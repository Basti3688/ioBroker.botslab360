'use strict';

/*
 * Created with @iobroker/create-adapter v2.3.0
 */

const net = require('net');
const utils = require('@iobroker/adapter-core');
const crypto = require('crypto');
const axios = require('axios').default;
const Json2iob = require('json2iob');
const quc = require('./lib/quc');
const api = require('./lib/api');
const china = require('./lib/china');
const rooms = require('./lib/rooms');

const REGIONS = ['na1', 'eu1', 'ap1'];
// Room cleaning: how long to wait for a fresh map, and how often to ask again meanwhile
// (a docked robot may answer the first request late or not at all).
const MAP_WAIT_MS = 45000;
const MAP_RESEND_MS = 12000;
// Push socket: a connection that held this long was healthy, so its loss starts a new count.
const PUSH_STABLE_MS = 60000;
// Consecutive push failures before they are reported as an error, and how often afterwards.
const PUSH_ERROR_AFTER = 3;
const PUSH_ERROR_EVERY = 30;
// China: a stored session is resumed after a restart. If the server cannot be reached the
// resume is repeated with a growing delay instead of falling back to the password login,
// because every password login may be answered with a captcha.
const RESUME_RETRY_MS = 60000;
const RESUME_RETRY_MAX_MS = 15 * 60000;
// Answers without a usable errno in a row (about 6 h) after which the password login is used again.
const RESUME_UNCLEAR_LIMIT = 30;
// Other errnos of the sid mint may be temporary; only repeated ones lead to the password login.
const RESUME_REJECT_LIMIT = 3;
// Pause for automatic password logins after the server refused the sid of a fresh one.
const PASSWORD_PAUSE_MS = 6 * 60 * 60000;
// Login errno for a wrong or expired captcha code.
const ERRNO_CAPTCHA_WRONG = 5011;
// v1 codes that mean the session is no longer accepted and a fresh login is required.
const AUTH_FAILURE_CODES = [100003];

class Botslab360 extends utils.Adapter {
  /**
   * @param {Partial<utils.AdapterOptions>} [options={}]
   */
  constructor(options) {
    super({
      ...options,
      name: 'botslab360',
    });
    this.on('ready', this.onReady.bind(this));
    this.on('stateChange', this.onStateChange.bind(this));
    this.on('unload', this.onUnload.bind(this));
    this.deviceArray = [];
    this.session = {};
    this.device = null;
    this.pendingCaptcha = null;
    this.started = false;
    this.discovering = false;
    this.sessionUnproven = false;
    this.resumeTimeout = null;
    this.resumeDelayMs = RESUME_RETRY_MS;
    this.resumeFailures = 0;
    this.resumeUnclear = 0;
    this.resumeRejected = 0;
    this.authPromise = null;
    this.mintRefused = false;
    this.passwordPausedUntil = 0;
    this.pushClient = null;
    this.pushBuffer = Buffer.alloc(0);
    this.pushReconnectTimeout = null;
    this.unloaded = false;
    this.mapWaiters = {};
    this.roomBusy = {};
    this.mapProblem = {};
    this.mapWaitMs = MAP_WAIT_MS;
    this.mapResendMs = MAP_RESEND_MS;
    this.pushConnectedAt = 0;
    this.pushFailures = 0;
    this.json2iob = new Json2iob(this);
    this.requestClient = axios.create();
  }

  async onReady() {
    this.setState('info.connection', false, true);

    if (this.config.interval < 0.5) {
      this.log.info('Set interval to minimum 0.5');
      this.config.interval = 0.5;
    }
    this.isChina = this.config.server === 'china';
    if (!this.isChina && !REGIONS.includes(this.config.region)) {
      this.config.region = 'eu1';
    }
    if (!this.config.email || !this.config.password) {
      this.log.error('Please enter your 360/Botslab account email and password in the instance settings');
      return;
    }

    this.subscribeStates('*');
    await this.ensureInfoObjects();
    this.device = await this.loadDeviceIdentity();
    this.log.debug(`Configured server=${this.isChina ? 'china' : 'international'}, region=${this.config.region}, interval=${this.config.interval} min`);
    this.log.debug(`Device identity mid=${this.device.mid} androidid=${this.device.androidid} m2=${this.device.m2}`);

    if (!(await this.login())) {
      return;
    }
  }

  // Discovery, polling and session refresh. Runs once after the first successful login
  // (initial or after a solved captcha), so recovering from a captcha resumes the adapter
  // while the periodic re-login does not restart discovery.
  async startOnce() {
    if (this.started) {
      // A resumed session may have been rejected before the devices were found.
      if (!this.deviceArray.length) {
        await this.discover();
      }
      return;
    }
    this.started = true;
    await this.discover();
    this.updateInterval = setInterval(
      async () => {
        await this.updateDevices();
      },
      this.config.interval * 60 * 1000,
    );
    // Refresh the session periodically; the sid is cheap to re-mint with the stable device.
    this.refreshTokenInterval = setInterval(
      () => {
        this.login().catch((error) => this.log.error(`Session refresh failed: ${error.message}`));
      },
      12 * 60 * 60 * 1000,
    );
  }

  async discover() {
    if (this.discovering) {
      return;
    }
    this.discovering = true;
    try {
      await this.getDeviceList();
      await this.updateDevices();
    } finally {
      this.discovering = false;
    }
  }

  async ensureInfoObjects() {
    await this.setObjectNotExistsAsync('info.session', {
      type: 'state',
      common: { name: 'Stored login session (encrypted)', type: 'string', role: 'text', read: true, write: false },
      native: {},
    });
    await this.setObjectNotExistsAsync('info.deviceId', {
      type: 'state',
      common: { name: 'Persisted device fingerprint', type: 'string', role: 'text', read: true, write: false },
      native: {},
    });
    await this.setObjectNotExistsAsync('info.captchaImage', {
      type: 'state',
      common: { name: 'Captcha image (data URL) to solve', type: 'string', role: 'text', read: true, write: false },
      native: {},
    });
    await this.setObjectNotExistsAsync('info.captchaRequest', {
      type: 'state',
      common: { name: 'Write the solved captcha code here to continue login', type: 'string', role: 'text', read: true, write: true },
      native: {},
    });
  }

  // A stable device fingerprint avoids the risk engine treating every login as a new
  // device (which forces a captcha). It is generated once and kept across restarts.
  async loadDeviceIdentity() {
    const state = await this.getStateAsync('info.deviceId');
    if (state && typeof state.val === 'string' && state.val) {
      try {
        const parsed = JSON.parse(state.val);
        if (parsed && parsed.mid && parsed.androidid && parsed.m2) {
          return parsed;
        }
      } catch {
        // fall through and regenerate
      }
    }
    const device = quc.createDeviceIdentity();
    await this.setStateAsync('info.deviceId', JSON.stringify(device), true);
    return device;
  }

  /**
   * Log in with email/password and mint a session id. When a captcha is required the
   * image is exposed via info.captchaImage and the solved code is read back from
   * info.captchaRequest.
   * China: without a captcha code the stored session is resumed first; the password is only
   * used when there is none or the server rejects it.
   * @param {string} [captchaCode]
   * @param {boolean} [usePassword] skip the stored session
   */
  async login(captchaCode, usePassword) {
    if (this.authPromise) {
      if (captchaCode) {
        this.log.debug('A login is already running; ignoring this captcha code');
        return false;
      }
    } else {
      // Only one login at a time; parallel callers share its result.
      this.authPromise = this.authenticate(captchaCode, usePassword).finally(() => {
        this.authPromise = null;
      });
    }
    if (!(await this.authPromise)) {
      return false;
    }
    // Outside the shared login: discovery may itself have to log in again.
    await this.startOnce();
    return true;
  }

  async authenticate(captchaCode, usePassword) {
    // A captcha is already waiting for the user; suppress automatic logins (periodic
    // refresh, auth-failure retries) that would overwrite its image and sc token.
    if (this.pendingCaptcha && !captchaCode) {
      this.log.debug('Captcha pending; deferring login until the solved code is provided');
      return false;
    }
    this.clearResumeRetry();
    let outcome;
    try {
      outcome = await this.tryLogin(captchaCode, usePassword);
    } catch (error) {
      this.log.error(`360 login failed (${error instanceof Error ? error.message : String(error)})`);
      outcome = 'retry';
    }
    if (outcome === 'ok') {
      this.resumeDelayMs = RESUME_RETRY_MS;
      this.resumeFailures = 0;
      this.resumeUnclear = 0;
      this.resumeRejected = 0;
      this.setState('info.connection', true, true);
      return true;
    }
    // Once running, the next poll or refresh tries again on its own.
    if (outcome === 'retry' && this.isChina && !this.deviceArray.length) {
      this.scheduleResumeRetry();
    }
    return false;
  }

  /**
   * @returns {Promise<'ok' | 'retry' | 'stop'>} 'stop': retrying alone would not help
   */
  async tryLogin(captchaCode, usePassword) {
    if (this.isChina && !captchaCode) {
      if (usePassword) {
        await this.clearSession();
      } else {
        const resumed = await this.resumeSession();
        if (resumed !== 'none') {
          return resumed === 'ok' ? 'ok' : 'retry';
        }
      }
      if (this.unloaded) {
        return 'stop';
      }
      if (Date.now() < this.passwordPausedUntil) {
        return 'retry';
      }
    }
    const backend = quc.backendFor(this.config.server);
    const opts = {
      backend: backend.id,
      email: String(this.config.email).trim(),
      password: String(this.config.password),
      device: this.device,
      needDeviceCheck: 0,
      debug: (m) => this.log.debug(m),
    };
    if (this.pendingCaptcha && captchaCode) {
      opts.captcha = { sc: this.pendingCaptcha.sc, code: String(captchaCode).trim() };
    }

    // China logs in against a single host (no region). International tries the configured
    // region first and falls through the others on a "account does not exist" errno, since
    // the login host is region-scoped. On a captcha retry the region is already fixed.
    const regionsToTry = !backend.regional
      ? [null]
      : this.pendingCaptcha && captchaCode
        ? [this.config.region]
        : [this.config.region, ...REGIONS.filter((r) => r !== this.config.region)];

    let result;
    let usedRegion = this.config.region;
    for (let i = 0; i < regionsToTry.length; i++) {
      const region = regionsToTry[i];
      this.log.debug(`Login attempt server=${backend.id} region=${region} email=${opts.email} captchaCode=${captchaCode ? 'yes' : 'no'}`);
      try {
        result = await quc.login(this.requestClient, { ...opts, region });
      } catch (error) {
        this.log.error(`360 login request failed (${this.getRequestFailure(error)})`);
        return 'retry';
      }
      usedRegion = region;
      if (backend.regional && result.errno === backend.errnoAccountNotFound && i < regionsToTry.length - 1) {
        this.log.info(`Account not found on region ${region}, trying the next region`);
        continue;
      }
      break;
    }

    // Adopt the region that answered, so mintSid and every later /v1 call use the same
    // host. This is a session switch; update the instance setting to make it permanent.
    if (backend.regional && usedRegion !== this.config.region) {
      this.log.info(`Account found on region ${usedRegion}; using it for this session. Set region=${usedRegion} in the instance settings to make it permanent.`);
      this.config.region = usedRegion;
    }
    const region = this.config.region;

    if (result.captchaRequired) {
      await this.requestCaptcha(region);
      return this.pendingCaptcha ? 'stop' : 'retry';
    }
    if (result.errno !== 0) {
      this.log.error(`360 login failed (errno ${result.errno}${result.errmsg ? ': ' + result.errmsg : ''})`);
      this.setState('info.connection', false, true);
      if (captchaCode && result.errno === ERRNO_CAPTCHA_WRONG) {
        // The old token is used up; without a new image only a restart would help.
        this.pendingCaptcha = null;
        await this.requestCaptcha(region);
        return this.pendingCaptcha ? 'stop' : 'retry';
      }
      return result.errno === -1 ? 'retry' : 'stop';
    }

    this.pendingCaptcha = null;
    // Store first: if the sid mint fails now, the next attempt needs no password.
    if (this.isChina) {
      await this.saveSession(result);
      // Fresh tokens: worth resuming even if the sid mint below fails.
      this.sessionUnproven = false;
    }
    this.mintRefused = false;
    if (await this.mintSession(result)) {
      this.passwordPausedUntil = 0;
      this.log.info('360 login successful');
      return 'ok';
    }
    // Repeating the password login against a refusing server would only provoke captchas.
    if (this.mintRefused) {
      this.passwordPausedUntil = Date.now() + PASSWORD_PAUSE_MS;
    }
    return 'retry';
  }

  // Exchange the QUC Q/T/qid for a session id on the active backend and store the session.
  async mintSession(result) {
    if (this.isChina) {
      let mint;
      try {
        mint = await china.mintSid(this.requestClient, { session: { q: result.q, t: result.t, qid: result.qid }, debug: (m) => this.log.debug(m) });
      } catch (error) {
        this.log.error(`Session mint request failed (${this.getRequestFailure(error)})`);
        return false;
      }
      if (mint.errno !== 0) {
        this.log.error(`Session mint was rejected (errno ${mint.errno}${mint.errmsg ? ': ' + mint.errmsg : ''})`);
        this.mintRefused = mint.errno > 0;
        return false;
      }
      this.sessionUnproven = false;
      return this.adoptChinaSession(result, mint);
    }

    let mint;
    try {
      mint = await api.mintSid(this.requestClient, { region: this.config.region, session: { q: result.q, t: result.t }, m2: this.device.m2, debug: (m) => this.log.debug(m) });
    } catch (error) {
      this.log.error(`Session mint request failed (${this.getRequestFailure(error)})`);
      return false;
    }
    if (mint.code !== 0) {
      this.log.error(`Session mint was rejected (code ${mint.code}${mint.msg ? ': ' + mint.msg : ''})`);
      return false;
    }
    this.session = { q: result.q, t: result.t, qid: result.qid, sid: mint.sid };
    return true;
  }

  adoptChinaSession(auth, mint) {
    this.session = { q: auth.q, t: auth.t, qid: auth.qid, sid: mint.sid, pushKey: mint.pushKey };
    if (this.unloaded) {
      return false;
    }
    this.connectChinaPush();
    return true;
  }

  // A stored session only counts for the account it was created with.
  accountKey() {
    return crypto
      .createHash('sha256')
      .update(`${this.config.server}|${String(this.config.email).trim()}|${this.config.password}`)
      .digest('hex');
  }

  async saveSession(auth) {
    try {
      const value = JSON.stringify({ account: this.accountKey(), q: auth.q, t: auth.t, qid: auth.qid });
      await this.setStateAsync('info.session', this.encrypt(value), true);
    } catch (error) {
      this.log.error(`Could not store the login session: ${error instanceof Error ? error.message : String(error)}`);
    }
  }

  async clearSession() {
    await this.setStateAsync('info.session', '', true);
  }

  async loadSession() {
    try {
      const state = await this.getStateAsync('info.session');
      if (!state || typeof state.val !== 'string' || !state.val) {
        return null;
      }
      const stored = JSON.parse(this.decrypt(state.val));
      if (stored && stored.account === this.accountKey() && stored.q && stored.t && stored.qid) {
        return stored;
      }
    } catch {
      this.log.info('Stored login session is unreadable, using the password login');
    }
    return null;
  }

  /**
   * Mint a new sid from the stored Q/T session.
   * @returns {Promise<'ok' | 'none' | 'later'>} 'none': use the password login
   */
  async resumeSession() {
    const stored = await this.loadSession();
    if (!stored) {
      return 'none';
    }
    let mint = null;
    let problem = '';
    try {
      mint = await china.mintSid(this.requestClient, { session: stored, debug: (m) => this.log.debug(m) });
    } catch (error) {
      problem = this.getRequestFailure(error);
    }
    if (this.unloaded) {
      return 'later';
    }
    if (mint && mint.errno === 0) {
      this.sessionUnproven = true;
      this.adoptChinaSession(stored, mint);
      this.log.info('360 login resumed from the stored session');
      return 'ok';
    }
    if (mint && china.isSessionExpired(mint.errno)) {
      this.log.info('Stored login session has expired, using the password login');
      await this.clearSession();
      return 'none';
    }
    if (mint && mint.errno > 0) {
      problem = `errno ${mint.errno}${mint.errmsg ? ': ' + mint.errmsg : ''}`;
      this.resumeUnclear = 0;
      if (++this.resumeRejected >= RESUME_REJECT_LIMIT) {
        this.resumeRejected = 0;
        this.log.error(`Stored login session was rejected (${problem}), using the password login`);
        return 'none';
      }
    } else if (mint) {
      problem = mint.errmsg || 'unclear answer';
      if (++this.resumeUnclear >= RESUME_UNCLEAR_LIMIT) {
        this.resumeUnclear = 0;
        return 'none';
      }
    } else {
      this.resumeUnclear = 0;
    }
    if (++this.resumeFailures === 3) {
      this.log.error(`Cannot resume the login session (${problem}), trying again later`);
    } else {
      this.log.debug(`Cannot resume the login session (${problem})`);
    }
    return 'later';
  }

  scheduleResumeRetry() {
    this.clearResumeRetry();
    if (this.unloaded) {
      return;
    }
    this.resumeTimeout = setTimeout(() => {
      this.resumeTimeout = null;
      this.login().catch((error) => this.log.error(`Login retry failed: ${error.message}`));
    }, this.resumeDelayMs);
    this.resumeDelayMs = Math.min(this.resumeDelayMs * 2, RESUME_RETRY_MAX_MS);
  }

  clearResumeRetry() {
    this.resumeTimeout && clearTimeout(this.resumeTimeout);
    this.resumeTimeout = null;
  }

  async requestCaptcha(region) {
    try {
      const captcha = await quc.getCaptcha(this.requestClient, { backend: this.config.server, region, device: this.device, debug: (m) => this.log.debug(m) });
      this.pendingCaptcha = { sc: captcha.sc };
      const b64 = captcha.image.toString('base64');
      await this.setStateAsync('info.captchaImage', 'data:image/jpeg;base64,' + b64, true);
      this.log.debug(`Captcha fetched: image ${captcha.image.length} bytes, sc length ${captcha.sc ? captcha.sc.length : 0}`);
      this.log.warn(
        'A captcha is required to log in. Open the image stored in state info.captchaImage (paste the data URL into a browser) and write the solved code to state info.captchaRequest.',
      );
      // Also emit the image inline in the log, so it can be read straight from the
      // downloaded log file without opening the state.
      this.log.info('Press on Log download/Protokolle -> Log herunterladen to see the captcha:');
      this.log.warn("<html><img src='data:image/jpeg;base64," + b64 + "' /></html>");
    } catch (error) {
      this.log.error(`Could not fetch captcha (${this.getRequestFailure(error)})`);
    }
  }

  getRequestFailure(error) {
    if (error && error.response && Number.isInteger(error.response.status)) {
      return `HTTP ${error.response.status}`;
    }
    if (error && typeof error.code === 'string' && /^[A-Z0-9_]+$/.test(error.code)) {
      return error.code;
    }
    return 'request failed';
  }

  // Re-login on an authentication failure, then run the given retry once.
  async handleAuthFailure(retry, usedSid) {
    // A late answer for an older sid: the session has been renewed meanwhile.
    if (usedSid && this.session.sid && usedSid !== this.session.sid) {
      if (retry) {
        await retry();
      }
      return;
    }
    this.log.info('Session rejected, logging in again');
    // A resumed session that never answered a request is not worth resuming again.
    if (await this.login(undefined, this.sessionUnproven)) {
      if (retry) {
        await retry();
      }
    } else {
      this.setState('info.connection', false, true);
      if (this.pendingCaptcha) {
        this.log.warn('Re-login needs a captcha: the pending request was dropped and must be repeated after solving info.captchaRequest');
      }
    }
  }

  async getDeviceList(retried = false) {
    if (this.isChina) {
      return this.getDeviceListChina();
    }
    let res;
    try {
      res = await api.request(this.requestClient, {
        region: this.config.region,
        method: 'get',
        path: '/v1/iot/device/list',
        session: this.session,
        m2: this.device.m2,
        debug: (m) => this.log.debug(m),
      });
    } catch (error) {
      this.log.error(`Device list request failed (${this.getRequestFailure(error)})`);
      return;
    }
    if (res && AUTH_FAILURE_CODES.includes(Number(res.code))) {
      if (!retried) {
        await this.handleAuthFailure(() => this.getDeviceList(true));
      } else {
        this.log.error('Device list still unauthorized after re-login');
      }
      return;
    }
    if (!res || Number(res.code) !== 0) {
      this.log.error(`Device list failed (code ${res && res.code}${res && res.msg ? ': ' + res.msg : ''})`);
      return;
    }

    this.log.debug(`Device list raw response: ${JSON.stringify(res)}`);
    const devices = (res.data && res.data.devices) || [];
    this.log.info(`Found ${devices.length} devices`);
    for (const device of devices) {
      const id = String(device.sn || device.did || device.device_id || '').trim();
      if (!id) {
        this.log.debug('Skipping device without an id: ' + JSON.stringify(device));
        continue;
      }
      this.deviceArray.push(id);
      const name = device.nickname || device.device_name || device.model || id;

      await this.setObjectNotExistsAsync(id, {
        type: 'device',
        common: { name },
        native: {},
      });
      await this.setObjectNotExistsAsync(id + '.remote', {
        type: 'channel',
        common: { name: 'Remote Controls' },
        native: {},
      });

      const remoteArray = [
        { command: 'Refresh', name: 'True = Refresh', type: 'boolean', role: 'button', def: false },
        {
          command: 'set_property',
          name: 'Set properties (JSON array, e.g. [{"siid":2,"piid":2,"value":1}])',
          type: 'string',
          role: 'json',
          def: '',
        },
        {
          command: 'invoke_service',
          name: 'Invoke a service (JSON, e.g. {"siid":2,"aiid":1,"params":[]})',
          type: 'string',
          role: 'json',
          def: '',
        },
      ];
      for (const remote of remoteArray) {
        await this.setObjectNotExistsAsync(id + '.remote.' + remote.command, {
          type: 'state',
          common: {
            name: remote.name,
            type: remote.type,
            role: remote.role,
            def: remote.def,
            write: true,
            read: true,
          },
          native: {},
        });
      }
      this.json2iob.parse(id + '.general', device, { forceIndex: true, channelName: 'Device information' });
    }
  }

  async updateDevices(retried = false) {
    if (this.isChina) {
      return this.updateDevicesChina();
    }
    for (const id of this.deviceArray) {
      let res;
      try {
        res = await api.request(this.requestClient, {
          region: this.config.region,
          method: 'post',
          path: '/v1/iot/device/get_info',
          session: this.session,
          m2: this.device.m2,
          data: JSON.stringify({ device_id: id }),
          debug: (m) => this.log.debug(m),
        });
      } catch (error) {
        this.log.error(`Update request failed (${this.getRequestFailure(error)})`);
        continue;
      }
      if (res && AUTH_FAILURE_CODES.includes(Number(res.code))) {
        if (!retried) {
          await this.handleAuthFailure(() => this.updateDevices(true));
        } else {
          this.log.error('Device update still unauthorized after re-login');
        }
        return;
      }
      if (!res || Number(res.code) !== 0) {
        this.log.debug(`Update for ${id} returned code ${res && res.code}`);
        continue;
      }
      this.log.debug(`get_info raw response for ${id}: ${JSON.stringify(res)}`);
      this.json2iob.parse(id + '.status', res.data, { forceIndex: true, channelName: 'Status of the device' });
    }
  }

  async getDeviceListChina(retried = false) {
    let res;
    const sid = this.session.sid;
    try {
      res = await china.getDevices(this.requestClient, { session: this.session, debug: (m) => this.log.debug(m) });
    } catch (error) {
      this.log.error(`Device list request failed (${this.getRequestFailure(error)})`);
      return;
    }
    if (china.isSessionExpired(res.errno)) {
      if (!retried) {
        await this.handleAuthFailure(() => this.getDeviceListChina(true), sid);
      } else {
        this.log.error('Device list still unauthorized after re-login');
      }
      return;
    }
    if (res.errno !== 0) {
      this.log.error(`Device list failed (errno ${res.errno}${res.errmsg ? ': ' + res.errmsg : ''})`);
      return;
    }

    this.sessionUnproven = false;
    this.log.info(`Found ${res.list.length} devices`);
    for (const device of res.list) {
      const id = String(device.sn || '').trim();
      if (!id) {
        this.log.debug('Skipping device without an id: ' + JSON.stringify(device));
        continue;
      }
      this.deviceArray.push(id);
      const name = [device.title, device.hardware].filter(Boolean).join(' ') || id;

      await this.setObjectNotExistsAsync(id, {
        type: 'device',
        common: { name },
        native: {},
      });
      await this.setObjectNotExistsAsync(id + '.remote', {
        type: 'channel',
        common: { name: 'Remote Controls' },
        native: {},
      });
      for (const remote of china.REMOTE_COMMANDS) {
        await this.setObjectNotExistsAsync(id + '.remote.' + remote.command, {
          type: 'state',
          common: { name: remote.name, type: 'boolean', role: 'button', def: false, write: true, read: true },
          native: {},
        });
      }
      this.json2iob.parse(id + '.general', device, { forceIndex: true, channelName: 'Device information' });
      await this.ensureRoomObjects(id);
    }
  }

  async ensureRoomObjects(id) {
    await this.setObjectNotExistsAsync(id + '.rooms', { type: 'channel', common: { name: 'Rooms' }, native: {} });
    const objects = {
      'remote.cleanRooms': { name: 'Clean rooms (ids or names, comma separated)', role: 'text', write: true },
      'rooms.list': { name: 'Rooms of the current map (JSON)', role: 'json', write: false },
      'rooms.lastResult': { name: 'Result of the last room cleaning request', role: 'text', write: false },
    };
    for (const [key, common] of Object.entries(objects)) {
      await this.setObjectNotExistsAsync(id + '.' + key, {
        type: 'state',
        common: { ...common, type: 'string', read: true, def: '' },
        native: {},
      });
    }
  }

  // List the rooms of every map that arrives and hand it to a waiting room request.
  // A map is never stored for later: sending old room definitions would overwrite newer ones.
  async handleMap(sn, body) {
    let found = rooms.findMap(body);
    if (found && found.url) {
      try {
        const res = await this.requestClient({ method: 'get', url: found.url, timeout: 15000 });
        found = rooms.findMap(res.data);
      } catch (error) {
        this.mapProblem[sn] = 'Karten-Download fehlgeschlagen';
        throw error;
      }
      if (!found || !found.mapInfo) {
        this.mapProblem[sn] = 'heruntergeladene Karte ohne Raeume oder ohne cleanId';
        return;
      }
    }
    if (!found || !found.mapInfo) {
      if (rooms.hasSmartArea(body)) {
        this.mapProblem[sn] = 'Karte mit Raeumen empfangen, aber ohne cleanId';
      }
      return;
    }
    if (!this.deviceArray.includes(sn)) {
      return;
    }
    await this.setStateAsync(sn + '.rooms.list', JSON.stringify(rooms.listRooms(found.mapInfo)), true);
    if (this.mapWaiters[sn]) {
      this.mapWaiters[sn](found.mapInfo);
    }
  }

  // Request the map and wait for it on the push socket. null if none arrives in time.
  // The request (read only) is repeated while waiting; the first map that arrives wins.
  async requestFreshMap(sn) {
    let timer;
    let resend;
    delete this.mapProblem[sn];
    const waiter = new Promise((resolve) => {
      this.mapWaiters[sn] = resolve;
      timer = setTimeout(() => resolve(null), this.mapWaitMs);
    });
    try {
      resend = setInterval(() => this.repeatMapRequest(sn), this.mapResendMs);
      // Not awaited: only the waiter and its timeout decide how long we wait, so a hanging
      // request can never start the cleaning minutes later.
      this.sendCommandChina(sn, '30000', false).catch((error) => this.log.debug(`Map request failed: ${error.message}`));
      return await waiter;
    } finally {
      clearTimeout(timer);
      clearInterval(resend);
      delete this.mapWaiters[sn];
    }
  }

  // A repeated map request stays quiet and never triggers a new login (that would rebuild
  // the push socket we are waiting on); the first request has already done both.
  async repeatMapRequest(sn) {
    try {
      const { infoType, data } = china.buildCommand('30000');
      await china.sendCommand(this.requestClient, { session: this.session, sn, infoType, data, debug: (m) => this.log.debug(m) });
    } catch (error) {
      this.log.debug(`Repeated map request failed: ${error.message}`);
    }
  }

  async cleanRooms(sn, input) {
    const report = async (text, failed) => {
      if (failed) {
        this.log.error(`Room cleaning ${sn}: ${text}`);
      }
      await this.setStateAsync(sn + '.rooms.lastResult', `${new Date().toISOString()} ${text}`, true);
    };
    if (this.roomBusy[sn]) {
      await report('abgelehnt: vorheriger Raumstart laeuft noch', true);
      return;
    }
    this.roomBusy[sn] = true;
    try {
      const mapInfo = await this.requestFreshMap(sn);
      if (this.unloaded) {
        return;
      }
      if (!mapInfo) {
        await report(`abgebrochen, nichts gesendet: ${this.mapProblem[sn] || `in ${Math.round(this.mapWaitMs / 1000)} s keine Karte empfangen`}`, true);
        return;
      }
      const ids = rooms.resolveRooms(input, rooms.listRooms(mapInfo));
      const request = {
        sn,
        cleanId: mapInfo.cleanId,
        areaSetting: rooms.buildAreaSetting(mapInfo, ids),
        debug: (m) => this.log.debug(m),
      };
      const sid = this.session.sid;
      let res = await rooms.postRoomCleaning(this.requestClient, { ...request, session: this.session });
      if (china.isSessionExpired(res.errno)) {
        await this.handleAuthFailure(async () => {
          res = await rooms.postRoomCleaning(this.requestClient, { ...request, session: this.session });
        }, sid);
      }
      if (res.errno !== 0) {
        await report(`fehlgeschlagen: errno ${res.errno}${res.errmsg ? ' ' + res.errmsg : ''}`, true);
        return;
      }
      await report(`gesendet: Raeume ${ids.join(',')}`, false);
    } catch (error) {
      await report(`abgebrochen: ${error instanceof Error ? error.message : String(error)}`, true);
    } finally {
      this.roomBusy[sn] = false;
    }
  }

  // Poll trigger only: the /clean/cmd/send response is a bare ACK. The device answers
  // asynchronously on the push socket (see connectChinaPush), which publishes the state.
  async updateDevicesChina(retried = false) {
    for (const id of this.deviceArray) {
      let res;
      const sid = this.session.sid;
      try {
        res = await china.sendCommand(this.requestClient, { session: this.session, sn: id, infoType: '20001', data: '', debug: (m) => this.log.debug(m) });
      } catch (error) {
        this.log.error(`Update request failed (${this.getRequestFailure(error)})`);
        continue;
      }
      if (china.isSessionExpired(res.errno)) {
        if (!retried) {
          await this.handleAuthFailure(() => this.updateDevicesChina(true), sid);
        } else {
          this.log.error('Device update still unauthorized after re-login');
        }
        return;
      }
      if (res.errno !== 0) {
        this.log.debug(`Update for ${id} returned errno ${res.errno}`);
      } else {
        this.sessionUnproven = false;
      }
    }
  }

  async sendCommandChina(deviceId, commandKey, retried) {
    const { infoType, data } = china.buildCommand(commandKey);
    let res;
    this.log.debug(`China command ${commandKey} for ${deviceId} infoType=${infoType} data=${data}`);
    const sid = this.session.sid;
    try {
      res = await china.sendCommand(this.requestClient, { session: this.session, sn: deviceId, infoType, data, debug: (m) => this.log.debug(m) });
    } catch (error) {
      this.log.error(`${commandKey} for ${deviceId} failed (${this.getRequestFailure(error)})`);
      return;
    }
    if (china.isSessionExpired(res.errno)) {
      if (!retried) {
        await this.handleAuthFailure(() => this.sendCommandChina(deviceId, commandKey, true), sid);
      } else {
        this.log.error(`${commandKey} for ${deviceId} still unauthorized after re-login`);
      }
      return;
    }
    if (res.errno !== 0) {
      this.log.error(`${commandKey} for ${deviceId} failed (errno ${res.errno}${res.errmsg ? ': ' + res.errmsg : ''})`);
    }
  }

  // China device state is not returned by the cmd endpoint; it is pushed asynchronously
  // over a persistent TCP socket. Connect, handshake with the sid, keep alive with a ping,
  // and publish each decoded frame to <sn>.status. Reconnects on close.
  connectChinaPush() {
    if (this.unloaded) {
      return;
    }
    this.log.debug('connectChinaPush');
    const sid = this.session && this.session.sid;
    if (!sid) {
      this.log.error('Cannot connect to device updates because session data is missing');
      return;
    }
    // Tear down any previous socket and timers before opening a fresh connection.
    this.stopPush();
    if (this.unloaded) {
      return;
    }

    const client = new net.Socket();
    this.pushClient = client;
    this.pushBuffer = Buffer.alloc(0);
    this.pushConnectedAt = 0;
    client.connect(china.PUSH_PORT, china.PUSH_HOST);

    client.on('connect', () => {
      this.log.debug('China push connected');
      this.pushConnectedAt = Date.now();
      const activeSid = this.session && this.session.sid;
      if (this.unloaded || !activeSid) {
        if (!activeSid) {
          this.log.error('Cannot connect to device updates because session data is missing');
        }
        client.destroy();
        return;
      }
      client.write('\x00\x05\x00\x02\x00Ecv:1.7\n');
      client.write('t:30\n');
      client.write(`u:${activeSid}@60009\n`);
      client.write(`ts:${Date.now()}`);
      // Start the keep-alive only after the handshake so it can never precede it.
      this.pushPingInterval && clearInterval(this.pushPingInterval);
      this.pushPingInterval = setInterval(() => {
        client.write('\x00\x05\x00\x00');
      }, 25000);
    });

    client.on('data', (chunk) => {
      this.pushBuffer = Buffer.concat([this.pushBuffer, chunk]);
      this.processPushBuffer(client);
    });

    client.on('close', () => {
      this.log.debug('China push closed');
      // A healthy connection that ends without an error also starts a new count.
      if (this.pushConnectedAt && Date.now() - this.pushConnectedAt >= PUSH_STABLE_MS) {
        this.pushFailures = 0;
      }
      this.pushPingInterval && clearInterval(this.pushPingInterval);
      this.pushPingInterval = null;
      this.pushBuffer = Buffer.alloc(0);
      this.schedulePushReconnect();
    });

    client.on('error', (error) => this.reportPushError(error));
  }

  // The server drops the long lived connection now and then and the reconnect fixes it,
  // so only repeated failures in a row are worth an error.
  reportPushError(error) {
    if (this.pushConnectedAt && Date.now() - this.pushConnectedAt >= PUSH_STABLE_MS) {
      this.pushFailures = 0;
    }
    this.pushConnectedAt = 0;
    this.pushFailures++;
    const text = `China push error: ${error.message} (${this.pushFailures} in a row)`;
    if (this.pushFailures === PUSH_ERROR_AFTER || this.pushFailures % PUSH_ERROR_EVERY === 0) {
      this.log.error(text);
    } else {
      this.log.debug(text);
    }
  }

  // Extract every complete frame currently buffered, ack each and publish the decoded state.
  processPushBuffer(client) {
    const pushKey = this.session && this.session.pushKey;
    // The base64/JSON body is ASCII; latin1 keeps a 1:1 byte-to-char mapping for scanning.
    let text = this.pushBuffer.toString('latin1');
    let lastBrace = text.lastIndexOf('}');
    while (lastBrace >= 0) {
      const firstBrace = text.indexOf('{');
      if (firstBrace < 0 || firstBrace > lastBrace) {
        // A closing brace with no matching opener: drop up to it to avoid a stuck buffer.
        this.pushBuffer = this.pushBuffer.subarray(lastBrace + 1);
        return;
      }
      const frame = this.pushBuffer.subarray(0, lastBrace + 1);
      this.pushBuffer = this.pushBuffer.subarray(lastBrace + 1);
      try {
        // Echo the binary header back as an ack (byte 3 set to 4), copied from the raw bytes.
        const nul = frame.indexOf(0x00, 5);
        if (nul > 0) {
          const ack = Buffer.from(frame.subarray(0, nul));
          ack[3] = 4;
          client.write(ack);
        }
        if (!pushKey) {
          this.log.error('Cannot decrypt device update because session data is missing');
        } else {
          const decoded = china.decodePush(frame.toString('latin1'), pushKey);
          if (decoded) {
            this.json2iob.parse(decoded.sn + '.status', decoded.status, { forceIndex: true, channelName: 'Status of the device' });
            this.handleMap(decoded.sn, decoded.body).catch((error) => this.log.error(`Could not process room map: ${error.message}`));
          }
        }
      } catch (error) {
        this.log.error(`Could not process device update: ${error instanceof Error ? error.message : String(error)}`);
      }
      text = this.pushBuffer.toString('latin1');
      lastBrace = text.lastIndexOf('}');
    }
  }

  schedulePushReconnect() {
    if (this.unloaded || this.pushReconnectTimeout) {
      return;
    }
    this.pushReconnectTimeout = setTimeout(() => {
      this.pushReconnectTimeout = null;
      this.connectChinaPush();
    }, 10000);
  }

  // Stop the push socket and all its timers.
  stopPush() {
    this.pushPingInterval && clearInterval(this.pushPingInterval);
    this.pushPingInterval = null;
    this.pushReconnectTimeout && clearTimeout(this.pushReconnectTimeout);
    this.pushReconnectTimeout = null;
    if (this.pushClient) {
      this.pushClient.removeAllListeners();
      this.pushClient.destroy();
      this.pushClient = null;
    }
    this.pushBuffer = Buffer.alloc(0);
  }

  async onUnload(callback) {
    try {
      this.unloaded = true;
      // End waiting room requests (clears their timers); cleanRooms then sends nothing.
      Object.values(this.mapWaiters).forEach((resolve) => resolve(null));
      this.setState('info.connection', false, true);
      this.updateInterval && clearInterval(this.updateInterval);
      this.refreshTokenInterval && clearInterval(this.refreshTokenInterval);
      this.clearResumeRetry();
      this.stopPush();
      callback();
    } catch {
      callback();
    }
  }

  /**
   * @param {string} id
   * @param {ioBroker.State | null | undefined} state
   */
  async onStateChange(id, state) {
    if (!state || state.ack) {
      return;
    }

    if (id.endsWith('info.captchaRequest')) {
      const code = String(state.val || '').trim();
      if (code && this.pendingCaptcha) {
        this.log.info('Retrying login with the provided captcha code');
        await this.login(code);
      }
      return;
    }

    const deviceId = id.split('.')[2];
    const command = id.split('.')[4];
    if (!deviceId || !command) {
      return;
    }

    if (command === 'Refresh') {
      await this.updateDevices();
      return;
    }

    if (this.isChina) {
      if (id.endsWith('.remote.cleanRooms')) {
        await this.cleanRooms(deviceId, state.val);
        return;
      }
      // China remote states are boolean buttons keyed by the command name.
      await this.sendCommandChina(deviceId, command, false);
      return;
    }

    let payload;
    try {
      payload = JSON.parse(String(state.val));
    } catch {
      this.log.error(`${command} expects a valid JSON value`);
      return;
    }

    let path;
    let data;
    if (command === 'set_property') {
      path = '/v1/iot/device/set_property';
      data = { device_id: deviceId, properties: payload };
    } else if (command === 'invoke_service') {
      path = '/v1/iot/device/invoke_service';
      // device_id comes from the state path and must win over any device_id in the payload.
      data = { ...payload, device_id: deviceId };
    } else {
      return;
    }

    await this.sendCommand(deviceId, command, path, data, false);
  }

  async sendCommand(deviceId, command, path, data, retried) {
    let res;
    this.log.debug(`${command} for ${deviceId} payload: ${JSON.stringify(data)}`);
    try {
      res = await api.request(this.requestClient, {
        region: this.config.region,
        method: 'post',
        path,
        session: this.session,
        m2: this.device.m2,
        data: JSON.stringify(data),
        debug: (m) => this.log.debug(m),
      });
    } catch (error) {
      this.log.error(`${command} for ${deviceId} failed (${this.getRequestFailure(error)})`);
      return;
    }
    if (res && AUTH_FAILURE_CODES.includes(Number(res.code))) {
      if (!retried) {
        await this.handleAuthFailure(() => this.sendCommand(deviceId, command, path, data, true));
      } else {
        this.log.error(`${command} for ${deviceId} still unauthorized after re-login`);
      }
      return;
    }
    if (!res || Number(res.code) !== 0) {
      this.log.error(`${command} for ${deviceId} failed (code ${res && res.code}${res && res.msg ? ': ' + res.msg : ''})`);
      return;
    }
    this.log.debug(`${command} response: ${JSON.stringify(res)}`);
  }
}

if (require.main !== module) {
  /**
   * @param {Partial<utils.AdapterOptions>} [options={}]
   */
  module.exports = (options) => new Botslab360(options);
} else {
  new Botslab360();
}
