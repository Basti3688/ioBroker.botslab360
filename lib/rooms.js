'use strict';

// Room cleaning for the China (360Robot) backend.
// Ported from placix/python-botslab360 (MIT, Copyright (c) 2026 placix): rooms.py,
// map_info.py and client.py (_post_room_cleaning).
//
// MIT License. Permission is hereby granted, free of charge, to any person obtaining a copy of this
// software and associated documentation files (the "Software"), to deal in the Software without
// restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute,
// sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions: The above copyright notice and this
// permission notice shall be included in all copies or substantial portions of the Software.
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
// NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
// NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES
// OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
// CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
const crypto = require('crypto');

const BASE = 'https://q.smart.360.cn';
const ROOM_CLEANING_PATH = '/clean/record/setAreaAndCleaning';

const REFERENCE_FIELDS = ['active', 'cacheType', 'forbidType', 'mode', 'name', 'roomType', 'tag', 'vertexs', 'windMode'];
const PRIMITIVE_DEFAULTS = { cleanTimes: 0, id: 0, material: 0, radius: 0, relativeRoom: -1, waterPump: 0 };

function parseMaybeJson(value) {
  if (typeof value !== 'string') {
    return value;
  }
  const text = value.trim();
  if (!text.startsWith('{') && !text.startsWith('[')) {
    return value;
  }
  try {
    return JSON.parse(text);
  } catch {
    return value;
  }
}

const isObject = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);

// Search one decoded push body for the map: either the MapInfo itself or a download URL.
function findMap(value, depth = 0) {
  const node = parseMaybeJson(value);
  if (depth > 6 || node === null || typeof node !== 'object') {
    return null;
  }
  if (isObject(node)) {
    const smartArea = parseMaybeJson(node.smartArea);
    if (isObject(smartArea) && Array.isArray(smartArea.value) && typeof node.cleanId === 'string' && node.cleanId) {
      return { mapInfo: { mapId: node.mapId, cleanId: node.cleanId, smartArea } };
    }
    if (typeof node.pushDataUrl === 'string' && /^https?:\/\//.test(node.pushDataUrl)) {
      return { url: node.pushDataUrl };
    }
  }
  for (const child of Object.values(node)) {
    const found = findMap(child, depth + 1);
    if (found) {
      return found;
    }
  }
  return null;
}

// True if any level carries room definitions, even without a usable cleanId.
function hasSmartArea(value, depth = 0) {
  const node = parseMaybeJson(value);
  if (depth > 6 || node === null || typeof node !== 'object') {
    return false;
  }
  return Object.entries(node).some(([key, child]) => key === 'smartArea' || hasSmartArea(child, depth + 1));
}

function decodeName(name) {
  if (typeof name !== 'string' || !name) {
    return '';
  }
  return Buffer.from(name.replace(/ /g, '+'), 'base64').toString('utf8').trim();
}

function listRooms(mapInfo) {
  return mapInfo.smartArea.value.filter((a) => isObject(a) && Number.isInteger(a.id)).map((a) => ({ id: a.id, name: decodeName(a.name) }));
}

// "3,4" or "Bad, Wohnzimmer" -> room ids. Throws instead of guessing.
function resolveRooms(input, rooms) {
  const tokens = String(input == null ? '' : input)
    .split(/[,;]/)
    .map((t) => t.trim())
    .filter(Boolean);
  if (!tokens.length) {
    throw new Error('keine Raeume angegeben');
  }
  const ids = tokens.map((token) => {
    const matches = /^\d+$/.test(token)
      ? rooms.filter((r) => r.id === Number(token))
      : rooms.filter((r) => r.name.toLowerCase() === token.toLowerCase());
    if (matches.length !== 1) {
      throw new Error(matches.length ? `Raumname "${token}" mehrfach vorhanden, bitte ID verwenden` : `unbekannter Raum "${token}"`);
    }
    return matches[0].id;
  });
  return [...new Set(ids)];
}

// Encode like the Android app's default Gson instance.
function gsonJson(value) {
  return JSON.stringify(value).replace(/[<>&='\u007f-￿]/g, (c) => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'));
}

// Complete, unchanged room definitions; only activeIds selects what gets cleaned.
function buildAreaSetting(mapInfo, roomIds) {
  const source = mapInfo.smartArea;
  if (!Array.isArray(source.value) || !source.value.length) {
    throw new Error('Karte ohne Raumdefinitionen');
  }
  if (source.value.some((a) => !isObject(a) || !Number.isInteger(a.id))) {
    throw new Error('Karte mit ungueltiger Raumdefinition');
  }
  const result = {};
  for (const field of ['activeIds', 'areaCleanActiveId']) {
    if (source[field] != null) {
      result[field] = source[field];
    }
  }
  result.autoOrder = typeof source.autoOrder === 'boolean' ? source.autoOrder : false;
  result.cleanTimes = Number.isInteger(source.cleanTimes) ? source.cleanTimes : 0;
  result.isAttrOn = Number.isInteger(source.isAttrOn) ? source.isAttrOn : 0;
  result.mapId = Number.isInteger(source.mapId) ? source.mapId : 0;
  result.value = source.value.map((area) => {
    const out = {};
    for (const field of REFERENCE_FIELDS) {
      if (area[field] != null) {
        out[field] = area[field];
      }
    }
    for (const [field, fallback] of Object.entries(PRIMITIVE_DEFAULTS)) {
      out[field] = Number.isInteger(area[field]) ? area[field] : fallback;
    }
    return out;
  });
  result.activeIds = roomIds;
  return gsonJson(result);
}

/**
 * @returns {Promise<{ errno: number, errmsg?: string }>}
 */
async function postRoomCleaning(http, { session, sn, cleanId, areaSetting, debug }) {
  const log = debug || (() => {});
  const res = await http({
    method: 'post',
    url: `${BASE}${ROOM_CLEANING_PATH}`,
    headers: {
      'Content-Type': 'application/x-www-form-urlencoded',
      Accept: '*/*',
      Connection: 'keep-alive',
      Cookie: `q=${session.q};t=${session.t};qid=${session.qid};sid=${encodeURIComponent(session.sid)}`,
      'User-Agent': 'okhttp/4.10.0',
    },
    data: new URLSearchParams({
      sn,
      cleanId,
      areaSetting,
      taskid: crypto.randomUUID(),
      from: 'mpc_and',
      devType: '3',
      channel_id: 'Overseas',
      appVer: '11.1.7',
      lang: 'de_DE',
      model: 'sdk_gphone64_x86_64',
      manufacturer: 'Google',
    }).toString(),
    timeout: 15000,
    validateStatus: () => true,
  });
  const body = res.data || {};
  let errno = Number(body.errno);
  if (body.errorCode !== undefined && Number(body.errorCode) !== 0) {
    errno = Number(body.errorCode);
  }
  log(`China room cleaning POST HTTP ${res.status} errno=${errno}`);
  if (res.status === 401) {
    return { errno: 102, errmsg: 'unauthorized' };
  }
  if (res.status !== 200 || !Number.isFinite(errno)) {
    return { errno: -1, errmsg: `HTTP ${res.status}, ungueltige Antwort` };
  }
  return { errno, errmsg: body.errmsg };
}

module.exports = {
  findMap,
  hasSmartArea,
  listRooms,
  resolveRooms,
  decodeName,
  gsonJson,
  buildAreaSetting,
  postRoomCleaning,
};
