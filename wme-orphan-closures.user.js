// ==UserScript==
// @name         WME Orphan Closures
// @namespace    https://github.com/SecuredUnderscore/WME-Orphan-Closures
// @version      2026.12.15.01
// @description  Adds an "Orphan Road Closures" layer that shows road closures left on segments that no longer exist in the editor, and lets you open, edit and delete them.
// @author       ThatVictoriaGuy (Discord: Secured_)
// @match        https://www.waze.com/editor*
// @match        https://www.waze.com/*/editor*
// @match        https://beta.waze.com/editor*
// @match        https://beta.waze.com/*/editor*
// @grant        none
// @run-at       document-idle
// @license      MIT
// @downloadURL  https://update.greasyfork.org/scripts/610945/WME%20Orphan%20Closures.user.js
// @updateURL    https://update.greasyfork.org/scripts/610945/WME%20Orphan%20Closures.meta.js
// ==/UserScript==

/*
 * An orphan road closure is a closure whose segment id is not in the editor's map any more.
 * The editor's server still returns it, with its id and its own geometry, but the editor
 * opens closures from a selected segment, so there is nothing to select.
 *
 * This script:
 *   1. asks the editor's closures endpoint for the closures in view,
 *   2. keeps the ones whose segment is not in the same answer,
 *   3. draws them as red lines on their own layer,
 *   4. on click, lists them in a "Road Closures" tab inside the Select tab, built like the
 *      editor's own: click a closure to edit it, or delete it from its menu.
 *
 * The layer and its clicks use the WME SDK. The closures request, the panel inside the Select
 * tab, and saving are outside the SDK: see "OUTSIDE THE SDK" markers below.
 *
 * Saving (edit and delete) has never been run against the server. It sends the same actions
 * the editor sends for a closure (read from the editor's code, beta v2.385-6). Whether the
 * server accepts them for a closure whose segment is gone is not known.
 */

(function () {
  'use strict';

  const SCRIPT_ID = 'wme-orphan-closures';
  const SCRIPT_NAME = 'WME Orphan Closures';
  const LOG = '[Orphan Closures]';

  const LAYER_NAME = 'Orphan Road Closures'; // map layer name and layer switcher checkbox name
  const STORE_KEY = 'wme-orphan-closures:layer'; // '1' = checked, anything else = unchecked
  const PANEL_ID = 'woc-panel';
  const STYLE_ID = 'woc-style';

  const MIN_ZOOM = 14; // no work below this zoom
  const MODEL_ZOOM = 16; // from this zoom the editor loads every road type
  const DEBOUNCE_MS = 700; // wait after the last map data load before working
  const CACHE_MS = 120000; // reuse an answer that covers the view for this long
  const MAX_BOX_W = 1.5; // the endpoint refuses boxes much larger than this (degrees)
  const MAX_BOX_H = 1.0;
  const SUSPICIOUS_ALL_ORPHANS = 10; // more closures than this, all orphans: answer not trusted

  const LIVE_STATUSES = ['ACTIVE', 'NOT_STARTED', 'SUSPENDED'];
  // English fallbacks. The editor's own words are used when its translations are available.
  const STATUS_LABELS = {
    ACTIVE: 'Active',
    NOT_STARTED: 'Not started',
    SUSPENDED: 'Suspended',
    UNKNOWN: 'Unknown',
    FINISHED: 'Ended',
    FINISHED_EARLY_DUE_TO_DELETION: 'Ended early',
    FINISHED_EARLY_DUE_TO_OVERLAPPING_CLOSURES: 'Inactive duplicate',
  };
  // File names of the editor's status chip pictures. Their folders change with every build,
  // so the full address is looked up in the page (chipImage).
  const CHIP_FILES = {
    ACTIVE: 'status-chip-active.svg',
    NOT_STARTED: 'status-chip-not-started.svg',
    SUSPENDED: 'status-chip-suspended.svg',
    FINISHED: 'status-chip-finished.svg',
    FINISHED_EARLY_DUE_TO_DELETION: 'status-chip-finished.svg',
    FINISHED_EARLY_DUE_TO_OVERLAPPING_CLOSURES: 'status-chip-not-started.svg',
  };

  const COLORS = {
    live: '#ff1744', // closure still counted as current by the server
    other: '#b71c1c', // unknown, finished or no status
    selected: '#ff8a80',
    casing: '#ffffff', // outline under the line
    selectedCasing: '#4a0000',
  };
  const CASING_SUFFIX = '|casing'; // feature id of a line's outline: "<segment id>|casing"

  let sdk = null;
  let enabled = false;
  let timer = null;
  let inFlight = null; // AbortController of the running request
  let lastFetch = null; // { bbox, time }
  let groups = new Map(); // segment id (string) -> orphan closures on it
  const users = new Map(); // user id -> user name, from the answers seen
  let selectedSegId = null; // segment whose panel is open
  let panelView = null; // { mode: 'list' } or { mode: 'edit', closureId }
  let panelStatus = null; // { kind: 'success' | 'danger' | 'info', text }
  let openToken = 0; // changes whenever the panel is opened or closed
  let paneOpenedByScript = false;
  let lastFeatureClick = 0;
  let mapClickTimer = null;

  function sleep(ms) {
    return new Promise((resolve) => window.setTimeout(resolve, ms));
  }

  // ─────────────────────────────────────────────────────────── settings ──

  function loadEnabled() {
    try {
      return window.localStorage.getItem(STORE_KEY) === '1';
    } catch (e) {
      return false;
    }
  }

  function saveEnabled(value) {
    try {
      window.localStorage.setItem(STORE_KEY, value ? '1' : '0');
    } catch (e) {
      /* storage not available: the setting just does not persist */
    }
  }

  // ───────────────────────────────────────────────── finding the orphans ──

  // OUTSIDE THE SDK: the editor's closures-by-box endpoint. The path comes from the editor's
  // own configuration so that it follows the server the editor is using.
  function closuresPath() {
    const path = window.W && window.W.Config && window.W.Config.paths && window.W.Config.paths.mteDetails;
    return typeof path === 'string' && path ? path : null;
  }

  async function requestClosures(bbox, signal) {
    const path = closuresPath();
    if (!path) throw new Error('W.Config.paths.mteDetails is missing');
    const url = `${path}?bbox=${bbox.join(',')}&view=CLOSURE_VIEW_FULL`;
    const response = await window.fetch(url, { headers: { accept: 'application/json' }, signal });
    if (!response.ok) throw new Error(`closures request answered ${response.status}`);
    return response.json();
  }

  // A closure is an orphan when its segment is not among the segments sent with the closures.
  function orphansFrom(answer) {
    const closures = answer && answer.roadClosures && answer.roadClosures.objects;
    if (!Array.isArray(closures)) throw new Error('closures answer has no roadClosures list');
    // The answer has no "segments" key at all when none of its closures has a segment
    // (seen with two orphans alone in view), so a missing list means an empty one.
    const segmentList = answer.segments && answer.segments.objects;
    const present = new Set(Array.isArray(segmentList) ? segmentList.map((s) => s.id) : []);
    const orphans = closures.filter(
      (c) =>
        c &&
        c.segID &&
        !present.has(c.segID) &&
        c.geometry &&
        c.geometry.type === 'LineString' &&
        Array.isArray(c.geometry.coordinates) &&
        c.geometry.coordinates.length > 1
    );
    // If the server ever stops sending segments, every closure would look like an orphan.
    // Many closures that are all orphans is taken as that, not as a real result.
    if (orphans.length > SUSPICIOUS_ALL_ORPHANS && orphans.length === closures.length) {
      throw new Error(`all ${closures.length} closures in the answer look orphaned: not trusting it`);
    }
    return orphans;
  }

  // Second check against the editor's own data: a closure whose segment is loaded in the
  // editor is not an orphan, whatever the answer said.
  async function dropLoadedSegments(orphans) {
    const loaded = new Set();
    for (const segId of new Set(orphans.map((c) => c.segID))) {
      try {
        if (await sdk.DataModel.Segments.getById({ segmentId: segId })) loaded.add(segId);
      } catch (e) {
        /* not loaded */
      }
    }
    if (loaded.size > 0) console.warn(LOG, 'ignored closures whose segment is loaded in the editor:', [...loaded]);
    return orphans.filter((c) => !loaded.has(c.segID));
  }

  // True when a LineString has any part inside the box, judged by its own bounding box.
  // A closure with no usable geometry counts as inside, so that it is never skipped.
  function touchesBox(geometry, bbox) {
    const points = geometry && Array.isArray(geometry.coordinates) ? geometry.coordinates : null;
    if (!points || points.length === 0) return true;
    let west = Infinity;
    let south = Infinity;
    let east = -Infinity;
    let north = -Infinity;
    for (const point of points) {
      west = Math.min(west, point[0]);
      east = Math.max(east, point[0]);
      south = Math.min(south, point[1]);
      north = Math.max(north, point[1]);
    }
    return west <= bbox[2] && east >= bbox[0] && south <= bbox[3] && north >= bbox[1];
  }

  // When the editor's own Road Closures layer is on, its data already holds the closures in
  // view. From MODEL_ZOOM up it also holds every segment in view, so "every closure in view has
  // its segment" means there is no orphan here and no request is needed.
  // Returns true only when that is certain. Any doubt returns false, which leads to a request.
  //
  // OUTSIDE THE SDK: W.model.roadClosures. The SDK's closure objects have no geometry, and the
  // editor's data keeps closures from places just left after their segments are gone, so the
  // closures have to be narrowed to the view by their own geometry.
  async function modelShowsNoOrphans(zoom, bbox) {
    if (zoom < MODEL_ZOOM) return false;
    let inView;
    try {
      inView = window.W.model.roadClosures
        .getObjectArray()
        .map((c) => ({ segId: c.getAttribute('segID'), geometry: c.getAttribute('geoJSONGeometry') }))
        .filter((c) => c.segId && touchesBox(c.geometry, bbox));
    } catch (e) {
      return false;
    }
    if (inView.length === 0) return false; // layer off, or nothing here: cannot tell
    let segments;
    try {
      segments = await sdk.DataModel.Segments.getAll();
    } catch (e) {
      return false;
    }
    const present = new Set(segments.map((s) => s.id));
    return inView.every((c) => present.has(c.segId));
  }

  // The same view read twice differs in the last decimals, so allow a hair of slack.
  function covers(outer, inner) {
    const slack = 1e-6; // degrees, about 10 cm
    return (
      outer[0] <= inner[0] + slack &&
      outer[1] <= inner[1] + slack &&
      outer[2] >= inner[2] - slack &&
      outer[3] >= inner[3] - slack
    );
  }

  // bbox is the box the answer was asked for. answer and bbox are null when there was no
  // answer (too far out, or the no-request shortcut).
  function setOrphans(list, answer, bbox) {
    const previous = groups;
    groups = new Map();
    for (const closure of list) {
      const key = String(closure.segID);
      if (!groups.has(key)) groups.set(key, []);
      groups.get(key).push(closure);
    }
    // The segment whose panel is open stays, unless an answer that covers it no longer has
    // it. Otherwise moving the map away would close a panel that is being worked in.
    if (selectedSegId && !groups.has(selectedSegId) && previous.has(selectedSegId)) {
      const kept = previous.get(selectedSegId);
      const answerCoversIt = Boolean(answer && bbox && touchesBox(kept[0].geometry, bbox));
      if (!answerCoversIt) groups.set(selectedSegId, kept);
    }
    const userList = answer && answer.users && answer.users.objects;
    if (Array.isArray(userList)) {
      for (const u of userList) users.set(u.id, u.userName);
    }
  }

  async function refresh(force) {
    if (!enabled) return;
    let zoom;
    let bbox;
    try {
      zoom = await sdk.Map.getZoomLevel();
      bbox = await sdk.Map.getMapExtent();
    } catch (e) {
      console.warn(LOG, 'could not read the map view:', e);
      return;
    }
    if (zoom < MIN_ZOOM) {
      // Too far out: show nothing instead of something stale.
      setOrphans([], null, null);
      lastFetch = null;
      await draw();
      return;
    }
    if (!force && lastFetch && Date.now() - lastFetch.time < CACHE_MS && covers(lastFetch.bbox, bbox)) {
      return; // what is drawn already covers this view
    }
    if (bbox[2] - bbox[0] > MAX_BOX_W || bbox[3] - bbox[1] > MAX_BOX_H) return;

    if (!force && (await modelShowsNoOrphans(zoom, bbox))) {
      // Not remembered as an answer: the editor's data can still be filling in, and this
      // check costs nothing to repeat on the next map data load.
      setOrphans([], null, null);
      lastFetch = null;
      await draw();
      return;
    }

    if (inFlight) inFlight.abort();
    const controller = new AbortController();
    inFlight = controller;
    try {
      const answer = await requestClosures(bbox, controller.signal);
      if (controller.signal.aborted || !enabled) return;
      const orphans = await dropLoadedSegments(orphansFrom(answer));
      if (controller.signal.aborted || !enabled) return;
      setOrphans(orphans, answer, bbox);
      lastFetch = { bbox, time: Date.now() };
      await draw();
    } catch (e) {
      if (e && e.name === 'AbortError') return;
      console.warn(LOG, 'could not load closures:', e);
    } finally {
      if (inFlight === controller) inFlight = null;
    }
  }

  function scheduleRefresh() {
    if (!enabled) return;
    window.clearTimeout(timer);
    timer = window.setTimeout(() => {
      refresh(false);
    }, DEBOUNCE_MS);
  }

  // ──────────────────────────────────────────────────────────── drawing ──

  // One line per segment id, drawn over a slightly wider outline. Closures in both directions
  // share the same geometry.
  async function draw() {
    try {
      await sdk.Map.removeAllFeaturesFromLayer({ layerName: LAYER_NAME });
      for (const [segId, closures] of groups) {
        const geometry = { type: 'LineString', coordinates: closures[0].geometry.coordinates };
        const live = closures.some((c) => LIVE_STATUSES.includes(c.closureStatus)) ? 1 : 0;
        const selected = segId === selectedSegId ? 1 : 0;
        await sdk.Map.addFeatureToLayer({
          layerName: LAYER_NAME,
          feature: { id: segId + CASING_SUFFIX, type: 'Feature', geometry, properties: { casing: 1, live, selected } },
        });
        await sdk.Map.addFeatureToLayer({
          layerName: LAYER_NAME,
          feature: { id: segId, type: 'Feature', geometry, properties: { casing: 0, live, selected } },
        });
      }
    } catch (e) {
      console.warn(LOG, 'could not draw the layer:', e);
    }
    // The closures shown in the panel are gone.
    if (selectedSegId && !groups.has(selectedSegId)) closePanel(true);
  }

  // ───────────────────────────────────────── panel inside the Select tab ──
  // OUTSIDE THE SDK: everything in this section. The SDK has no way to show a script's panel
  // in the Select tab, so the panel is put next to the editor's own content in #edit-panel and
  // built from the editor's own components, laid out like its Road Closures tab.

  function editPane() {
    return document.getElementById('edit-panel');
  }

  function panelElement() {
    return document.getElementById(PANEL_ID);
  }

  function nativeContents() {
    const pane = editPane();
    return pane ? pane.querySelector(':scope > .contents') : null;
  }

  function selectTabButton() {
    const item = document.querySelector('wz-navigation-item[data-for="feature_editor"]');
    return item && item.shadowRoot ? item.shadowRoot.querySelector('button') : null;
  }

  function paneHidden() {
    const pane = editPane();
    return !pane || window.getComputedStyle(pane).display === 'none';
  }

  // Shows the Select tab's pane with the editor's own content hidden. Safe to call again.
  function showPane() {
    const native = nativeContents();
    if (native && native.style.display !== 'none') native.style.display = 'none';
    if (paneHidden()) {
      const button = selectTabButton();
      if (button) {
        button.click();
        paneOpenedByScript = true;
      }
    }
  }

  // The editor's own wording, when it has one (window.I18n), so the panel reads like the rest
  // of the editor and follows its language. Falls back to English.
  function tr(key, fallback, vars) {
    try {
      const i18n = window.I18n;
      if (i18n && typeof i18n.t === 'function') {
        const text = i18n.t(key, vars);
        if (typeof text === 'string' && text && !/missing/i.test(text)) return text;
      }
    } catch (e) {
      /* fall through */
    }
    return fallback;
  }

  function ensureStyle() {
    if (document.getElementById(STYLE_ID)) return;
    const style = document.createElement('style');
    style.id = STYLE_ID;
    // Sizes and colours measured on the editor's own Road Closures tab (beta v2.385-6).
    style.textContent = `
      #${PANEL_ID} .woc-status, #${PANEL_ID} .woc-alert { display: block; margin-bottom: 16px; }
      #${PANEL_ID} .woc-cards { display: flex; flex-direction: column; gap: 16px; }
      #${PANEL_ID} .woc-card { cursor: pointer; width: 100%; --wz-card-margin: 0; --wz-card-padding: 12px; --wz-card-width: 100%; --wz-card-box-sizing: border-box; }
      #${PANEL_ID} .woc-card-body { width: 100%; }
      #${PANEL_ID} .woc-card-body { display: flex; flex-direction: column; gap: var(--space-xs, 8px); }
      #${PANEL_ID} .woc-title { display: flex; flex-direction: row; align-items: center; gap: var(--space-always-xs, 8px); }
      #${PANEL_ID} .woc-icon { width: 32px; height: 32px; flex: 0 0 32px; border-radius: 50%; display: grid; place-items: center; background: var(--content_secondary, #72767d); color: #fff; font-size: 20px; }
      #${PANEL_ID} .woc-headline { overflow-wrap: anywhere; min-width: 0; }
      #${PANEL_ID} .woc-chip { align-self: flex-start; }
      #${PANEL_ID} .woc-grey { color: var(--content_secondary, #72767d); }
      #${PANEL_ID} .woc-bottom { display: flex; flex-direction: row; align-items: end; justify-content: space-between; gap: var(--space-always-xs, 8px); }
      #${PANEL_ID} .woc-meta { display: flex; flex-direction: column; gap: var(--space-xxs, 4px); }
      #${PANEL_ID} .woc-form { padding: 5px 0 20px 0; }
      #${PANEL_ID} .woc-group { margin: 0 0 16px 0; }
      #${PANEL_ID} .woc-group > wz-label { display: inline-block; margin: 0 0 8px 0; }
      #${PANEL_ID} .woc-datetime { display: flex; flex-direction: row; gap: 8px; }
      #${PANEL_ID} .woc-date { flex: 1 1 auto; min-width: 0; }
      #${PANEL_ID} .woc-time { flex: 0 0 122px; width: 122px; }
      #${PANEL_ID} .woc-error { color: var(--alarming, #e42828); display: block; margin-top: 4px; }
      #${PANEL_ID} .woc-error:empty { display: none; }
      #${PANEL_ID} .woc-actions { display: flex; flex-direction: row; justify-content: flex-end; gap: 8px; padding-top: 12px; }
      #${PANEL_ID} .woc-footer { font-size: 12px; padding: 12px 0; overflow-wrap: anywhere; }
      #${PANEL_ID} .woc-footer ul { list-style: none; margin: 0 0 12px 0; padding: 0; }
    `;
    document.head.appendChild(style);
  }

  function el(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined && text !== null) node.textContent = String(text);
    return node;
  }

  function icon(name, slot) {
    const node = el('i', `w-icon w-icon-${name}`);
    if (slot) node.setAttribute('slot', slot);
    return node;
  }

  function userLabel(id) {
    if (id === null || id === undefined) return 'unknown';
    const name = users.get(id);
    return name ? `${name} (${id})` : String(id);
  }

  function formatMillis(ms) {
    if (!ms) return 'unknown';
    const d = new Date(ms);
    return Number.isNaN(d.getTime()) ? 'unknown' : d.toISOString().replace('T', ' ').slice(0, 16) + ' UTC';
  }

  // "2026-12-08 07:00" -> "08-12-2026 07:00", the way the editor's closure cards show dates.
  function cardDate(serverDate) {
    const match = /^(\d{4})-(\d{2})-(\d{2})[ T](\d{2}:\d{2})/.exec(serverDate || '');
    return match ? `${match[3]}-${match[2]}-${match[1]} ${match[4]}` : serverDate || tr('closures.date_not_set', 'Not set');
  }

  function statusLabel(status) {
    return tr(`closures.statuses.${status}`, STATUS_LABELS[status] || status);
  }

  function directionLabel(closure) {
    // Forward is the segment's A to B direction, as in the editor's own closure cards.
    return closure.forward ? 'A → B' : 'B → A';
  }

  // The address of the editor's picture for a status, if the page has shown it already.
  const chipImages = new Map();
  function chipImage(status) {
    const file = CHIP_FILES[status];
    if (!file) return null;
    if (chipImages.has(file)) return chipImages.get(file);
    let address = null;
    const shown = document.querySelector(`wz-image-chip[image-src*="${file}"]`);
    if (shown) address = shown.getAttribute('image-src');
    if (!address) {
      try {
        const entry = window.performance.getEntriesByType('resource').find((r) => r.name.includes(file));
        if (entry) address = entry.name;
      } catch (e) {
        /* no picture */
      }
    }
    if (address) chipImages.set(file, address);
    return address;
  }

  function currentGroup() {
    return (selectedSegId && groups.get(selectedSegId)) || [];
  }

  function findClosure(id) {
    return currentGroup().find((c) => c.id === id) || null;
  }

  // The message line at the top of the tab, like the editor's own closure messages.
  function setStatus(kind, text) {
    panelStatus = text ? { kind, text } : null;
    const panel = panelElement();
    const slot = panel && panel.querySelector('.woc-status-slot');
    if (!slot) return;
    slot.textContent = '';
    if (!panelStatus) return;
    const alert = document.createElement('wz-alert');
    alert.className = 'woc-status';
    alert.setAttribute('variant', panelStatus.kind);
    alert.setAttribute('level', 'page');
    const body = el('span', null, panelStatus.text);
    body.setAttribute('slot', 'body');
    alert.appendChild(body);
    slot.appendChild(alert);
  }

  // One closure in the list, built like the editor's own closure card.
  function buildCard(closure) {
    const card = document.createElement('wz-card');
    card.className = 'woc-card';
    card.setAttribute('size', 'sm');
    card.setAttribute('variant', 'elevated');
    card.setAttribute('elevation', '0');
    card.setAttribute('elevation-on-hover', '4');
    const body = el('div', 'woc-card-body');

    const title = el('div', 'woc-title');
    const iconWrap = el('div', 'woc-icon');
    iconWrap.appendChild(icon('road-fill'));
    title.appendChild(iconWrap);
    title.appendChild(el('wz-h7', 'woc-headline', closure.reason || tr('closures.no_description', 'No description')));
    body.appendChild(title);

    if (closure.closureStatus) {
      const chip = document.createElement('wz-image-chip');
      chip.className = 'woc-chip';
      chip.setAttribute('size', 'md');
      const image = chipImage(closure.closureStatus);
      if (image) chip.setAttribute('image-src', image);
      chip.textContent = statusLabel(closure.closureStatus);
      body.appendChild(chip);
    }

    body.appendChild(el('wz-caption', 'woc-grey', directionLabel(closure)));

    const bottom = el('div', 'woc-bottom');
    const meta = el('div', 'woc-meta');
    meta.appendChild(
      el('wz-caption', 'woc-grey', `${tr('closures.fields.startDate', 'Start')}: ${cardDate(closure.startDate)}`)
    );
    meta.appendChild(el('wz-caption', 'woc-grey', `${tr('closures.fields.endDate', 'End')}: ${cardDate(closure.endDate)}`));
    bottom.appendChild(meta);

    // The dot menu, as on the editor's cards. Delete is the only entry that applies here.
    const menuBox = el('div', 'woc-menu-box');
    const menu = document.createElement('wz-menu');
    menu.setAttribute('fixed', '');
    menu.setAttribute('auto-focus-on-open', '');
    menu.setAttribute('close-menu-on-click', '');
    menu.setAttribute('height-behavior', 'fixed');
    const deleteItem = el('wz-menu-item', 'woc-delete', tr('closures.delete', 'Delete'));
    deleteItem.addEventListener('click', (event) => {
      event.stopPropagation();
      deleteClosure(closure);
    });
    menu.appendChild(deleteItem);
    const dots = document.createElement('wz-button');
    dots.className = 'woc-dots';
    dots.setAttribute('color', 'clear-icon');
    dots.setAttribute('size', 'sm');
    dots.setAttribute('type', 'button');
    dots.appendChild(icon('dot-menu'));
    dots.addEventListener('click', (event) => {
      event.stopPropagation();
      if (typeof menu.toggleMenu === 'function') menu.toggleMenu(event);
    });
    menuBox.appendChild(menu);
    menuBox.appendChild(dots);
    menuBox.addEventListener('click', (event) => event.stopPropagation());
    bottom.appendChild(menuBox);
    body.appendChild(bottom);

    card.appendChild(body);
    card.addEventListener('click', () => {
      panelView = { mode: 'edit', closureId: closure.id };
      panelStatus = null;
      renderPanel();
    });
    return card;
  }

  function buildList(segId, closures) {
    const box = el('div', 'woc-list');
    const alert = document.createElement('wz-alert');
    alert.className = 'woc-alert';
    alert.setAttribute('variant', 'info');
    alert.setAttribute('level', 'page');
    const body = el(
      'span',
      null,
      `Segment ${segId} is no longer in the editor. ` +
        `${closures.length === 1 ? 'This road closure is' : 'These road closures are'} still attached to it.`
    );
    body.setAttribute('slot', 'body');
    alert.appendChild(body);
    box.appendChild(alert);
    const cards = el('div', 'woc-cards');
    for (const closure of closures) cards.appendChild(buildCard(closure));
    box.appendChild(cards);
    return box;
  }

  function textInput(className, type, value, label) {
    const input = document.createElement('wz-text-input');
    input.className = className;
    input.setAttribute('type', type);
    input.setAttribute('size', 'md');
    input.setAttribute('autocomplete', 'off');
    if (label) input.setAttribute('label', label);
    input.setAttribute('value', value || '');
    return input;
  }

  function dateTimeGroup(labelText, serverDate, prefix) {
    const group = el('div', 'woc-group');
    group.appendChild(el('wz-label', null, labelText));
    const row = el('div', 'woc-datetime');
    const match = /^(\d{4}-\d{2}-\d{2})[ T](\d{2}:\d{2})/.exec(serverDate || '');
    row.appendChild(textInput(`woc-date woc-${prefix}-date`, 'date', match ? match[1] : ''));
    row.appendChild(textInput(`woc-time woc-${prefix}-time`, 'time', match ? match[2] : ''));
    group.appendChild(row);
    group.appendChild(el('wz-caption', `woc-error woc-${prefix}-error`));
    return group;
  }

  // The edit view of one closure, built like the editor's own: Back, the fields, Cancel and
  // Save, then who created it and its id. Direction is shown but cannot be changed: the
  // editor itself changes a closure's direction by deleting it and adding another.
  function buildEdit(closure) {
    const box = el('div', 'woc-edit');

    const back = document.createElement('wz-button');
    back.className = 'woc-back';
    back.setAttribute('color', 'text');
    back.setAttribute('size', 'md');
    back.setAttribute('type', 'button');
    back.appendChild(icon('arrow-left', 'left-icon'));
    back.appendChild(document.createTextNode(tr('closures.back_to_closures', 'Back')));
    const toList = () => {
      panelView = { mode: 'list' };
      panelStatus = null;
      renderPanel();
    };
    back.addEventListener('click', toList);
    box.appendChild(back);

    const form = el('div', 'woc-form');

    const reasonGroup = el('div', 'woc-group');
    reasonGroup.appendChild(
      textInput('woc-reason', 'text', closure.reason || '', tr('closures.fields.reason', 'Description'))
    );
    form.appendChild(reasonGroup);

    const directionGroup = el('div', 'woc-group');
    const direction = document.createElement('wz-select');
    direction.setAttribute('label', tr('closures.fields.direction', 'Direction'));
    direction.setAttribute('value', '1');
    direction.setAttribute('disabled', '');
    const option = el('wz-option', null, directionLabel(closure));
    option.setAttribute('value', '1');
    direction.appendChild(option);
    directionGroup.appendChild(direction);
    form.appendChild(directionGroup);

    form.appendChild(dateTimeGroup(tr('closures.fields.startDate', 'Start'), closure.startDate, 'start'));
    form.appendChild(dateTimeGroup(tr('closures.fields.endDate', 'End'), closure.endDate, 'end'));

    const permanentGroup = el('div', 'woc-group');
    const permanent = el(
      'wz-checkbox',
      'woc-permanent',
      tr('closures.fields.permanent', 'Turn off traffic detection')
    );
    if (closure.permanent) permanent.setAttribute('checked', '');
    permanentGroup.appendChild(permanent);
    form.appendChild(permanentGroup);

    const actions = el('div', 'woc-actions');
    const cancel = el('wz-button', 'woc-cancel', 'Cancel');
    cancel.setAttribute('color', 'secondary');
    cancel.setAttribute('size', 'md');
    cancel.setAttribute('type', 'button');
    cancel.addEventListener('click', toList);
    const save = el('wz-button', 'woc-save', 'Save');
    save.setAttribute('color', 'primary');
    save.setAttribute('size', 'md');
    save.setAttribute('type', 'button');
    save.addEventListener('click', () => saveEdit(closure, form, save));
    actions.appendChild(cancel);
    actions.appendChild(save);
    form.appendChild(actions);
    box.appendChild(form);

    const footer = el('div', 'woc-footer');
    const list = el('ul');
    list.appendChild(
      el('li', null, `Created: ${formatMillis(closure.createdOn)} by ${userLabel(closure.createdBy)}`)
    );
    const provider = closure.provider || closure.externalProvider;
    if (provider) list.appendChild(el('li', null, `Source: ${provider}`));
    list.appendChild(el('li', null, `Segment (not in the editor): ${closure.segID}`));
    footer.appendChild(list);
    footer.appendChild(el('div', null, `${tr('closures.fields.ids', 'IDs')}:`));
    footer.appendChild(el('div', null, closure.id));
    box.appendChild(footer);
    return box;
  }

  // Builds the panel for the selected segment and the current view, replacing the old one.
  function renderPanel() {
    const pane = editPane();
    const closures = currentGroup();
    if (!pane || closures.length === 0) return;
    ensureStyle();

    const old = panelElement();
    if (old) old.remove();

    const panel = el('div');
    panel.id = PANEL_ID;
    panel.dataset.segId = selectedSegId;
    const tabs = document.createElement('wz-tabs');
    const tab = document.createElement('wz-tab');
    tab.setAttribute('label', 'Road Closures');
    tab.setAttribute('tooltip', 'Road Closures');
    tab.setAttribute('is-active', '');
    const closuresBox = el('div', 'woc-closures');
    closuresBox.appendChild(el('div', 'woc-status-slot'));

    const editing = panelView && panelView.mode === 'edit' ? findClosure(panelView.closureId) : null;
    if (editing) {
      closuresBox.appendChild(buildEdit(editing));
    } else {
      panelView = { mode: 'list' };
      closuresBox.appendChild(buildList(selectedSegId, closures));
    }

    tab.appendChild(closuresBox);
    tabs.appendChild(tab);
    panel.appendChild(tabs);
    pane.appendChild(panel);
    setStatus(panelStatus && panelStatus.kind, panelStatus && panelStatus.text);
    const native = nativeContents();
    if (native) native.style.display = 'none';
    pane.scrollTop = 0;
  }

  async function openPanel(segId) {
    if (!groups.has(segId)) return;
    if (!editPane()) {
      console.warn(LOG, '#edit-panel not found: cannot show the closures panel');
      return;
    }
    window.clearTimeout(mapClickTimer);
    if (segId === selectedSegId && panelElement()) {
      // Already open for this segment: keep what is on screen, an edit in progress included.
      showPane();
      return;
    }
    const token = ++openToken;
    selectedSegId = segId;
    panelView = { mode: 'list' };
    panelStatus = null;
    renderPanel();
    showPane();
    draw(); // shows the clicked line as selected
    try {
      await sdk.Editing.clearSelection();
    } catch (e) {
      /* nothing was selected */
    }
    // When a selection is cleared the editor closes the Select tab a moment later, and it can
    // put its own content back. Keep the pane open and that content hidden while it settles.
    for (let i = 0; i < 8; i++) {
      if (token !== openToken || !panelElement()) return;
      showPane();
      await sleep(200);
    }
    if (paneHidden() && !selectTabButton()) {
      console.warn(LOG, 'Select tab button not found: open the Select tab by hand to see the panel');
    }
  }

  function removePanel() {
    const panel = panelElement();
    if (panel) panel.remove();
    const native = nativeContents();
    if (native) native.style.display = '';
  }

  // If this script opened the Select tab and nothing is using it any more, close it again,
  // as the editor does when a selection is cleared.
  async function collapseIfIdle(token) {
    await sleep(250);
    if (token !== openToken || panelElement() || paneHidden()) return;
    let selection = null;
    try {
      selection = await sdk.Editing.getSelection();
    } catch (e) {
      /* treated as nothing selected */
    }
    if (selection && selection.ids && selection.ids.length > 0) return;
    if (token !== openToken || panelElement() || paneHidden()) return;
    const button = selectTabButton();
    if (button) button.click();
  }

  function closePanel(collapse) {
    const hadPanel = Boolean(panelElement());
    const token = ++openToken;
    window.clearTimeout(mapClickTimer);
    removePanel();
    const wasSelected = selectedSegId;
    selectedSegId = null;
    panelView = null;
    panelStatus = null;
    if (collapse && hadPanel && paneOpenedByScript) collapseIfIdle(token);
    paneOpenedByScript = false;
    if (wasSelected) draw();
  }

  // ───────────────────────────────────────────────── saving to the server ──
  // OUTSIDE THE SDK, and NEVER RUN against the server. sdk.DataModel.RoadClosures cannot be
  // used: it throws when the closure's segment is not in the editor's data.
  // The payloads are what the editor's own serializer produces for a multi delete and a multi
  // update of road closures on beta v2.385-6, and they are sent through the editor's own
  // client, the same call the Save button uses.

  function wrapActions(groupName, actions) {
    return {
      actions: {
        name: 'DESCARTES_SERIALIZATION',
        _subActions: [{ name: groupName, _subActions: actions }],
      },
    };
  }

  function deletePayload(closure) {
    return wrapActions('MULTI_DELETE_ROAD_CLOSURE', [
      {
        name: 'DELETE_ROAD_CLOSURE',
        _objectType: 'roadClosure',
        action: 'DELETE',
        attributes: { id: closure.id, segID: closure.segID },
      },
    ]);
  }

  // changed: only the attributes that differ, as the editor's update action sends them.
  function updatePayload(closure, changed) {
    return wrapActions('MULTI_UPDATE_ROAD_CLOSURE', [
      {
        name: 'UPDATE_OBJECT',
        _objectType: 'roadClosure',
        action: 'UPDATE',
        attributes: { id: closure.id, ...changed },
      },
    ]);
  }

  // The editor's client rejects with an error whose "response" is the server's answer:
  // { errorLevel: "ERROR" | "WARNING", errorList: [{ code, details, description }] }, or one
  // such item on its own (read from the editor's code, beta v2.385-6).
  function serverErrors(error) {
    const body = error && (error.response || error);
    if (!body || typeof body !== 'object') return [];
    if (Array.isArray(body.errorList)) return body.errorList.filter(Boolean);
    return body.code !== undefined || body.details !== undefined ? [body] : [];
  }

  function isWarningOnly(error) {
    return Boolean(error && error.response && error.response.errorLevel === 'WARNING');
  }

  function describeError(error) {
    if (!error) return 'unknown error';
    const parts = [];
    for (const item of serverErrors(error)) {
      const text = [item.code, item.details || item.description || item.message]
        .filter((v) => v || v === 0)
        .join(': ');
      if (text && !parts.includes(text)) parts.push(text);
    }
    if (parts.length === 0 && error.message) parts.push(error.message);
    if (parts.length === 0) {
      try {
        parts.push(JSON.stringify(error).slice(0, 300));
      } catch (e) {
        parts.push(String(error));
      }
    }
    return parts.join(' | ');
  }

  // Sends one payload through the editor's save client. A warning from the server is put to
  // the user, as the editor's save dialog does, and sent again with warnings ignored on yes.
  // Resolves to true when saved, false when the user backed out. Throws when refused.
  async function sendToServer(payload, what) {
    const client = window.W && window.W.controller && window.W.controller.descartesClient;
    if (!client || typeof client.postFeatures !== 'function') {
      console.error(LOG, 'W.controller.descartesClient.postFeatures is missing');
      throw new Error('the editor save client was not found');
    }
    try {
      const answer = await client.postFeatures(payload, false);
      console.info(LOG, `${what} accepted`, answer);
      return true;
    } catch (error) {
      if (!isWarningOnly(error)) throw error;
      console.warn(LOG, `${what} answered with a warning`, error);
      const question = `The server answered with a warning:\n\n${describeError(error)}\n\nGo on anyway?`;
      if (!window.confirm(question)) return false;
      const answer = await client.postFeatures(payload, true);
      console.info(LOG, `${what} accepted with warnings ignored`, answer);
      return true;
    }
  }

  // After a save: ask the server again, then show the list for what is left.
  async function afterSave(segId, message) {
    lastFetch = null;
    await sleep(1500);
    await refresh(true);
    if (selectedSegId !== segId || !groups.has(segId)) return; // closed, or nothing left
    panelView = { mode: 'list' };
    panelStatus = { kind: 'success', text: message };
    renderPanel();
  }

  async function deleteClosure(closure) {
    const info = closure.reason || tr('closures.no_description', 'No description');
    const question =
      `${tr('closures.delete_confirm', `Delete closure "${info}"?`, { info })}\n\n` +
      `${cardDate(closure.startDate)} to ${cardDate(closure.endDate)}\n` +
      'This is saved right away and cannot be undone.';
    if (!window.confirm(question)) return;
    const segId = selectedSegId;
    setStatus('info', tr('closures.loading.delete', 'Deleting closure...'));
    try {
      if (!(await sendToServer(deletePayload(closure), `delete of ${closure.id}`))) {
        setStatus('info', 'Not deleted.');
        return;
      }
      const done = tr('closures.success.delete', 'Closure deleted successfully');
      setStatus('success', done);
      await afterSave(segId, done);
    } catch (error) {
      console.error(LOG, 'delete refused for', closure.id, error);
      setStatus('danger', `Not deleted: ${describeError(error)}`);
    }
  }

  function fieldValue(form, selector) {
    const node = form.querySelector(selector);
    return node && typeof node.value === 'string' ? node.value : '';
  }

  // Reads the edit form. Returns { changed } or { error: { start, end } }.
  function readForm(closure, form) {
    const required = tr('closures.validation.required', 'Field is required');
    const startDay = fieldValue(form, '.woc-start-date');
    const startTime = fieldValue(form, '.woc-start-time').slice(0, 5);
    const endDay = fieldValue(form, '.woc-end-date');
    const endTime = fieldValue(form, '.woc-end-time').slice(0, 5);
    const errors = {};
    if (!startDay || !startTime) errors.start = required;
    if (!endDay || !endTime) errors.end = required;
    const start = `${startDay} ${startTime}`;
    const end = `${endDay} ${endTime}`;
    // Dates in the same year-first format compare correctly as text.
    if (!errors.start && !errors.end && end <= start) {
      errors.end = tr('closures.validation.before-start-date', 'End date must be later than start date');
    }
    if (errors.start || errors.end) return { error: errors };

    const changed = {};
    const reason = fieldValue(form, '.woc-reason');
    if (reason !== (closure.reason || '')) changed.reason = reason;
    if (start !== closure.startDate) changed.startDate = start;
    if (end !== closure.endDate) changed.endDate = end;
    const box = form.querySelector('.woc-permanent');
    const permanent = Boolean(box && box.checked);
    if (permanent !== Boolean(closure.permanent)) changed.permanent = permanent;
    return { changed };
  }

  async function saveEdit(closure, form, saveButton) {
    const result = readForm(closure, form);
    form.querySelector('.woc-start-error').textContent = (result.error && result.error.start) || '';
    form.querySelector('.woc-end-error').textContent = (result.error && result.error.end) || '';
    if (result.error) return;
    const changed = result.changed;
    if (Object.keys(changed).length === 0) {
      setStatus('info', 'Nothing was changed.');
      return;
    }
    if (changed.permanent === true) {
      const ask = tr(
        'closures.permanent_confirm',
        'Turn off traffic detection?\n\nThis disables automatic reopening for this segment.'
      );
      if (!window.confirm(ask)) return;
    }
    const segId = selectedSegId;
    saveButton.setAttribute('disabled', '');
    setStatus('info', tr('closures.loading.update', 'Updating closure...'));
    try {
      if (!(await sendToServer(updatePayload(closure, changed), `update of ${closure.id}`))) {
        setStatus('info', 'Not saved.');
        saveButton.removeAttribute('disabled');
        return;
      }
      const done = tr('closures.success.update', 'Closure updated successfully');
      setStatus('success', done);
      await afterSave(segId, done);
    } catch (error) {
      console.error(LOG, 'update refused for', closure.id, error);
      setStatus('danger', `Not saved: ${describeError(error)}`);
      saveButton.removeAttribute('disabled');
    }
  }

  // ──────────────────────────────────────────────────────────── startup ──

  async function setEnabled(value) {
    enabled = value;
    saveEnabled(value);
    try {
      await sdk.Map.setLayerVisibility({ layerName: LAYER_NAME, visibility: value });
    } catch (e) {
      console.warn(LOG, 'could not change the layer visibility:', e);
    }
    if (value) {
      lastFetch = null;
      refresh(false);
    } else {
      window.clearTimeout(timer);
      if (inFlight) inFlight.abort();
      closePanel(true);
      groups = new Map();
      lastFetch = null;
      await draw();
    }
  }

  // Something real was selected: give the Select tab back to the editor.
  async function onSelectionChanged() {
    if (!panelElement()) return;
    let selection = null;
    try {
      selection = await sdk.Editing.getSelection();
    } catch (e) {
      /* treated as nothing selected */
    }
    if (selection && selection.ids && selection.ids.length > 0) {
      paneOpenedByScript = false;
      closePanel(false);
    }
  }

  function onFeatureClicked(event) {
    if (!event || event.layerName !== LAYER_NAME) return;
    lastFeatureClick = Date.now();
    window.clearTimeout(mapClickTimer);
    openPanel(String(event.featureId).replace(CASING_SUFFIX, ''));
  }

  // A click on the map that is not on an orphan line closes the panel, as clicking away from
  // a segment closes its panel. The click on a line also arrives here, before or after the
  // layer's own click event, so wait a moment for that one.
  function onMapClicked() {
    if (!panelElement()) return;
    window.clearTimeout(mapClickTimer);
    mapClickTimer = window.setTimeout(() => {
      if (Date.now() - lastFeatureClick < 500) return;
      closePanel(true);
    }, 200);
  }

  function onKeyDown(event) {
    if (event.key === 'Escape' && panelElement()) closePanel(true);
  }

  async function start() {
    enabled = loadEnabled();

    await sdk.Map.addLayer({
      layerName: LAYER_NAME,
      // Later rules win over earlier ones, property by property.
      styleRules: [
        {
          style: {
            strokeColor: COLORS.other,
            strokeWidth: 7,
            strokeOpacity: 1,
            strokeLinecap: 'round',
            cursor: 'pointer',
          },
        },
        {
          predicate: (properties) => properties.live === 1,
          style: { strokeColor: COLORS.live },
        },
        {
          predicate: (properties) => properties.selected === 1,
          style: { strokeColor: COLORS.selected, strokeWidth: 9 },
        },
        {
          predicate: (properties) => properties.casing === 1,
          style: { strokeColor: COLORS.casing, strokeWidth: 10, strokeOpacity: 0.9 },
        },
        {
          predicate: (properties) => properties.casing === 1 && properties.selected === 1,
          style: { strokeColor: COLORS.selectedCasing, strokeWidth: 13, strokeOpacity: 1 },
        },
      ],
    });
    await sdk.Map.setLayerVisibility({ layerName: LAYER_NAME, visibility: enabled });
    await sdk.Events.trackLayerEvents({ layerName: LAYER_NAME });
    await sdk.LayerSwitcher.addLayerCheckbox({ name: LAYER_NAME, isChecked: enabled });

    await sdk.Events.on({
      eventName: 'wme-layer-checkbox-toggled',
      eventHandler: (event) => {
        if (event && event.name === LAYER_NAME) setEnabled(Boolean(event.checked));
      },
    });
    await sdk.Events.on({ eventName: 'wme-layer-feature-clicked', eventHandler: onFeatureClicked });
    await sdk.Events.on({ eventName: 'wme-map-mouse-click', eventHandler: onMapClicked });
    await sdk.Events.on({ eventName: 'wme-map-data-loaded', eventHandler: scheduleRefresh });
    await sdk.Events.on({ eventName: 'wme-selection-changed', eventHandler: onSelectionChanged });
    document.addEventListener('keydown', onKeyDown);

    console.info(LOG, `ready (layer ${enabled ? 'on' : 'off'}).`);
    if (enabled) refresh(false);
  }

  async function bootstrap() {
    try {
      sdk = await window.getWmeSdk({ scriptId: SCRIPT_ID, scriptName: SCRIPT_NAME, mode: 'async' });
    } catch (e) {
      console.error(LOG, 'getWmeSdk failed:', e);
      return;
    }
    try {
      if (!(await sdk.State.isReady())) {
        await sdk.Events.once({ eventName: 'wme-ready' });
      }
      await start();
    } catch (e) {
      console.error(LOG, 'startup failed:', e);
    }
  }

  function whenSdkReady(callback) {
    if (window.SDK_INITIALIZED && typeof window.SDK_INITIALIZED.then === 'function') {
      window.SDK_INITIALIZED.then(callback);
      return;
    }
    let tries = 0;
    const poll = window.setInterval(() => {
      if (window.SDK_INITIALIZED && typeof window.SDK_INITIALIZED.then === 'function') {
        window.clearInterval(poll);
        window.SDK_INITIALIZED.then(callback);
      } else if (++tries > 200) {
        // about 60 seconds
        window.clearInterval(poll);
        console.error(LOG, 'SDK_INITIALIZED never appeared. Is the WME SDK available?');
      }
    }, 300);
  }

  whenSdkReady(bootstrap);
})();
