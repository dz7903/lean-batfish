// Abstract analysis of the fat-tree configs: which community sets routes for an external
// prefix can carry at each router, for each tenant set S.
const fs = require('fs'), path = require('path');
const dir = process.argv[2];
const R = {};
const unknown = new Set();
for (const f of fs.readdirSync(dir)) {
  if (!f.endsWith('.cfg')) continue;
  const lines = fs.readFileSync(path.join(dir, f), 'utf8').split('\n');
  const c = { host: null, nbr: {}, cl: {}, rm: {}, ifs: [] };
  let cur = null, curIf = null;
  for (const l of lines) {
    let m;
    if ((m = l.match(/^hostname (\S+)/))) c.host = m[1];
    else if ((m = l.match(/^ip community-list standard (\S+) (permit|deny) (.+)$/))) {
      if (m[2] !== 'permit') unknown.add(l);
      (c.cl[m[1]] ??= []).push(m[3].trim().split(/\s+/));
    } else if ((m = l.match(/^route-map (\S+) (permit|deny) (\d+)/))) {
      cur = { action: m[2], seq: +m[3], match: [], set: [] };
      (c.rm[m[1]] ??= []).push(cur);
    } else if ((m = l.match(/^ match (.+)$/))) cur.match.push(m[1]);
    else if ((m = l.match(/^ set (.+)$/))) cur.set.push(m[1]);
    else if ((m = l.match(/^ neighbor (\S+) (\S+) ?(.*)$/))) {
      const n = (c.nbr[m[1]] ??= {});
      if (m[2] === 'description') n.desc = m[3];
      else if (m[2] === 'route-map') n[m[3].split(' ')[1]] = m[3].split(' ')[0];
      else if (m[2] === 'remote-as') n.as = m[3];
      else if (m[2] === 'send-community') n.sc = true;
      else unknown.add(l);
    } else if (/^(interface|ip address|router bgp| bgp| network| no shut| description| ip address|ip prefix-list|version|!|end|$)/.test(l) || /^ ip address/.test(l)) {}
    else unknown.add(l);
  }
  R[c.host] = c;
}
console.error('unknown lines:', [...unknown].slice(0, 20));
// abstract community sets: bitmask: bit0 DOWN(65000:1), bit1 EXT(65003:1), bit(1+t) tenant t
const bitOf = s => s === '65000:1' ? 1 : s === '65003:1' ? 2 : (/^65100:[1-8]$/.test(s) ? 1 << (1 + +s.split(':')[1]) : 0);
const unk2 = new Set();
function hasList(c, name, C) {
  const L = c.cl[name]; if (!L) { unk2.add(c.host + ' missing list ' + name); return false; }
  return L.some(line => line.every(s => { const b = bitOf(s); if (!b) unk2.add('list with other comm ' + s); return C & b; }));
}
// returns null (deny) or new C
function apply(c, rmName, C) {
  if (!rmName) return c.nbr ? C : C;
  const rm = c.rm[rmName]; if (!rm) { unk2.add(c.host + ' missing rm ' + rmName); return null; }
  const cl = [...rm].sort((a, b) => a.seq - b.seq);
  for (const cls of cl) {
    let ok = true;
    for (const m of cls.match) {
      let mm;
      if ((mm = m.match(/^community (.+)$/))) { if (!mm[1].split(/\s+/).some(n => hasList(c, n, C))) ok = false; }
      else if (/^ip address prefix-list FABRIC/.test(m)) ok = false;
      else unk2.add('match ' + m);
    }
    if (!ok) continue;
    if (cls.action === 'deny') return null;
    for (const s of cls.set) {
      let mm;
      if ((mm = s.match(/^community (.+) additive$/))) for (const x of mm[1].split(/\s+/)) C |= bitOf(x);
      else if (/^(local-preference|metric) \d+$/.test(s)) {}
      else unk2.add('set ' + s);
    }
    return C;
  }
  return null;
}
// links: neighbor description is the peer hostname
const hosts = Object.keys(R);
const edges = []; // [u, v, outMap(u), inMap(v)]
for (const u of hosts) for (const [ip, n] of Object.entries(R[u].nbr)) {
  if (n.desc === 'WAN') continue;
  const v = n.desc; const rv = R[v]; if (!rv) { unk2.add('no host ' + v); continue; }
  const back = Object.values(rv.nbr).find(x => x.desc === u);
  if (!n.sc) unk2.add('no send-community ' + u + '->' + v);
  edges.push([u, v, n.out, back.in]);
}
console.error('edges', edges.length);
const tenantsets = [];
for (let a = 1; a <= 8; a++) { tenantsets.push([a]); for (let b = a + 1; b <= 8; b++) tenantsets.push([a, b]); }
let bad = 0;
for (const S of tenantsets) {
  const sm = S.reduce((m, t) => m | (1 << (1 + t)), 0);
  const A = {}; for (const h of hosts) A[h] = new Set();
  for (const h of hosts) if (h.startsWith('core')) {
    const wan = Object.values(R[h].nbr).find(x => x.desc === 'WAN');
    const r = apply(R[h], wan.in, sm); if (r !== null) A[h].add(r); else console.log('core refuses', h, S);
  }
  let changed = true;
  while (changed) { changed = false;
    for (const [u, v, o, i] of edges) for (const C of A[u]) {
      let r = apply(R[u], o, C); if (r === null) continue; r = apply(R[v], i, r); if (r === null) continue;
      if (!A[v].has(r)) { A[v].add(r); changed = true; } } }
  for (const h of hosts) {
    for (const C of A[h]) if (!(C & 2) || (C & 0x3fc) !== sm) { console.log('SAFETY', S, h, C.toString(2)); bad++; }
    if (h.startsWith('edge') && A[h].size === 0) { console.log('LIVENESS', S, h); bad++; }
  }
}
console.error('unk2', [...unk2].slice(0, 20));
console.log('bad', bad);
