// Which links are open to which tenants, and how many failures each edge router tolerates.
const fs = require('fs'), path = require('path');
const d = process.argv[2], K = +process.argv[3], H = K / 2;
const cfgs = {};
for (const f of fs.readdirSync(d)) {
  if (!f.endsWith('.cfg')) continue;
  const txt = fs.readFileSync(path.join(d, f), 'utf8');
  const host = txt.match(/^hostname (\S+)/m)[1];
  const clists = {}, rmaps = {}, nbr = {}, inm = {}, outm = {};
  for (const m of txt.matchAll(/^ip community-list standard (\S+) permit (\S+)/mg))
    (clists[m[1]] ??= new Set()).add(m[2]);
  let cur = null;
  for (const line of txt.split('\n')) {
    let m = line.match(/^route-map (\S+) (permit|deny) (\d+)/);
    if (m) { cur = { act: m[2], match: [], set: [] }; (rmaps[m[1]] ??= []).push(cur); continue; }
    if (cur && line.startsWith(' match community ')) cur.match.push(['comm', line.split(/\s+/)[3]]);
    else if (cur && line.startsWith(' match')) cur.match.push(['other', line]);
    else if (cur && line.startsWith(' set community')) cur.set.push(...line.trim().split(/\s+/).slice(2).filter(x => x.includes(':')));
    else if (!line.startsWith(' ')) cur = null;
  }
  for (const m of txt.matchAll(/^ neighbor (\S+) description (\S+)/mg)) nbr[m[1]] = m[2];
  for (const m of txt.matchAll(/^ neighbor (\S+) route-map (\S+) (in|out)/mg))
    (m[3] == 'in' ? inm : outm)[nbr[m[1]]] = m[2];
  cfgs[host] = { clists, rmaps, inm, outm };
}
function run(host, rm, comms) {
  const { clists, rmaps } = cfgs[host];
  if (!rm) return [true, comms];
  for (const c of rmaps[rm]) {
    let ok = true;
    for (const [k, v] of c.match) {
      if (k == 'other') ok = false;
      else if (![...(clists[v] ?? [])].some(x => comms.has(x))) ok = false;
    }
    if (ok) {
      if (c.act == 'deny') return [false, comms];
      return [true, new Set([...comms, ...c.set])];
    }
  }
  return [false, comms];
}
function passes(u, v, comms) {
  let [ok, c] = run(u, cfgs[u].outm[v], comms);
  if (!ok) return false;
  return run(v, cfgs[v].inm[u], c)[0];
}
const tt = t => '65100:' + t;
const Ss = [];
for (let a = 1; a <= 8; a++) { Ss.push([a]); for (let b = a + 1; b <= 8; b++) Ss.push([a, b]); }
let worst = 99;
for (const S of Ss) {
  const comms = new Set(['65003:1', ...S.map(tt)]);
  for (let p = 0; p < K; p++) for (let x = 0; x < H; x++) {
    const e = `edge${p}_${x}`;
    let groups = 0;
    for (let i = 0; i < H; i++) {
      const a = `aggr${p}_${i}`;
      if (!passes(a, e, new Set([...comms, '65000:1', '65010:0']))) continue;
      let n = 0;
      for (let j = 0; j < H; j++) if (passes(`core${i * H + j}`, a, comms)) n++;
      if (n > 0) groups++;
    }
    if (groups <= 4) console.log('S', S.join(','), e, groups);
    worst = Math.min(worst, groups);
  }
}
console.log('worst', worst);
