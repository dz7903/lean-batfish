const fs = require('fs'), path = require('path');
const d = process.argv[2];
const cfgs = {};
for (const f of fs.readdirSync(d)) {
  if (!f.endsWith('.cfg')) continue;
  const txt = fs.readFileSync(path.join(d, f), 'utf8');
  const host = txt.match(/^hostname (\S+)/m)[1];
  const clists = {}, rmaps = {}, nbr = {}, inm = {}, outm = {};
  for (const m of txt.matchAll(/^ip community-list standard (\S+) permit (\S+)/mg)) (clists[m[1]] ??= []).push(m[2]);
  let cur = null;
  for (const line of txt.split('\n')) {
    let m = line.match(/^route-map (\S+) (permit|deny) (\d+)/);
    if (m) { cur = [m[2]]; (rmaps[m[1]] ??= []).push(cur); continue; }
    if (cur && line.startsWith(' ')) { let l = line.trim(); const mm = l.match(/^match community (\S+)/); if (mm) l = 'match ' + clists[mm[1]].join(','); cur.push(l); }
    else cur = null;
  }
  for (const m of txt.matchAll(/^ neighbor (\S+) description (\S+)/mg)) nbr[m[1]] = m[2];
  for (const m of txt.matchAll(/^ neighbor (\S+) route-map (\S+) (in|out)/mg)) (m[3] == 'in' ? inm : outm)[nbr[m[1]]] = m[2];
  cfgs[host] = { rmaps, inm, outm };
}
const role = h => h.replace(/[0-9_]+$/, '');
const sigs = new Map();
for (const u in cfgs) for (const v in cfgs[u].outm) {
  if (!cfgs[v]) continue;
  const s = role(u) + '>' + role(v) + '|' + JSON.stringify(cfgs[u].rmaps[cfgs[u].outm[v]]) + '|' + JSON.stringify(cfgs[v].rmaps[cfgs[v].inm[u]]);
  sigs.set(s, (sigs.get(s) ?? 0) + 1);
}
console.log(sigs.size);
const byRole = {};
for (const [s, n] of sigs) { const r = s.split('|')[0]; byRole[r] = (byRole[r] ?? 0) + 1; }
console.log(byRole);
// delivery classes: down links by (receiver, signature)
const del = new Set(); let nd = 0;
for (const u in cfgs) for (const v in cfgs[u].outm) {
  if (!cfgs[v]) continue;
  const r = role(u) + '>' + role(v);
  if (r != 'core>aggr' && r != 'aggr>edge') continue;
  nd++;
  del.add(v + '|' + JSON.stringify(cfgs[u].rmaps[cfgs[u].outm[v]]) + '|' + JSON.stringify(cfgs[v].rmaps[cfgs[v].inm[u]]));
}
console.log('down links', nd, 'delivery classes by receiver', del.size);
