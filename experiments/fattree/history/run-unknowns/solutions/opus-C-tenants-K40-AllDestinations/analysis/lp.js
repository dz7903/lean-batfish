const fs=require('fs');const R=JSON.parse(fs.readFileSync(process.argv[2]));
const role=h=>h.replace(/[0-9_]+$/,'');const cnt={};
for(const h in R){for(const p in R[h].peers){for(const dir of ['in','out']){const n=R[h].peers[p][dir];
 const m=n?R[h].rm[n]:null; const lps=m?[...new Set(m.map(c=>c.lp))].join('/'):'none';
 const sets=m?[...new Set(m.flatMap(c=>c.set.filter(s=>!s.startsWith('65100')&&!s.startsWith('65010'))))].join('/'):'';
 const k=role(h)+'-'+dir+'-'+role(p)+' lp='+lps+' set='+sets; cnt[k]=(cnt[k]||0)+1;}}}
console.log(cnt);
