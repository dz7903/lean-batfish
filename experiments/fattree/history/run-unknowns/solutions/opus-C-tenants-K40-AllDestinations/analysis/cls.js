const fs=require('fs');const R=JSON.parse(fs.readFileSync(process.argv[2]));
const role=h=>h.replace(/[0-9_]+$/,'');const cls={};
function norm(h,name){ if(!name) return 'none'; const r=R[h];
  return R[h].rm[name].map(c=>c.act+'['+c.match.map(l=>r.cl[l].join('|')).join(',')+']'+(c.lp||'')+'{'+c.set.join(',')+'}').join(';');}
for(const h in R){for(const p in R[h].peers){ // link h -> p
  const k=role(h)+'>'+role(p)+' '+norm(h,R[h].peers[p].out)+' || '+norm(p,R[p].peers[h].in);
  cls[k]=(cls[k]||0)+1;}}
const ks=Object.keys(cls);console.log(ks.length);
const byRole={};for(const k of ks){const r=k.split(' ')[0];byRole[r]=(byRole[r]||0)+1}console.log(byRole);
console.log(ks.slice(0,5));
