const fs=require('fs');const R=JSON.parse(fs.readFileSync(process.argv[2]));
const role=h=>h.replace(/[0-9_]+$/,'');
const pod=h=>{const m=h.match(/^(edge|aggr)(\d+)_(\d+)$/);return m?m[2]:'c'};
function norm(h,name){ if(!name) return 'none'; const r=R[h];
  return R[h].rm[name].map(c=>c.act+'['+c.match.map(l=>r.cl[l].join('|')).join(',')+']'+(c.lp||'')+'{'+c.set.join(',')+'}').join(';');}
const a={},b={},c={};
for(const h in R){for(const p in R[h].peers){
  const k=role(h)+'>'+role(p)+' '+norm(h,R[h].peers[p].out)+' || '+norm(p,R[p].peers[h].in);
  a[k]=1; b[k+'#'+pod(p)+'/'+pod(h)]=1; c[k+'#'+p]=1;}}
const cnt=o=>{const r={};for(const k in o){const x=k.split(' ')[0];r[x]=(r[x]||0)+1}return r};
console.log(cnt(a),cnt(b),cnt(c));
