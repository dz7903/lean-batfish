// Local preferences that import policies set, by tier of the router and of the neighbor.
const {R,runrm}=require('./sim.js');
const cnt={};
for(const h in R){const r=R[h];const t=h.replace(/[0-9_]+$/,'');
 const k={};
 for(const p in r.peers){const pt=p.replace(/[0-9_]+$/,'');
   const res=runrm(r,r.peers[p].in,new Set(['65100:9']),100); k[pt]=(k[pt]||new Set()).add(res?res[1]:'deny');}
 const key=t+' '+Object.entries(k).map(([a,b])=>a+':'+[...b].join('/')).join(' ');
 cnt[key]=(cnt[key]||0)+1;}
console.log(cnt);
