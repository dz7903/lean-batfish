const fs=require('fs');const R=JSON.parse(fs.readFileSync(process.argv[2]));
function apply(h,name,C){ if(!name) return C; const r=R[h]; const m=r.rm[name]; if(!m) throw 'norm '+h+name;
  for(const c of m){ let ok=true; if(c.match.length){ ok=c.match.some(l=>(r.cl[l]||(()=>{throw 'nocl'+l})()).some(x=>C.has(x)))}
    if(ok){ if(c.act==='deny') return null; const D=new Set(C); c.set.forEach(x=>D.add(x)); return D;} }
  return null;}
const edges=Object.keys(R).filter(h=>h.startsWith('edge'));
let bad=0;let tsets={};
for(const e of edges){
  const seen=new Map(); const q=[[e,new Set()]]; seen.set(e,true);
  while(q.length){const [h,C]=q.shift();
    for(const p in R[h].peers){ if(seen.has(p))continue;
      let D=apply(h,R[h].peers[p].out,C); if(!D)continue;
      const back=Object.entries(R[p].peers).find(([k,v])=>k===h); D=apply(p,back[1].in,D); if(!D)continue;
      seen.set(p,true); q.push([p,D]); if(h===e) tsets[e]=[...D].join(',');}}
  const miss=edges.filter(x=>!seen.has(x));
  if(miss.length){bad++; console.log(e,tsets[e],'misses',miss.length,miss.slice(0,5).join(' '));}
}
console.log('bad',bad,'of',edges.length);
