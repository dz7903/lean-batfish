// Parse the k4 configs: per directed link, which classes the route maps block.
const fs=require('fs'); const dir=process.argv[2];
const files=fs.readdirSync(dir).filter(f=>f.endsWith('.cfg'));
const R={};
function classOf(re){
  if(/42\[0-9\]/.test(re)) return 'INT';
  if(/174|3257/.test(re)) return 1;
  if(/64500/.test(re)) return 2;
  if(/2914/.test(re)) return 4;
  if(/7018/.test(re)) return 6;
  if(/645|646|647|6451/.test(re)) return 5;
  if(/\[0-9\]\[0-9\]\[0-9\]\[0-9\]\[0-9\]|\[1-9\]/.test(re)) return 3;
  if(re=='.*') return 'ALL';
  return '?'+re;
}
for(const f of files){
  const t=fs.readFileSync(dir+'/'+f,'utf8').split('\n'); const h=f.replace('.cfg','');
  const r={nb:{},aspl:{},rm:{}}; R[h]=r; let cur=null; let ip=null;
  for(const l of t){
    let m;
    if((m=l.match(/^ neighbor (\S+) description (\S+)/))) {r.nb[m[1]]=r.nb[m[1]]||{}; r.nb[m[1]].peer=m[2];}
    if((m=l.match(/^ neighbor (\S+) route-map (\S+) (in|out)/))) {r.nb[m[1]]=r.nb[m[1]]||{}; r.nb[m[1]][m[3]]=m[2];}
    if((m=l.match(/^ip as-path access-list (\S+) (permit|deny) (.*)$/))) {(r.aspl[m[1]]=r.aspl[m[1]]||[]).push([m[2],classOf(m[3])]);}
    if((m=l.match(/^route-map (\S+) (permit|deny) (\d+)/))) {cur={act:m[2],match:[],set:[]}; (r.rm[m[1]]=r.rm[m[1]]||[]).push(cur);}
    else if(cur && (m=l.match(/^ match (.*)$/))) cur.match.push(m[1]);
    else if(cur && (m=l.match(/^ set (.*)$/))) cur.set.push(m[1]);
  }
}
function blocked(h,rm){ // classes a route map denies (for a DOWN-tagged/untagged route)
  const r=R[h]; const out=new Set(); const desc=[];
  for(const c of r.rm[rm]||[]){
    desc.push(c.act+' '+c.match.join(',')+' '+c.set.join(','));
    for(const m of c.match){ const mm=m.match(/as-path (\S+)/); if(!mm) continue;
      const lines=r.aspl[mm[1]];
      if(c.act=='deny'){ for(const [a,k] of lines) if(a=='permit') out.add(k); }
      else { for(const [a,k] of lines){ if(a=='deny') out.add(k); else break; } }
    }
  }
  return [[...out],desc.join(' | ')];
}
const tier=h=>h.startsWith('gw')?3:h.startsWith('hub')?2:h.startsWith('dist')?1:0;
const edges=[];
for(const h in R) for(const ip in R[h].nb){ const n=R[h].nb[ip]; if(n.peer=='WAN') continue;
  const p=n.peer.toLowerCase(); if(tier(p)<=tier(h)) continue; // h lower, p upper: edge p->h
  const pn=Object.values(R[p].nb).find(x=>x.peer.toLowerCase()==h);
  const [b1,d1]=blocked(p,pn.out), [b2,d2]=blocked(h,n.in);
  edges.push([p,h,[...new Set([...b1,...b2])]]);
  if(process.argv[3]) console.log(p,'->',h,JSON.stringify(b1),JSON.stringify(b2),'\n   ',d1,'\n   ',d2);
}
for(let t=1;t<=6;t++){ const reach=new Set(Object.keys(R).filter(h=>tier(h)==3));
  let ch=true; while(ch){ch=false; for(const [a,b,bl] of edges) if(reach.has(a)&&!reach.has(b)&&!bl.includes(t)){reach.add(b);ch=true;}}
  console.log('class',t,'unreached:',Object.keys(R).filter(h=>!reach.has(h)).join(' '));
}
