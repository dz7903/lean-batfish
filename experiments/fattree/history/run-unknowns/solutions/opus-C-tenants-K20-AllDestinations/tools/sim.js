const fs=require('fs');
const D=process.argv[2]||'/work/experiments/fattree/spec/tenants/k20/configs';
const R={};
for(const f of fs.readdirSync(D)){ if(!f.endsWith('.cfg'))continue;
  const r={nbr:{},rm:{},cl:{},asn:0};let cur=null;
  for(const line of fs.readFileSync(D+'/'+f,'utf8').split('\n')){
    let m;
    if(m=line.match(/^hostname (\S+)/))r.host=m[1];
    if(m=line.match(/^router bgp (\d+)/))r.asn=+m[1];
    if(m=line.match(/^ neighbor (\S+) (description|route-map|remote-as) (\S+)(?: (in|out))?/)){
      const n=r.nbr[m[1]]=r.nbr[m[1]]||{};
      if(m[2]=='description')n.peer=m[3]; else if(m[2]=='remote-as')n.as=+m[3]; else n[m[4]]=m[3];}
    if(m=line.match(/^ip community-list standard (\S+) permit (\S+)/))(r.cl[m[1]]=r.cl[m[1]]||[]).push(m[2]);
    if(m=line.match(/^route-map (\S+) (permit|deny) (\d+)/)){cur={act:m[2],match:[],set:[]};(r.rm[m[1]]=r.rm[m[1]]||[]).push(cur);continue;}
    if(m=line.match(/^ match community (\S+)/))cur.match.push(m[1]);
    if(m=line.match(/^ set (.*)/))cur.set.push(m[1]);
  }
  r.peers={};for(const ip in r.nbr){r.peers[r.nbr[ip].peer]=r.nbr[ip];}
  R[r.host]=r;}
function runrm(r,name,comms,lp){
  for(const cl of r.rm[name]){
    const ok=cl.match.every(l=>(r.cl[l]||[]).some(c=>comms.has(c)));
    if(ok){ if(cl.act=='deny')return null; comms=new Set(comms);
      for(const s of cl.set){let m;
        if(m=s.match(/^community (.*) additive/))m[1].split(' ').forEach(c=>comms.add(c));
        else if(m=s.match(/^local-preference (\d+)/))lp=+m[1];
        else if(s.match(/^metric/)){} else throw s;}
      return [comms,lp];}}
  return null;}
// transfer u->v of route {comms,path}
function xfer(u,v,rt){const U=R[u],V=R[v];
  const e=runrm(U,U.peers[v].out,rt.comms,100); if(!e)return null;
  const path=[U.asn,...rt.path]; if(path.includes(V.asn))return null;
  const i=runrm(V,V.peers[u].in,e[0],100); if(!i)return null;
  return {comms:i[0],path,lp:i[1],hops:[...rt.hops,v]};}
module.exports={R,runrm,xfer};
if(require.main===module){
 const edges=Object.keys(R).filter(h=>h.startsWith('edge'));
 let bad=0;
 for(const E of edges){
  // BFS all routes (simple paths)
  const got={}; let q=[{r:E,rt:{comms:new Set(),path:[],hops:[E]}}];
  const all={};
  while(q.length){const {r,rt}=q.pop(); (all[r]=all[r]||[]).push(rt);
    for(const n in R[r].peers){const rt2=xfer(r,n,rt); if(rt2)q.push({r:n,rt:rt2});}}
  const miss=edges.filter(e=>!all[e]);
  // tenant sets seen
  const ts=new Set(); for(const r in all)for(const rt of all[r])ts.add([...rt.comms].filter(c=>c.startsWith('65100')).sort().join(','));
  if(miss.length||ts.size>2){bad++;console.log(E,'miss',miss.length,miss.slice(0,5).join(' '),'tsets',[...ts].join('|'));}
 }
 console.log('bad',bad);
}
