const {R}=require('./sim.js');
function rmSig(r,name){return r.rm[name].map(c=>c.act+'['+c.match.map(l=>(r.cl[l]||[]).slice().sort().join('|')).join(';')+']{'+c.set.map(s=>s.replace(/65010:\d+/,'65010:X')).join(';')+'}').join(' ');}
const sigs={};const tset={};
for(const u in R)for(const v in R[u].peers){
  const tu=u.replace(/[0-9_]+$/,''),tv=v.replace(/[0-9_]+$/,'');
  const s=tu+'>'+tv+' OUT '+rmSig(R[u],R[u].peers[v].out)+' IN '+rmSig(R[v],R[v].peers[u].in);
  sigs[s]=(sigs[s]||0)+1;}
console.log(Object.keys(sigs).length);
const byDir={};for(const s in sigs){const d=s.split(' ')[0];byDir[d]=(byDir[d]||0)+1;}console.log(byDir);
for(const h in R)if(h.startsWith('edge')){const rm=R[h].rm[R[h].peers[Object.keys(R[h].peers)[0]].out];const t=rm.flatMap(c=>c.set).join(';');tset[t]=(tset[t]||0)+1;}
console.log(Object.keys(tset).length, tset);
