const fs=require('fs'),path=require('path');
const d=process.argv[2], k=+process.argv[3], h=k/2;
const P={};
for(const f of fs.readdirSync(d)){const txt=fs.readFileSync(path.join(d,f),'utf8');const host=f.slice(0,-4);
 const cl={};for(const m of txt.matchAll(/^ip community-list standard (\S+) permit (\d+:\d+)/gm)){(cl[m[1]]??=new Set()).add(m[2]);}
 const rms={};let cur=null;
 for(const line of txt.split('\n')){let m=line.match(/^route-map (\S+) (permit|deny) (\d+)/);
  if(m){cur={act:m[2],matches:[],sets:[]};(rms[m[1]]??=[]).push(cur);continue;}
  if(line.startsWith(' match')&&cur)cur.matches.push(line.trim());else if(line.startsWith(' set')&&cur)cur.sets.push(line.trim());else if(!line.startsWith(' '))cur=null;}
 const nb={};for(const m of txt.matchAll(/^ neighbor (\S+) description (\S+)/gm))nb[m[2]]=m[1];
 const rmap={};for(const m of txt.matchAll(/^ neighbor (\S+) route-map (\S+) (in|out)/gm))rmap[m[1]+' '+m[3]]=m[2];
 P[host]={cl,rms,nb,rmap};}
function evalrm(hst,name,comms){const {cl,rms}=P[hst];
 for(const c of rms[name]||[]){let ok=true;
  for(const mm of c.matches){const m=mm.match(/^match community (\S+)$/);if(!m)throw new Error(hst+' '+mm);
   if(![...(cl[m[1]]||[])].some(x=>comms.has(x)))ok=false;}
  if(ok){if(c.act=='deny')return null;const n=new Set(comms);
   for(const s of c.sets){let m=s.match(/^set community (.*) additive$/);if(m)m[1].split(' ').forEach(x=>n.add(x));else if(s.startsWith('set community'))throw new Error(s);}
   return n;}}
 return null;}
function passes(s,r,comms){const ps=P[s];const o=ps.rmap[ps.nb[r]+' out'];let c=o?evalrm(s,o,comms):comms;if(!c)return null;
 const pr=P[r];const i=pr.rmap[pr.nb[s]+' in'];return i?evalrm(r,i,c):c;}
const Ss=[];for(let t=1;t<=8;t++)Ss.push([t]);for(let a=1;a<=8;a++)for(let b=a+1;b<=8;b++)Ss.push([a,b]);
let worst=[99],bad=[],hist={};
for(const S of Ss){const base=new Set(S.map(t=>'65100:'+t));base.add('65003:1');
 for(let p=0;p<k;p++){const n=[],rs=[];
  for(let i=0;i<h;i++){const a=`aggr${p}_${i}`;let cnt=0;
   for(let c=i*h;c<(i+1)*h;c++){const r=passes(`core${c}`,a,base);if(r){cnt++;rs[i]=r;
     for(let e=0;e<h;e++){const r2=passes(a,`edge${p}_${e}`,r);if(r2){const ten=[...r2].filter(x=>x.startsWith('65100:')).sort().join();if(ten!=S.map(t=>'65100:'+t).sort().join()||!r2.has('65003:1'))bad.push([S,c,a,e,[...r2]]);}}}}
   n[i]=cnt;}
  for(let x=0;x<h;x++){const e=`edge${p}_${x}`;let cut=0;
   for(let i=0;i<h;i++){if(n[i]>=1&&passes(`aggr${p}_${i}`,e,rs[i]))cut++;}
   hist[cut]=(hist[cut]||0)+1;
   if(cut<worst[0])worst=[cut,S,e];}}}
console.log('worst',JSON.stringify(worst),'hist',JSON.stringify(hist),'bad',bad.length,JSON.stringify(bad.slice(0,3)));
