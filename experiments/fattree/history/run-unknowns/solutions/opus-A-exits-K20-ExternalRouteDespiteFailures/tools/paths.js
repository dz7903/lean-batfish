const fs=require('fs'),path=require('path');
const d=process.argv[2],k=+process.argv[3];
const cfg={};
for(const f of fs.readdirSync(d)){
  const t=fs.readFileSync(path.join(d,f),'utf8');
  const h=t.match(/^hostname (\S+)/m)[1];
  const cl={},rm={},nb={},ipd={};let cur=null;
  for(const m of t.matchAll(/^ip community-list standard (\S+) permit (\S+)/mg)){(cl[m[1]]??=new Set()).add(m[2]);}
  for(const line of t.split('\n')){
    let m=line.match(/^route-map (\S+) (permit|deny) (\d+)/);
    if(m){cur={act:m[2],match:[],set:[]};(rm[m[1]]??=[]).push(cur);continue;}
    if(line.startsWith(' match')&&cur)cur.match.push(line.trim().split(/\s+/).slice(1));
    else if(line.startsWith(' set')&&cur)cur.set.push(line.trim().split(/\s+/).slice(1));
    else if(!line.startsWith(' '))cur=null;
  }
  for(const m of t.matchAll(/^ neighbor (\S+) description (\S+)/mg)){nb[m[2]]={ip:m[1]};ipd[m[1]]=m[2];}
  for(const m of t.matchAll(/^ neighbor (\S+) route-map (\S+) (in|out)/mg)){nb[ipd[m[1]]][m[3]]=m[2];}
  cfg[h]={cl,rm,nb};
}
function run(h,name,C){
  const {cl,rm}=cfg[h];
  if(!rm[name]) throw new Error('no rm '+h+' '+name);
  for(const c of rm[name]){
    let ok=true;
    for(const m of c.match){
      if(m[0]==='community') ok=ok&&m.slice(1).some(x=>[...cl[x]].some(y=>C.has(y)));
      else ok=false;
    }
    if(ok){
      if(c.act==='deny')return null;
      C=new Set(C);
      for(const s of c.set) if(s[0]==='community'){ if(s[s.length-1]!=='additive')throw 'nonadd'; s.slice(1,-1).forEach(x=>C.add(x)); }
      return C;
    }
  }
  return null;
}
function cross(u,v,C){C=run(u,cfg[u].nb[v].out,C);if(!C)return null;return run(v,cfg[v].nb[u].in,C);}
const h=k/2,res=[];const Ss=[];
for(let a=1;a<=8;a++){Ss.push([a]);for(let b=a+1;b<=8;b++)Ss.push([a,b]);}
for(const S of Ss){
  const T=S.map(t=>'65100:'+t);
  for(let p=0;p<k;p++)for(let x=0;x<h;x++){
    const e=`edge${p}_${x}`;let cnt=0;const det=[];
    for(let i=0;i<h;i++){
      const a=`aggr${p}_${i}`;const cores=[];let open=false;
      for(let c=i*h;c<(i+1)*h;c++){
        const cn='core'+c;
        const C=run(cn,cfg[cn].nb['WAN'].in,new Set([...T,'65555:1']));if(!C)continue;
        const C2=cross(cn,a,C);if(!C2)continue;cores.push(c);
        const C3=cross(a,e,C2);
        if(C3){open=true;const tt=[...C3].filter(z=>z.startsWith('65100:'));
          if(tt.length!==T.length||!C3.has('65003:1'))console.log('BAD',S,e,c,[...C3]);}
      }
      if(open){cnt++;det.push([i,cores.length]);}
    }
    res.push([cnt,S.join(','),e,JSON.stringify(det)]);
  }
}
res.sort((a,b)=>a[0]-b[0]);
for(const r of res.slice(0,15))console.log(r.join(' '));
