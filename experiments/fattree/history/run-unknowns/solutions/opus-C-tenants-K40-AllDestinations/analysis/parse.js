const fs=require('fs');const dir=process.argv[2];
const R={};
for(const f of fs.readdirSync(dir).filter(f=>f.endsWith('.cfg'))){
  const host=f.replace('.cfg','');const lines=fs.readFileSync(dir+'/'+f,'utf8').split('\n');
  const cl={},rm={},nb={};let cur=null;let ip2={};let nets=[];
  for(const l of lines){
    let m;
    if(m=l.match(/^ip community-list standard (\S+) permit (\S+)/)){(cl[m[1]]=cl[m[1]]||[]).push(m[2]);continue}
    if(m=l.match(/^route-map (\S+) (permit|deny) (\d+)/)){cur={act:m[2],seq:+m[3],match:[],set:[],lp:null};(rm[m[1]]=rm[m[1]]||[]).push(cur);continue}
    if(cur&&(m=l.match(/^ match community (.*)/))){cur.match.push(...m[1].trim().split(/\s+/));continue}
    if(cur&&(m=l.match(/^ set community (.*) additive/))){cur.set.push(...m[1].trim().split(/\s+/));continue}
    if(cur&&(m=l.match(/^ set local-preference (\d+)/))){cur.lp=+m[1];continue}
    if(cur&&(m=l.match(/^ set metric/))){continue}
    if(cur&&l.startsWith(' ')){console.error('unknown',host,l)}
    if(!l.startsWith(' '))cur=null;
    if(m=l.match(/^ neighbor (\S+) description (\S+)/)){(nb[m[1]]=nb[m[1]]||{}).peer=m[2]}
    if(m=l.match(/^ neighbor (\S+) route-map (\S+) (in|out)/)){(nb[m[1]]=nb[m[1]]||{})[m[3]]=m[2]}
    if(m=l.match(/^ network (\S+) mask/)){nets.push(m[1])}
    if(m=l.match(/^ (neighbor \S+ (?!remote-as|description|send-community|route-map)\S+.*)/)){console.error('nbopt',host,l)}
  }
  for(const k in rm)rm[k].sort((a,b)=>a.seq-b.seq);
  const peers={};for(const ip in nb)peers[nb[ip].peer]={in:nb[ip].in,out:nb[ip].out};
  R[host]={cl,rm,peers,nets};
}
fs.writeFileSync(process.argv[3],JSON.stringify(R));
