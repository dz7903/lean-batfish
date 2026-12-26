const fs=require('fs');const R=JSON.parse(fs.readFileSync(process.argv[2]));
let n=0,tot=0;
const usesAcl=(h,name)=>name&&R[h].rm[name].some(c=>c.match.some(l=>R[h].cl[l].length>1));
for(const h in R)for(const p in R[h].peers){tot++; if(usesAcl(h,R[h].peers[p].out)||usesAcl(p,R[p].peers[h].in))n++;}
console.log(n,tot);
