// Node.js 18+ • no dependencies. All quantities are whole blocks.
'use strict';
const assert = require('node:assert/strict');
const demo=[[2,3,0],[4,4,0],[7,6,0]];
// Fixed cut: an adversary can withhold the k largest credits at that cut.
function reserve(js,k,d) {
  let worst=0,cut=0;
  for (let x=1;x<=d;x++) {
    const credits=js.filter(([s,g,b])=>s+b<x && g>b)
      .map(([s,g,b])=>g-b).sort((a,b)=>b-a);
    let need=x;
    for(let i=k;i<credits.length;i++) need-=credits[i];
    if(need>worst){worst=need;cut=x;}
  }
  return {worst,cut};
}
// Reference: try stopping or every legal next job, including loss-making jobs.
// No sorting, cut formula, pruning by profitability, or greedy selection.
function best(js,mask,f) {
  let hi=f;
  for(let i=0;i<js.length;i++) if(mask & (1<<i)){
    const [s,g,b]=js[i];
    if(f-s>=b) hi=Math.max(hi,best(js,mask^(1<<i),f-b+g));
  }
  return hi;
}
function reference(js,D) {
  const full=(1<<js.length)-1;
  const out=Array.from({length:js.length+1},()=>Array(D+1).fill(0));
  for(let mask=0;mask<=full;mask++){
    const losses=js.length-[...mask.toString(2)].filter(x=>x==='1').length;
    let next=0;
    for(let f=0;f<=D;f++){
      const h=best(js,mask,f);
      while(next<=D && next<=h){
        for(let k=losses;k<=js.length;k++)out[k][next]=Math.max(out[k][next],f);
        next++;
      }
    }
    assert.equal(next,D+1);
  }
  return out;
}
const types=[];
for(let s=0;s<=3;s++)for(let g=0;g<=4;g++)for(let b=0;b<=2;b++)types.push([s,g,b]);
let lists=0,checks=0;
function visit(js,start) {
  const ref=reference(js,10); lists++;
  for(let k=0;k<=js.length;k++)for(let d=0;d<=10;d++){
    const a=reserve(js,k,d).worst;
    if(a!==ref[k][d])throw Error(JSON.stringify({js,k,d,a,ref:ref[k][d]}));
    checks++;
  }
  if(js.length<3)for(let i=start;i<types.length;i++)visit(js.concat([types[i]]),i);
}
visit([],0);
assert.equal(lists,39711);
console.log('Multisets '+lists+' | reserve comparisons '+checks+' | mismatches 0');
console.log('Three jobs, target 12 | background blocks per job | k=0,1,2,3');
for(let rate=0;rate<=6;rate++) {
 const js=demo.map(([s,g])=>[s,g,rate]);
 const row=[0,1,2,3].map(k=>reserve(js,k,12).worst);
 assert.deepEqual(row,reference(js,12).map(a=>a[12]));
 console.log(rate+' | '+row.join(', '));
}
// Paired control, equal free blocks, equal aggregate gain and scratch.
for(const jobs of [demo,[[3,3,0],[4,4,0],[6,6,0]]]){
 console.log('F=2 | '+JSON.stringify(jobs)+' | peak reachable '+best(jobs,7,2));
}
// Exhaustive minimum *cost* for selected cases, with and without one optional
// hypothetical preemption. Cost includes assigned recovery penalty, not time.
function cost(js,f,d) {
 if(f>=d)return 0;
 let ans=Infinity;
 js.forEach(([s,g,b,c],i)=>{
   if(f>=s+b)ans=Math.min(ans,c+cost(js.filter((_,j)=>i!==j),f+g-b,d));
 });
 return ans;
}
const priced=demo.map(j=>[...j,1]);
for(const f of [1,2,5]){
 let own=cost(priced,f,12);
 let after=cost(priced,f+4,12);
 console.log('F='+f+' | own cost '+own+' | with forced release of 4: P + '+after);
}

