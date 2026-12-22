// Lossless, synthetic byte experiment. The arena tracks payload pages only.
// Node, JS bookkeeping and the test oracle live outside it. No GPU access.
'use strict';
const assert=require('node:assert/strict');
const B=65536;
const demo=[[2,3],[4,4],[7,6]];
const stalled=[[2,3],[5,4],[10,6]], open=[[2,6],[5,4],[10,3]];
let executions=0, operations=0, checked=0;
// Exactly s*B/2 runs in a source of (s+g)*B bytes. Counts fit a byte.
// Encoding writes a run count and a value for every run; no source overwrite.
function run(pairs,F,drain,lost,verbose=false){
 executions++;
 const size=F+pairs.reduce((a,[s,g])=>a+s+g,0);
 const buf=new Uint8Array(size*B);
 const free=Array.from({length:size},(_,i)=>size-1-i);
 function alloc(n){
   assert(n<=free.length);
   return Array.from({length:n},()=>free.pop());
 }
 function addr(p,i){return p[Math.floor(i/B)]*B+(i%B);}
 const jobs=pairs.map(([s,g],id)=>{
   const p=alloc(s+g), runs=s*B/2, bytes=(s+g)*B, base=Math.floor(bytes/runs);
   let w=0;
   for(let i=0;i<runs;i++){
     let count=base+Number(i<bytes%runs);
     while(count-->0)buf[addr(p,w++)]=(i+id*61)%251;
   }
   assert.equal(w,bytes);
   return {p,s,g,id};
 });
 assert.equal(free.length,F);
 const ordered=jobs.filter(j=>!(lost&(1<<j.id))).sort((a,b)=>a.s-b.s);
 const trace=[F];
 for(const {p,s,g,id} of ordered){
   if(free.length>=12)break;
   if(free.length<s+drain || g<=drain) continue;
   const before=free.length, dst=alloc(s);
   const busy=alloc(drain); // synthetic background claim stays resident
   for(const z of busy)buf.fill(7,z*B,(z+1)*B);
   let out=0,count=0,prev=-1;
   function flush(){
     assert(out+2<=s*B);
     buf[addr(dst,out++)]=count;buf[addr(dst,out++)]=prev;
   }
   for(let i=0;i<p.length*B;i++){
     const c=buf[addr(p,i)];
     if(c!==prev || count===255){
       if(count)flush();
       count=0;prev=c;
     }
     count++;
   }
   if(count)flush();
   assert.equal(out,s*B);
   let at=0;
   for(let i=0;i<out;i+=2){
     const val=buf[addr(dst,i+1)], len=buf[addr(dst,i)];
     for(let t=0;t<len;t++){
       if(buf[addr(p,at++)]!==val)throw Error('round-trip mismatch');
     }
   }
   assert.equal(at,p.length*B);
   checked+=at;operations++;
   for(const z of p){buf.fill(0,z*B,(z+1)*B); free.push(z);}
   assert.equal(free.length,before+g-drain);
   trace.push(free.length);
 }
 if(verbose)console.log(JSON.stringify(pairs)+' | free '+trace.join(' -> '));
 return free.length;
}
assert.equal(run(stalled,2,0,0,true),9);
assert.equal(run(open,2,0,0,true),12);
assert.equal(run(demo,2,0,0,true),15);
for(let rate=0;rate<=2;rate++){
 let limits=Array(4).fill(0);
 for(let mask=0;mask<8;mask++){
   const losses=[...mask.toString(2)].filter(x=>x==='1').length;
   let first=13;
   for(let f=0;f<=12;f++){
     const end=run(demo,f,rate,mask);
     if(end>=12)first=Math.min(first,f);
     else assert(first>f);
   }
   for(let k=losses;k<=3;k++)limits[k]=Math.max(limits[k],first);
 }
 assert.deepEqual(limits,[[2,5,9,12],[3,7,10,12],[6,9,11,12]][rate]);
 console.log('Drain '+rate+' | minimum reserves '+limits.join(', '));
}
console.log('Arena runs '+executions+' | compressions '+operations+' | decoded bytes compared '+checked+' | mismatches 0');

