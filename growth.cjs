// Lossless, synthetic byte experiment. The arena tracks payload pages only.
// Node, JS bookkeeping and the test oracle live outside it. No GPU access.
'use strict';
const assert=require('node:assert/strict');
const B=1024;
let executions=0, operations=0, checked=0;
// Exactly s*B/2 runs in a source of (s+g)*B bytes. Counts fit a byte.
// Encoding writes a run count and a value for every run; no source overwrite.
function run(pairs,F,lost,target){ const drain=0;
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
   if(free.length>=target)break;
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

 return free.length;
}
// Exhaust over subsets, conditioning on the LAST job; never uses cut formulas.
// An order on M leaves F + sum(M). Last job j requires F >= s_j - sum(M - j).
function reserves(js,d){
  const size=2**js.length, sums=new Float64Array(size), req=new Float64Array(size);
  const mins=Array(js.length+1).fill(d); // index 0 intact, i+1 means remove i
  for(let mask=1;mask<size;mask++){
    let bits=mask, smallest=Infinity;
    while(bits){
      const bit=bits&(-bits), j=31-Math.clz32(bit), prev=mask^bit;
      sums[mask]=sums[prev]+js[j][1];
      smallest=Math.min(smallest,Math.max(req[prev],js[j][0]-sums[prev]));
      bits^=bit;
    }
    req[mask]=smallest;
    const r=Math.max(smallest,d-sums[mask]);
    mins[0]=Math.min(mins[0],r);
    for(let i=0;i<js.length;i++)if(!(mask&(1<<i)))mins[i+1]=Math.min(mins[i+1],r);
  }
  return mins;
}
function build(n,l){
  const t=1+(n+1)*l;
  const A=[[1,l],[1,l+1]],C=[[1,l],[1,t]];
  for(let i=1;i<=n;i++){
    const z=1+i*l;
    A.push([z,l+1],[t,z+l],[t+l,1]);
    C.push([z,1],[t,l+1],[t+l,z]);
  }
  return [A,C,t+l+1];
}
let cases=0;
function assess(A,C,d,ra,rb,bytes=false) {
  for(const stat of [(s,g)=>s,(s,g)=>g,(s,g)=>s+g]){
    const hist=js=>js.map(([s,g])=>stat(s,g)).sort((x,y)=>x-y);
    assert.deepEqual(hist(A),hist(C));
  }
  for(const [pool,js,want] of [['A',A,ra],['B',C,rb]]){
    const rr=reserves(js,d);
    assert.equal(rr[0],1);assert.equal(Math.max(...rr),want);
    if(js.length!==4) {
      const report=d-js[0][1]; // T + 1
      const locked=js.map(([s,g],i)=>s+g===report?i:-1).filter(i=>i>=0);
      assert.equal(locked.length,1);
      assert.equal(rr[locked[0]+1],want);
    }
    cases+=rr.length;
    if(!bytes)continue;
    console.log('D='+d+' pool '+pool+' | intact then one lock per row | '+rr.join(','));
    rr.forEach((r,j)=>{
      const mask=j===0?0:1<<(j-1);
      for(const f of new Set([0,1,r-1,r,want-1,want,d])){
        assert(f>=0);
        const got=run(js,f,mask,d);
        assert.equal(got>=d,f>=r);
      }
    });
  }
}
for(let m=2;m<=128;m++){
  const A=[[1,m-1],[1,m],[m,2*m],[2*m,1]],C=[[1,m-1],[1,2*m],[m,1],[2*m,m]];
  assess(A,C,2*m,1,m,m===8);
}
for(let n=1;n<=5;n++)for(const l of [1,2,3,4,8,10,14,19,37,101]){
  let [A,C,d]=build(n,l);
  assert(A.concat(C).every(([s,g])=>s>=1 && g>=1 && s<d && g<d));
  assess(A,C,d,1,1+n*(l-1),n===5&&l===14);
}
console.log('127 four-job pairs, 50 general pairs | lock cases including intact '+cases+' | 0 mismatches');
console.log('50 general pairs | unique lock at T+1 in each pool realizes the exact reserve in all 100 pools');
console.log('Bytes per page '+B+' | trials '+executions+' | compression cycles '+operations+' | bytes verified '+checked+' | mismatches 0');

