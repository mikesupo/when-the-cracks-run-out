// Exact finite cross-check of the endpoint test. Node.js, no dependencies.
'use strict';
const assert = require('node:assert/strict');
function peak(js,f){
  let p=f;
  js.forEach(([s,g,b],i)=>{
    if(f>=s+b) p=Math.max(p,peak(js.filter((_,j)=>j!==i),f+g-b));
  });
  return p;
}
// Build and sort each list separately. The pairings are discarded.
function levels(js){
  const left=js.map(([s,g,b])=>s+b).sort((u,v)=>u-v);
  const right=js.map(([s,g,b])=>s+Math.max(g,b)).sort((u,v)=>u-v);
  return [left,right];
}
function hinge(x,xs){return xs.reduce((v,n)=>v+Math.max(x-n,0),0);}
const choices=[];
for(let s=0;s<=3;s++)for(let g=0;g<=4;g++)for(let b=0;b<=2;b++)choices.push([s,g,b]);
let cases=0,lists=0;
function visit(js,lo){
  lists++;
  const [left,right]=levels(js);
  const peaks=Array.from({length:11},(_,f)=>peak(js,f));
  let r=0;
  for(let d=0;d<=10;d++){
    r=Math.max(r,d+hinge(d,right)-hinge(d,left));
    for(let f=0;f<=10;f++){
      assert.equal(peaks[f]>=d,f>=r); cases++;
    }
  }
  if(js.length<3)for(let i=lo;i<choices.length;i++)visit([...js,choices[i]],i);
}
visit([],0);
assert.equal(lists,39711);
console.log(lists+' multisets, '+cases+' direct reachability tests, 0 mismatches.');
function minimum(js,d){
  for(let f=0;f<=d;f++)if(peak(js,f)>=d)return f;
  throw Error('unreachable target with full starting balance');
}
function reserves(js,d){
  const each=js.map((_,i)=>minimum(js.filter((_,j)=>j!==i),d));
  return [minimum(js,d),Math.max(...each)];
}
for(let m=2;m<=128;m++){
  const A=[[1,m,0],[m,2*m,0],[2*m,1,0]];
  const B=[[1,2*m,0],[m,1,0],[2*m,m,0]];
  assert.deepEqual(levels(A),levels(B));
  assert.deepEqual(A.map(j=>j[1]).sort((u,v)=>u-v),B.map(j=>j[1]).sort((u,v)=>u-v));
  assert.deepEqual(reserves(A,2*m+1),[1,m]);
  assert.deepEqual(reserves(B,2*m+1),[1,2*m-1]);
}
console.log('127 parameter values (2 through 128), no loss and every single loss, 0 mismatches.');

