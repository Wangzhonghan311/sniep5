// SNIEP5 exterior-exact
// Exact rational construction and independent characteristic-polynomial check.
// Run: node exterior_exact.js
// Entry convention: A[i][j] = the nonnegative square root of entrySquares[i][j].
// Domain: integer/fraction strings, BigInt, or finite Number interpreted exactly as binary64.
// This module handles the classical exterior sufficient region; it is not the whole SNIEP5 solver.
"use strict";
function assert(ok,msg){if(!ok)throw Error(msg);}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
class Q{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);assert(d!==0n,"zero denominator");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(b){b=Q.of(b);return new Q(this.n*b.d+b.n*this.d,this.d*b.d);}
 neg(){return new Q(-this.n,this.d);}
 sub(b){return this.add(Q.of(b).neg());}
 mul(b){b=Q.of(b);return new Q(this.n*b.n,this.d*b.d);}
 div(b){b=Q.of(b);return new Q(this.n*b.d,this.d*b.n);}
 cmp(b){b=Q.of(b);const x=this.n*b.d-b.n*this.d;return x<0n?-1:x>0n?1:0;}
 eq(b){return this.cmp(b)===0;}
 str(){return this.d===1n?String(this.n):this.n+"/"+this.d;}
 toJSON(){return this.str();}
 static of(v){if(v instanceof Q)return v;if(typeof v==="number")return Q.dyadic(v);if(typeof v==="string"){assert(/^[+-]?\d+(\/[+-]?\d+)?$/.test(v),"expected integer or n/d string");const a=v.split("/");return new Q(a[0],a.length===1?1:a[1]);}return new Q(v);}
 static dyadic(x){assert(Number.isFinite(x),"finite input required");if(x===0)return new Q(0n);const a=new ArrayBuffer(8),v=new DataView(a);v.setFloat64(0,x,false);const hi=v.getUint32(0,false),lo=v.getUint32(4,false);const sign=(hi>>>31)?-1n:1n,E=(hi>>>20)&2047;let m=(BigInt(hi&1048575)<<32n)|BigInt(lo);let e;if(E===0)e=-1074;else{m+=(1n<<52n);e=E-1023-52;}return e>=0?new Q(sign*(m<<BigInt(e))):new Q(sign*m,1n<<BigInt(-e));}
}
const Z=new Q(0n),O=new Q(1n);
const sum=xs=>xs.reduce((a,b)=>a.add(b),Z);
const qmax=(a,b)=>a.cmp(b)>=0?a:b;
const sort=xs=>xs.map(Q.of).sort((a,b)=>b.cmp(a));
function scalar(p){p=Q.of(p);assert(p.cmp(Z)>=0,"negative scalar");return {kind:"scalar",p};}
function direct(children){assert(children.length>0,"empty direct sum");return {kind:"direct",children,p:children.map(x=>x.p).reduce(qmax)};}
function couple(X,Y,p,q){p=Q.of(p);q=Q.of(q);const a=X.p,b=Y.p;assert(a.add(b).eq(p.add(q)),"coupling trace");assert(p.cmp(a)>=0&&p.cmp(b)>=0&&a.cmp(q)>=0&&b.cmp(q)>=0,"coupling order");const c2=p.sub(a).mul(p.sub(b));let wx2,wy2;if(c2.eq(Z)){wx2=a.eq(p)?O:Z;wy2=O.sub(wx2);}else{wx2=p.sub(b).div(p.sub(q));wy2=p.sub(a).div(p.sub(q));}return {kind:"couple",X,Y,p,q,c2,wx2,wy2};}
function onePositive(p,neg){assert(p.cmp(Z)>=0&&neg.every(x=>x.cmp(Z)<=0)&&p.add(sum(neg)).cmp(Z)>=0,"one-positive assumptions");if(neg.length===0)return scalar(p);const q=neg[neg.length-1],X=onePositive(p.add(q),neg.slice(0,-1));return couple(X,scalar(Z),p,q);}
function four(l){const [p,q,r,s]=l;assert(l.length===4&&p.cmp(q)>=0&&q.cmp(r)>=0&&r.cmp(s)>=0&&p.cmp(s.neg())>=0&&sum(l).cmp(Z)>=0,"four assumptions");if(s.cmp(Z)>=0)return direct(l.map(scalar));if(r.cmp(Z)>=0)return direct([onePositive(p,[s]),scalar(q),scalar(r)]);if(q.cmp(Z)<=0)return onePositive(p,[q,r,s]);const a=qmax(q,s.neg()),b=p.add(q).sub(a);return couple(onePositive(a,[s]),onePositive(b,[r]),p,q);}
function exterior(input){const l=sort(input);assert(l.length===5,"order must be five");const [p,q,r,s,t]=l,tau=sum(l);assert(p.cmp(Z)>=0&&p.cmp(t.neg())>=0&&tau.cmp(Z)>=0&&p.add(r).add(s).cmp(Z)>=0,"PF/trace/MN");assert(r.cmp(tau)<=0,"strict low-trace core requires another branch");if(p.eq(Z))return direct(l.map(scalar));if(r.cmp(Z)>=0)return direct([four([p,q,s,t]),scalar(r)]);if(q.cmp(Z)<=0)return onePositive(p,[q,r,s,t]);const a=qmax(q,r.add(s).neg()),b=p.add(q).sub(a);return couple(onePositive(a,[r,s]),onePositive(b,[t]),p,q);}
function zero(n){return Array.from({length:n},()=>Array(n).fill(Z));}
function materialize(T){
 if(T.kind==="scalar")return {entrySquares:[[T.p.mul(T.p)]],weights:[O],p:T.p};
 if(T.kind==="direct"){
  const children=T.children.map(materialize),n=children.reduce((s,c)=>s+c.weights.length,0),R=zero(n),w=Array(n).fill(Z);
  let offset=0,chosen=false;
  for(const c of children){const m=c.weights.length;for(let i=0;i<m;i++)for(let j=0;j<m;j++)R[offset+i][offset+j]=c.entrySquares[i][j];
   if(!chosen&&c.p.eq(T.p)){for(let i=0;i<m;i++)w[offset+i]=c.weights[i];chosen=true;}offset+=m;}
  return {entrySquares:R,weights:w,p:T.p};
 }
 assert(T.kind==="couple","unknown node");
 const X=materialize(T.X),Y=materialize(T.Y),n=X.weights.length,m=Y.weights.length,R=zero(n+m);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)R[i][j]=X.entrySquares[i][j];
 for(let i=0;i<m;i++)for(let j=0;j<m;j++)R[n+i][n+j]=Y.entrySquares[i][j];
 for(let i=0;i<n;i++)for(let j=0;j<m;j++)R[i][n+j]=R[n+j][i]=T.c2.mul(X.weights[i]).mul(Y.weights[j]);
 return {entrySquares:R,weights:[...X.weights.map(w=>T.wx2.mul(w)),...Y.weights.map(w=>T.wy2.mul(w))],p:T.p};
}
function isqrt(n){
 assert(n>=0n,"negative square root");if(n<2n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}
}
function rationalSqrt(q){
 q=Q.of(q);assert(q.n>=0n,"negative radicand");
 const n=isqrt(q.n),d=isqrt(q.d);
 assert(n*n===q.n&&d*d===q.d,"non-rational cycle product: checker does not approximate");
 return new Q(n,d);
}
// This checker never calls exterior, couple, or materialize.
// det(xI-A) is computed by summing exact principal minors.
function verifySpectrum(entrySquares,input){
 const n=entrySquares.length;assert(n===5&&entrySquares.every(r=>r.length===n),"matrix order");
 const R=entrySquares.map(row=>row.map(Q.of));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){assert(R[i][j].cmp(Z)>=0,"negative square");assert(R[i][j].eq(R[j][i]),"asymmetric certificate");}
 const actual=Array(n+1).fill(Z);actual[0]=O;
 let permutationTerms=0;
 for(let mask=1;mask<(1<<n);mask++){
  const I=[];for(let i=0;i<n;i++)if(mask&(1<<i))I.push(i);
  const k=I.length;let det=Z;
  function permute(prefix,remaining){
   if(remaining.length===0){
    let sign=1,rad=O;
    for(let a=0;a<k;a++){rad=rad.mul(R[I[a]][I[prefix[a]]]);for(let b=a+1;b<k;b++)if(prefix[a]>prefix[b])sign=-sign;}
    const term=rationalSqrt(rad);det=det.add(sign===1?term:term.neg());permutationTerms++;return;
   }
   for(let i=0;i<remaining.length;i++)permute([...prefix,remaining[i]],remaining.filter((_,j)=>j!==i));
  }
  permute([],Array.from({length:k},(_,i)=>i));
  actual[k]=actual[k].add(k%2?det.neg():det);
 }
 let target=[O];
 for(const v of input.map(Q.of)){
  const next=Array(target.length+1).fill(Z);
  for(let i=0;i<target.length;i++){next[i]=next[i].add(target[i]);next[i+1]=next[i+1].sub(v.mul(target[i]));}
  target=next;
 }
 assert(actual.every((q,i)=>q.eq(target[i])),"exact characteristic polynomial mismatch");
 return {passed:true,coefficients:actual.map(q=>q.str()),permutationTerms};
}
function sqrtApprox(q){
 q=Q.of(q);assert(q.cmp(Z)>=0,"negative preview radicand");if(q.eq(Z))return 0;
 const ns=Math.max(0,q.n.toString(2).length-54),ds=Math.max(0,q.d.toString(2).length-54);
 let a=Number(q.n>>BigInt(ns)),b=Number(q.d>>BigInt(ds)),e=ns-ds;
 if(e%2!==0){a*=2;e-=1;}
 return Math.sqrt(a/b)*(2**(e/2));
}
function preview(M){
 const scale=M.p.eq(Z)?O:M.p,scale2=scale.mul(scale);
 const A=M.entrySquares.map(row=>row.map(q=>sqrtApprox(q.div(scale2))));
 const underflow=[];
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)
  if(M.entrySquares[i][j].cmp(Z)>0&&A[i][j]===0)underflow.push([i,j]);
 return {scale:scale.str(),matrixOverScale:A,underflowPositions:underflow,exactCertificateIsAuthoritative:true};
}
function construct(input){
 const T=exterior(input),M=materialize(T),verification=verifySpectrum(M.entrySquares,input);
 return {input:input.map(v=>Q.of(v).str()),entrySquares:M.entrySquares.map(row=>row.map(v=>v.str())),verification,preview:preview(M)};
}
if(typeof module!=="undefined")module.exports={Q,construct,verifySpectrum,exterior,materialize};




function runRegression(){
 const inputs=[
 ["original_0",[0,0,0,0,0]],
 ["original_1",[4,-1,-1,-1,-1]],
 ["original_2",[8,3,-3,-3,-4]],
 ["original_3",[5,1,-2,-2,-2]],
 ["original_4",[5,3,2,-3,-4]],
 ["original_5",[3,2,1,0,-3]],
 ["original_6",[2,2,1,1,0]],
 ["original_7",[2,0,0,-1,-1]],
 ["rounding_regression",[1,2**-53,-(2**-55),-(2**-55),-1]],
 ["underflow_regression",[2**-600,2**-601,0,0,-(2**-600)]],
 ["smallest_binary64_scale",[Number.MIN_VALUE,0,0,0,-Number.MIN_VALUE]],
 ["large_scale",[2**600,2**599,0,0,-(2**600)]]
 ];
 const results=inputs.map(([name,l])=>{
  const c=construct(l);
  return {name,exactCoefficientMatches:c.verification.passed?6:0,principalMinorPermutationTerms:c.verification.permutationTerms,previewUnderflowPositions:c.preview.underflowPositions};
 });
 // Recheck the actual wrong output shape from the old underflow case.
 const tiny=2**-600,wrong=zero(5);wrong[2][2]=Q.of(tiny/2).mul(Q.of(tiny/2));
 let rejectedWrongMatrix=false;
 try{verifySpectrum(wrong,[tiny,tiny/2,0,0,-tiny]);}catch(e){
  assert(e.message==="exact characteristic polynomial mismatch","unexpected negative-control failure");
  rejectedWrongMatrix=true;
 }
 assert(rejectedWrongMatrix,"old incorrect matrix passed");
 return {module:"exterior-exact",domain:"rational inputs; finite Number means its exact binary64 rational",passed:results.length,results,oldIncorrectUnderflowMatrixRejected:true,numericalPreviewIsNotProof:true};
}
if(typeof module!=="undefined"){
 module.exports={Q,construct,verifySpectrum,exterior,materialize,runRegression};
 if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(runRegression(),null,2));
}