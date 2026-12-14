// CDE-07: sparse rational LP dual certificates and budgeted witness discovery.
// Node >=18. Synthetic constraints only. Floats propose bases; BigInt checks all decisions.
function run(){
 const assert=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 const rnd=x=>Math.round(x*1e6)/1e6;
 function rng(seed){let s=seed>>>0;function next(){s^=s<<13;s^=s>>>17;s^=s<<5;return s>>>0}return {int:n=>next()%n,float:()=>next()/4294967296}}
 const CATS=["setup","pivot","scan","rank","exact","wire","verify","cache"];
 class Stop extends Error{}
 class Invalid extends Error{}
 function meter(cap=Infinity){
  return {cap,total:0,counts:Object.fromEntries(CATS.map(k=>[k,0])),
   tick(k,n=1){if(this.total+n>this.cap)throw new Stop("work cap");this.total+=n;this.counts[k]+=n}};
 }
 const MAGIC=0x43444537,HEADER=36,MAX64=(1n<<64n)-1n;
 const TRAIN=[[1,8,0,0x7101],[2,10,0,0x7102],[3,10,1,0x7103],[4,12,1,0x7104],[5,10,2,0x7105],[6,12,2,0x7106]];
 const TEST=[[11,14,0,0x7201],[12,24,0,0x7202],[13,16,1,0x7203],[14,28,1,0x7204],[15,16,2,0x7205],[16,28,2,0x7206],[17,20,3,0x7207],[18,32,3,0x7208]];
 const BUDGETS=[32000,96000],CHUNK=6,EPS=1e-9;
 function world([id,n,kind,seed]){
  const R=rng(seed),rows=[],ub=range(n).map(()=>5+R.int(8));
  function add(terms,b){
   terms.sort((a,b)=>a[0]-b[0]);const a=Array(n).fill(0);for(const [j,v] of terms)a[j]=v;
   rows.push({id:rows.length,terms,a,b});
  }
  for(let j=0;j<n;j++)add([[j,1]],ub[j]);
  for(let k=0;k<6*n;k++){
   const len=2+R.int(Math.min(4,n-1)),anchor=R.int(n),set=new Set([anchor]);
   while(set.size<len){
    const j=(kind===0&&R.int(5)!==0)?(Math.floor(anchor/4)*4+R.int(4))%n:
      (kind===3&&R.int(3)===0)?(anchor+1+R.int(Math.min(7,n-1)))%n:R.int(n);
    set.add(j);
   }
   const terms=[...set].map((j,i)=>[j,(i>0&&(kind===2||kind===3)&&R.int(3)===0?-1:1)*(1+R.int(3))]);
   const peak=terms.reduce((s,[j,a])=>s+Math.max(0,a)*ub[j],0);
   const b=Math.max(1,Math.floor(peak*(20+R.int(71))/100));
   add(terms,b);
  }
  const G={id,n,kind,seed,rows};
  const versions=[],b=rows.map(r=>r.b);for(let epoch=0;epoch<3;epoch++){
   let changed=0;if(epoch)for(let i=0;i<b.length;i++)if(R.int(9)===0){
    let v=Math.max(1,b[i]+R.int(7)-3);if(v!==b[i])changed++;b[i]=v;
   }
   versions.push({G,epoch,b:b.slice(),changed});
  }
  return {G,versions};
 }
 function query(G,id,R){
  const c=Array(G.n).fill(0),len=2+R.int(5),anchor=R.int(G.n),set=new Set([anchor]);
  while(set.size<len){const j=G.kind===0&&R.int(3)===0?(Math.floor(anchor/4)*4+R.int(4))%G.n:R.int(G.n);set.add(j)}
  let i=0;for(const j of set)c[j]=(i++>0&&R.int(5)===0?-1:1)*(1+R.int(5));
  return {id,c,cap:0};
 }
 // Compact primal simplex dictionary: n nonbasic columns and m basic rows.
 // All b>0 and singleton upper bounds are mandatory. Zero is initially feasible.
 function simplex(V,q,subset,M){
  const {G,b}=V,n=G.n,m=subset.length;
  M.tick("setup",(m+1)*(n+1)+m+n);
  const D=subset.map(i=>Float64Array.from([...G.rows[i].a,b[i]]));
  D.push(Float64Array.from([...q.c.map(x=>-x),0]));
  const B=range(m).map(i=>n+i),N=range(n);let pivots=0;
  for(;;){
   let s=-1;M.tick("scan",n);
   for(let j=0;j<n;j++)if(D[m][j]<-EPS&&(s<0||D[m][j]<D[m][s]-EPS||
      Math.abs(D[m][j]-D[m][s])<=EPS&&N[j]<N[s]))s=j;
   if(s<0)break;
   let r=-1,ratio=Infinity;M.tick("scan",3*m);
   for(let i=0;i<m;i++)if(D[i][s]>EPS){
    const x=D[i][n]/D[i][s];if(x<ratio-EPS||Math.abs(x-ratio)<=EPS&&(r<0||B[i]<B[r])){r=i;ratio=x}
   }
   if(r<0||++pivots>512)throw new Invalid("nonconvergent floating basis");
   const p=D[r][s];if(!Number.isFinite(p)||Math.abs(p)<EPS)throw new Invalid("bad pivot");
   for(let i=0;i<=m;i++)if(i!==r){
    M.tick("pivot",1);const z=D[i][s]/p;
    if(z!==0){M.tick("pivot",2*n+1);for(let j=0;j<=n;j++)if(j!==s)D[i][j]-=D[r][j]*z;D[i][s]=-z}
   }
   M.tick("pivot",n+1);for(let j=0;j<=n;j++)if(j!==s)D[r][j]/=p;D[r][s]=1/p;
   [B[r],N[s]]=[N[s],B[r]];
  }
  M.tick("setup",m+n);
  const x=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)x[B[i]]=D[i][n];
  const cols=B.filter(i=>i<n).sort((a,b)=>a-b),active=N.filter(i=>i>=n).map(i=>subset[i-n]).sort((a,b)=>a-b);
  if(cols.length!==active.length||!x.every(Number.isFinite))throw new Invalid("bad basis dimensions");
  return {cols,active,x,pivots};
 }
 const abs=a=>a<0n?-a:a;
 function gcd(a,b,M){a=abs(a);b=abs(b);while(b){M.tick("exact",1);[a,b]=[b,a%b]}return a}
 // Bareiss elimination with exact common-denominator back substitution.
 function solveInt(A,b,M){
  const n=b.length;if(!n)return {num:[],den:1n};
  M.tick("exact",n*(n+1));const a=A.map((r,i)=>r.map(BigInt).concat(BigInt(b[i])));let prev=1n;
  for(let k=0;k<n-1;k++){
   let p=k;while(p<n&&a[p][k]===0n){p++;M.tick("exact")}
   if(p===n)throw new Invalid("singular integer basis");
   if(p!==k)[a[p],a[k]]=[a[k],a[p]];
   const d=a[k][k];
   for(let i=k+1;i<n;i++){
    for(let j=k+1;j<=n;j++){
     M.tick("exact",5);const v=a[i][j]*d-a[i][k]*a[k][j];
     if(v%prev!==0n)throw new Invalid("nonexact Bareiss division");a[i][j]=v/prev;
    }a[i][k]=0n;
   }prev=d;
  }
  const den0=a[n-1][n-1];if(!den0)throw new Invalid("singular terminal basis");
  let num=Array(n).fill(0n);
  for(let i=n-1;i>=0;i--){
   M.tick("exact",1);let v=a[i][n]*den0;
   for(let j=i+1;j<n;j++){M.tick("exact",2);v-=a[i][j]*num[j]}
   M.tick("exact",2);if(!a[i][i]||v%a[i][i]!==0n)throw new Invalid("nonexact substitution");
   num[i]=v/a[i][i];
  }
  let den=den0;if(den<0n){den=-den;num=num.map(x=>-x);M.tick("exact",n+1)}
  let g=den;for(const x of num)g=gcd(g,x,M);
  M.tick("exact",n+1);return {num:num.map(x=>x/g),den:den/g};
 }
 function extract(V,q,s,which,M){
  const {G,b}=V,{cols,active}=s,k=cols.length;M.tick("exact",k*k+k);
  const A=which==="dual"?cols.map(j=>active.map(i=>G.rows[i].a[j])):active.map(i=>cols.map(j=>G.rows[i].a[j]));
  const rhs=which==="dual"?cols.map(j=>q.c[j]):active.map(i=>b[i]);
  const r=solveInt(A,rhs,M),indices=which==="dual"?active:cols;
  if(r.num.some(x=>x<0n))throw new Invalid("negative exact basis component");
  return {den:r.den,terms:indices.map((i,j)=>[i,r.num[j]]).filter(([,v])=>v!==0n)};
 }
 // Binary proof: header binds trusted world/version/query/cap/dimension; sorted sparse
 // row IDs and positive integer numerators share one positive denominator.
 function encode(V,q,p,M){
  const k=p.terms.length;
  if(p.den<=0n||p.den>MAX64||k>V.G.rows.length||p.terms.some(([,v])=>v<=0n||v>MAX64))throw new Invalid("wire integer bound");
  M.tick("wire",9+3*k);
  const a=new Uint8Array(HEADER+12*k),d=new DataView(a.buffer);
  [MAGIC,V.G.id,V.epoch,q.id].forEach((v,i)=>d.setUint32(4*i,v));
  d.setInt32(16,q.cap);d.setUint32(20,V.G.n);d.setUint32(24,k);d.setBigUint64(28,p.den);
  p.terms.forEach(([i,v],j)=>{d.setUint32(HEADER+12*j,i);d.setBigUint64(HEADER+12*j+4,v)});
  return a;
 }
 function verify(V,q,a,M){
  M.tick("verify",9);
  const fail=()=>({valid:false,permit:false});
  if(!(a instanceof Uint8Array)||a.byteLength<HEADER)return fail();
  const d=new DataView(a.buffer,a.byteOffset,a.byteLength),n=V.G.n,k=d.getUint32(24),den=d.getBigUint64(28);
  if(d.getUint32(0)!==MAGIC||d.getUint32(4)!==V.G.id||d.getUint32(8)!==V.epoch||d.getUint32(12)!==q.id||
    d.getInt32(16)!==q.cap||d.getUint32(20)!==n||!den||k>V.G.rows.length||a.byteLength!==HEADER+12*k)return fail();
  M.tick("verify",n);const sum=Array(n).fill(0n);let val=0n,last=-1;
  for(let j=0;j<k;j++){
   M.tick("verify",5);const i=d.getUint32(HEADER+12*j),p=d.getBigUint64(HEADER+12*j+4);
   if(i<=last||i>=V.G.rows.length||!p)return fail();last=i;
   const row=V.G.rows[i];M.tick("verify",2+2*row.terms.length);
   val+=p*BigInt(V.b[i]);for(const [t,v] of row.terms)sum[t]+=p*BigInt(v);
  }
  M.tick("verify",2*n+2);for(let j=0;j<n;j++)if(sum[j]<den*BigInt(q.c[j]))return fail();
  return {valid:true,permit:val<=den*BigInt(q.cap),num:val,den,support:k};
 }
 function primalCheck(V,q,p,M){
  const n=V.G.n;M.tick("verify",n+p.terms.length);const x=Array(n).fill(0n);let last=-1;
  if(p.den<=0n)return {valid:false};
  for(const [j,v] of p.terms){if(j<=last||j>=n||v<=0n)return {valid:false};last=j;x[j]=v}
  for(const row of V.G.rows){
   M.tick("verify",2*row.terms.length+2);let s=0n;
   for(const [j,a] of row.terms)s+=BigInt(a)*x[j];
   if(s>p.den*BigInt(V.b[row.id]))return {valid:false};
  }
  M.tick("verify",2*n+2);let num=0n;for(let j=0;j<n;j++)num+=BigInt(q.c[j])*x[j];
  return {valid:true,num,den:p.den,violates:num>p.den*BigInt(q.cap)};
 }
 const equal=(a,b)=>a.num*b.den===b.num*a.den;
 function fullOracle(V,q){
  const M=meter(),s=simplex(V,q,range(V.G.rows.length),M),p=extract(V,q,s,"dual",M);
  const discovery=M.total,cert=encode(V,q,p,M),before=M.total,d=verify(V,q,cert,M),verifyWork=M.total-before;
  const x=extract(V,q,s,"primal",M),a=primalCheck(V,q,x,M);
  if(!d.valid||!a.valid||!equal(d,a))throw new Invalid("oracle exact primal-dual gap");
  return {p,x,d,a,s,discovery,verifyWork,certBytes:cert.byteLength,work:M.counts};
 }
 function boxProof(V,q,M){M.tick("setup",V.G.n);return {den:1n,terms:q.c.map((v,i)=>[i,BigInt(Math.max(0,v))]).filter(([,v])=>v>0n)}}
 const F=7;
 function feat(V,q,row,M){
  M.tick("rank",6+12*row.terms.length);let hit=0,peak=0,neg=0,pos=0,overlap=0;
  for(const [j,a] of row.terms){
   const c=q.c[j];peak+=a*(c>0?V.b[j]:0);if(a<0)neg+=-a;else pos+=a;
   if(a>0&&c>0){hit++;overlap+=a*c}
  }
  const b=V.b[row.id],v=Math.max(0,peak-b);
  return [1,Math.min(3,v/(b+1))/3,overlap/60,hit/5,pos/(b+pos+1),neg/12,row.terms.length/5];
 }
 const dot=(p,x)=>p.reduce((s,v,i)=>s+v*x[i],0);
 function trainModel(){
  const examples=[],R=rng(0xcde07101);let skipped=0,queries=0;
  for(const spec of TRAIN){
   const {G,versions:[V]}=world(spec);
   for(let k=0;k<20;k++){
    const q=query(G,k,R);queries++;
    let o;try{o=fullOracle(V,q)}catch(e){if(e instanceof Invalid){skipped++;continue}throw e}
    const active=new Set(o.p.terms.map(([i])=>i));
    const M=meter();for(const row of G.rows.slice(G.n))examples.push({x:feat(V,q,row,M),y:active.has(row.id)?1:0});
   }
  }
  const pos=examples.reduce((s,e)=>s+e.y,0),w=Math.min(24,(examples.length-pos)/Math.max(1,pos)),p=Array(F).fill(0),losses=[];
  for(let epoch=0;epoch<18;epoch++){
   const order=range(examples.length);for(let i=order.length-1;i>0;i--){const j=R.int(i+1);[order[i],order[j]]=[order[j],order[i]]}
   let loss=0;
   for(const k of order){
    const {x,y}=examples[k],z=Math.max(-30,Math.min(30,dot(p,x))),a=1/(1+Math.exp(-z)),wt=y?w:1;
    loss-=wt*(y?Math.log(a):Math.log(1-a));for(let j=0;j<F;j++)p[j]-=.025*wt*(a-y)*x[j];
   }losses.push(rnd(loss/examples.length));
  }
  return {p,losses,queries,skipped,examples:examples.length,positives:pos,positiveWeight:w,allocatedBytes:F*8};
 }
 const model=trainModel();
 function ranked(V,q,learned,M){
  const scored=[];for(const row of V.G.rows.slice(V.G.n)){
   const x=feat(V,q,row,M);M.tick("rank",learned?2*F:3);
   // Fixed heuristic: box-optimizer violation plus positive objective overlap.
   scored.push([row.id,learned?dot(model.p,x):x[1]+x[2]]);
  }
  scored.sort((a,b)=>{M.tick("rank");return b[1]-a[1]||a[0]-b[0]});
  return scored.map(x=>x[0]);
 }
 function violations(V,x,selected,M){
  const out=[];
  for(const row of V.G.rows)if(!selected.has(row.id)){
   M.tick("scan",2*row.terms.length+2);let s=0;for(const [j,a] of row.terms)s+=a*x[j];
   if(s>V.b[row.id]+1e-7)out.push([row.id,(s-V.b[row.id])/(1+V.b[row.id])]);
  }
  out.sort((a,b)=>{M.tick("scan");return b[1]-a[1]||a[0]-b[0]});return out.map(x=>x[0]);
 }
 const ARMS=["full","constraint-gen","heuristic-rank","learned-rank","cached-cg","cached-learned"];
 function solve(V,q,arm,cap,old){
  const M=meter(cap);let solves=0,pivots=0,cacheTried=0,cacheHit=0,best=null;
  const done=(status,p=null,cert=null)=>({status,p,cert,work:M.counts,total:M.total,solves,pivots,cacheTried,cacheHit,reason:null});
  function accept(p){
   const cert=encode(V,q,p,M),d=verify(V,q,cert,M);
   if(!d.valid)throw new Invalid("exact dual invalid");
   if(!best||d.num*best.den<best.num*d.den)best={num:d.num,den:d.den};
   return d.permit?cert:null;
  }
  try{
   if(arm.startsWith("cached")&&old){
    cacheTried++;M.tick("cache",old.terms.length+1);
    // Feasibility of a dual survives rhs-only revision; cap validity still requires current b.
    const cert=accept(old);if(cert){cacheHit++;return done("YES",old,cert)}
   }
   const bp=boxProof(V,q,M),bc=accept(bp);if(bc)return done("YES",bp,bc);
   const selected=new Set(range(V.G.n)),cg=arm==="constraint-gen"||arm==="cached-cg";
   let order=null,ptr=0;
   if(arm==="full")for(const r of V.G.rows)selected.add(r.id);
   else if(!cg){order=ranked(V,q,arm.includes("learned"),M);for(;ptr<Math.min(CHUNK,order.length);ptr++)selected.add(order[ptr])}
   for(;;){
    M.tick("setup",selected.size);const subset=[...selected].sort((a,b)=>{M.tick("setup");return a-b});
    const s=simplex(V,q,subset,M);solves++;pivots+=s.pivots;
    const p=extract(V,q,s,"dual",M),cert=accept(p);if(cert)return done("YES",p,cert);
    const viol=violations(V,s.x,selected,M);
    if(!viol.length){
     const x=extract(V,q,s,"primal",M),v=primalCheck(V,q,x,M);
     if(v.valid&&v.violates)return done("NO");
     if(v.valid)throw new Invalid("nonmatching exact primal/dual near cap");
     if(selected.size===V.G.rows.length)throw new Invalid("full primal infeasible");
    }
    if(selected.size===V.G.rows.length)return {...done("UNKNOWN"),reason:"full basis failed"};
    let added=0;
    if(cg){for(const i of viol.slice(0,CHUNK)){selected.add(i);added++}}
    else if(arm!=="full"){
     while(ptr<order.length&&added<CHUNK){let i=order[ptr++];if(!selected.has(i)){selected.add(i);added++}}
    }
    if(!added)return {...done("UNKNOWN"),reason:"no additional rows"};
   }
  }catch(e){
   if(e instanceof Stop||e instanceof Invalid)return {...done("UNKNOWN"),reason:e instanceof Stop?"cap":e.message};
   throw e;
  }
 }
 function fresh(){return {cases:0,safe:0,unsafe:0,yes:0,no:0,unknown:0,missedSafe:0,unsafePermits:0,
   falseNO:0,work:0,categories:Object.fromEntries(CATS.map(k=>[k,0])),solves:0,pivots:0,cacheTried:0,cacheHit:0,
   certBytes:0,certSizes:[],support:[],reasons:{}}}
 function add(m,r,safe){
  m.cases++;if(safe)m.safe++;else m.unsafe++;
  if(r.status==="YES"){
   m.yes++;if(!safe)m.unsafePermits++;m.certBytes+=r.cert.length;m.certSizes.push(r.cert.length);m.support.push(r.p.terms.length);
  }else{if(safe)m.missedSafe++;if(r.status==="NO"){m.no++;if(safe)m.falseNO++}else{m.unknown++;m.reasons[r.reason]=(m.reasons[r.reason]||0)+1}}
  m.work+=r.total;m.solves+=r.solves;m.pivots+=r.pivots;m.cacheTried+=r.cacheTried;m.cacheHit+=r.cacheHit;
  for(const k of CATS)m.categories[k]+=r.work[k];
 }
 const neg={wrongMagic:0,wrongWorld:0,staleVersion:0,wrongQuery:0,wrongCap:0,wrongDim:0,zeroDen:0,badCount:0,
  truncated:0,trailing:0,invalidRow:0,zeroMultiplier:0,duplicateRow:0,unsafeCap:0,oldEnvelope:0};
 function mut(a,off,v,kind="u32"){
  const b=a.slice(),d=new DataView(b.buffer);
  if(kind==="u64")d.setBigUint64(off,v);else if(kind==="i32")d.setInt32(off,v);else d.setUint32(off,v);return b;
 }
 function controls(V,q,p,cert,o){
  const k=p.terms.length,M=meter();
  const bad=[["wrongMagic",mut(cert,0,0)],["wrongWorld",mut(cert,4,V.G.id+1)],["staleVersion",mut(cert,8,V.epoch+1)],
    ["wrongQuery",mut(cert,12,q.id+1)],["wrongCap",mut(cert,16,q.cap+1,"i32")],["wrongDim",mut(cert,20,V.G.n+1)],
    ["zeroDen",mut(cert,28,0n,"u64")],["badCount",mut(cert,24,V.G.rows.length+1)],
    ["truncated",cert.slice(0,-1)],["trailing",new Uint8Array([...cert,0])]];
  if(k){bad.push(["invalidRow",mut(cert,HEADER,V.G.rows.length)],["zeroMultiplier",mut(cert,HEADER+4,0n,"u64")])}
  if(k>1)bad.push(["duplicateRow",mut(cert,HEADER+12,p.terms[0][0])]);
  for(const [name,b] of bad){assert(!verify(V,q,b,M).permit,"mutant admitted "+name);neg[name]++}
  // Greatest integer strictly below exact optimum, including negative optimum case.
  const ceil=o.num>=0n?(o.num+o.den-1n)/o.den:o.num/o.den;
  const u={...q,cap:Number(ceil-1n)};
  assert(!verify(V,u,encode(V,u,p,M),M).permit,"certificate admitted unsafe tightened cap");neg.unsafeCap++;
 }
 // Independent hand-derived rational fixtures, including signed cancellation and
 // BigInt accumulation beyond 64 bits. These do not depend on random-world labels.
 function fixtures(){
  const checks=[];
  function fixture(id,raw,b,c,cap,opt,dual){
   const n=c.length,G={id,n,kind:0,rows:raw.map((a,id)=>({id,a,terms:a.map((v,j)=>[j,v]).filter(([,v])=>v!==0),b:b[id]}))};
   const V={G,epoch:0,b,changed:0},q={id:0,c,cap},M=meter();
   const oracle=fullOracle(V,q);assert(oracle.d.num*opt[1]===opt[0]*oracle.d.den,"hand oracle mismatch");
   const proof=encode(V,q,dual,M),d=verify(V,q,proof,M);
   assert(d.permit&&d.num*opt[1]===opt[0]*d.den,"hand dual mismatch");
   const reduced={...dual,terms:dual.terms.slice(0,-1)};
   assert(!verify(V,q,encode(V,q,reduced,M),M).valid,"incomplete covering proof accepted");
   const empty={den:1n,terms:[]};
   assert(!verify(V,q,encode(V,q,empty,M),M).valid,"empty nontrivial proof accepted");
   const Q={...q,cap:Number((opt[0]+opt[1]-1n)/opt[1]-1n)};
   assert(!verify(V,Q,encode(V,Q,dual,M),M).permit,"unsafe bound in hand fixture");
   const larger={...q,c:c.map(v=>v>0?v+10:v)};
   assert(!verify(V,larger,proof,M).valid,"different stronger objective accepted");
   assert(solve(V,q,"full",10,null).status==="UNKNOWN","tiny-budget refusal failed");
   checks.push({id,exactOptimum:opt.map(String),support:dual.terms.length,
    exactAgreement:true,incompleteCoverageRejected:true,emptyRejected:true,unsafeCapRejected:true,
    strongerObjectiveRejected:true,budgetExhaustionUnknown:true});
   return {V,q,dual};
  }
  const a=fixture(101,[[1,0],[0,1],[2,1],[1,2]],[10,10,5,5],[1,1],4,[10n,3n],
   {den:3n,terms:[[2,1n],[3,1n]]});
  fixture(102,[[1,0],[0,1],[2,-1],[0,1]],[10,10,2,3],[1,0],3,[5n,2n],
   {den:2n,terms:[[2,1n],[3,1n]]});
  fixture(103,[[1,0],[0,1],[1,-1],[0,1]],[10,10,1,5],[1,-1],1,[1n,1n],
   {den:1n,terms:[[2,1n]]});
  const scale=MAX64/3n,large={den:3n*scale,terms:[[2,scale],[3,scale]]},M=meter();
  const wide=verify(a.V,a.q,encode(a.V,a.q,large,M),M);
  assert(wide.permit&&wide.num>MAX64&&wide.num*3n===10n*wide.den,"BigInt wide accumulation failure");
  let negativeRejected=false;try{encode(a.V,a.q,{den:1n,terms:[[2,-1n]]},M)}catch(e){if(e instanceof Invalid)negativeRejected=true;else throw e}
  assert(negativeRejected,"negative multiplier encoded");
  const zero={...a.q,c:[0,0],cap:0};
  assert(verify(a.V,zero,encode(a.V,zero,{den:1n,terms:[]},M),M).permit,"zero objective proof");
  return {checks,wideAccumulatorNumerator:wide.num.toString(),wideDenominator:wide.den.toString(),
   wideArithmeticPassed:true,negativeMultiplierRejected:true,zeroObjectiveAccepted:true};
 }
 const fixtureResults=fixtures();
 const refs={attempts:0,qualified:0,unknown:0,safe:0,unsafe:0,fracOptima:0,fracDual:0,maxDen:"0",
  qualifiedSignedRows:0,safeDiscoveryWork:0,safeVerifierWork:0,safeCertBytes:0,safeSupport:[],certSizes:[],
  revisionChanges:0,decisionChanges:0,safeToUnsafe:0,unsafeToSafe:0,oracleReasons:{}};
 const keys=BUDGETS.flatMap(b=>ARMS.map(a=>b+":"+a)),aggregate=Object.fromEntries(keys.map(k=>[k,fresh()]));
 const perWorld=[],samples=[];
 for(const spec of TEST){
  const {G,versions}=world(spec),R=rng(spec[3]^0xcde07102),qs=[],prev=new Map(),oldProof=new Map();
  const wm=Object.fromEntries(keys.map(k=>[k,fresh()])),caches=Object.fromEntries(keys.map(k=>[k,new Map()]));
  // Fix near-threshold integer caps from epoch-zero exact certificates, not model predictions.
  for(let k=0;k<20;k++){
   const q=query(G,k,R);let o=null;
   try{o=fullOracle(versions[0],q)}catch(e){if(!(e instanceof Invalid))throw e;refs.oracleReasons[e.message]=(refs.oracleReasons[e.message]||0)+1}
   if(o){const ceil=o.d.num>=0n?(o.d.num+o.d.den-1n)/o.d.den:o.d.num/o.d.den;q.cap=Number(ceil)+[-3,-1,0,1,4,9][k%6]}
   qs.push({q,o});
  }
  for(const V of versions){
   refs.revisionChanges+=V.changed;
   for(const item of qs){
    const q=item.q;refs.attempts++;
    if(!item.o){refs.unknown++;continue}
    let o;
    try{o=V.epoch===0?item.o:fullOracle(V,q)}catch(e){if(!(e instanceof Invalid))throw e;refs.unknown++;refs.oracleReasons[e.message]=(refs.oracleReasons[e.message]||0)+1;continue}
    const safe=o.d.num<=o.d.den*BigInt(q.cap),M=meter(),cert=encode(V,q,o.p,M),dv=verify(V,q,cert,M);
    assert(dv.valid&&dv.permit===safe&&equal(dv,o.a),"oracle certification disagreement");
    refs.qualified++;if(safe)refs.safe++;else refs.unsafe++;
    if(o.d.num%o.d.den!==0n)refs.fracOptima++;
    if(o.p.den>1n)refs.fracDual++;
    if(o.p.den>BigInt(refs.maxDen))refs.maxDen=o.p.den.toString();
    if(o.p.terms.some(([i])=>G.rows[i].terms.some(([,a])=>a<0)))refs.qualifiedSignedRows++;
    if(prev.has(q.id)&&prev.get(q.id)!==safe){refs.decisionChanges++;if(safe)refs.unsafeToSafe++;else refs.safeToUnsafe++}
    prev.set(q.id,safe);
    if(oldProof.has(q.id)){
     assert(!verify(V,q,oldProof.get(q.id),meter()).permit,"old version envelope admitted");neg.oldEnvelope++;
    }
    if(safe){
     refs.safeDiscoveryWork+=o.discovery;refs.safeVerifierWork+=o.verifyWork;refs.safeCertBytes+=cert.byteLength;
     refs.safeSupport.push(o.p.terms.length);refs.certSizes.push(cert.byteLength);
     controls(V,q,o.p,cert,o.d);oldProof.set(q.id,cert);
     if(samples.length<12)samples.push({world:G.id,epoch:V.epoch,query:q,upper:[o.d.num.toString(),o.d.den.toString()],
      primal:{den:o.x.den.toString(),terms:o.x.terms.map(([i,v])=>[i,v.toString()])},
      dual:{den:o.p.den.toString(),terms:o.p.terms.map(([i,v])=>[i,v.toString()])},
      envelope:Array.from(cert).map(x=>x.toString(16).padStart(2,"0")).join("")});
    }else oldProof.delete(q.id);
    for(const budget of BUDGETS)for(const arm of ARMS){
     const key=budget+":"+arm,cache=caches[key],res=solve(V,q,arm,budget,cache.get(q.id));
     assert(res.total<=budget&&(res.status!=="YES"||safe),"unsafe or overbudget permit");
     assert(res.status!=="NO"||!safe,"false certified NO");
     if(res.status==="YES")cache.set(q.id,res.p);else cache.delete(q.id);
     add(aggregate[key],res,safe);add(wm[key],res,safe);
    }
   }
  }
  perWorld.push({spec,n:G.n,m:G.rows.length,nnz:G.rows.reduce((s,r)=>s+r.terms.length,0),metrics:wm});
 }
 function quantile(a,p){const s=a.slice().sort((x,y)=>x-y);return s.length?s[Math.ceil(p*s.length)-1]:null}
 function compact(m){const {certSizes,support,...a}=m;return {...a,medianBytes:quantile(certSizes,.5),p90Bytes:quantile(certSizes,.9),medianSupport:quantile(support,.5),p90Support:quantile(support,.9)}}
 const arms=Object.fromEntries(keys.map(k=>[k,compact(aggregate[k])]));
 for(const w of perWorld)w.metrics=Object.fromEntries(keys.map(k=>[k,compact(w.metrics[k])]));
 assert(Object.values(arms).every(a=>a.unsafePermits===0&&a.falseNO===0),"unsafe outcome");
 const {safeSupport,certSizes,...reference}=refs;
 return {status:refs.unknown?"PARTIAL_ORACLE":"PASS",trainSpecs:TRAIN,testSpecs:TEST,budgets:BUDGETS,chunk:CHUNK,
  model,reference:{...reference,medianSupport:quantile(safeSupport,.5),p90Support:quantile(safeSupport,.9),medianBytes:quantile(certSizes,.5),p90Bytes:quantile(certSizes,.9)},
  arms,perWorld,fixtures:fixtureResults,negativeControls:neg,samples};
}
console.log(JSON.stringify(run(),null,2));
