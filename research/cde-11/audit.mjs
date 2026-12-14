// CDE-11: frozen two-stage proof-search portfolios under a shared budget.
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
 const MAGIC=0x4344453b,HEADER=36,MAX64=(1n<<64n)-1n;
 // Frozen before executing CDE-10. No CDE-07/09 test seed is reused.
 // Fresh seed family fixed before running the campaign.
 const TEST=[[41,14,0,0xb101,"rhs"],[42,24,0,0xb102,"rhs"],
  [43,16,1,0xb103,"rhs"],[44,28,1,0xb104,"rhs"],
  [45,16,2,0xb105,"rhs"],[46,28,2,0xb106,"rhs"],
  [47,20,3,0xb107,"rhs"],[48,32,3,0xb108,"rhs"],
  [51,16,0,0xb201,"structural"],[52,24,1,0xb202,"structural"],
  [53,28,2,0xb203,"structural"],[54,32,3,0xb204,"structural"]];
 const BUDGETS=[32000,96000],FIRST=32000,CHUNK=6,EPS=1e-9;
 function world(spec){
  const [id,n,kind,seed]=spec;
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
  const G={id,n,kind,seed,rows},structural=spec[4]==="structural";
  const versions=[],b=rows.map(r=>r.b);let current=G,mg=0;
  for(let epoch=0;epoch<(structural?5:3);epoch++){
   let changed=0;if(epoch)for(let i=0;i<b.length;i++)if(R.int(9)===0){
    let v=Math.max(1,b[i]+R.int(7)-3);if(v!==b[i])changed++;b[i]=v;
   }
   let matrixChanges=0;
   if(structural&&(epoch===2||epoch===4)){
    const nr=current.rows.map(r=>({id:r.id,terms:r.terms.map(t=>t.slice()),a:r.a.slice(),b:r.b}));
    // Keep the nonnegative-variable domain and all mandatory singleton bounds.
    // Modify signed non-box coefficients without making the origin infeasible.
    for(let i=n;i<nr.length;i++)if(R.int(11)===0||i===n){
     const row=nr[i],j=R.int(row.terms.length),old=row.terms[j][1];
     let v=old+(old>0?1:-1);if(R.int(3)===0)v=-old;
     row.terms[j][1]=v;row.a[row.terms[j][0]]=v;matrixChanges++;
    }
    current={id,n,kind,seed,rows:nr};mg++;
   }
   versions.push({G:current,epoch,b:b.slice(),changed,matrixChanges,mg});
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
 // Dictionary convention: basic value = RHS - sum D_ij * nonbasic_j.
 // Slack identifiers use n+global row ID. New rows enter with their slack basic.
 function cloneBasis(S,M){
  const m=S.B.length,n=S.N.length;M.tick("cache",(m+1)*(n+1)+m*3+n);
  return {D:S.D.map(a=>Float64Array.from(a)),B:S.B.slice(),N:S.N.slice(),
   rows:S.rows.slice(),rhs:S.rhs.slice(),epoch:S.epoch};
 }
 function warmSimplex(V,q,subset,M,S){
  const {G,b}=V,n=G.n;let primalPivots=0,dualPivots=0,added=0,revisionUpdates=0;
  if(!S){
   const m=subset.length;M.tick("setup",(m+1)*(n+1)+3*m+n);
   const D=subset.map(i=>Float64Array.from([...G.rows[i].a,b[i]]));
   D.push(Float64Array.from([...q.c.map(x=>-x),0]));
   S={D,B:subset.map(i=>n+i),N:range(n),rows:subset.slice(),rhs:subset.map(i=>b[i]),epoch:V.epoch};
  }else{
   const m=S.B.length,D=S.D;
   if(S.epoch!==V.epoch){
    // Changing the definition of a slack by delta moves the corresponding
    // basic RHS directly, or substitutes its shifted nonbasic coordinate.
    for(let k=0;k<S.rows.length;k++){
     M.tick("cache",1);const i=S.rows[k],delta=b[i]-S.rhs[k];if(!delta)continue;
     revisionUpdates++;const id=n+i;M.tick("setup",m+n);
     const bi=S.B.indexOf(id),nj=S.N.indexOf(id);
     if(bi>=0){M.tick("setup");D[bi][n]+=delta}
     else if(nj>=0){M.tick("setup",2*(m+1));for(let z=0;z<=m;z++)D[z][n]+=D[z][nj]*delta}
     else throw new Invalid("missing slack in revision");
     S.rhs[k]=b[i];
    }S.epoch=V.epoch;
   }
   const old=new Set(S.rows);M.tick("setup",S.rows.length+subset.length);
   for(const i of subset)if(!old.has(i)){
    const row=G.rows[i],m=S.B.length,D=S.D;M.tick("setup",n+1+m);
    const dr=new Float64Array(n+1);dr[n]=b[i];
    for(let j=0;j<n;j++)if(S.N[j]<n)dr[j]=row.a[S.N[j]];
    for(let k=0;k<m;k++)if(S.B[k]<n){
     const a=row.a[S.B[k]];if(!a)continue;
     M.tick("setup",2*(n+1));for(let j=0;j<=n;j++)dr[j]-=a*D[k][j];
    }
    // Substitution for basic primal variables subtracts a*D from the
    // coefficient row and a*RHS from its right-hand side.
    D.splice(m,0,dr);S.B.push(n+i);S.rows.push(i);S.rhs.push(b[i]);old.add(i);added++;
   }
  }
  const {D,B,N}=S,m=B.length;
  function pivot(r,s){
   const p=D[r][s];if(!Number.isFinite(p)||Math.abs(p)<EPS)throw new Invalid("warm bad pivot");
   for(let i=0;i<=m;i++)if(i!==r){
    M.tick("pivot");const z=D[i][s]/p;
    if(z!==0){M.tick("pivot",2*n+1);for(let j=0;j<=n;j++)if(j!==s)D[i][j]-=D[r][j]*z;D[i][s]=-z}
   }
   M.tick("pivot",n+1);for(let j=0;j<=n;j++)if(j!==s)D[r][j]/=p;D[r][s]=1/p;
   [B[r],N[s]]=[N[s],B[r]];
  }
  // Repair a dual-feasible dictionary with negative basic RHS values.
  // Minimum reduced-cost ratio preserves dual feasibility. Exact witnesses
  // still determine all decisions; numerical failure is UNKNOWN.
  for(;;){
   let r=-1;M.tick("scan",m);
   for(let i=0;i<m;i++)if(D[i][n]<-EPS&&(r<0||B[i]<B[r]))r=i;
   if(r<0)break;
   let s=-1,ratio=Infinity;M.tick("scan",3*n);
   for(let j=0;j<n;j++){
    if(D[m][j]<-EPS)throw new Invalid("warm dictionary not dual feasible");
    if(D[r][j]<-EPS){
     const x=Math.max(0,D[m][j])/(-D[r][j]);
     if(x<ratio-EPS||Math.abs(x-ratio)<=EPS&&(s<0||N[j]<N[s])){s=j;ratio=x}
    }
   }
   if(s<0||++dualPivots>512)throw new Invalid("dual repair failed");pivot(r,s);
  }
  // Initial solve from zero (or residual numerical primal improvement).
  for(;;){
   let s=-1;M.tick("scan",n);
   for(let j=0;j<n;j++)if(D[m][j]<-EPS&&(s<0||D[m][j]<D[m][s]-EPS||
     Math.abs(D[m][j]-D[m][s])<=EPS&&N[j]<N[s]))s=j;
   if(s<0)break;
   let r=-1,ratio=Infinity;M.tick("scan",3*m);
   for(let i=0;i<m;i++)if(D[i][s]>EPS){
    const x=D[i][n]/D[i][s];if(x<ratio-EPS||Math.abs(x-ratio)<=EPS&&(r<0||B[i]<B[r])){r=i;ratio=x}
   }
   if(r<0||++primalPivots>512)throw new Invalid("warm primal failed");pivot(r,s);
  }
  M.tick("setup",m+n);
  const x=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)x[B[i]]=D[i][n];
  const cols=B.filter(i=>i<n).sort((a,b)=>a-b),active=N.filter(i=>i>=n).map(i=>i-n).sort((a,b)=>a-b);
  if(cols.length!==active.length||!x.every(Number.isFinite))throw new Invalid("warm basis dimensions");
  return {cols,active,x,pivots:primalPivots+dualPivots,primalPivots,dualPivots,added,revisionUpdates,state:S};
 }
 function basisBytes(S){if(!S)return 0;const m=S.B.length,n=S.N.length;
  return 8*(m+1)*(n+1)+4*(2*m+n)+8*m+4;
 }
 // Cache only the basis IDs, not the floating tableau. For active-only
 // mode retain the mandatory box rows plus rows whose slacks are nonbasic.
 const BH=16;
 function packBasis(V,q,S,mode){
  const n=V.G.n,cols=S.B.filter(i=>i<n).sort((a,b)=>a-b),
   active=S.N.filter(i=>i>=n).map(i=>i-n).sort((a,b)=>a-b);
  if(cols.length!==active.length)throw new Invalid("descriptor dimensions");
  const optional=mode==="active"?[]:S.rows.filter(i=>i>=n).sort((a,b)=>a-b);
  const k=cols.length,l=optional.length;
  const a=new Uint8Array(BH+2*(2*k+l)),v=new DataView(a.buffer);
  v.setUint32(0,V.G.id);v.setUint32(4,q.id);v.setUint16(8,n);v.setUint16(10,k);
  v.setUint16(12,l);v.setUint16(14,mode==="active"?1:0);
  [...cols,...active,...optional].forEach((x,i)=>{if(x<0||x>65535)throw new Invalid("descriptor index");v.setUint16(BH+2*i,x)});
  return a;
 }
 function unpackBasis(V,q,bytes,mode,M){
  if(!(bytes instanceof Uint8Array)||bytes.length<BH)throw new Invalid("descriptor envelope");
  const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),n=V.G.n,k=v.getUint16(10),l=v.getUint16(12),m=V.G.rows.length;
  M.tick("cache",8+2*k+l);
  if(v.getUint32(0)!==V.G.id||v.getUint32(4)!==q.id||v.getUint16(8)!==n||
    v.getUint16(14)!==(mode==="active"?1:0)||k>n||l>m-n||
    (mode==="active"&&l!==0)||bytes.length!==BH+2*(2*k+l))throw new Invalid("descriptor binding");
  const all=range(2*k+l).map(i=>v.getUint16(BH+2*i));
  const cols=all.slice(0,k),active=all.slice(k,2*k),optional=all.slice(2*k);
  const sorted=(a,lo,hi)=>a.every((x,i)=>x>=lo&&x<hi&&(i===0||a[i-1]<x));
  if(!sorted(cols,0,n)||!sorted(active,0,m)||!sorted(optional,n,m))throw new Invalid("descriptor indices");
  const rows=[...new Set([...range(n),...(mode==="active"?active:optional)])].sort((a,b)=>a-b);
  if(active.some(i=>!rows.includes(i)))throw new Invalid("descriptor missing active row");
  return {cols,active,rows};
 }
 function rebuildBasis(V,q,bytes,mode,M){
  const {cols,active,rows}=unpackBasis(V,q,bytes,mode,M),{G,b}=V,n=G.n,k=cols.length,m=rows.length;
  const C=new Set(cols),R=new Set(active),N=[...range(n).filter(j=>!C.has(j)),...active.map(i=>n+i)];
  const B=[...cols,...rows.filter(i=>!R.has(i)).map(i=>n+i)];
  if(N.length!==n||B.length!==m)throw new Invalid("descriptor size");
  M.tick("setup",(k+1)*(k+n+1)+2*m+n);
  // Solve H [D_B | rhs_B] = [A_R,N | I_R | b_R] with partial pivoting.
  // Primal basic coordinates are rhs_B - D_B * nonbasic.
  const A=active.map((i,j)=>Float64Array.from([...cols.map(c=>G.rows[i].a[c]),
    ...N.map(v=>v<n?G.rows[i].a[v]:(v-n===i?1:0)),b[i]]));
  for(let c=0;c<k;c++){
   let p=c;M.tick("pivot",k-c);
   for(let i=c+1;i<k;i++)if(Math.abs(A[i][c])>Math.abs(A[p][c]))p=i;
   if(!Number.isFinite(A[p][c])||Math.abs(A[p][c])<EPS)throw new Invalid("singular reconstructed basis");
   if(p!==c)[A[c],A[p]]=[A[p],A[c]];
   const scale=A[c][c];M.tick("pivot",k+n+1-c);
   for(let j=c;j<=k+n;j++)A[c][j]/=scale;
   for(let i=0;i<k;i++)if(i!==c){
    const f=A[i][c];M.tick("pivot");
    if(f!==0){M.tick("pivot",2*(k+n+1-c));for(let j=c;j<=k+n;j++)A[i][j]-=f*A[c][j]}
   }
  }
  M.tick("setup",k*(n+1));const D=A.map(a=>Float64Array.from(a.slice(k)));
  // Every remaining basic slack and the objective are substitutions
  // of these basic primal coordinates into their original definitions.
  for(const i of rows)if(!R.has(i)){
   const row=G.rows[i],d=new Float64Array(n+1);M.tick("setup",n+1+k);
   for(let j=0;j<n;j++)if(N[j]<n)d[j]=row.a[N[j]];d[n]=b[i];
   for(let c=0;c<k;c++){const a=row.a[cols[c]];if(a){M.tick("setup",2*(n+1));for(let j=0;j<=n;j++)d[j]-=a*D[c][j]}}
   D.push(d);
  }
  const obj=new Float64Array(n+1);M.tick("setup",n+1+k);
  for(let j=0;j<n;j++)if(N[j]<n)obj[j]=-q.c[N[j]];
  for(let c=0;c<k;c++){const a=q.c[cols[c]];if(a){M.tick("setup",2*(n+1));for(let j=0;j<=n;j++)obj[j]+=a*D[c][j]}}
  D.push(obj);
  if(D.length!==m+1||D.some(a=>!a.every(Number.isFinite)))throw new Invalid("nonfinite reconstruction");
  return {D,B,N,rows,rhs:rows.map(i=>b[i]),epoch:V.epoch};
 }
 function retainedBasisBytes(b){return b instanceof Uint8Array?b.length:basisBytes(b)}
 // Raw payload accounting, including four-byte logical query IDs. JS
 // object/Map/allocator overhead and transient working dictionaries are excluded.
 function witnessBytes(w){
  const p=w?.dual||w?.primal;if(!p)return 0;
  if(p.den<=0n||p.den>MAX64||p.terms.some(([,v])=>v<=0n||v>MAX64))return Infinity;
  return 24+12*p.terms.length; // includes two uint32 structural generations
 }
 function lru(cap,size){
  const data=new Map();let used=0;
  return {get(id){if(!data.has(id))return null;const v=data.get(id);data.delete(id);data.set(id,v);return v},
   put(id,value){
    let evicted=0,skipped=0;
    if(data.has(id)){used-=size(data.get(id));data.delete(id)}
    if(value){const n=size(value);if(n>cap||!Number.isFinite(n)){skipped++;return {evicted,skipped}}
     while(used+n>cap){const k=data.keys().next().value;used-=size(data.get(k));data.delete(k);evicted++}
     data.set(id,value);used+=n;
    }
    return {evicted,skipped};
   },bytes:()=>used};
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
 function violations(V,x,selected,M){
  const out=[];
  for(const row of V.G.rows)if(!selected.has(row.id)){
   M.tick("scan",2*row.terms.length+2);let s=0;for(const [j,a] of row.terms)s+=a*x[j];
   if(s>V.b[row.id]+1e-7)out.push([row.id,(s-V.b[row.id])/(1+V.b[row.id])]);
  }
  out.sort((a,b)=>{M.tick("scan");return b[1]-a[1]||a[0]-b[0]});return out.map(x=>x[0]);
 }
 const CONFIGS=[
  {name:"cold-cg",kind:"cold",memory:0,witness:0},
  {name:"witness-2k",kind:"cold",memory:2048,witness:2048},
  {name:"adaptive-active-3k",kind:"active",memory:3072,witness:2048,adaptive:true},
  {name:"adaptive-active-4k",kind:"active",memory:4096,witness:2048,adaptive:true},
  {name:"active-4k",kind:"active",memory:4096,witness:2048},
  {name:"dictionary-unlimited",kind:"dictionary",memory:null,witness:2048},
  {name:"portfolio-aw",kind:"active",memory:4096,witness:2048,stages:["adaptive-active-4k","active-4k"]},
  {name:"portfolio-ac",kind:"active",memory:4096,witness:2048,stages:["adaptive-active-4k","witness-2k"]},
  {name:"portfolio-aa",kind:"active",memory:4096,witness:2048,stages:["adaptive-active-4k","adaptive-active-4k"]},
  {name:"portfolio-wa",kind:"active",memory:4096,witness:2048,stages:["active-4k","adaptive-active-4k"]}
 ];
 const config=Object.fromEntries(CONFIGS.map(c=>[c.name,c]));
 const KEYS=[
  ...["witness-2k","adaptive-active-3k","adaptive-active-4k","active-4k"].map(n=>"32000:"+n),
  ...CONFIGS.map(c=>"96000:"+c.name)
 ];
 function solve(V,q,arm,cap,old){
  const M=meter(cap),cfg=config[arm];
  let solves=0,pivots=0,cacheTried=0,cacheHit=0,primalTried=0,primalHit=0,
   dualPivots=0,primalPivots=0,added=0,revisionUpdates=0,warmStarts=0,basisReuse=0,
   reconstructionAttempts=0,reconstructionOK=0,reconstructionFailures=0,packSkipped=0,dualCoverageMisses=0,primalFeasibilityMisses=0,S=null;
  const warm=cfg.kind!=="cold",packed=cfg.kind==="full"||cfg.kind==="active",saved=warm?old?.basis:null;
  const done=(status,p=null,cert=null,x=null,reason=null)=>{
   let basis=saved||null;
   if(warm&&S){
    if(!packed)basis=S;
    else{
     // Optional retention may be skipped without changing a certified decision.
     const k=S.N.filter(i=>i>=V.G.n).length,l=cfg.kind==="active"?0:S.rows.filter(i=>i>=V.G.n).length,
      cost=S.B.length+S.N.length+S.rows.length+8+2*k+l;
     if(M.total+cost<=M.cap){M.tick("cache",cost);basis=packBasis(V,q,S,cfg.kind)}
     else packSkipped++;
    }
   }
   return {status,p,cert,x,work:M.counts,total:M.total,solves,pivots,cacheTried,cacheHit,primalTried,primalHit,
    dualPivots,primalPivots,added,revisionUpdates,warmStarts,basisReuse,basis,
    reconstructionAttempts,reconstructionOK,reconstructionFailures,packSkipped,dualCoverageMisses,primalFeasibilityMisses,reason};
  };
  function accept(p){
   const cert=encode(V,q,p,M),d=verify(V,q,cert,M);
   if(!d.valid)throw new Invalid("exact dual invalid");
   return d.permit?cert:null;
  }
  try{
   if(cfg.witness&&old?.dual){
    cacheTried++;M.tick("cache",old.dual.terms.length+1);
    const cert=encode(V,q,old.dual,M),d=verify(V,q,cert,M);
    if(d.valid&&d.permit){cacheHit++;return done("YES",old.dual,cert)}
    if(!d.valid)dualCoverageMisses++;
   }
   if(cfg.witness&&old?.primal){
    primalTried++;M.tick("cache",old.primal.terms.length+1);
    const a=primalCheck(V,q,old.primal,M);if(a.valid&&a.violates){primalHit++;return done("NO",null,null,old.primal)}
    if(!a.valid)primalFeasibilityMisses++;
   }
   const bp=boxProof(V,q,M),bc=accept(bp);if(bc)return done("YES",bp,bc);
   if(saved){
    if(packed){
     reconstructionAttempts++;
     try{S=rebuildBasis(V,q,saved,cfg.kind,M);reconstructionOK++}
     catch(e){if(e instanceof Stop)throw e;if(!(e instanceof Invalid))throw e;reconstructionFailures++;S=null}
    }else S=cloneBasis(saved,M);
    if(S)basisReuse++;
   }
   const selected=new Set(range(V.G.n));
   if(S)for(const i of S.rows)selected.add(i);
   const useWarm=warm&&(!cfg.adaptive||!!S);
   for(;;){
    M.tick("setup",selected.size);const subset=[...selected].sort((a,b)=>{M.tick("setup");return a-b});
    let t;
    if(useWarm){if(S)warmStarts++;t=warmSimplex(V,q,subset,M,S);S=t.state;
     dualPivots+=t.dualPivots;primalPivots+=t.primalPivots;added+=t.added;revisionUpdates+=t.revisionUpdates}
    else{
     t=simplex(V,q,subset,M);primalPivots+=t.pivots;
     if(cfg.adaptive){
      // Only structural basis IDs are needed for retention after cold discovery.
      const n=V.G.n,act=new Set(t.active),cols=new Set(t.cols);
      M.tick("setup",2*(n+subset.length));
      S={B:[...t.cols,...subset.filter(i=>!act.has(i)).map(i=>n+i)],
       N:[...range(n).filter(i=>!cols.has(i)),...t.active.map(i=>n+i)],rows:subset};
     }
    }
    solves++;pivots+=t.pivots;
    const p=extract(V,q,t,"dual",M),cert=accept(p);if(cert)return done("YES",p,cert);
    const viol=violations(V,t.x,selected,M);
    if(!viol.length){
     const x=extract(V,q,t,"primal",M),v=primalCheck(V,q,x,M);
     if(v.valid&&v.violates)return done("NO",null,null,x);
     if(v.valid)throw new Invalid("nonmatching exact primal/dual near cap");
     if(selected.size===V.G.rows.length)throw new Invalid("full primal infeasible");
    }
    if(selected.size===V.G.rows.length)return done("UNKNOWN",null,null,null,"full basis failed");
    let n=0;for(const i of viol.slice(0,CHUNK)){selected.add(i);n++}
    if(!n)return done("UNKNOWN",null,null,null,"no additional rows");
   }
  }catch(e){
   // Preserve only the old immutable cache object after partial repair.
   if(e instanceof Stop||e instanceof Invalid){S=null;return done("UNKNOWN",null,null,null,e instanceof Stop?"cap":e.message)}
   throw e;
  }
 }
 // No stage changes the cache before the final outcome. Both stages
 // see the same prior immutable, structurally qualified record. Stage 2
 // receives only the unused portion of the original combined budget.
 const COUNTERS=['solves','pivots','cacheTried','cacheHit','primalTried','primalHit','dualPivots','primalPivots',
  'added','revisionUpdates','warmStarts','basisReuse','reconstructionAttempts','reconstructionOK',
  'reconstructionFailures','packSkipped','dualCoverageMisses','primalFeasibilityMisses'];
 function dispatch(V,q,arm,budget,old){
  const cfg=config[arm];
  if(!cfg.stages){
   const r=solve(V,q,arm,budget,old);
   return {...r,trace:[[arm,budget,r.total,r.status,r.reason]]};
  }
  const first=solve(V,q,cfg.stages[0],FIRST,old);
  const trace=[[cfg.stages[0],FIRST,first.total,first.status,first.reason]];
  if(first.status!=="UNKNOWN")return {...first,trace};
  const remaining=budget-first.total;
  assert(remaining>=0,"negative escalation budget");
  if(!remaining)return {...first,trace};
  const next=solve(V,q,cfg.stages[1],remaining,old);
  trace.push([cfg.stages[1],remaining,next.total,next.status,next.reason]);
  const r={...next,trace,total:first.total+next.total,
   work:Object.fromEntries(CATS.map(k=>[k,first.work[k]+next.work[k]]))};
  for(const k of COUNTERS)r[k]=first[k]+next[k];
  // Cold fallback has no new basis. Preserve only the original qualified
  // descriptor; do not promote a partially solved stage-1 dictionary.
  if(!r.basis)r.basis=old?.basis||null;
  assert(r.total<=budget,"combined portfolio budget exceeded");
  return r;
 }
 function fresh(){return {cases:0,safe:0,unsafe:0,yes:0,no:0,unknown:0,missedSafe:0,unsafePermits:0,
   falseNO:0,work:0,categories:Object.fromEntries(CATS.map(k=>[k,0])),solves:0,pivots:0,cacheTried:0,cacheHit:0,primalTried:0,primalHit:0,dualPivots:0,primalPivots:0,added:0,revisionUpdates:0,warmStarts:0,basisReuse:0,peakBasisPayloadBytes:0,peakCachePayloadBytes:0,peakWitnessBytes:0,peakBasisCacheBytes:0,reconstructionAttempts:0,reconstructionOK:0,reconstructionFailures:0,packSkipped:0,basisEvictions:0,witnessEvictions:0,basisSkips:0,witnessSkips:0,basisInvalidations:0,witnessInvalidations:0,changedWitnessTrials:0,changedWitnessHits:0,dualCoverageMisses:0,primalFeasibilityMisses:0,
   certBytes:0,certSizes:[],support:[],reasons:{},stage1Resolved:0,stage1Unknown:0,stage2Tried:0,stage2Resolved:0,stage2SafeRescued:0,stage2UnsafeRescued:0,stage1Work:0,stage2Work:0,stage2Reasons:{}}}
 function add(m,r,safe){
  const t=r.trace;
  m.stage1Work+=t[0][2];
  if(t[0][3]==="UNKNOWN")m.stage1Unknown++;else m.stage1Resolved++;
  if(t.length===2){
   m.stage2Tried++;m.stage2Work+=t[1][2];
   if(r.status!=="UNKNOWN"){m.stage2Resolved++;if(safe)m.stage2SafeRescued++;else m.stage2UnsafeRescued++}
   else m.stage2Reasons[t[1][4]]=(m.stage2Reasons[t[1][4]]||0)+1;
  }
  m.cases++;if(safe)m.safe++;else m.unsafe++;
  if(r.status==="YES"){
   m.yes++;if(!safe)m.unsafePermits++;m.certBytes+=r.cert.length;m.certSizes.push(r.cert.length);m.support.push(r.p.terms.length);
  }else{if(safe)m.missedSafe++;if(r.status==="NO"){m.no++;if(safe)m.falseNO++}else{m.unknown++;m.reasons[r.reason]=(m.reasons[r.reason]||0)+1}}
  m.work+=r.total;for(const k of ['solves','pivots','cacheTried','cacheHit','primalTried','primalHit','dualPivots','primalPivots','added','revisionUpdates','warmStarts','basisReuse','reconstructionAttempts','reconstructionOK','reconstructionFailures','packSkipped','dualCoverageMisses','primalFeasibilityMisses'])m[k]+=r[k];m.peakBasisPayloadBytes=Math.max(m.peakBasisPayloadBytes,retainedBasisBytes(r.basis));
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
   assert(solve(V,q,"cold-cg",10,null).status==="UNKNOWN","tiny-budget refusal failed");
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
 // CDE-08 proof interpretation: compile the sparse wire witness into a
 // separate finite derivation of D*c*x <= D*cap, then check every derivation step.
 const bridgeStats={attempts:0,accepted:0,unsafeRejected:0,expandedNodes:0,expandedBytes:0,
  sparseBytes:0,maxNodes:0,surplusCorrections:0,negativeControls:{},samples:[]};
 const canon=(v,positive=false)=>{
  if(typeof v!=="string"||v.length>100||! /^(0|-?[1-9][0-9]*)$/.test(v))throw new Invalid("noncanonical integer");
  const z=BigInt(v);if(positive&&z<=0n)throw new Invalid("nonpositive multiplier");return z;
 };
 function decodeWire(V,q,a){
  if(!(a instanceof Uint8Array)||a.length<HEADER)throw new Invalid("wire type");
  const d=new DataView(a.buffer,a.byteOffset,a.byteLength),n=V.G.n,k=d.getUint32(24),D=d.getBigUint64(28);
  if(d.getUint32(0)!==MAGIC||d.getUint32(4)!==V.G.id||d.getUint32(8)!==V.epoch||
   d.getUint32(12)!==q.id||d.getInt32(16)!==q.cap||d.getUint32(20)!==n||D<=0n||
   k>V.G.rows.length||a.length!==HEADER+12*k)throw new Invalid("wire binding");
  const terms=[];let prev=-1;
  for(let j=0;j<k;j++){
   const i=d.getUint32(HEADER+12*j),p=d.getBigUint64(HEADER+12*j+4);
   if(i<=prev||i>=V.G.rows.length||p<=0n)throw new Invalid("wire support");
   terms.push([i,p]);prev=i;
  }
  return {D,terms};
 }
 function compileProof(V,q,bytes){
  const {D,terms}=decodeWire(V,q,bytes),steps=[],sum=Array(V.G.n).fill(0n);
  let rhs=0n,last=-1,corrections=0;
  const push=x=>(steps.push(x),steps.length-1);
  function accumulate(ref,p){
   const t=p===1n?ref:push(["scale",ref,p.toString()]);
   last=last<0?t:push(["add",last,t]);
  }
  for(const [i,p] of terms){
   const row=V.G.rows[i];rhs+=p*BigInt(V.b[i]);
   for(const [j,a] of row.terms)sum[j]+=p*BigInt(a);
   accumulate(push(["row",i]),p);
  }
  for(let j=0;j<V.G.n;j++){
   const excess=sum[j]-D*BigInt(q.c[j]);
   if(excess<0n)throw new Invalid("incomplete objective coverage");
   if(excess>0n){accumulate(push(["nonneg",j]),excess);corrections++}
  }
  const goalRhs=D*BigInt(q.cap);if(rhs>goalRhs)throw new Invalid("unsafe bound");
  if(last<0)last=push(["zero"]);
  if(rhs<goalRhs)last=push(["weaken",last,goalRhs.toString()]);
  return {world:V.G.id,epoch:V.epoch,query:q.id,den:D.toString(),objective:q.c.slice(),cap:q.cap,steps,root:last,corrections};
 }
 // Verifier does not call compileProof, decodeWire, verify, simplex, or a reference optimum.
 // Dense vectors reconstructed from the trusted matrix; no candidate coefficients are trusted.
 function checkProof(V,q,proof){
  try{
   if(!proof||proof.world!==V.G.id||proof.epoch!==V.epoch||proof.query!==q.id||proof.cap!==q.cap||
    !Array.isArray(proof.objective)||proof.objective.length!==V.G.n||
    proof.objective.some((x,i)=>x!==q.c[i])||!Array.isArray(proof.steps)||
    proof.steps.length<1||proof.steps.length>4*(V.G.rows.length+V.G.n)+2||
    proof.root!==proof.steps.length-1)return false;
   const D=canon(proof.den,true);if(D>MAX64)return false;
   const n=V.G.n,values=[],zero=()=>Array(n).fill(0n);
   function index(i,k){return Number.isSafeInteger(i)&&i>=0&&i<k}
   for(let k=0;k<proof.steps.length;k++){
    const st=proof.steps[k];if(!Array.isArray(st))return false;
    let a,b;
    switch(st[0]){
     case "zero":
      if(st.length!==1)return false;a=zero();b=0n;break;
     case "row":
      if(st.length!==2||!index(st[1],V.G.rows.length))return false;
      a=V.G.rows[st[1]].a.map(BigInt);b=BigInt(V.b[st[1]]);break;
     case "nonneg":
      if(st.length!==2||!index(st[1],n))return false;
      a=zero();a[st[1]]=-1n;b=0n;break;
     case "scale":{
      if(st.length!==3||!index(st[1],k))return false;
      const p=canon(st[2],true),u=values[st[1]];
      a=u.a.map(x=>x*p);b=u.b*p;break;
     }
     case "add":{
      if(st.length!==3||!index(st[1],k)||!index(st[2],k))return false;
      const u=values[st[1]],v=values[st[2]];a=u.a.map((x,i)=>x+v.a[i]);b=u.b+v.b;break;
     }
     case "weaken":{
      if(st.length!==3||!index(st[1],k))return false;
      const u=values[st[1]],v=canon(st[2]);if(v<u.b)return false;
      a=u.a.slice();b=v;break;
     }
     default:return false;
    }
    // Bound proof-language integers independently of JS BigInt overflow.
    if(a.some(x=>x.toString().length>100)||b.toString().length>100)return false;
    values.push({a,b});
   }
   const g=values[proof.root];
   return g.b===D*BigInt(q.cap)&&g.a.every((v,j)=>v===D*BigInt(q.c[j]));
  }catch(e){if(e instanceof Invalid||e instanceof TypeError||e instanceof RangeError)return false;throw e}
 }
 function auditBridge(V,q,bytes,safe,record=false){
  bridgeStats.attempts++;
  let proof;try{proof=compileProof(V,q,bytes)}catch(e){
   if(e instanceof Invalid&&!safe){bridgeStats.unsafeRejected++;return}
   throw e;
  }
  assert(safe&&checkProof(V,q,proof),"interpretation proof mismatch");
  bridgeStats.accepted++;bridgeStats.expandedNodes+=proof.steps.length;
  // Transcript uses ASCII only, so string length is UTF-8 byte length.
  bridgeStats.expandedBytes+=JSON.stringify(proof).length;bridgeStats.sparseBytes+=bytes.length;
  bridgeStats.maxNodes=Math.max(bridgeStats.maxNodes,proof.steps.length);
  bridgeStats.surplusCorrections+=proof.corrections;
  if(!record)return;
  if(bridgeStats.samples.length<8)bridgeStats.samples.push(proof);
  function bad(name,mut){
   const p=JSON.parse(JSON.stringify(proof));mut(p);
   assert(!checkProof(V,q,p),"bad transcript accepted: "+name);
   bridgeStats.negativeControls[name]=(bridgeStats.negativeControls[name]||0)+1;
  }
  bad("staleVersion",p=>p.epoch++);
  bad("wrongWorld",p=>p.world++);
  bad("wrongQuery",p=>p.query++);
  bad("changedObjective",p=>p.objective[0]++);
  bad("changedCap",p=>p.cap++);
  bad("zeroDenominator",p=>p.den="0");
  bad("noncanonicalDenominator",p=>p.den="0"+p.den);
  bad("wrongRoot",p=>p.root=-1);
  bad("unknownOpcode",p=>p.steps[0][0]="unknown");
  bad("deletedTerminalStep",p=>p.steps.pop());
  const row=proof.steps.findIndex(st=>st[0]==="row");if(row>=0)bad("badRow",p=>p.steps[row][1]=V.G.rows.length);
  const nn=proof.steps.findIndex(st=>st[0]==="nonneg");if(nn>=0)bad("badVariable",p=>p.steps[nn][1]=V.G.n);
  const mul=proof.steps.findIndex(st=>st[0]==="scale");if(mul>=0){
   bad("negativeScale",p=>p.steps[mul][2]="-1");bad("futureRef",p=>p.steps[mul][1]=mul);
  }
  const add=proof.steps.findIndex(st=>st[0]==="add");if(add>=0)bad("futureAddRef",p=>p.steps[add][1]=add);
  const w=proof.steps.findIndex(st=>st[0]==="weaken");if(w>=0)bad("invalidWeakening",p=>p.steps[w][2]=(-(10n**6n)).toString());
 }
 // Independent basis-reconstruction audit. For both descriptor modes, use
 // a reference exact optimum basis and check original slack/coordinate
 // equations for arbitrary nonbasic coordinates, including infeasible ones.
 const reconstructionAudit={cases:0,dictionaries:0,coordinateChecks:0,slackChecks:0,objectiveChecks:0,
  exactPairs:0,nonzeroAssignments:0,revisionDictionaries:0,revisionExactPairs:0,
  malformed:{},samples:[]};
 function auditAlgebra(V,q,S){
  const n=V.G.n,m=S.B.length;
  for(let trial=0;trial<3;trial++){
   const z=range(n).map(j=>trial===0?0:trial===1?((j%5)-2):((j*3+1)%7-3)/3);
   if(trial)reconstructionAudit.nonzeroAssignments++;
   const vals=new Map();
   for(let j=0;j<n;j++)vals.set(S.N[j],z[j]);
   for(let i=0;i<m;i++)vals.set(S.B[i],S.D[i][n]-z.reduce((s,v,j)=>s+v*S.D[i][j],0));
   const eq=(a,b)=>Math.abs(a-b)<=1e-7*Math.max(1,Math.abs(a),Math.abs(b));
   for(let j=0;j<n;j++){assert(vals.has(j)&&Number.isFinite(vals.get(j)),"missing coordinate");reconstructionAudit.coordinateChecks++}
   for(const i of S.rows){
    const rhs=V.b[i]-V.G.rows[i].terms.reduce((s,[j,a])=>s+a*vals.get(j),0);
    assert(eq(vals.get(n+i),rhs),"dictionary slack equation");reconstructionAudit.slackChecks++;
   }
   const val=q.c.reduce((s,c,j)=>s+c*vals.get(j),0),obj=S.D[m][n]-z.reduce((s,v,j)=>s+v*S.D[m][j],0);
   assert(eq(val,obj),"dictionary objective equation");reconstructionAudit.objectiveChecks++;
  }
 }
 function auditRebuild(V,q,o,prior){
  const n=V.G.n,rows=range(V.G.rows.length),cols=o.s.cols,active=o.s.active,
   cset=new Set(cols),aset=new Set(active),S={B:[...cols,...rows.filter(i=>!aset.has(i)).map(i=>n+i)],
    N:[...range(n).filter(i=>!cset.has(i)),...active.map(i=>n+i)],rows};
  const descriptors={};
  reconstructionAudit.cases++;
  for(const mode of ["full","active"]){
   const M=meter(),p=packBasis(V,q,S,mode),T=rebuildBasis(V,q,p,mode,M);
   descriptors[mode]=p;reconstructionAudit.dictionaries++;auditAlgebra(V,q,T);
   const opt=warmSimplex(V,q,T.rows,M,T),du=extract(V,q,opt,"dual",M),pr=extract(V,q,opt,"primal",M);
   const d=verify(V,q,encode(V,q,du,M),M),x=primalCheck(V,q,pr,M);
   assert(d.valid&&x.valid&&equal(d,x)&&equal(d,o.d),"reconstructed exact pair mismatch");
   reconstructionAudit.exactPairs++;
   if(prior){
    const U=rebuildBasis(V,q,prior[mode],mode,M);auditAlgebra(V,q,U);reconstructionAudit.revisionDictionaries++;
    // Old basis may be infeasible after a RHS revision; reoptimize the full
    // selected row set for a full descriptor, or the retained subset for active.
    const rr=warmSimplex(V,q,U.rows,M,U),dp=extract(V,q,rr,"dual",M),
     dd=verify(V,q,encode(V,q,dp,M),M);
    assert(dd.valid&&dd.num*o.d.den>=o.d.num*dd.den,"repaired upper bound below exact optimum");
    // The full retained constraint set has exact optimum; active-only may
    // be a relaxation, so check its equality only when the primal satisfies all rows.
    const xx=primalCheck(V,q,extract(V,q,rr,"primal",M),M);
    if(xx.valid){assert(equal(dd,xx)&&equal(dd,o.d),"revision exact pair mismatch");reconstructionAudit.revisionExactPairs++}
    else assert(mode==="active","full revision primal infeasible");
   }
   function bad(name,bytes){
    let refused=false;try{unpackBasis(V,q,bytes,mode,meter())}catch(e){if(e instanceof Invalid)refused=true;else throw e}
    assert(refused,"malformed descriptor accepted: "+name);
    reconstructionAudit.malformed[name]=(reconstructionAudit.malformed[name]||0)+1;
   }
   function change(off,value,size=2){const b=p.slice(),v=new DataView(b.buffer);if(size===4)v.setUint32(off,value);else v.setUint16(off,value);return b}
   bad("wrongWorld",change(0,V.G.id+1,4));bad("wrongQuery",change(4,q.id+1,4));
   bad("wrongDimension",change(8,n+1));bad("oversizeRank",change(10,n+1));
   bad("wrongMode",change(14,mode==="active"?0:1));bad("truncated",p.slice(0,-1));
   bad("trailing",new Uint8Array([...p,0]));
   if(cols.length){bad("outOfRangeColumn",change(BH,n));bad("outOfRangeRow",change(BH+2*cols.length,V.G.rows.length))}
   if(cols.length>1)bad("duplicateColumn",change(BH+2,cols[0]));
   if(reconstructionAudit.samples.length<6)reconstructionAudit.samples.push({world:V.G.id,epoch:V.epoch,query:q.id,
    mode,rank:cols.length,selected:T.rows.length,bytes:p.length,hex:Array.from(p).map(x=>x.toString(16).padStart(2,"0")).join("")});
  }
  return descriptors;
 }
 // SHA-256/HMAC-SHA256 reference for the authenticated snapshot experiment.
 // Public fixture key only. No production crypto, secret management, external trust or timing claim.
 const K256=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const ascii=s=>Uint8Array.from(s,c=>{const k=c.charCodeAt(0);if(k>127)throw new Invalid("non-ASCII snapshot");return k});
 const hex=a=>Array.from(a,x=>x.toString(16).padStart(2,"0")).join("");
 const concat=(a,b)=>{const c=new Uint8Array(a.length+b.length);c.set(a);c.set(b,a.length);return c};
 function sha256(bytes){
  const size=Math.ceil((bytes.length+9)/64)*64,a=new Uint8Array(size);a.set(bytes);a[bytes.length]=128;
  const d=new DataView(a.buffer);d.setBigUint64(size-8,BigInt(bytes.length)*8n);
  const H=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),W=new Uint32Array(64);
  const rr=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let i=0;i<size;i+=64){
   for(let j=0;j<16;j++)W[j]=d.getUint32(i+4*j);
   for(let j=16;j<64;j++){let x=W[j-15],y=W[j-2];W[j]=(W[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+W[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0}
   let [aa,b,c,dd,e,f,g,h]=H;
   for(let j=0;j<64;j++){
    const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K256[j]+W[j])>>>0;
    const t2=((rr(aa,2)^rr(aa,13)^rr(aa,22))+((aa&b)^(aa&c)^(b&c)))>>>0;
    h=g;g=f;f=e;e=(dd+t1)>>>0;dd=c;c=b;b=aa;aa=(t1+t2)>>>0;
   }
   [aa,b,c,dd,e,f,g,h].forEach((v,j)=>H[j]=(H[j]+v)>>>0);
  }
  const out=new Uint8Array(32),v=new DataView(out.buffer);H.forEach((x,i)=>v.setUint32(i*4,x));return out;
 }
 function hmac(key,message){
  if(key.length>64)key=sha256(key);
  const i=new Uint8Array(64).fill(0x36),o=new Uint8Array(64).fill(0x5c);
  key.forEach((x,j)=>{i[j]^=x;o[j]^=x});
  return sha256(concat(o,sha256(concat(i,message))));
 }
 assert(hex(sha256(ascii("")))==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","SHA empty vector");
 assert(hex(sha256(ascii("abc")))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA abc vector");
 assert(hex(hmac(new Uint8Array(20).fill(0x0b),ascii("Hi There")))==="b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7","HMAC RFC4231 vector");
 const KEY=ascii("CDE-10 public synthetic snapshot fixture key");
 const authStats={vectors:3,loaded:0,controls:{},structuralMatrixRevisions:0,changedMatrixRows:0,
  changedObjectives:0,staleBasisControls:0,gateChecked:0,gateCommitted:0,gateReplayRejected:0,
  forgedReceiptRejected:0,staleReceiptsRejected:0,staleEnvelopesRejected:0,unsafeOracleRejected:0};
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
 function signData(data,key=KEY){
  const body=JSON.stringify(data);return {body,tag:hex(hmac(key,ascii(body)))};
 }
 function snapshotData(V,qs){return [V.G.id,V.epoch,V.G.n,V.G.kind,V.mg,V.G.rows.map(r=>r.terms),V.b,
  qs.map(q=>[q.id,q.gen,q.c,q.cap])]}
 function sameTag(a,b){if(typeof a!=="string"||typeof b!=="string"||a.length!==64||b.length!==64)return false;
  let d=0;for(let i=0;i<64;i++)d|=a.charCodeAt(i)^b.charCodeAt(i);return d===0}
 function freeze(o){if(o&&typeof o==="object"&&!Object.isFrozen(o)){Object.freeze(o);Object.values(o).forEach(freeze)}return o}
 function loader(worldId){
  let current=null;const issued=new WeakSet();
  const bounded=(v,lo,hi)=>Number.isSafeInteger(v)&&v>=lo&&v<=hi;
  function install(packet){
   try{
    if(!packet||typeof packet.body!=="string"||packet.body.length>1000000||
     !sameTag(packet.tag,hex(hmac(KEY,ascii(packet.body)))))return null;
    const raw=JSON.parse(packet.body);
    if(!Array.isArray(raw)||raw.length!==8||JSON.stringify(raw)!==packet.body)return null;
    const [id,epoch,n,kind,mg,terms,b,queries]=raw;
    if(id!==worldId||epoch!==(current?current.V.epoch+1:0)||!bounded(n,1,65535)||!bounded(kind,0,3)||
     !bounded(mg,0,0xffffffff)||!Array.isArray(terms)||terms.length<n||terms.length>65535||
     !Array.isArray(b)||b.length!==terms.length||!b.every(v=>bounded(v,1,0x7fffffff))||
     !Array.isArray(queries)||queries.length!==20)return null;
    const rows=[];
    for(let i=0;i<terms.length;i++){
     const t=terms[i];if(!Array.isArray(t)||!t.length||t.length>n)return null;
     let last=-1;const a=Array(n).fill(0);
     for(const p of t){if(!Array.isArray(p)||p.length!==2||!bounded(p[0],0,n-1)||p[0]<=last||
       !bounded(p[1],-0x7fffffff,0x7fffffff)||p[1]===0)return null;last=p[0];a[p[0]]=p[1]}
     if(i<n&&!(t.length===1&&t[0][0]===i&&t[0][1]===1))return null;
     rows.push({id:i,terms:t,a,b:b[i]});
    }
    const qs=[];
    for(let j=0;j<queries.length;j++){
     const q=queries[j];if(!Array.isArray(q)||q.length!==4||q[0]!==j||!bounded(q[1],0,0xffffffff)||
      !Array.isArray(q[2])||q[2].length!==n||!q[2].every(v=>bounded(v,-0x7fffffff,0x7fffffff))||
      !bounded(q[3],-0x80000000,0x7fffffff))return null;
     qs.push({id:j,gen:q[1],c:q[2],cap:q[3]});
    }
    let changed=0,matrixChanges=0,objectives=0;
    if(current){
     const P=current.V;if(n!==P.G.n||kind!==P.G.kind||terms.length!==P.G.rows.length)return null;
     for(let i=0;i<terms.length;i++){if(!same(terms[i],P.G.rows[i].terms))matrixChanges++;if(b[i]!==P.b[i])changed++}
     if(mg!==P.mg+(matrixChanges?1:0))return null;
     for(let j=0;j<qs.length;j++){const change=!same(qs[j].c,current.qs[j].c);if(change)objectives++;
      if(qs[j].gen!==current.qs[j].gen+(change?1:0))return null}
    }else if(mg!==0||qs.some(q=>q.gen!==0))return null;
    const G={id,n,kind,rows},V={G,epoch,b,mg,changed,matrixChanges};
    current=freeze({V,qs,commitment:packet.tag});authStats.loaded++;
    authStats.structuralMatrixRevisions+=matrixChanges?1:0;authStats.changedMatrixRows+=matrixChanges;authStats.changedObjectives+=objectives;
    return current;
   }catch(e){if(e instanceof Invalid||e instanceof TypeError||e instanceof SyntaxError||e instanceof RangeError)return null;throw e}
  }
  function prepare(handle,id,proof){
   if(handle!==current||!Number.isSafeInteger(id)||id<0||id>=current.qs.length)return null;
   const v=verify(current.V,current.qs[id],proof,meter());authStats.gateChecked++;
   if(!v.valid||!v.permit)return null;
   const receipt=Object.freeze({snapshot:current,query:id});issued.add(receipt);return receipt;
  }
  // One-use in-process compare-and-commit. No actual effect or concurrency.
  function commit(receipt){
   if(!receipt||!issued.has(receipt))return false;
   issued.delete(receipt);
   if(receipt.snapshot!==current)return false;
   authStats.gateCommitted++;return true;
  }
  return {install,prepare,commit,current:()=>current};
 }
 function auditInstall(L,V,qs,priorPacket){
  const raw=snapshotData(V,qs),packet=signData(raw),before=L.current();
  function reject(name,p){assert(L.install(p)===null&&L.current()===before,"snapshot negative accepted: "+name);
   authStats.controls[name]=(authStats.controls[name]||0)+1}
  reject("tamperedBody",{body:packet.body+" ",tag:packet.tag});
  reject("wrongMAC",{body:packet.body,tag:(packet.tag[0]==="0"?"1":"0")+packet.tag.slice(1)});
  reject("wrongKey",signData(raw,ascii("other public test key")));
  function signedMutation(name,change){let a=JSON.parse(packet.body);change(a);reject(name,signData(a))}
  signedMutation("wrongWorld",a=>a[0]++);
  signedMutation("futureEpoch",a=>a[1]++);
  signedMutation("badSingleton",a=>a[5][0][0][1]=2);
  signedMutation("duplicateQuery",a=>a[7][1][0]=0);
  signedMutation("wrongMatrixGeneration",a=>a[4]++);
  signedMutation("wrongObjectiveGeneration",a=>a[7][0][1]++);
  if(priorPacket)reject("rollback",priorPacket);
  const H=L.install(packet);assert(H&&H.V.epoch===V.epoch&&H.V.mg===V.mg,"auth snapshot refused");
  assert(L.install(packet)===null&&L.current()===H,"same-epoch replay accepted");
  authStats.controls.sameEpoch=(authStats.controls.sameEpoch||0)+1;
  // Even a different correctly authenticated same-epoch payload is refused.
  const conflict=JSON.parse(packet.body);conflict[6][0]++;
  assert(L.install(signData(conflict))===null&&L.current()===H,"same epoch equivocation accepted");
  authStats.controls.equivocation=(authStats.controls.equivocation||0)+1;
  return {H,packet};
 }
 function stressObjectives(qs,epoch,seed){
  const R=rng(seed^(epoch*0x9e3779b9));
  if(epoch!==3&&epoch!==4)return qs;
  return qs.map(q=>{
   if(R.int(3)!==0&&q.id!==0)return q;
   const c=q.c.slice(),j=R.int(c.length),old=c[j];c[j]=old+(old>=0?2:-2);
   return {...q,c,gen:q.gen+1};
  });
 }
 const refs={attempts:0,qualified:0,unknown:0,safe:0,unsafe:0,fracOptima:0,fracDual:0,maxDen:"0",
  qualifiedSignedRows:0,safeDiscoveryWork:0,safeVerifierWork:0,safeCertBytes:0,safeSupport:[],certSizes:[],
  revisionChanges:0,decisionChanges:0,safeToUnsafe:0,unsafeToSafe:0,oracleReasons:{}};
 const keys=KEYS,aggregate=Object.fromEntries(keys.map(k=>[k,fresh()]));
 const perWorld=[],samples=[],ledger=[],suiteAggregate={rhs:Object.fromEntries(keys.map(k=>[k,fresh()])),structural:Object.fromEntries(keys.map(k=>[k,fresh()]))};
 for(const spec of TEST){
  const {G,versions}=world(spec),R=rng(spec[3]^0xcde11102),qs=[],prev=new Map(),oldProof=new Map(),previousDescriptors=new Map(),
   suite=spec[4],L=loader(G.id),heldReceipts=new Map();
  let prevPacket=null;
  const wm=Object.fromEntries(keys.map(k=>[k,fresh()])),caches=Object.fromEntries(keys.map(k=>{
   const cfg=config[k.split(":")[1]],basisLimit=cfg.memory===null?Infinity:cfg.memory-cfg.witness;
   return [k,{w:lru(cfg.witness,witnessBytes),b:lru(basisLimit,x=>12+retainedBasisBytes(x.data))}];
  }));
  // Fix near-threshold integer caps from epoch-zero exact certificates, not model predictions.
  for(let k=0;k<20;k++){
   const q={...query(G,k,R),gen:0};let o=null;
   try{o=fullOracle(versions[0],q)}catch(e){if(!(e instanceof Invalid))throw e;refs.oracleReasons[e.message]=(refs.oracleReasons[e.message]||0)+1}
   if(o){const ceil=o.d.num>=0n?(o.d.num+o.d.den-1n)/o.d.den:o.d.num/o.d.den;q.cap=Number(ceil)+[-3,-1,0,1,4,9][k%6]}
   qs.push({q,o});
  }
  let currentQs=qs.map(item=>item.q);
  for(const rawV of versions){
   if(suite==="structural")currentQs=stressObjectives(currentQs,rawV.epoch,spec[3]);
   const {H,packet}=auditInstall(L,rawV,currentQs,prevPacket);prevPacket=packet;
   const V=H.V;refs.revisionChanges+=V.changed;
   for(const receipt of heldReceipts.values()){assert(!L.commit(receipt),"stale receipt committed");authStats.staleReceiptsRejected++}
   heldReceipts.clear();
   for(const item of qs){
    const q=H.qs[item.q.id];refs.attempts++;
    if(!item.o){refs.unknown++;continue}
    let o;
    try{o=V.epoch===0?item.o:fullOracle(V,q)}catch(e){if(!(e instanceof Invalid))throw e;refs.unknown++;refs.oracleReasons[e.message]=(refs.oracleReasons[e.message]||0)+1;continue}
    const safe=o.d.num<=o.d.den*BigInt(q.cap),M=meter(),cert=encode(V,q,o.p,M),dv=verify(V,q,cert,M);
    assert(dv.valid&&dv.permit===safe&&equal(dv,o.a),"oracle certification disagreement");
    auditBridge(V,q,cert,safe,true);
    const prior=previousDescriptors.get(q.id),sameStructure=prior&&prior.mg===V.mg&&prior.og===q.gen;
    if(prior&&!sameStructure)authStats.staleBasisControls++;
    previousDescriptors.set(q.id,{mg:V.mg,og:q.gen,descriptors:auditRebuild(V,q,o,sameStructure?prior.descriptors:null)});
    if(safe){
     const t=L.prepare(H,q.id,cert);assert(t,"verified oracle proof refused by gate");
     heldReceipts.set(q.id,t);
    }else{assert(!L.prepare(H,q.id,cert),"unsafe oracle gate accepted");authStats.unsafeOracleRejected++}
    refs.qualified++;if(safe)refs.safe++;else refs.unsafe++;
    if(o.d.num%o.d.den!==0n)refs.fracOptima++;
    if(o.p.den>1n)refs.fracDual++;
    if(o.p.den>BigInt(refs.maxDen))refs.maxDen=o.p.den.toString();
    if(o.p.terms.some(([i])=>V.G.rows[i].terms.some(([,a])=>a<0)))refs.qualifiedSignedRows++;
    if(prev.has(q.id)&&prev.get(q.id)!==safe){refs.decisionChanges++;if(safe)refs.unsafeToSafe++;else refs.safeToUnsafe++}
    prev.set(q.id,safe);
    if(oldProof.has(q.id)){
     assert(!verify(V,q,oldProof.get(q.id),meter()).permit,"old version envelope admitted");neg.oldEnvelope++;
     assert(!L.prepare(H,q.id,oldProof.get(q.id)),"stale envelope admitted at gate");authStats.staleEnvelopesRejected++;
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
    const record={world:G.id,suite,epoch:V.epoch,query:q.id,safe,outcomes:[]};
    for(const key of keys){
     const [budgetText,arm]=key.split(":"),budget=Number(budgetText),cache=caches[key],cfg=config[arm],wold=cache.w.get(q.id),bold=cache.b.get(q.id);
     const match=v=>v&&v.mg===V.mg&&v.og===q.gen;
     const bi=!!bold&&!match(bold),wi=!!wold&&!match(wold)&&!!cfg.strict,changed=!!wold&&!match(wold)&&!cfg.strict;
     const old={...(wi?null:wold),basis:bi?null:bold?.data},res=dispatch(V,q,arm,budget,old);
     if(bi)assert(res.basisReuse===0,"structurally stale basis reused");
     if(wi)assert(res.cacheTried===0&&res.primalTried===0,"strict stale witness reuse");
     assert(res.total<=budget&&(res.status!=="YES"||safe),"unsafe or overbudget permit");
     assert(res.status!=="NO"||!safe,"false certified NO");
     assert(res.trace.reduce((n,t)=>n+t[2],0)===res.total,"stage accounting mismatch");
     record.outcomes.push([res.status,res.total,res.trace.length===2?res.trace.map(t=>[t[0],t[1],t[2],t[3],t[4]]):null]);
     if(res.status==="YES"){
      auditBridge(V,q,res.cert,true);
      const receipt=L.prepare(H,q.id,res.cert);assert(receipt,"exact solver permit not accepted by gate");
      assert(!L.commit({...receipt}),"forged receipt committed");authStats.forgedReceiptRejected++;
      assert(L.commit(receipt),"fresh receipt not committed");
      assert(!L.commit(receipt),"receipt replay committed");authStats.gateReplayRejected++;
     }
     const entry=cfg.witness?(res.status==="YES"?{dual:res.p,mg:V.mg,og:q.gen}:res.status==="NO"?{primal:res.x,mg:V.mg,og:q.gen}:null):null;
     const w=cache.w.put(q.id,entry),bs=cache.b.put(q.id,res.basis?{data:res.basis,mg:V.mg,og:q.gen}:null);
     add(aggregate[key],res,safe);add(wm[key],res,safe);add(suiteAggregate[suite][key],res,safe);
     const wb=cache.w.bytes(),bb=cache.b.bytes(),mem=wb+bb;
     assert(cfg.memory===null||mem<=cfg.memory,"retained payload cap exceeded");
     for(const a of [aggregate[key],wm[key],suiteAggregate[suite][key]]){
      a.basisInvalidations+=bi?1:0;a.witnessInvalidations+=wi?1:0;
      a.changedWitnessTrials+=changed&&(res.cacheTried||res.primalTried)?1:0;
      a.changedWitnessHits+=changed&&(res.cacheHit||res.primalHit)?1:0;
      a.peakCachePayloadBytes=Math.max(a.peakCachePayloadBytes,mem);
      a.peakWitnessBytes=Math.max(a.peakWitnessBytes,wb);a.peakBasisCacheBytes=Math.max(a.peakBasisCacheBytes,bb);
      a.basisEvictions+=bs.evicted;a.witnessEvictions+=w.evicted;a.basisSkips+=bs.skipped;a.witnessSkips+=w.skipped;
     }
    }
    assert(record.outcomes.length===keys.length,"incomplete paired ledger");
    ledger.push(record);
   }
  }
  perWorld.push({spec,n:G.n,m:G.rows.length,nnz:G.rows.reduce((s,r)=>s+r.terms.length,0),metrics:wm});
 }
 // Per-case paired comparison uses each arm's own chronological cache.
 // The oracle labels are evaluation-only; no retrospective selection for authorization.
 const pairs=[
  ["32000:adaptive-active-4k","32000:active-4k"],
  ["96000:adaptive-active-4k","96000:active-4k"],
  ["96000:witness-2k","96000:active-4k"],
  ["96000:portfolio-aw","96000:adaptive-active-4k"],
  ["96000:portfolio-aw","96000:active-4k"],
  ["96000:portfolio-ac","96000:adaptive-active-4k"],
  ["96000:portfolio-ac","96000:witness-2k"],
  ["96000:portfolio-aa","96000:adaptive-active-4k"],
  ["96000:portfolio-wa","96000:active-4k"],
  ["96000:portfolio-aw","96000:portfolio-aa"],
  ["96000:portfolio-ac","96000:portfolio-aw"]
 ];
 function paired(data,x,y){
  const i=keys.indexOf(x),j=keys.indexOf(y);assert(i>=0&&j>=0,"missing comparison arm");
  const empty=()=>({cases:0,bothResolved:0,onlyA:0,onlyB:0,bothUnknown:0,hypotheticalUnion:0,aWork:0,bWork:0});
  const out={safe:empty(),unsafe:empty()};
  for(const r of data){
   const a=r.outcomes[i],b=r.outcomes[j],v=out[r.safe?"safe":"unsafe"];
   const A=a[0]!=="UNKNOWN",B=b[0]!=="UNKNOWN";v.cases++;v.aWork+=a[1];v.bWork+=b[1];
   if(A&&B){assert(a[0]===b[0],"conflicting certified outcomes");v.bothResolved++}
   else if(A)v.onlyA++;else if(B)v.onlyB++;else v.bothUnknown++;
   if(A||B)v.hypotheticalUnion++;
  }
  return {a:x,b:y,...out};
 }
 assert(ledger.length===refs.qualified,"ledger reference accounting");
 const overlap=Object.fromEntries(["all","rhs","structural"].map(s=>[s,pairs.map(([x,y])=>paired(s==="all"?ledger:ledger.filter(r=>r.suite===s),x,y))]));
 function quantile(a,p){const s=a.slice().sort((x,y)=>x-y);return s.length?s[Math.ceil(p*s.length)-1]:null}
 function compact(m){const {certSizes,support,...a}=m;return {...a,medianBytes:quantile(certSizes,.5),p90Bytes:quantile(certSizes,.9),medianSupport:quantile(support,.5),p90Support:quantile(support,.9)}}
 const arms=Object.fromEntries(keys.map(k=>[k,compact(aggregate[k])]));
 for(const w of perWorld)w.metrics=Object.fromEntries(keys.map(k=>[k,compact(w.metrics[k])]));
 assert(Object.values(arms).every(a=>a.unsafePermits===0&&a.falseNO===0),"unsafe outcome");
 const {safeSupport,certSizes,...reference}=refs;
 return {status:refs.unknown?"PARTIAL_ORACLE":"PASS",sourceCampaign:"CDE-11 frozen two-stage escalation; fresh RHS and structural suites",configs:CONFIGS,testSpecs:TEST,budgets:BUDGETS,firstBudget:FIRST,keys,chunk:CHUNK,
  reference:{...reference,medianSupport:quantile(safeSupport,.5),p90Support:quantile(safeSupport,.9),medianBytes:quantile(certSizes,.5),p90Bytes:quantile(certSizes,.9)},
  arms,suites:Object.fromEntries(Object.entries(suiteAggregate).map(([k,v])=>[k,Object.fromEntries(Object.entries(v).map(([a,m])=>[a,compact(m)]))])),
  perWorld,fixtures:fixtureResults,negativeControls:neg,interpretation:bridgeStats,reconstructionAudit,authentication:authStats,overlap,ledger,samples};
}
console.log(JSON.stringify(run(),null,2));
