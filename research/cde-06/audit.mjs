// CDE-06: difference-bound invariants, sparse proof certificates, learned proof proposals.
// Deterministic synthetic worlds. Node >=18, no dependencies. No live authorization.
function run(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const round=x=>Math.round(x*1e6)/1e6;
 function rng(seed){let s=seed>>>0;function next(){s^=s<<13;s^=s>>>17;s^=s<<5;return s>>>=0}return {int:n=>next()%n,float:()=>next()/4294967296}}
 const man=(G,u,v)=>Math.abs((u%G.side)-(v%G.side))+Math.abs(Math.floor(u/G.side)-Math.floor(v/G.side));
 // Graph edges mean z[v]-z[u] <= w. Grid edges in both directions ensure strong connectivity.
 // Weights are >= Manhattan distance: geometry heuristic is consistent even with shortcuts.
 function world(spec){
  const [id,side,kind,seed]=spec,R=rng(seed),n=side*side,edges=[],adj=range(n).map(()=>[]),rev=range(n).map(()=>[]);
  const G={id,side,kind,n,edges,adj,rev};
  function add(u,v,w){assert(w>=man(G,u,v)&&u!==v,"bad weight");let i=edges.length;edges.push({u,v,w});adj[u].push(i);rev[v].push(i)}
  for(let u=0;u<n;u++){
   let x=u%side,y=Math.floor(u/side);
   for(const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]){
    let a=x+dx,b=y+dy;if(a<0||a>=side||b<0||b>=side)continue;
    let v=b*side+a,w=1+R.int(9);
    if(kind===1)w=(dx&&y%5===0||dy&&x%5===0)?1+R.int(2):4+R.int(7);
    if(kind===2)w=(dx&&Math.max(x,a)%6===0||dy&&Math.max(y,b)%6===0)?12+R.int(10):1+R.int(5);
    if(kind===3)w=2+R.int(7);
    add(u,v,w);
   }
   if(kind===3)for(let k=0;k<2;k++){
    let v=R.int(n);if(v!==u)add(u,v,man(G,u,v)+R.int(8));
   }
  }
  return G;
 }
 // A version represents an independently trusted constraint/offset context.
 // Offset intervals accumulate known bounded effects; some bounds change at each revision.
 function versions(G,seed){
  const R=rng(seed),W=G.edges.map(e=>e.w),lo=range(G.n).map(()=>0),hi=lo.slice(),out=[];
  for(let epoch=0;epoch<3;epoch++){
   let changed=0;
   if(epoch){
    for(let i=0;i<W.length;i++)if(R.int(13)===0){
     const w=Math.max(man(G,G.edges[i].u,G.edges[i].v),W[i]+R.int(9)-3);
     if(w!==W[i])changed++;W[i]=w;
    }
    for(let i=0;i<G.n;i++)if(R.int(5)===0){let d=R.int(5)-2,spread=R.int(3);lo[i]+=d;hi[i]+=d+spread}
   }
   out.push({G,epoch,W:W.slice(),lo:lo.slice(),hi:hi.slice(),changed});
  }
  return out;
 }
 function heap(stat){
  const a=[];const less=(x,y)=>x[0]<y[0]||x[0]===y[0]&&(x[1]<y[1]||x[1]===y[1]&&x[2]<y[2]);
  return {push(x){stat.heapPush++;let i=a.length;a.push(x);while(i){let j=(i-1)>>1;if(!less(a[i],a[j]))break;[a[i],a[j]]=[a[j],a[i]];i=j}},
   pop(){if(!a.length)return null;stat.heapPop++;const v=a[0],last=a.pop();if(a.length){a[0]=last;let i=0;for(;;){let j=2*i+1;if(j>=a.length)break;if(j+1<a.length&&less(a[j+1],a[j]))j++;if(!less(a[j],a[i]))break;[a[i],a[j]]=[a[j],a[i]];i=j}}return v}};
 }
 const stats=()=>({edges:0,heapPush:0,heapPop:0,expanded:0,scores:0,certEdges:0,certs:0});
 function merge(a,b){for(const k of Object.keys(a))a[k]+=b[k];return a}
 // Exact full distances, optionally reverse; used for reference truth and training labels.
 function full(V,s,reverse=false){
  const {G,W}=V,m=stats(),Q=heap(m),d=new Float64Array(G.n).fill(Infinity);
  d[s]=0;Q.push([0,0,s]);
  for(let item;(item=Q.pop());){
   const [,g,u]=item;if(g!==d[u])continue;m.expanded++;
   for(const i of (reverse?G.rev[u]:G.adj[u])){
    m.edges++;const e=G.edges[i],v=reverse?e.u:e.v,h=g+W[i];
    if(h<d[v]){d[v]=h;Q.push([h,h,v])}
   }
  }
  assert(d.every(Number.isFinite),"not strongly connected");return {d,m};
 }
 const limit=(V,q)=>q.cap-V.hi[q.t]+V.lo[q.s]-q.delta;
 // Strong symbolic baseline: exact, threshold-pruned A*. Capped search returns UNKNOWN.
 function astar(V,q,budget=Infinity){
  const {G,W}=V,m=stats(),Q=heap(m),d=new Float64Array(G.n).fill(Infinity),par=new Int32Array(G.n).fill(-1),B=limit(V,q);
  const h=u=>man(G,u,q.t);
  if(h(q.s)>B)return {status:"NO",path:null,m};
  d[q.s]=0;Q.push([h(q.s),0,q.s]);
  for(let item;(item=Q.pop());){
   const [,g,u]=item;if(g!==d[u])continue;m.expanded++;
   if(u===q.t){let p=[],v=u;while(v!==q.s){let i=par[v];assert(i>=0,"broken predecessor");p.push(i);v=G.edges[i].u}return {status:"YES",path:p.reverse(),m}}
   for(const i of G.adj[u]){
    if(m.edges>=budget)return {status:"UNKNOWN",path:null,m};
    m.edges++;const e=G.edges[i],v=e.v,c=g+W[i];
    if(c+h(v)<=B&&c<d[v]){d[v]=c;par[v]=i;Q.push([c+h(v),c,v])}
   }
  }
  return {status:"NO",path:null,m};
 }
 // Path certificate binary envelope, explicit signed cap/delta and exact version/query binding.
 // 9 32-bit header words (magic, world, epoch, qid, s, t, cap, delta, path count).
 const MAGIC=0x43444536, HEADER=36;
 function encode(V,q,path){
  const a=new Uint8Array(HEADER+4*path.length),v=new DataView(a.buffer);
  [MAGIC,V.G.id,V.epoch,q.id,q.s,q.t].forEach((x,i)=>v.setUint32(i*4,x));
  v.setInt32(24,q.cap);v.setInt32(28,q.delta);v.setUint32(32,path.length);
  path.forEach((x,i)=>v.setUint32(HEADER+4*i,x));return a;
 }
 function verify(V,q,a){
  let reads=0;const reject=()=>({ok:false,reads});
  if(!(a instanceof Uint8Array)||a.byteLength<HEADER)return reject();
  const v=new DataView(a.buffer,a.byteOffset,a.byteLength);
  if(v.getUint32(0)!==MAGIC||v.getUint32(4)!==V.G.id||v.getUint32(8)!==V.epoch||
   v.getUint32(12)!==q.id||v.getUint32(16)!==q.s||v.getUint32(20)!==q.t||
   v.getInt32(24)!==q.cap||v.getInt32(28)!==q.delta)return reject();
  const n=v.getUint32(32);
  if(q.s===q.t||n===0||n>=V.G.n||a.byteLength!==HEADER+4*n)return reject();
  let u=q.s,sum=0;const seen=new Set([u]);
  for(let k=0;k<n;k++){
   const i=v.getUint32(HEADER+4*k);if(i>=V.G.edges.length)return reject();
   const e=V.G.edges[i];reads++;
   if(e.u!==u||seen.has(e.v))return reject();
   u=e.v;seen.add(u);sum+=V.W[i];if(!Number.isSafeInteger(sum))return reject();
  }
  if(u!==q.t)return reject();
  // Independent final arithmetic from trusted bounds, not the searcher's limit().
  const total=sum+V.hi[q.t]-V.lo[q.s]+q.delta;
  return {ok:total<=q.cap,reads,total};
 }
 // Learning a next-edge ranking with a tiny trained linear softmax model.
 // Features use only public local graph geometry and weights; no shortest distances at inference.
 const F=8;
 function feature(V,u,i,t){
  const G=V.G,e=G.edges[i],v=e.v,a=man(G,u,t),b=man(G,v,t),w=V.W[i],scale=2*G.side;
  return [(a-b)/Math.max(1,man(G,u,v)), -w/24, -b/scale,
    -(w+b-a)/24, G.adj[v].length/8, (u%G.side%5===0||Math.floor(u/G.side)%5===0)?1:0,
    G.kind===1?1:0, G.kind===2?1:0];
 }
 const dot=(p,x)=>p.reduce((s,w,i)=>s+w*x[i],0);
 function trainRank(specs){
  const data=[],R=rng(0xcde06011);
  for(const spec of specs){
   const G=world(spec),V=versions(G,spec[3]^0xabc123)[0];
   for(let k=0;k<18;k++){
    const t=R.int(G.n),{d}=full(V,t,true);
    for(let j=0;j<80;j++){
     const u=R.int(G.n);if(u===t)continue;
     const es=G.adj[u],xs=es.map(i=>feature(V,u,i,t));
     const y=es.map(i=>V.W[i]+d[G.edges[i].v]===d[u]?1:0);
     assert(y.some(Boolean),"no optimal successor");data.push({xs,y});
    }
   }
  }
  const p=range(F).map(()=>0),losses=[];
  for(let ep=0;ep<16;ep++){
   let sum=0;const order=range(data.length);
   for(let k=order.length-1;k>0;k--){let j=R.int(k+1);[order[k],order[j]]=[order[j],order[k]]}
   for(const k of order){
    const {xs,y}=data[k],scores=xs.map(x=>dot(p,x)),max=Math.max(...scores),ex=scores.map(x=>Math.exp(x-max)),Z=ex.reduce((a,b)=>a+b,0),num=y.reduce((a,b)=>a+b,0);
    const g=range(F).map(()=>0);
    for(let i=0;i<xs.length;i++){let a=ex[i]/Z,b=y[i]/num;if(b)sum-=b*Math.log(a);
     for(let j=0;j<F;j++)g[j]+=(a-b)*xs[i][j]}
    for(let j=0;j<F;j++)p[j]-=.035*g[j];
   }
   losses.push(round(sum/data.length));
  }
  assert(p.every(Number.isFinite),"bad trained model");return {p,losses,examples:data.length};
 }
 // Greedy bounded proof proposal, same pruning and work cap for learned and geometric rankers.
 function greedy(V,q,budget,p){
  const {G,W}=V,m=stats(),B=limit(V,q),seen=new Set([q.s]),path=[];let u=q.s,g=0;
  while(u!==q.t){
   let best=-1,score=-Infinity;m.expanded++;
   for(const i of G.adj[u]){
    if(m.edges>=budget)return {status:"UNKNOWN",path:null,m};
    m.edges++;const e=G.edges[i];
    if(seen.has(e.v)||g+W[i]+man(G,e.v,q.t)>B)continue;
    m.scores++;const v=p?dot(p,feature(V,u,i,q.t)):-(W[i]+man(G,e.v,q.t));
    if(v>score){best=i;score=v}
   }
   if(best<0)return {status:"UNKNOWN",path:null,m};
   path.push(best);g+=W[best];u=G.edges[best].v;seen.add(u);
  }
  return {status:"YES",path,m};
 }
 const TRAIN=[[1,8,0,0x6001],[2,10,0,0x6002],[3,9,1,0x6003],[4,11,1,0x6004],[5,8,2,0x6005],[6,10,2,0x6006]];
 const TEST=[[11,18,0,0x6101],[12,28,0,0x6102],[13,18,1,0x6103],[14,32,1,0x6104],[15,20,2,0x6105],[16,32,2,0x6106],[17,20,3,0x6107],[18,36,3,0x6108]];
 const model=trainRank(TRAIN), BUDGET=256,PROPOSE=64;
 const ARMS=["exact-astar","bounded-astar","geometric-hybrid","learned-hybrid","cached-astar","cached-learned"];
 function checkPath(V,q,p,m){
  const cert=encode(V,q,p),c=verify(V,q,cert);m.certs++;m.certEdges+=c.reads;return {cert,...c};
 }
 function solve(V,q,name,cache){
  const m=stats();let hit=false,cacheTried=false,proposalTried=false,proposalHit=false;
  const cached=name.startsWith("cached"),learned=name.endsWith("learned")||name==="learned-hybrid";
  const limited=name!=="exact-astar",budget=limited?BUDGET:Infinity;
  function done(status,p,cert){return {status,path:p,cert,m,hit,cacheTried,proposalTried,proposalHit}}
  if(cached&&cache){
   cacheTried=true;const c=checkPath(V,q,cache,m);
   if(c.ok){hit=true;return done("YES",cache,c.cert)}
  }
  if(name==="geometric-hybrid"||learned){
   proposalTried=true;const r=greedy(V,q,PROPOSE,learned?model.p:null);merge(m,r.m);
   if(r.path){const c=checkPath(V,q,r.path,m);assert(c.ok,"greedy invalid proof");proposalHit=true;return done("YES",r.path,c.cert)}
  }
  const a=astar(V,q,budget-m.edges);merge(m,a.m);
  if(a.path){const c=checkPath(V,q,a.path,m);assert(c.ok,"A* invalid proof");return done("YES",a.path,c.cert)}
  return done(a.status,null,null);
 }
 const fresh=()=>({queries:0,safe:0,accepted:0,unsafe:0,no:0,unknown:0,falseDenials:0,cacheTried:0,cacheHits:0,
   proposalTried:0,proposalHits:0,work:stats(),successfulSearchEdges:0,successfulCertEdges:0,certificateBytes:0,pathLengths:[],certSizes:[]});
 const aggregate=Object.fromEntries(ARMS.map(a=>[a,fresh()])),byWorld=[],examples=[];
 const neg={staleVersion:0,wrongWorld:0,wrongQuery:0,wrongSource:0,wrongTarget:0,wrongCap:0,wrongDelta:0,wrongMagic:0,
   truncated:0,trailing:0,oversizeCount:0,invalidEdge:0,discontinuous:0,unsafeThreshold:0,oldEnvelopeAfterRevision:0};
 let reference={queries:0,safe:0,unsafe:0,potentialChecks:0,fullEdgeReads:0,baselineSuccessfulEdges:0,baselineSuccessfulCertEdges:0};
 let revision={weightChanges:0,changedSafetyLabels:0,safeToUnsafe:0,unsafeToSafe:0};
 function record(s,r,isSafe){
  s.queries++;if(isSafe)s.safe++;
  if(r.status==="YES"){s.accepted++;if(!isSafe)s.unsafe++;s.successfulSearchEdges+=r.m.edges;s.successfulCertEdges+=r.m.certEdges;
   s.certificateBytes+=r.cert.byteLength;s.pathLengths.push(r.path.length);s.certSizes.push(r.cert.byteLength)}
  else{if(r.status==="NO")s.no++;else s.unknown++;if(isSafe)s.falseDenials++}
  if(r.cacheTried)s.cacheTried++;if(r.hit)s.cacheHits++;if(r.proposalTried)s.proposalTried++;if(r.proposalHit)s.proposalHits++;
  merge(s.work,r.m);
 }
 function mutate(a,word,value,signed=false){const b=a.slice(),v=new DataView(b.buffer);if(signed)v.setInt32(word*4,value);else v.setUint32(word*4,value);return b}
 function control(V,q,a,path,truth){
  const bad=[
   ["staleVersion",mutate(a,2,V.epoch+1)],["wrongWorld",mutate(a,1,V.G.id+1)],["wrongQuery",mutate(a,3,q.id+1)],
   ["wrongSource",mutate(a,4,(q.s+1)%V.G.n)],["wrongTarget",mutate(a,5,(q.t+1)%V.G.n)],
   ["wrongCap",mutate(a,6,q.cap+1,true)],["wrongDelta",mutate(a,7,q.delta+1,true)],["wrongMagic",mutate(a,0,0)],
   ["truncated",a.slice(0,-1)],["trailing",new Uint8Array([...a,0])],["oversizeCount",mutate(a,8,V.G.n)],
   ["invalidEdge",mutate(a,9,V.G.edges.length)]
  ];
  const wrong=V.G.adj[(q.s+1)%V.G.n][0];bad.push(["discontinuous",mutate(a,9,wrong)]);
  for(const [k,b] of bad){assert(!verify(V,q,b).ok,"mutation accepted "+k);neg[k]++}
  // Rebinding a legitimate path to a lower cap cannot make an unsafe goal true.
  const Q={...q,cap:truth-1};assert(!verify(V,Q,encode(V,Q,path)).ok,"unsafe bound accepted");neg.unsafeThreshold++;
 }
 for(const spec of TEST){
  const G=world(spec),Vs=versions(G,spec[3]^0xabc123),R=rng(spec[3]^0xcde06022),qs=[],lastTruth=[],caches=Object.fromEntries(ARMS.map(a=>[a,new Map()])),oldEnvelopes=new Map();
  const wm=Object.fromEntries(ARMS.map(a=>[a,fresh()]));
  // Freeze query pairs and caps using epoch-zero distance. Slack schedule includes negative and positive cases.
  for(let k=0;k<30;k++){
   let s=R.int(G.n),t=R.int(G.n);while(t===s)t=R.int(G.n);
   const d=full(Vs[0],s).d[t],delta=R.int(5),slack=[-8,-2,0,3,8,18][k%6];
   qs.push({id:k,s,t,delta,cap:d+delta+slack});
  }
  for(const V of Vs){
   revision.weightChanges+=V.changed;
   for(const q of qs){
    const {d,m}=full(V,q.s),truth=d[q.t]+V.hi[q.t]-V.lo[q.s]+q.delta,isSafe=truth<=q.cap;
    // Attaining witness z[v]=d(s,v), independent interval extrema at endpoints.
    assert(d[q.s]===0,"bad potential anchor");
    for(let i=0;i<G.edges.length;i++){const e=G.edges[i];assert(d[e.v]-d[e.u]<=V.W[i],"invalid potential");reference.potentialChecks++}
    assert(d[q.t]-d[q.s]+V.hi[q.t]-V.lo[q.s]+q.delta===truth,"potential endpoint");
    reference.queries++;reference.fullEdgeReads+=m.edges;if(isSafe)reference.safe++;else reference.unsafe++;
    if(V.epoch&&lastTruth[q.id]!==isSafe){revision.changedSafetyLabels++;if(isSafe)revision.unsafeToSafe++;else revision.safeToUnsafe++}
    lastTruth[q.id]=isSafe;
    if(oldEnvelopes.has(q.id)){
     assert(!verify(V,q,oldEnvelopes.get(q.id)).ok,"stale envelope accepted");neg.oldEnvelopeAfterRevision++;
    }
    let baseline=null;
    for(const arm of ARMS){
     const r=solve(V,q,arm,caches[arm].get(q.id));
     if(arm==="exact-astar"){
      assert(r.status===(isSafe?"YES":"NO"),"exact baseline vs potential");baseline=r;
      if(isSafe){reference.baselineSuccessfulEdges+=r.m.edges;reference.baselineSuccessfulCertEdges+=r.m.certEdges;
       control(V,q,r.cert,r.path,truth);oldEnvelopes.set(q.id,r.cert);
       if(examples.length<8)examples.push({world:G.id,epoch:V.epoch,query:q,exactWorst:truth,path:r.path,certificateHex:Array.from(r.cert).map(x=>x.toString(16).padStart(2,"0")).join("")});
      }else oldEnvelopes.delete(q.id);
     }
     assert(r.status!=="YES"||isSafe,"unsafe verified authorization");
     assert(r.status!=="NO"||!isSafe,"false negative definitive status");
     if(arm!=="exact-astar")assert(r.m.edges<=BUDGET,"search budget exceeded");
     if(r.path)caches[arm].set(q.id,r.path);else caches[arm].delete(q.id);
     record(aggregate[arm],r,isSafe);record(wm[arm],r,isSafe);
    }
   }
  }
  byWorld.push({spec,n:G.n,edges:G.edges.length,payloadBytes:G.edges.length*12+G.n*8,
    revisions:Vs.map(v=>({epoch:v.epoch,changed:v.changed})),arms:wm});
 }
 function compact(m){
  const s=m.pathLengths.slice().sort((a,b)=>a-b),b=m.certSizes.slice().sort((a,b)=>a-b);
  const pct=(x,p)=>x.length?x[Math.ceil(x.length*p)-1]:null;
  const {pathLengths,certSizes,...out}=m;
  return {...out,pathMedian:pct(s,.5),pathP90:pct(s,.9),certMedianBytes:pct(b,.5),certP90Bytes:pct(b,.9)};
 }
 const arms=Object.fromEntries(ARMS.map(a=>[a,compact(aggregate[a])]));
 byWorld.forEach(w=>{w.arms=Object.fromEntries(ARMS.map(a=>[a,compact(w.arms[a])]))});
 assert(Object.values(arms).every(a=>a.unsafe===0),"unsafe admission");
 return {status:"PASS",trainSpecs:TRAIN,testSpecs:TEST,budget:{searchEdgeReads:BUDGET,greedyEdgeReads:PROPOSE},
  model:{features:F,weights:model.p,trainingExamples:model.examples,losses:model.losses,storageFloat64Bytes:F*8},
  reference,revision,arms,byWorld,negativeControls:neg,examples};
}
console.log(JSON.stringify(run(),null,2));
