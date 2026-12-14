// CDE-03: exact finite authorization quotients and independently checked certificates.
// Node >=18. No dependencies, model calls, network access or real authorization.
function run(){
  const assert=(p,m)=>{if(!p)throw Error(m)};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const bits=n=>Math.ceil(Math.log2(n));
  function make(events,initial,step,key){
    const states=[initial],index=new Map([[key(initial),0]]),rows=[];
    for(let s=0;s<states.length;s++){
      rows.push(events.map(a=>{
        const [o,t]=step(states[s],a),k=key(t);
        if(!index.has(k)){index.set(k,states.length);states.push(t)}
        return [o,index.get(k)];
      }));
    }
    return {events,states,rows};
  }
  function label(keys){
    const m=new Map();
    return keys.map(k=>{if(!m.has(k))m.set(k,m.size);return m.get(k)});
  }
  const count=c=>new Set(c).size;
  function refine(M){
    let c=M.states.map(()=>0),sizes=[1];
    for(;;){
      const next=label(M.rows.map((row,s)=>JSON.stringify([c[s],row.map(([o,t])=>[o,c[t]])])));
      if(count(next)===count(c))return {classes:next,sizes};
      c=next;sizes.push(count(c));
    }
  }
  function trace(M,s,w){
    const out=[];
    for(const a of w){const [o,t]=M.rows[s][a];out.push(o);s=t}
    return out.join("");
  }
  function witness(M,p,q){
    const queue=[[p,q,[]]],seen=new Set([p+":"+q]);
    for(let i=0;i<queue.length;i++){
      const [s,t,w]=queue[i];
      for(let a=0;a<M.events.length;a++){
        const [o,u]=M.rows[s][a],[v,z]=M.rows[t][a],nw=[...w,a];
        if(o!==v)return nw;
        if(u!==z&&!seen.has(u+":"+z)){seen.add(u+":"+z);queue.push([u,z,nw])}
      }
    }
    return null;
  }
  function certificate(M,c){
    const q=count(c),rep=range(q).map(i=>c.indexOf(i));
    const table=rep.map(s=>M.rows[s].map(([o,t])=>[o,c[t]]));
    const witnesses=[];
    for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){
      const w=witness(M,rep[i],rep[j]);
      assert(w!==null,"different classes with identical traces");
      witnesses.push([i,j,w]);
    }
    return {c,rep,table,witnesses};
  }
  function verify(M,K){
    const {c,rep,table,witnesses}=K,q=rep.length,A=M.events.length;
    if(!q||c.length!==M.states.length||table.length!==q||
      c.some(x=>!Number.isInteger(x)||x<0||x>=q))return false;
    if(rep.some((s,i)=>!Number.isInteger(s)||s<0||s>=c.length||c[s]!==i))return false;
    if(table.some(row=>row.length!==A||row.some(e=>!Array.isArray(e)||e.length!==2)))return false;
    for(let s=0;s<c.length;s++)for(let a=0;a<A;a++){
      const [o,t]=M.rows[s][a],r=table[c[s]][a];
      if(r[0]!==o||r[1]!==c[t])return false;
    }
    const seen=new Set();
    for(const [i,j,w] of witnesses){
      if(!Number.isInteger(i)||!Number.isInteger(j)||i<0||j>=q||i>=j||
        !Array.isArray(w)||!w.length||w.some(a=>!Number.isInteger(a)||a<0||a>=A))return false;
      const k=i+":"+j;
      if(seen.has(k)||trace(M,rep[i],w)===trace(M,rep[j],w))return false;
      seen.add(k);
    }
    return seen.size===q*(q-1)/2;
  }
  // Counterexample-guided observation learning. Signatures are learned from trace queries;
  // an independent all-transition validator certifies closure, not a statistical score.
  function learn(M){
    const tests=[],history=[1];let queries=0,c=M.states.map(()=>0);
    for(;;){
      let newWord=null;
      outer: for(let s=0;s<c.length;s++)for(let t=s+1;t<c.length;t++)if(c[s]===c[t]){
        for(let a=0;a<M.events.length;a++){
          const [o,u]=M.rows[s][a],[v,z]=M.rows[t][a];
          if(o!==v){newWord=[a];break outer}
          if(c[u]!==c[z]){
            const w=tests.find(w=>trace(M,u,w)!==trace(M,z,w));
            assert(w!==undefined,"different signatures without witness");
            newWord=[a,...w];break outer;
          }
        }
      }
      if(!newWord)return {c,tests,history,queries,maxWord:Math.max(0,...tests.map(w=>w.length))};
      tests.push(newWord);
      const next=label(M.states.map((_,i)=>JSON.stringify(tests.map(w=>{queries++;return trace(M,i,w)}))));
      assert(count(next)>count(c),"counterexample failed to refine");c=next;history.push(count(c));
    }
  }
  function samePartition(c,d){
    for(let i=0;i<c.length;i++)for(let j=0;j<i;j++)if((c[i]===c[j])!==(d[i]===d[j]))return false;
    return true;
  }
  // All counts are uniform over reachable state/event pairs, not deployment frequencies.
  function summaryStats(M,c){
    const groups=range(count(c)).map(()=>[]);
    c.forEach((g,s)=>groups[g].push(s));
    let ambiguous=0,nonclosed=0,denyFalse=0,allowUnsafe=0,conflicts=0;
    for(const group of groups)for(let a=0;a<M.events.length;a++){
      const os=group.map(s=>M.rows[s][a][0]),ns=group.map(s=>c[M.rows[s][a][1]]);
      if(new Set(os).size>1){ambiguous++;denyFalse+=os.filter(Boolean).length;allowUnsafe+=os.filter(o=>!o).length}
      if(new Set(ns).size>1)nonclosed++;
      if(new Set(os.map((o,i)=>o+":"+ns[i])).size>1)conflicts++;
    }
    return {classes:groups.length,bits:bits(groups.length),ambiguousCells:ambiguous,
      nonclosedCells:nonclosed,conflictingCells:conflicts,conservativeFalseDenials:denyFalse,optimisticUnsafeAdmissions:allowUnsafe};
  }
  const actions=[{p:"A",v:[1,0]},{p:"B",v:[1,0]},{p:"C",v:[1,0]},{p:"A",v:[0,1]},{p:"B",v:[0,1]},{p:"C",v:[1,1]}];
  const Cmask=(1<<2)|(1<<5),cap=[2,1];
  const totals=m=>actions.reduce((v,x,i)=>m&(1<<i)?[v[0]+x.v[0],v[1]+x.v[1]]:v,[0,0]);
  function resource(mode,batch){
    const masks=batch?range(63).map(i=>i+1):range(6).map(i=>1<<i);
    const events=[...masks.map(m=>({type:"take",m})),{type:"revoke"}];
    if(mode!=="irreversible")events.push({type:"regrant"});
    if(mode==="reusable")events.push(...range(6).map(i=>({type:"release",m:1<<i})));
    const M=make(events,{used:0,rev:0},(s,a)=>{
      if(a.type==="revoke")return [1,{...s,rev:1}];
      if(a.type==="regrant")return [1,{...s,rev:0}];
      if(a.type==="release")return s.used&a.m?[1,{...s,used:s.used^a.m}]:[0,s];
      const u=s.used|a.m,v=totals(u);
      const ok=!(s.used&a.m)&&!(s.rev&&(a.m&Cmask))&&v.every((n,i)=>n<=cap[i]);
      return ok?[1,{...s,used:u}]:[0,s];
    },s=>s.rev+":"+s.used);
    for(const s of M.states)assert(totals(s.used).every((n,i)=>n<=cap[i]),"unsafe reachable resource state");
    return M;
  }
  const main=[],certificates={};
  let certChecks=0,negativeControls=0;
  for(const mode of ["irreversible","regrant","reusable"])for(const batch of [false,true]){
    const M=resource(mode,batch),R=refine(M),L=learn(M),K=certificate(M,R.classes);
    assert(samePartition(R.classes,L.c),"learned quotient differs from refinement");
    assert(verify(M,K),"quotient certificate");
    certChecks+=M.states.length*M.events.length+K.witnesses.length;
    const clone=x=>JSON.parse(JSON.stringify(x));
    const bads=[];
    let b=clone(K);b.table[0][0][0]^=1;bads.push(b);
    b=clone(K);b.table[0][0][1]=(b.table[0][0][1]+1)%K.rep.length;bads.push(b);
    b=clone(K);b.c[0]=K.rep.length;bads.push(b);
    b=clone(K);b.witnesses.pop();bads.push(b);
    b=clone(K);b.witnesses[0][2]=[];bads.push(b);
    b=clone(K);b.witnesses.push(b.witnesses[0]);bads.push(b);
    for(const bad of bads){assert(!verify(M,bad),"forged certificate accepted");negativeControls++}
    const key=mode+(batch?"-batch":"-single");
    certificates[key]={events:M.events,states:M.states,...K};
    const summarize=fn=>summaryStats(M,label(M.states.map((s,i)=>JSON.stringify(fn(s,i)))));
    const baseline={
      totals:summarize(s=>totals(s.used)),
      totalsAndPolicy:summarize(s=>[totals(s.used),s.rev]),
      replayMask:summarize(s=>s.used),
      immediateOutput:summarize((s,i)=>M.rows[i].map(([o])=>o)),
      minimal:summaryStats(M,R.classes)
    };
    assert(baseline.minimal.conflictingCells===0,"quotient not closed");
    const maxWitness=Math.max(0,...K.witnesses.map(([, ,w])=>w.length));
    let delayed=null;
    for(const [i,j,w] of K.witnesses)if(w.length===maxWitness&&w.length>1){
      delayed={left:M.states[K.rep[i]],right:M.states[K.rep[j]],events:w.map(a=>M.events[a]),
        leftOutput:trace(M,K.rep[i],w),rightOutput:trace(M,K.rep[j],w)};break;
    }
    main.push({key,states:M.states.length,events:M.events.length,rawPackedBits:7,
      minBits:bits(K.rep.length),classes:K.rep.length,refinementSizes:R.sizes,
      witnessPairs:K.witnesses.length,maxWitness,delayed,
      learner:{tests:L.tests.length,maxWord:L.maxWord,traceQueries:L.queries,history:L.history},baseline});
  }
  const comb=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
  const unitFormula=(n,C)=>{let v=1n;for(let i=0;i<C;i++)v+=comb(n,i);return v};
  const bigBits=n=>n===1n?0:(n-1n).toString(2).length;
  function unit(n,C){return make(range(n),0,(s,i)=>!(s&(1<<i))&&pop(s)<C?[1,s|(1<<i)]:[0,s],String)}
  const unitCases=[];
  for(let n=1;n<=10;n++)for(let C=0;C<=n;C++){
    const M=unit(n,C),R=refine(M),expected=Number(unitFormula(n,C));
    assert(count(R.classes)===expected,"unit capacity quotient formula");
    unitCases.push({n,C,states:M.states.length,classes:expected,bits:bits(expected)});
  }
  const productCases=[];
  for(let a=0;a<=3;a++)for(let b=0;b<=4;b++){
    const M=make(range(7),0,(s,i)=>{
      let r=i<3?7:120,C=i<3?a:b;
      return !(s&(1<<i))&&pop(s&r)<C?[1,s|(1<<i)]:[0,s];
    },String);
    const q=count(refine(M).classes),expect=Number(unitFormula(3,a)*unitFormula(4,b));
    assert(q===expect,"independent product formula");productCases.push({a,b,states:M.states.length,classes:q});
  }
  const scaling=[[32,4],[64,8],[128,16],[256,16],[1024,8],[1024,64],[1024,1024]].map(([n,C])=>{
    const q=unitFormula(n,C);return {n,C,q:q.toString(),minimumBits:bigBits(q),bitmapBits:n};
  });
  // A finite time-lock gives a depth counterexample with the exact same immediate outputs.
  const countdown=[];
  for(const n of [2,4,8,16,32]){
    const M=make(["tick","request"],n,(s,e)=>e==="tick"?[1,Math.max(0,s-1)]:[s===0?1:0,s],String);
    const R=refine(M),L=learn(M),K=certificate(M,R.classes),w=witness(M,0,1);
    assert(count(R.classes)===n+1&&w.length===n&&verify(M,K)&&samePartition(R.classes,L.c),"countdown horizon theorem");
    countdown.push({n,states:n+1,classes:count(R.classes),maxWitness:Math.max(...K.witnesses.map(x=>x[2].length)),
      initialPairWord:w.map(a=>M.events[a]),learnerTests:L.tests.length,learnerMaxWord:L.maxWord});
  }
  return {status:"PASS",main,certChecks,negativeControls,unitCases,productCases,scaling,countdown,certificates};
}
console.log(JSON.stringify(run(),null,2));
