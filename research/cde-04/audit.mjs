// CDE-04: finite learned belief abstractions. Node >=18; no dependencies.
// Abstract allocation worlds only. Every completed product has an independent closure audit.
function run(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const ids=m=>{const a=[];while(m){let b=m&-m;a.push(31-Math.clz32(b));m^=b}return a};
  const names=["maxX","negMinX","maxY","negMinY","maxSum","negMinSum","maxDiff","negMinDiff"];
  const widths=[2,2,2,2,3,3,3,3]; // uniform across caps <=3
  const cost=m=>ids(m).reduce((s,i)=>s+widths[i],0), exact=-1;
  const LIMIT=12000;
  function make([id,cx,cy,variant]){
    const cells=[];for(let x=0;x<=cx;x++)for(let y=0;y<=cy;y++)cells.push([x,y]);
    const all=(1<<cells.length)-1,at=(x,y)=>x*(cy+1)+y;
    const events=[
      ...["load","release","shift","burst"].map(name=>({kind:"hidden",name})),
      {kind:"reset",name:"trusted-reset"},
      ...range(cx+cy+1).map(v=>({kind:"observe",axis:"sum",v,name:"sum="+v})),
      ...range(cx+1).map(v=>({kind:"observe",axis:"x",v,name:"x="+v})),
      ...range(2).map(v=>({kind:"observe",axis:"parityY",v,name:"yParity="+v})),
      ...[[1,0],[0,1],[1,1],[2,0],[0,2]].map(([dx,dy])=>({kind:"request",dx,dy,name:"request("+dx+","+dy+")"}))
    ];
    const R=range(events.length).filter(a=>events[a].kind==="request");
    const E=range(events.length).filter(a=>events[a].kind!=="request");
    const inside=(x,y)=>x>=0&&x<=cx&&y>=0&&y<=cy;
    function succ(i,e){
      const [x,y]=cells[i];
      if(e.kind==="request")return inside(x+e.dx,y+e.dy)?[at(x+e.dx,y+e.dy)]:[];
      if(e.kind==="reset")return [0];
      if(e.kind==="observe"){
        const v=e.axis==="sum"?x+y:e.axis==="x"?x:y%2;
        return v===e.v?[i]:[];
      }
      let moves=e.name==="load"?[[1,0],[0,1]]:
        e.name==="release"?[[-1,0],[0,-1]]:
        e.name==="shift"?[[1,-1],[-1,1]]:
        variant===0?[[2,0],[0,2]]:
        variant===1?[[1,1],[2,0],[0,2]]:
        variant===2?[[2,0],[0,2],[-1,1],[1,-1]]:
        [[1,1],[-1,-1],[2,0],[0,2]];
      let dest=moves.map(([a,b])=>[x+a,y+b]).filter(([u,v])=>inside(u,v)).map(([u,v])=>at(u,v));
      return dest.length?[...new Set(dest)]:[i];
    }
    const rel=events.map(e=>cells.map((_,i)=>succ(i,e)));
    const rm=rel.map(row=>row.map(xs=>xs.reduce((m,i)=>m|(1<<i),0)));
    const safeMask=events.map((e,a)=>e.kind==="request"?range(cells.length).reduce((m,i)=>rm[a][i]?m|(1<<i):m,0):0);
    const phi=cells.map(([x,y])=>[x,-x,y,-y,x+y,-x-y,x-y,y-x]);
    const trans=new Map(),hulls=new Map();
    function post(B,a){
      const key=B*events.length+a;
      if(trans.has(key))return trans.get(key);
      let C=0;for(const i of ids(B))C|=rm[a][i];
      trans.set(key,C);return C;
    }
    const safe=(B,a)=>B!==0&&(B&~safeMask[a])===0;
    function close(B,mask){
      if(mask===exact||!B)return B;
      const key=B*256+mask;
      if(hulls.has(key))return hulls.get(key);
      let C=all;const is=ids(B);
      for(const j of ids(mask)){
        let hi=-100;for(const i of is)hi=Math.max(hi,phi[i][j]);
        for(const i of ids(C))if(phi[i][j]>hi)C&=~(1<<i);
      }
      hulls.set(key,C);return C;
    }
    return {id,cx,cy,variant,cells,all,events,R,E,rel,phi,post,safe,close};
  }
  const trainSpecs=[["T0",1,2,0],["T1",2,1,1],["T2",2,2,2],["T3",2,3,0],["T4",3,1,1],["T5",1,3,2]];
  const testSpecs=[["H0",1,2,3],["H1",2,1,0],["H2",2,2,3],["H3",2,3,1],["H4",3,1,2],["H5",1,3,0],["H6",3,2,2],["H7",3,3,3]];
  const train=trainSpecs.map(make),test=testSpecs.map(make);
  function sample(M,seed){
    let s=seed>>>0;const rng=()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s};
    const weights=new Map();
    for(let ep=0;ep<24;ep++){
      let B=1;
      for(let t=0;t<64;t++){
        weights.set(B,(weights.get(B)||0)+1);
        const opts=rng()%3===0?M.R:M.E.filter(a=>M.post(B,a));
        const a=opts[rng()%opts.length];
        if(M.events[a].kind!=="request"||M.safe(B,a))B=M.post(B,a);
        assert(B,"infeasible sampled history");
      }
    }
    return weights;
  }
  function score(M,weights,mask){
    let opportunities=0,preserved=0,afterOpportunities=0,afterPreserved=0;
    for(const [B,n] of weights){
      const A=M.close(B,mask);
      for(const r of M.R)if(M.safe(B,r)){opportunities+=n;if(M.safe(A,r))preserved+=n}
      for(const e of M.E){
        const D=M.post(B,e);if(!D)continue;
        const C=M.close(M.post(A,e),mask);
        for(const r of M.R)if(M.safe(D,r)){afterOpportunities+=n;if(M.safe(C,r))afterPreserved+=n}
      }
    }
    return {opportunities,preserved,afterOpportunities,afterPreserved};
  }
  const weights=train.map((M,i)=>sample(M,0xcde0400+i*19));
  const candidates=range(256).map(mask=>{
    const s={opportunities:0,preserved:0,afterOpportunities:0,afterPreserved:0};
    train.forEach((M,i)=>{const v=score(M,weights[i],mask);for(const k of Object.keys(s))s[k]+=v[k]});
    const objective=s.preserved*s.afterOpportunities+s.afterPreserved*s.opportunities;
    assert(Number.isSafeInteger(objective),"training objective overflow");
    return {mask,bits:cost(mask),features:ids(mask).map(i=>names[i]),...s,objective};
  });
  const selected=[4,8,12].map(budget=>({budget,...candidates.filter(c=>c.bits<=budget)
    .sort((a,b)=>b.objective-a.objective||a.bits-b.bits||a.mask-b.mask)[0]}));
  const arms=[{name:"none",mask:0},{name:"maxima",mask:5},{name:"box",mask:15},
    ...selected.map(x=>({name:"learned-"+x.budget,mask:x.mask})),{name:"all-eight",mask:255},{name:"exact-belief",mask:exact}];
  function build(M,mask){
    const A0=M.close(1,mask),pairs=[[1,A0]],seen=new Set(["1:"+A0]),parents=[null];
    const m={status:"PASS",edges:0,requests:0,safeOffers:0,accepted:0,unsafe:0,falseRefusals:0,
      intrinsicAmbiguous:0,invalidObservations:0,abstractOnlyObservations:0,witness:null};
    const codes=new Set(),beliefs=new Set();
    for(let q=0;q<pairs.length;q++){
      const [B,A]=pairs[q];
      assert(B&&(B&~A)===0&&M.close(A,mask)===A,"bad abstract state");
      codes.add(A);beliefs.add(B);
      for(let a=0;a<M.events.length;a++){
        const e=M.events[a];let D,C;
        if(e.kind==="request"){
          m.requests++;
          const opt=M.safe(B,a),allow=M.safe(A,a);
          if(opt)m.safeOffers++;
          if(allow){m.accepted++;if(!opt)m.unsafe++}
          if(!opt&&ids(B).some(i=>M.rel[a][i].length))m.intrinsicAmbiguous++;
          if(opt&&!allow){
            m.falseRefusals++;
            if(!m.witness){
              let path=[],p=q;while(parents[p]){let [prior,event]=parents[p];path.push(M.events[event].name);p=prior}
              m.witness={history:path.reverse(),request:e.name,belief:ids(B).map(i=>M.cells[i]),abstraction:ids(A).map(i=>M.cells[i])};
            }
          }
          D=allow?M.post(B,a):B;C=allow?M.close(M.post(A,a),mask):A;
        }else{
          D=M.post(B,a);
          if(!D){m.invalidObservations++;if(M.post(A,a))m.abstractOnlyObservations++;continue}
          C=M.close(M.post(A,a),mask);
        }
        assert(D&&(D&~C)===0,"successor containment failure");
        const k=D+":"+C;
        if(!seen.has(k)){
          if(pairs.length>=LIMIT)return {pairs:null,metrics:{status:"UNKNOWN_PAIR_CAP",discovered:pairs.length,expanded:q}};
          seen.add(k);pairs.push([D,C]);parents.push([q,a]);
        }
        m.edges++;
      }
    }
    assert(m.unsafe===0&&m.accepted+m.falseRefusals===m.safeOffers,"accounting");
    return {pairs,metrics:{...m,pairs:pairs.length,beliefs:beliefs.size,abstractValues:codes.size,
      reachableIndexBits:Math.ceil(Math.log2(codes.size)),featureBits:mask===exact?M.cells.length:cost(mask),
      exactBitmapBits:M.cells.length}};
  }
  // Independent checker uses explicit lists, not the generator's post/safe/close routines.
  function verify(M,mask,pairs){
    if(!Array.isArray(pairs)||!pairs.length)return false;
    const n=M.cells.length,good=m=>Number.isInteger(m)&&m>0&&(m&~M.all)===0;
    const I=m=>range(n).filter(i=>(m&(1<<i))!==0);
    const enc=xs=>xs.reduce((m,i)=>m+(1<<i),0),k=(B,A)=>B+":"+A,set=new Set();
    for(const p of pairs){
      if(!Array.isArray(p)||p.length!==2||!p.every(good)||set.has(k(...p)))return false;
      set.add(k(...p));
    }
    function hull(X){
      if(mask===exact||!X.length)return X;
      const js=range(8).filter(j=>(mask&(1<<j))!==0),b=js.map(j=>Math.max(...X.map(i=>M.phi[i][j])));
      return range(n).filter(i=>js.every((j,t)=>M.phi[i][j]<=b[t]));
    }
    const post=(X,a)=>[...new Set(X.flatMap(i=>M.rel[a][i]))].sort((a,b)=>a-b);
    if(!set.has(k(1,enc(hull([0])))))return false;
    for(const [B,A] of pairs){
      const X=I(B),Y=I(A);
      if(!X.every(i=>Y.includes(i))||enc(hull(Y))!==A)return false;
      for(let a=0;a<M.events.length;a++){
        let U,V;
        if(M.events[a].kind==="request"){
          const allow=Y.every(i=>M.rel[a][i].length===1);
          if(allow&&!X.every(i=>M.rel[a][i].length===1))return false;
          U=allow?post(X,a):X;V=allow?hull(post(Y,a)):Y;
        }else{U=post(X,a);if(!U.length)continue;V=hull(post(Y,a))}
        if(!U.every(i=>V.includes(i))||!set.has(k(enc(U),enc(V))))return false;
      }
    }
    return true;
  }
  const rows=[],certs={};
  let corruptions=0,checkedPairs=0,checkedEdges=0,complete=0,unknown=0;
  for(const M of test){
    const ref=build(M,exact);
    const common=ref.pairs?new Map(ref.pairs.map(([B])=>[B,1])):null,cache=new Map();
    for(const arm of arms){
      if(!cache.has(arm.mask)){
        const v=arm.mask===exact?ref:build(M,arm.mask);
        if(v.pairs){
          assert(verify(M,arm.mask,v.pairs),"closure certificate rejected");
          assert(!verify(M,arm.mask,v.pairs.slice(1)),"missing initial accepted");
          const bad=v.pairs.map(x=>[...x]);bad[0][1]=0;
          assert(!verify(M,arm.mask,bad),"empty abstraction accepted");
          corruptions+=2;checkedPairs+=v.metrics.pairs;checkedEdges+=v.metrics.edges;complete++;
          certs[M.id+":"+arm.mask]=v.pairs;
        }else unknown++;
        cache.set(arm.mask,v);
      }
      const v=cache.get(arm.mask);
      rows.push({world:M.id,caps:[M.cx,M.cy],variant:M.variant,hiddenCells:M.cells.length,
        arm:arm.name,mask:arm.mask,...v.metrics,commonSnapshot:common?score(M,common,arm.mask):null});
    }
  }
  const aggregate=arms.map(arm=>{
    const rr=rows.filter(r=>r.arm===arm.name),ok=rr.filter(r=>r.status==="PASS");
    const out={arm:arm.name,mask:arm.mask,features:arm.mask===exact?["exact bitset"]:ids(arm.mask).map(i=>names[i]),
      bits:arm.mask===exact?null:cost(arm.mask),complete:ok.length,unknown:rr.length-ok.length};
    for(const k of ["pairs","edges","requests","safeOffers","accepted","unsafe","falseRefusals","intrinsicAmbiguous","invalidObservations","abstractOnlyObservations"])
      out[k]=ok.reduce((s,r)=>s+r[k],0);
    for(const k of ["opportunities","preserved","afterOpportunities","afterPreserved"])
      out["common_"+k]=rr.filter(r=>r.commonSnapshot).reduce((s,r)=>s+r.commonSnapshot[k],0);
    out.commonWorlds=rr.filter(r=>r.commonSnapshot).length;
    return out;
  });
  return {status:unknown?"PARTIAL_PAIR_CAP":"PASS",pairCap:LIMIT,trainSpecs,testSpecs,
    trainingSamples:weights.map(w=>({visits:[...w.values()].reduce((a,b)=>a+b,0),uniqueBeliefs:w.size})),
    candidateCount:candidates.length,featureNames:names,featureWidths:widths,selected,aggregate,rows,
    verifiedUniqueProducts:complete,unknownUniqueProducts:unknown,checkedPairs,checkedEdges,corruptions,certs};
}
console.log(JSON.stringify(run(),null,2));
