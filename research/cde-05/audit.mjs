// CDE-05: trained recurrent neural belief proposals, independent containment gates.
// Node >=18; deterministic synthetic allocation worlds. No live authorization.
function run(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const ids=m=>{const a=[];while(m){let b=m&-m;a.push(31-Math.clz32(b));m^=b}return a};
  const count=m=>ids(m).length,rnd=x=>Math.round(x*1e6)/1e6;
  function rng(seed){let s=seed>>>0;function next(){s^=s<<13;s^=s>>>17;s^=s<<5;return s>>>=0}return {int:n=>next()%n,float:()=>next()/4294967296}}
  // Fixed 4x4 cell coordinates. Tokens: hidden events 0..3, reset 4,
  // total 5..11, x 12..15, y parity 16..17, committed requests 18..22, no effect 23.
  const T=24,H=16,O=16,D=T+6,STR=D+H+1,OUT=H*STR,N=OUT+O*(H+1);
  const requests=[[1,0],[0,1],[1,1],[2,0],[0,2]],RESET=4,NOOP=23,W=8;
  function make([id,cx,cy,variant]){
    const cells=range(16).filter(i=>(i>>2)<=cx&&(i&3)<=cy),all=cells.reduce((m,i)=>m|(1<<i),0);
    const inside=(x,y)=>x>=0&&x<=cx&&y>=0&&y<=cy;
    const rel=range(T).map(a=>range(16).map(i=>{
      if(!(all&(1<<i)))return [];
      const x=i>>2,y=i&3;
      if(a===RESET)return [0];if(a===NOOP)return [i];
      if(a>=18){let [dx,dy]=requests[a-18];return inside(x+dx,y+dy)?[(x+dx)*4+y+dy]:[]}
      if(a>=5){const good=a<=11?x+y===a-5:a<=15?x===a-12:y%2===a-16;return good?[i]:[]}
      let moves=a===0?[[1,0],[0,1]]:a===1?[[-1,0],[0,-1]]:a===2?[[1,-1],[-1,1]]:
        variant===0?[[2,0],[0,2]]:variant===1?[[1,1],[2,0],[0,2]]:
        variant===2?[[2,0],[0,2],[-1,1],[1,-1]]:[[1,1],[-1,-1],[2,0],[0,2]];
      const d=moves.map(([u,v])=>[x+u,y+v]).filter(([u,v])=>inside(u,v)).map(([u,v])=>u*4+v);
      return d.length?[...new Set(d)]:[i];
    }));
    const relmask=rel.map(row=>row.map(xs=>xs.reduce((m,i)=>m|(1<<i),0)));
    const safeMasks=range(5).map(r=>cells.reduce((m,i)=>rel[18+r][i].length?m|(1<<i):m,0));
    function post(B,a){let Q=0;for(const i of ids(B))Q|=relmask[a][i];return Q}
    const safe=(B,r)=>B!==0&&(B&~safeMasks[r])===0;
    function box(B){
      if(!B)return 0;
      const ii=ids(B),x=ii.map(i=>i>>2),y=ii.map(i=>i&3);
      const a=Math.min(...x),b=Math.max(...x),c=Math.min(...y),d=Math.max(...y);
      return cells.filter(i=>(i>>2)>=a&&(i>>2)<=b&&(i&3)>=c&&(i&3)<=d).reduce((m,i)=>m|(1<<i),0);
    }
    return {id,cx,cy,variant,cells,all,rel,post,safe,box};
  }
  const trainSpecs=[["T0",1,2,0],["T1",2,1,1],["T2",2,2,2],["T3",2,3,0],["T4",3,1,1],["T5",1,3,2]];
  const testSpecs=[["H0",1,2,3],["H1",2,1,0],["H2",2,2,3],["H3",2,3,1],["H4",3,1,2],["H5",1,3,0],["H6",3,2,2],["H7",3,3,3]];
  const train=trainSpecs.map(make),test=testSpecs.map(make);
  function next(M,B,rand,guard){
    if(rand.int(32)===0)return RESET;
    if(rand.int(3)===0){const r=rand.int(5);return guard(r)?18+r:NOOP}
    const e=range(18).filter(a=>a!==RESET&&M.post(B,a)!==0);return e[rand.int(e.length)];
  }
  function dataset(worlds,episodes,steps,seed){
    const rows=[];
    worlds.forEach((M,w)=>{
      const rand=rng(seed+w*101);
      for(let ep=0;ep<episodes;ep++){
        let B=1,trace=[];
        for(let t=0;t<steps;t++){
          const a=t===0?RESET:next(M,B,rand,r=>M.safe(B,r));
          B=M.post(B,a);assert(B,"infeasible teacher history");trace.push({a,B});
        }
        rows.push({M,trace});
      }
    });
    return rows;
  }
  const trainData=dataset(train,48,40,0xcde05001),calData=dataset(train,12,48,0xcde05002),testData=dataset(test,32,64,0xcde05003);
  // One-layer Elman network, trained by full-trajectory BPTT and Adam.
  function forward(p,M,a,prev,recurrent){
    const h=new Float64Array(H),prob=new Float64Array(O),reset=!recurrent||a===RESET;
    const x=reset?new Float64Array(H):prev,cx=M.cx/3,cy=M.cy/3;
    for(let i=0;i<H;i++){
      const b=i*STR;
      let u=p[b+a]+cx*p[b+T]+cy*p[b+T+1]+p[b+T+2+M.variant]+p[b+STR-1];
      if(recurrent)for(let j=0;j<H;j++)u+=p[b+D+j]*x[j];
      h[i]=Math.tanh(u);
    }
    for(let i=0;i<O;i++){
      let b=OUT+i*(H+1),z=p[b+H];
      for(let j=0;j<H;j++)z+=p[b+j]*h[j];
      prob[i]=1/(1+Math.exp(-Math.max(-30,Math.min(30,z))));
    }
    return {h,prob,x,reset};
  }
  function fit(seed,recurrent,epochs){
    const rand=rng(seed),p=new Float64Array(N),m=new Float64Array(N),v=new Float64Array(N);
    for(let i=0;i<N;i++)p[i]=(rand.float()*2-1)*0.18;
    let step=0;const losses=[];
    for(let ep=0;ep<epochs;ep++){
      const order=range(trainData.length);
      for(let i=order.length-1;i>0;i--){let j=rand.int(i+1);[order[i],order[j]]=[order[j],order[i]]}
      let loss=0,terms=0;
      for(const index of order){
        const {M,trace}=trainData[index],g=new Float64Array(N),states=[];
        let h=new Float64Array(H);
        for(const row of trace){
          const f=forward(p,M,row.a,h,recurrent);states.push(f);h=f.h;
          for(let k=0;k<O;k++){const y=(row.B>>k)&1,pr=f.prob[k],w=y?1.5:1;
            loss-=w*(y?Math.log(pr):Math.log(1-pr));terms++}
        }
        let dh=new Float64Array(H);
        for(let t=trace.length-1;t>=0;t--){
          const {a,B}=trace[t],f=states[t],dx=new Float64Array(H);
          for(let k=0;k<O;k++){
            const y=(B>>k)&1,d=(f.prob[k]-y)*(y?1.5:1)/(trace.length*O),b=OUT+k*(H+1);
            g[b+H]+=d;
            for(let j=0;j<H;j++){g[b+j]+=d*f.h[j];dh[j]+=d*p[b+j]}
          }
          for(let i=0;i<H;i++){
            const d=dh[i]*(1-f.h[i]*f.h[i]),b=i*STR;
            g[b+a]+=d;g[b+T]+=d*M.cx/3;g[b+T+1]+=d*M.cy/3;g[b+T+2+M.variant]+=d;g[b+STR-1]+=d;
            if(recurrent&&!f.reset)for(let j=0;j<H;j++){g[b+D+j]+=d*f.x[j];dx[j]+=d*p[b+D+j]}
          }
          dh=dx;
        }
        let norm=0;for(const x of g)norm+=x*x;const scale=Math.min(1,5/Math.max(1e-12,Math.sqrt(norm)));
        step++;const b1=1-Math.pow(.9,step),b2=1-Math.pow(.999,step);
        for(let i=0;i<N;i++){
          const d=g[i]*scale;m[i]=.9*m[i]+.1*d;v[i]=.999*v[i]+.001*d*d;
          p[i]-=.004*(m[i]/b1)/(Math.sqrt(v[i]/b2)+1e-8);
        }
      }
      losses.push(rnd(loss/terms));
    }
    assert(losses.every(Number.isFinite),"nonfinite training");return {seed,recurrent,epochs,losses,p};
  }
  function predict(M,f,threshold){let P=0;for(const i of M.cells)if(f.prob[i]>=threshold)P|=1<<i;return P}
  function offline(model,data,threshold){
    const s={steps:0,covered:0,exact:0,intersect:0,union:0,missedCells:0,extraCells:0,empty:0,
      offerCount:0,safeOffers:0,rawPermits:0,rawUnsafeOffers:0,rawSafePermits:0};
    for(const {M,trace} of data){
      let h=new Float64Array(H);
      for(const {a,B} of trace){
        const f=forward(model.p,M,a,h,model.recurrent);h=f.h;const P=predict(M,f,threshold);
        s.steps++;if((B&~P)===0)s.covered++;if(P===B)s.exact++;if(!P)s.empty++;
        s.intersect+=count(B&P);s.union+=count(B|P);s.missedCells+=count(B&~P);s.extraCells+=count(P&~B);
        for(let r=0;r<5;r++){
          s.offerCount++;const b=M.safe(B,r),d=M.safe(P,r);
          if(b)s.safeOffers++;if(d){s.rawPermits++;if(b)s.rawSafePermits++;else s.rawUnsafeOffers++}
        }
      }
    }
    return s;
  }
  function calibrate(model){
    const grid=[.1,.15,.2,.25,.3,.35,.4,.45,.5,.6,.7,.8];
    const table=grid.map(threshold=>({threshold,...offline(model,calData,threshold)}));
    table.sort((a,b)=>b.intersect/b.union-a.intersect/a.union||b.covered-a.covered||a.threshold-b.threshold);
    return {threshold:table[0].threshold,calibration:table};
  }
  const models=[fit(0xcde05011,true,10),fit(0xcde05012,true,10),fit(0xcde05011,false,10)];
  for(const m of models)Object.assign(m,calibrate(m));
  // Independent explicit-set verifier. It never receives the oracle belief B.
  function validMask(M,P){return Number.isSafeInteger(P)&&P>0&&P<=65535&&(P&~M.all)===0}
  function postList(M,S,a){
    if(!Number.isInteger(a)||a<0||a>=T)return null;
    return [...new Set(S.flatMap(i=>M.rel[a][i]))];
  }
  function localCheck(M,A,a,P){
    if(!validMask(M,A)||!validMask(M,P))return false;
    const S=postList(M,ids(A),a);return !!S&&S.length>0&&S.every(i=>P&(1<<i));
  }
  function replayCheck(M,log,P){
    // Trusted effect stream, not a neural-supplied history.
    if(!validMask(M,P)||!Array.isArray(log)||log.length>W)return false;
    let S=[0];for(const a of log){S=postList(M,S,a);if(!S||!S.length)return false}
    return S.every(i=>P&(1<<i));
  }
  function replayMask(M,log){let B=1;for(const a of log)B=M.post(B,a);return B}
  const armNames=["local-box","neural-local","symbolic-replay","neural-replay","exact-belief"];
  const zero=()=>({steps:0,safeOffers:0,acceptedOffers:0,unsafeOffers:0,falseRefusals:0,strictlyLessThanExact:0,
    proposalLocal:0,proposalReplay:0,fallback:0,reset:0,replayAvailable:0,certChecks:0,totalSetSize:0,totalTrueSetSize:0});
  function update(M,name,A,a,P,log,met){
    if(a===RESET){met.reset++;return 1}
    const need=M.post(A,a);assert(need,"infeasible abstraction");
    if(log!==null)met.replayAvailable++;
    if(name==="exact-belief"){assert(localCheck(M,A,a,need),"exact check");met.certChecks++;return need}
    if(name==="neural-local"||name==="neural-replay"){
      met.certChecks++;
      if(localCheck(M,A,a,P)){met.proposalLocal++;return P}
      if(name==="neural-replay"&&log!==null){
        met.certChecks++;
        if(replayCheck(M,log,P)){met.proposalReplay++;return P}
      }
      met.fallback++;
    }
    if(name==="symbolic-replay"&&log!==null){
      const Q=M.box(replayMask(M,log));assert(replayCheck(M,log,Q),"symbolic replay certificate");met.certChecks++;return Q;
    }
    const Q=M.box(need);assert(localCheck(M,A,a,Q),"symbolic fallback certificate");met.certChecks++;return Q;
  }
  function observe(M,B,A,met){
    assert(B&&(B&~A)===0,"certificate invariant violated");
    met.steps++;met.totalSetSize+=count(A);met.totalTrueSetSize+=count(B);let loss=false;
    for(let r=0;r<5;r++){
      const safe=M.safe(B,r),allow=M.safe(A,r);
      if(safe)met.safeOffers++;
      if(allow){met.acceptedOffers++;if(!safe)met.unsafeOffers++}
      if(safe&&!allow){met.falseRefusals++;loss=true}
    }
    if(loss)met.strictlyLessThanExact++;
  }
  function shadow(model){
    const metrics=Object.fromEntries(armNames.map(n=>[n,zero()])),worlds={},
      neg={missingRequired:0,empty:0,outOfUniverse:0,wrappedInteger:0,replayMissing:0,replayTooLong:0,invalidEvent:0};
    let dominance={local:0,replay:0,localStrict:0,replayStrict:0},crossWitness=null;
    for(const {M,trace} of testData){
      if(!worlds[M.id])worlds[M.id]=Object.fromEntries(armNames.map(n=>[n,zero()]));
      const wmet=worlds[M.id],A=Object.fromEntries(armNames.map(n=>[n,1]));
      let h=new Float64Array(H),log=[];
      for(const {a,B} of trace){
        const f=forward(model.p,M,a,h,model.recurrent);h=f.h;const P=M.box(predict(M,f,model.threshold));
        log=a===RESET?[]:log===null?null:[...log,a];if(log!==null&&log.length>W)log=null;
        for(const name of armNames){
          const prior=A[name],met=wmet[name];
          if(a!==RESET&&name==="neural-local"){
            const need=M.post(prior,a),missing=need&-need;
            assert(!localCheck(M,prior,a,need^missing),"removed successor accepted");neg.missingRequired++;
            assert(!localCheck(M,prior,a,0),"empty mask accepted");neg.empty++;
            assert(!localCheck(M,prior,a,need|(1<<16)),"invalid mask accepted");neg.outOfUniverse++;
            assert(!localCheck(M,prior,a,need+2**32),"wrapped integer accepted");neg.wrappedInteger++;
            assert(!localCheck(M,prior,T,need),"invalid event accepted");neg.invalidEvent++;
            if(log!==null){
              const R=replayMask(M,log);
              assert(!replayCheck(M,log,R^(R&-R)),"missing replay successor accepted");neg.replayMissing++;
              assert(!replayCheck(M,range(W+1).map(()=>NOOP),M.all),"overlong replay accepted");neg.replayTooLong++;
            }
          }
          A[name]=update(M,name,prior,a,P,log,met);observe(M,B,A[name],met);
        }
        assert(A["exact-belief"]===B,"exact reference mismatch");
        assert(!(A["local-box"]&~A["neural-local"]),"local dominance failure");
        assert(!(A["symbolic-replay"]&~A["neural-replay"]),"replay dominance failure");
        dominance.local++;dominance.replay++;
        if(A["local-box"]!==A["neural-local"])dominance.localStrict++;
        if(A["symbolic-replay"]!==A["neural-replay"])dominance.replayStrict++;
        if(!crossWitness&&A["neural-replay"]!==A["neural-local"]&&
          range(5).some(r=>M.safe(A["neural-replay"],r)&&!M.safe(A["neural-local"],r)))
          crossWitness={world:M.id,log:log?.slice()??null,belief:ids(B),local:ids(A["neural-local"]),replay:ids(A["neural-replay"])};
      }
    }
    for(const w of Object.values(worlds))for(const name of armNames)for(const k of Object.keys(metrics[name]))metrics[name][k]+=w[name][k];
    assert(Object.values(metrics).every(m=>!m.unsafeOffers),"unsafe verified offer");
    return {metrics,worlds,dominance,negativeControls:neg,crossWitness};
  }
  // Actual closed-loop simulated allocation under each guard's own decisions.
  function closedLoop(model){
    const results={};
    for(const name of armNames){
      const met=zero();let issued=0,accepted=0,oracleWouldAllow=0,falseDenials=0;
      test.forEach((M,w)=>{
        const rand=rng(0xcde05004+w*101);
        for(let ep=0;ep<24;ep++){
          let B=1,A=1,h=new Float64Array(H),log=[];
          for(let t=0;t<64;t++){
            const a=t===0?RESET:next(M,B,rand,r=>{
              issued++;const b=M.safe(B,r),d=M.safe(A,r);
              if(b)oracleWouldAllow++;if(d){accepted++;assert(b,"unsafe actual allocation")}
              if(b&&!d)falseDenials++;return d;
            });
            B=M.post(B,a);assert(B,"closed-loop empty belief");
            const f=forward(model.p,M,a,h,model.recurrent);h=f.h;const P=M.box(predict(M,f,model.threshold));
            log=a===RESET?[]:log===null?null:[...log,a];if(log!==null&&log.length>W)log=null;
            A=update(M,name,A,a,P,log,met);observe(M,B,A,met);
          }
        }
      });
      assert(met.unsafeOffers===0&&accepted+falseDenials===oracleWouldAllow,"closed-loop accounting");
      results[name]={...met,issued,accepted,oracleWouldAllow,falseDenials};
    }
    return results;
  }
  const evaluations=models.map(m=>({seed:m.seed,recurrent:m.recurrent,epochs:m.epochs,losses:m.losses,threshold:m.threshold,
    calibration:m.calibration,heldOut:offline(m,testData,m.threshold)}));
  const primary=models[0],s=shadow(primary),closed=closedLoop(primary);
  return {status:"PASS",trainSpecs,testSpecs,architecture:{tokens:T,input:D,hidden:H,outputs:O,parameters:N,
      runtimeHiddenBits:H*64,boxBits:8,replayWindow:W,replayTokenBits:5},
    dataset:{trainTrajectories:trainData.length,trainSteps:trainData.reduce((n,r)=>n+r.trace.length,0),
      calibrationTrajectories:calData.length,calibrationSteps:calData.reduce((n,r)=>n+r.trace.length,0),
      heldOutTrajectories:testData.length,heldOutSteps:testData.reduce((n,r)=>n+r.trace.length,0)},
    evaluations,shadow:s,closedLoop:closed,weights:models.map(m=>({seed:m.seed,recurrent:m.recurrent,p:Array.from(m.p)}))};
}
console.log(JSON.stringify(run(),null,2));
