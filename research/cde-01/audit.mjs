// CDE-01: exact finite controls, no dependencies. Node >=18.
// This is a toy safety/proof-search model, independent of the PA checker.
function run() {
  const assert = (b, m) => { if (!b) throw Error(m); };
  const pop = x => { let c=0; for (;x;x&=x-1)c++; return c; };
  const subset = (a,b) => (a&b)===a;
  const policies=[];
  for(let n=1;n<=4;n++){
    const N=1<<n;
    let families=0,checks=0,unsafeAdmissions=0,rankChecks=0;
    for(let bits=1;bits<2**N;bits+=2){
      const safe=s=>((bits>>>s)&1)===1;
      let down=true;
      for(let s=1;s<N&&down;s++) if(safe(s))
        for(let b=1;b<N;b<<=1) if((s&b)&&!safe(s^b)){down=false;break;}
      if(!down)continue;
      families++;
      const minima=[];
      for(let s=1;s<N;s++) if(!safe(s)){
        let minimal=true;
        for(let b=1;b<N;b<<=1) if((s&b)&&!safe(s^b))minimal=false;
        if(minimal)minima.push(s);
      }
      const rank=Math.max(0,...minima.map(pop));
      for(let r=0;r<=n;r++){
        let exact=true;
        for(let s=0;s<N;s++){
          let local=true;
          for(let t=s;;t=(t-1)&s){
            if(pop(t)<=r&&!safe(t)){local=false;break;}
            if(t===0)break;
          }
          const expected=!minima.some(h=>pop(h)<=r&&subset(h,s));
          assert(local===expected,"minimal forbidden-set characterization");
          assert(!safe(s)||local,"false refusal for hereditary policy");
          if(local&&!safe(s)){exact=false;unsafeAdmissions++;}
          checks++;
        }
        assert(exact===(r>=rank),"rank equivalence");
        rankChecks++;
      }
    }
    policies.push({n,families,checks,rankChecks,unsafeAdmissions});
  }
  const capWitnesses=[];
  for(let r=1;r<=12;r++){
    // Independent actions consume one unit of a common capacity.
    // Every proper subset of r+1 requests is safe; their union is unsafe.
    const n=r+1, total=(1<<n)-1;
    let local=true;
    for(let t=total;;t=(t-1)&total){
      if(pop(t)<=r && pop(t)>r)local=false;
      if(t===0)break;
    }
    assert(local && pop(total)>r,"capacity witness");
    capWitnesses.push({r,agents:n,capacity:r,localAccept:local,globalAccept:false});
  }
  // Toy bounded certificate system: each symbol selects a rule that proves
  // its own atom if all prerequisite atoms were proved earlier.
  const A="abcdefgh";
  function check(rules, goal, budget, word){
    if(typeof word!=="string"||!word.length||word.length>budget)return false;
    let seen=new Set(),last=-1;
    for(const ch of word){
      const i=A.indexOf(ch);
      if(i<0||i>=rules.length||!rules[i].every(x=>seen.has(x)))return false;
      seen.add(i);last=i;
    }
    return last===goal;
  }
  function scan(rules,goal,budget){
    let checks=0,word=null;
    function rec(p,remain){
      if(!remain){checks++;if(check(rules,goal,budget,p)){word=p;return true;}return false;}
      for(let i=0;i<rules.length;i++)if(rec(p+A[i],remain-1))return true;
      return false;
    }
    for(let l=1;l<=budget;l++)if(rec("",l))break;
    return {word,checks};
  }
  function propose(rules,goal,budget){
    const seen=new Set(),active=new Set(),order=[];
    function visit(i){
      if(seen.has(i))return true;
      if(active.has(i))return false;
      active.add(i);
      for(const j of rules[i])if(!visit(j))return false;
      active.delete(i);seen.add(i);order.push(A[i]);return true;
    }
    if(!visit(goal))return {word:null,checks:0};
    const w=order.join("");
    return {word:check(rules,goal,budget,w)?w:null,checks:1};
  }
  let seed=0xcde0101;
  function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  let worlds=0,positive=0,negative=0,shortlexChecks=0,proposerChecks=0,invalidControls=0;
  const detail=[];
  for(let w=0;w<48;w++){
    const perm=Array.from({length:8},(_,i)=>i);
    for(let i=7;i>0;i--){const j=rng()%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
    const len=2+(w%4),budget=5,goal=perm[len-1],reachable=(w%3)!==0;
    const rules=Array.from({length:8},(_,i)=>[i]);
    rules[perm[0]]=reachable?[]:[perm[0]];
    for(let j=1;j<len;j++)rules[perm[j]]=[perm[j-1]];
    const a=scan(rules,goal,budget),b=propose(rules,goal,budget);
    assert((a.word!==null)===reachable,"shortlex oracle");
    assert((b.word!==null)===reachable,"proposer agreement");
    if(reachable){
      positive++;
      assert(a.word.length===len&&b.word.length===len,"minimal length");
      for(const bad of ["",b.word+"!",b.word.split("").reverse().join(""),b.word.slice(0,-1)]){
        assert(!check(rules,goal,budget,bad),"invalid certificate accepted");
        invalidControls++;
      }
    }else negative++;
    worlds++;shortlexChecks+=a.checks;proposerChecks+=b.checks;
    detail.push({world:w,goal,reachable,shortlexChecks:a.checks,proposerChecks:b.checks,shortest:a.word?.length??null});
  }
  return {status:"PASS",policies,capWitnesses,proofSearch:{worlds,positive,negative,shortlexChecks,proposerChecks,invalidControls,detail}};
}
const result=run();
console.log(JSON.stringify(result,null,2));
