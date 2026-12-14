// CDE-02: finite safety-state controls and restricted upstream wire-format comparison port.
// Node 18+; pure JS; no network, packages, real permissions, or deployment.
function run(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const acts=[{id:0,p:"A",v:[1,0]},{id:1,p:"B",v:[1,0]},{id:2,p:"C",v:[1,0]},
    {id:3,p:"A",v:[0,1]},{id:4,p:"B",v:[0,1]},{id:5,p:"C",v:[1,1]}];
  const N=1<<acts.length, cap=[2,1];
  const set=m=>acts.filter(a=>m&(1<<a.id));
  const total=xs=>[xs.reduce((s,a)=>s+a.v[0],0),xs.reduce((s,a)=>s+a.v[1],0)];
  const key=s=>s.epoch+":"+s.used;
  const equal=(a,b)=>a.id===b.id&&a.p===b.p&&a.v[0]===b.v[0]&&a.v[1]===b.v[1];
  const permitted=(s,a)=>s.epoch===0||a.p!=="C";
  const sumOK=xs=>total(xs).every((n,i)=>n<=cap[i]);
  // The policy revocation applies only to future actions. Historic allocations remain charged.
  const reachable=[];
  for(let epoch=0;epoch<=1;epoch++)for(let used=0;used<N;used++)
    if(sumOK(set(used)))reachable.push({epoch,used});
  const reachableKeys=new Set(reachable.map(key));
  const canPrecede=(old,cur)=>old.epoch<=cur.epoch&&(old.used&cur.used)===old.used&&
    (old.epoch===0||set(cur.used^old.used).every(a=>permitted(cur,a)));
  const trusted=new Map();
  for(const s of reachable)for(const a of acts)
    if(!(s.used&(1<<a.id))&&permitted(s,a)&&sumOK([...set(s.used),a]))
      trusted.set(key(s)+":"+a.id,{snapshot:key(s),action:a});
  const valid=(r)=>{const c=trusted.get(r.cert);return !!c&&equal(c.action,r.action)};
  const modes=["snapshotOnly","currentSingles","strictAtomic","revalidateAtomic"];
  const stats=Object.fromEntries(modes.map(m=>[m,{accepted:0,unsafe:0,falseRefusals:0}]));
  let cases=0,oracleAccept=0,staleCases=0;
  // Oracle computes policy against the entire batch, independently of the modes' incremental guard.
  function oracle(cur,rs){
    if(!rs.length||rs.some(r=>!valid(r)))return false;
    let all=[...set(cur.used),...rs.map(r=>r.action)];
    if(new Set(all.map(a=>a.id)).size!==all.length)return false;
    if(rs.some(r=>!permitted(cur,r.action)))return false;
    return sumOK(all);
  }
  function decision(mode,cur,rs){
    if(!rs.length||rs.some(r=>!valid(r)))return false;
    if(mode==="snapshotOnly")return true;
    const currentLocal=r=>!(cur.used&(1<<r.action.id))&&permitted(cur,r.action)&&
      sumOK([...set(cur.used),r.action]);
    if(mode==="currentSingles")return rs.every(currentLocal);
    if(mode==="strictAtomic"&&rs.some(r=>trusted.get(r.cert).snapshot!==key(cur)))return false;
    let used=cur.used,remaining=cap.map((n,i)=>n-total(set(used))[i]);
    for(const r of rs){
      const a=r.action,bit=1<<a.id;
      if((used&bit)||!permitted(cur,a)||a.v.some((n,i)=>n>remaining[i]))return false;
      used|=bit;remaining=remaining.map((n,i)=>n-a.v[i]);
    }
    assert(reachableKeys.has(key({epoch:cur.epoch,used})),"atomic next state outside safe set");
    return true;
  }
  function observe(cur,rs,expected){
    const o=oracle(cur,rs);
    if(expected!==undefined)assert(o===expected,"control oracle");
    cases++;if(o)oracleAccept++;
    if(rs.some(r=>trusted.has(r.cert)&&trusted.get(r.cert).snapshot!==key(cur)))staleCases++;
    for(const mode of modes){
      const d=decision(mode,cur,rs),t=stats[mode];
      if(d)t.accepted++;
      if(d&&!o)t.unsafe++;
      if(!d&&o)t.falseRefusals++;
      if(mode==="revalidateAtomic")assert(d===o,"revalidate vs exact oracle");
      if(mode==="strictAtomic")assert(!d||o,"strict atomic unsafe");
    }
  }
  let sameSnapshotCases=0,mixedSnapshotCases=0,negativeControls=0;
  for(const cur of reachable){
    const old=reachable.filter(s=>canPrecede(s,cur));
    // Every nonempty batch certified at a common preceding state.
    for(const s of old)for(let mask=1;mask<N;mask++){
      const rs=set(mask).map(action=>({action,cert:key(s)+":"+action.id}));
      if(rs.every(valid)){observe(cur,rs);sameSnapshotCases++}
    }
    // Every pair of distinct historical issuance snapshots, with one request from each.
    for(let i=0;i<old.length;i++)for(let j=i+1;j<old.length;j++)for(const a of acts)for(const b of acts){
      const rs=[{action:a,cert:key(old[i])+":"+a.id},{action:b,cert:key(old[j])+":"+b.id}];
      if(rs.every(valid)){observe(cur,rs);mixedSnapshotCases++}
    }
  }
  const s0={epoch:0,used:0};
  for(const a of acts){
    const r={action:a,cert:key(s0)+":"+a.id};assert(valid(r),"initial issue");
    for(const rs of [[r,r],[{...r,action:{...a,p:"X"}}],[{...r,action:{...a,v:[0,0]}}],[{...r,cert:"unknown"}]]){
      observe(s0,rs,false);negativeControls++;
    }
  }
  // Observation fiber counterexample: individual counts cannot establish total capacity.
  const obsPair=[{local:[1,1],capacity:2,prior:0},{local:[1,1],capacity:2,prior:1}];
  assert(JSON.stringify(obsPair[0].local)===JSON.stringify(obsPair[1].local),"fiber observation");
  assert(obsPair[0].prior+2<=2&&obsPair[1].prior+2>2,"different global safety");
  // CDEBot wire fragment: Term.num (binary Horner), Formula.lt and single comparison node tag 3.
  // Independently parse canonical Horner numeral; refuse all other node types. A negative
  // result is restricted-fragment refusal, not general PA proof failure.
  function num(n){return n===0n?"1":"34221"+num(n/2n)+(n%2n===1n?"21":"1")}
  function parseNum(s){
    function rec(i){
      if(s[i]==="1")return [0n,i+1];
      if(s.slice(i,i+5)!=="34221")throw Error("prefix");
      const [n,j]=rec(i+5);
      let d,k;
      if(s.slice(j,j+2)==="21"){d=1n;k=j+2}
      else if(s[j]==="1"){d=0n;k=j+1}
      else throw Error("digit");
      if(n===0n&&d===0n)throw Error("leading zero");
      return [2n*n+d,k];
    }
    const [n,j]=rec(0);if(j!==s.length)throw Error("trailing numeral");return n;
  }
  function field(s){return [...s].map(c=>c.charCodeAt(0).toString(16).padStart(2,"0")).join("")+"."}
  function rawCmp(a,b){let x=num(a),y=num(b);return "3"+field("1"+x+y)+field(x)+field(y)}
  function decodeCmp(w,target,k){
    if(typeof w!=="string"||w.length>k||w[0]!=="3")return false;
    const fields=w.slice(1).split(".");
    if(fields.length!==4||fields[3]!=="")return false;
    function unhex(s){if(!/^(?:[0-9a-f]{2})+$/.test(s))throw Error("hex");
      let t="";for(let i=0;i<s.length;i+=2)t+=String.fromCharCode(parseInt(s.slice(i,i+2),16));return t}
    try{
      const [end,x,y]=fields.slice(0,3).map(unhex);
      return parseNum(x)<parseNum(y)&&end==="1"+x+y&&end===target;
    }catch{return false}
  }
  let cmpCases=0,cmpValid=0,cmpInvalid=0,mutants=0,maxWordLength=0;
  for(let a=0n;a<64n;a++)for(let b=0n;b<64n;b++){
    const target="1"+num(a)+num(b),w=rawCmp(a,b);
    const check=decodeCmp(w,target,w.length);
    assert(check===(a<b),"comparison oracle");cmpCases++;if(check)cmpValid++;else cmpInvalid++;
    maxWordLength=Math.max(maxWordLength,w.length);
    if(a<b){
      const bad=[["",target,w.length],[w+"0",target,w.length+1],[w,target,w.length-1],
        [w,"1"+num(b)+num(a),w.length],["0"+w.slice(1),target,w.length],
        [w.slice(0,-1),target,w.length],["3"+field(target)+field("3422111")+field(num(b)),target,w.length+32]];
      for(const [v,t,k] of bad){assert(!decodeCmp(v,t,k),"invalid comparison admitted");mutants++}
    }
  }
  let lengths=[];
  for(const bits of [1,2,4,8,16,32,64,128]){
    const a=2n**BigInt(bits)-1n,b=a+1n,w=rawCmp(a,b),t="1"+num(a)+num(b);
    assert(decodeCmp(w,t,w.length),"large numeral comparison");
    // Upper bound log10(sum 100^i) differs from 2*length by <0.005.
    lengths.push({bits,wordLength:w.length,log10FullScanLower:2*w.length});
  }
  return {status:"PASS",guard:{states:reachable.length,issued:trusted.size,cases,oracleAccept,staleCases,sameSnapshotCases,mixedSnapshotCases,negativeControls,stats},
    comparison:{cmpCases,cmpValid,cmpInvalid,mutants,maxWordLength,lengths}};
}
console.log(JSON.stringify(run(),null,2));
