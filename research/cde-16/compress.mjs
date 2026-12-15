// CDE-16: exact-goal proof sharing and upstream parameterized payload declarations.
// No dependencies. The port follows the pinned Lean syntax; actual Lean replay is separate.
function run(options={}){
 const assert=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 class Refuse extends Error{}
 class Cap extends Refuse{}
 const need=(x,m)=>{if(!x)throw new Refuse(m)};
 const V=i=>["v",i],Z=["z"],S=t=>["s",t],A=(t,u)=>["a",t,u],M=(t,u)=>["m",t,u],
  E=(t,u)=>["e",t,u],L=(t,u)=>["l",t,u],B=["b"],I=(p,q)=>["i",p,q],C=(p,q)=>["c",p,q],
  O=(p,q)=>["o",p,q],U=p=>["u",p],X=p=>["x",p],N=p=>I(p,B),LC=(p,q)=>N(I(p,N(q)));
 const termTags={v:"0",z:"1",s:"2",a:"3",m:"4"},formTags={e:"0",l:"1",b:"2",i:"3",c:"4",o:"5",u:"6",x:"7"};
 const isTerm=t=>Object.hasOwn(termTags,t[0]);
 const eq=(a,b)=>a===b||(isTerm(a)===isTerm(b)&&enc(a)===enc(b));
 const bin=n=>n.toString(2)+".";
 const hex=s=>Array.from(s,c=>c.charCodeAt(0).toString(16).padStart(2,"0")).join("")+".";
 const rawCache=new WeakMap(),scopeCache=new WeakMap();
 function enc(t){
  if(rawCache.has(t))return rawCache.get(t);
  const k=t[0],tag=termTags[k]??formTags[k];need(tag!==undefined,"unknown AST");
  const w=k==="v"?tag+bin(t[1]):tag+t.slice(1).map(enc).join("");rawCache.set(t,w);return w;
 }
 function scope(t){
  if(scopeCache.has(t))return scopeCache.get(t);
  let n=t[0]==="v"?t[1]+1:Math.max(0,...t.slice(1).map(scope));
  if(t[0]==="u"||t[0]==="x")n=Math.max(0,n-1);
  scopeCache.set(t,n);return n;
 }
 function mapVars(t,f,d=0){
  if(t[0]==="v")return f(d,t[1]);
  if(t.length===1)return t;
  return [t[0],...t.slice(1).map(v=>mapVars(v,f,d+(t[0]==="u"||t[0]==="x"?1:0)))];
 }
 const shift=(t,k,cut=0)=>mapVars(t,(d,i)=>V(i>=d+cut?i+k:i));
 function subst(t,index,arg,mode){
  return mapVars(t,(d,i)=>i<d?V(i):i===d+index?(mode===2?V(d):shift(arg,d)):
   V(mode===2?i+1:mode===1&&i>d+index?i-1:i));
 }
 const inst=(t,arg)=>subst(t,0,arg,1),general=(f,i)=>U(subst(f,i,Z,2));
 function free(t,index){let yes=false;mapVars(t,(d,i)=>{if(i===d+index)yes=true;return V(i)});return yes}
 const nest=(n,f,q)=>{while(n--)f=q(f);return f};
 const ordinary=t=>!["l","c","o","x"].includes(t[0])&&(t[0]==="v"||t.slice(1).every(ordinary));
 // Exact ordinary fragment of Surface.Checker.graph/tr and Formula.lower.
 function graph(t){
  if(t[0]==="v")return E(V(0),V(t[1]+1));
  if(t[0]==="z")return E(V(0),Z);
  const children=t.slice(1),n=children.length;
  let core=E(V(n),[t[0],...range(n).map(i=>V(n-1-i))]);
  for(let i=n-1;i>=0;i--)core=C(inst(shift(graph(children[i]),n+1,1),V(n-1-i)),core);
  return nest(n,core,X);
 }
 function tr(f){
  if(f[0]==="e"||f[0]==="l")return X(X(C(inst(shift(graph(f[1]),2,1),V(1)),
   C(inst(shift(graph(f[2]),2,1),V(0)),[f[0],V(1),V(0)]))));
  if(f[0]==="b")return f;
  return [f[0],...f.slice(1).map(tr)];
 }
 function lower(f){
  switch(f[0]){
   case "e":case "b":return f;
   case "l":return N(U(N(E(A(shift(f[1],1),S(V(0))),shift(f[2],1)))));
   case "i":return I(lower(f[1]),lower(f[2]));
   case "c":return LC(lower(f[1]),lower(f[2]));
   case "o":return I(N(lower(f[1])),lower(f[2]));
   case "u":return U(lower(f[1]));
   case "x":return N(U(N(lower(f[1]))));
   default:throw new Refuse("bad formula");
  }
 }
 const translated=f=>lower(tr(f));
 function num(v){need(typeof v==="bigint"&&v>=0n,"natural numeral");return v===0n?Z:A(M(S(S(Z)),num(v/2n)),v%2n?S(Z):Z)}
 function numer(t){
  if(t[0]==="z")return 0n;
  if(t[0]!=="a"||t[1][0]!=="m"||!eq(t[1][1],S(S(Z)))||!(eq(t[2],Z)||eq(t[2],S(Z))))throw new Refuse("noncanonical numeral");
  const a=numer(t[1][2]),b=eq(t[2],Z)?0n:1n;need(a||b,"leading zero");return 2n*a+b;
 }
 const SIG=["FF","FFF","FF","VFT","VFF","T","VFTT","TT","T","T","TT","T","TT","VF"];
 function scheme(j,args){
  need(j>=0&&j<SIG.length&&args.length===SIG[j].length,"scheme arity");
  const [p,q,r,t]=args;
  switch(j){
   case 0:return I(p,I(q,p));
   case 1:return I(I(p,I(q,r)),I(I(p,q),I(p,r)));
   case 2:return I(I(N(q),N(p)),I(p,q));
   case 3:return I(general(q,p),subst(q,p,r,0));
   case 4:need(!free(q,p),"distribution free variable");return I(general(I(q,r),p),I(q,general(r,p)));
   case 5:return E(p,p);
   case 6:return I(E(r,t),I(subst(q,p,r,0),subst(q,p,t,0)));
   case 7:return I(E(S(p),S(q)),E(p,q));
   case 8:return N(E(S(p),Z));
   case 9:return E(A(p,Z),p);
   case 10:return E(A(p,S(q)),S(A(p,q)));
   case 11:return E(M(p,Z),Z);
   case 12:return E(M(p,S(q)),A(M(p,q),p));
   case 13:return I(LC(subst(q,p,Z,0),general(I(q,subst(q,p,S(V(p)),0)),p)),general(q,p));
  }
 }
 // Hilbert line compiler with the deduction theorem for the implication fragment.
 // Assumptions exist only in temporary derivations; the serialized base payload has none.
 class Proof{
  constructor(){this.lines=[]}
  put(x){if(this.lines.length>=80000)throw new Cap("Hilbert line cap");this.lines.push(x);return this.lines.length-1}
  f(i){return this.lines[i].f}
  ax(j,...args){return this.put({k:"A",j,args,f:scheme(j,args)})}
  hyp(f){return this.put({k:"H",f})}
  mp(i,j){const a=this.f(i);need(a[0]==="i"&&eq(a[1],this.f(j)),"compiler MP mismatch");return this.put({k:"M",i,j,f:a[2]})}
  gen(i,v){return this.put({k:"G",i,v,f:general(this.f(i),v)})}
  append(Q){
   const d=this.lines.length;
   for(const a of Q.lines){if(a.k==="A")this.put(a);else if(a.k==="M")this.put({...a,i:a.i+d,j:a.j+d});
    else if(a.k==="G")this.put({...a,i:a.i+d});else this.put(a)}
   return this.lines.length-1;
  }
 }
 function ident(P,p){
  const a=P.ax(0,p,p),b=P.ax(0,p,I(p,p)),c=P.ax(1,p,I(p,p),p);
  return P.mp(P.mp(c,b),a);
 }
 function deduct(Q,h){
  const P=new Proof(),map=[];
  for(const a of Q.lines){
   let i;
   if(eq(a.f,h))i=ident(P,h);
   else if(a.k==="M"){
    const u=Q.f(a.j),v=a.f,t=P.ax(1,h,u,v);
    i=P.mp(P.mp(t,map[a.i]),map[a.j]);
   }else{
    need(a.k==="A"||a.k==="H","deduction fragment");
    const k=P.put(a);i=P.mp(P.ax(0,a.f,h),k);
   }
   map.push(i);
  }
  return P;
 }
 function conjunctionRule(p,q){
  const h=I(p,N(q)),T=new Proof(),i=T.hyp(p),j=T.hyp(q),k=T.hyp(h);
  T.mp(T.mp(k,i),j);
  const R=deduct(deduct(deduct(T,h),q),p);
  need(eq(R.f(R.lines.length-1),I(p,I(q,LC(p,q)))),"conjunction compilation");return R;
 }
 // Direct consequence of already established premises: discharge only the
 // last hypothetical implication, rather than re-proving a generic rule.
 function under(P,h,i){return P.mp(P.ax(0,P.f(i),h),i)}
 function underMP(P,h,i,j){
  const a=P.f(i),b=P.f(j);need(eq(a[1],h)&&eq(b[1],h)&&a[2][0]==="i"&&eq(a[2][1],b[2]),"lifted MP");
  return P.mp(P.mp(P.ax(1,h,b[2],a[2][2]),i),j);
 }
 function combine(P,i,j){
  const p=P.f(i),q=P.f(j),h=I(p,N(q));
  return underMP(P,h,underMP(P,h,ident(P,h),under(P,h,i)),under(P,h,j));
 }
 function introEx(P,target,witness,bodyProof){
  need(target[0]==="x","existential scope");
  const p=lower(inst(target[1],witness)),h=U(N(lower(target[1])));
  need(eq(p,P.f(bodyProof)),"existential body mismatch");
  const v=Math.max(scope(target),scope(witness)),body=N(lower(inst(target[1],V(v))));
  need(eq(general(body,v),h),"open existential abstraction");
  const ax=P.ax(3,v,body,witness);
  need(eq(P.f(ax),I(h,N(p))),"open existential axiom instance");
  const k=underMP(P,h,ax,under(P,h,bodyProof));need(eq(P.f(k),lower(target)),"existential end mismatch");return k;
 }
 // Base payload macros: nullary declarations only, closed ordinary terms/formulas.
 // Repeated subtrees are selected bottom-up; exact upstream prefix/hex fields.
 function legacyPlan(P){
  need(P.lines.every(x=>x.k!=="H"),"undischarged hypothesis");
  const freq=new Map(),seen=new Set(),topo=[],weights=new Map(),rootWeights=new Map();let visits=0;
  function bump(t,n){weights.set(t,Math.min(1000000,(weights.get(t)||0)+n))}
  function visit(t){
   if(seen.has(t))return;seen.add(t);
   if(++visits>1000000)throw new Cap("unique AST traversal cap");
   if(t[0]!=="v")t.slice(1).forEach(visit);
   topo.push(t);
  }
  function root(t){visit(t);bump(t,1);rootWeights.set(t,(rootWeights.get(t)||0)+1)}
  for(const a of P.lines){root(a.f);if(a.k==="A")a.args.forEach((t,i)=>{if(SIG[a.j][i]!=="V")root(t)})}
  for(let i=topo.length-1;i>=0;i--){
   const t=topo[i],n=weights.get(t)||0;
   const n0=rootWeights.get(t)||0,w=scope(t)===0?n:n0;
   if(w){const key=(isTerm(t)?"T":"F")+enc(t),old=freq.get(key);if(old)old.count=Math.min(1000000,old.count+w);else freq.set(key,{key,t,count:w})}
   if(t[0]!=="v")t.slice(1).forEach(u=>{bump(u,n);if(t[0]!=="u"&&t[0]!=="x")rootWeights.set(u,Math.min(1000000,(rootWeights.get(u)||0)+n0))});
  }
  const eligible=[...freq.values()].filter(a=>a.count>=3&&a.key.length>=13).sort((a,b)=>a.key.length-b.key.length||(a.key<b.key?-1:1));
  const ids=new Map(),defs=[],records=[];
  function encode(t,skip=false,depth=0){
   const tag=termTags[t[0]]??formTags[t[0]],key=(isTerm(t)?"T":"F")+enc(t);
   if(!skip&&ids.has(key)&&(depth===0||scope(t)===0))return "~"+bin(ids.get(key));
   return t[0]==="v"?tag+bin(t[1]):tag+t.slice(1).map(x=>encode(x,false,depth+(t[0]==="u"||t[0]==="x"?1:0))).join("");
  }

  for(const a of eligible){
   const body=encode(a.t,true),ref="~"+bin(ids.size);
   if((body.length-ref.length)*a.count<=body.length+8)continue;
   defs.push({sort:a.key[0],sig:"",body,ast:a.t});ids.set(a.key,ids.size);
  }
  for(const a of P.lines){
   if(a.k==="A")records.push({prefix:"A"+bin(a.j)+bin(a.args.length),fields:[...a.args.map((t,i)=>SIG[a.j][i]==="V"?t.toString(2):encode(t)),encode(a.f)]});
   else if(a.k==="M")records.push({prefix:"M"+bin(a.i)+bin(a.j),fields:[encode(a.f)]});
   else if(a.k==="G")records.push({prefix:"G"+bin(a.i)+bin(a.v),fields:[encode(a.f)]});
   else throw new Refuse("unknown proof line");
  }
  return {defs,records,lines:P.lines.length,ids};
 }

 // Raw fields are prefix syntax, before hexadecimal wrapping. Declaration
 // references are self-delimiting; pruning never rewrites numeric line IDs.
 const refsIn=s=>Array.from(s.matchAll(/~([01]+)\./g),m=>parseInt(m[1],2));
 function assemble(plan){
  let chunks=plan.defs.map(d=>"D"+d.sort+hex(d.sig)+hex(d.body));
  for(const a of plan.records)chunks.push(a.prefix+a.fields.map(hex).join(""));
  const ids=new Set(plan.defs.map((d,i)=>d.sig.length?i:-1).filter(i=>i>=0));
  let applications=0;
  for(const d of plan.defs)for(const i of refsIn(d.body))if(ids.has(i))applications++;
  for(const a of plan.records)for(const t of a.fields)for(const i of refsIn(t))if(ids.has(i))applications++;
  return {payload:chunks.join(""),lines:plan.lines,decls:plan.defs.length,templates:ids.size,applications};
 }
 function prune(plan){
  const keep=new Set(),remap=new Map();
  function mark(i){need(Number.isSafeInteger(i)&&i>=0&&i<plan.defs.length,"bad declaration reference");if(keep.has(i))return;keep.add(i);for(const j of refsIn(plan.defs[i].body)){need(j<i,"forward declaration");mark(j)}}
  for(const a of plan.records)for(const t of a.fields)for(const j of refsIn(t))mark(j);
  const defs=[];for(let i=0;i<plan.defs.length;i++)if(keep.has(i)){remap.set(i,defs.length);defs.push(plan.defs[i])}
  const rewrite=t=>t.replace(/~([01]+)\./g,(_,v)=>{const j=remap.get(parseInt(v,2));need(j!==undefined,"unmarked reference");return "~"+bin(j)});
  return {defs:defs.map(d=>({...d,body:rewrite(d.body)})),records:plan.records.map(r=>({...r,fields:r.fields.map(rewrite)})),lines:plan.lines};
 }
 // Reuse an already established syntactically identical ordinary formula.
 // All input lines are unconditional Hilbert lines after liveness pruning.
 // Stop when the requested final formula is first established.
 function share(P){
  const Q=new Proof(),seen=new Map(),map=new Map(),goal=enc(P.f(P.lines.length-1));
  for(let i=0;i<P.lines.length;i++){
   const a=P.lines[i],key=enc(a.f);let j=seen.get(key);
   need(a.k!=="H","sharing live hypothesis");
   if(j===undefined){
    j=Q.put(a.k==="M"?{...a,i:map.get(a.i),j:map.get(a.j)}:a.k==="G"?{...a,i:map.get(a.i)}:a);
    seen.set(key,j);
   }
   map.set(i,j);
   if(key===goal)break;
  }
  need(enc(Q.f(Q.lines.length-1))===goal,"shared proof final goal");
  // A duplicate can make more earlier lines dead. Retain only the actual
  // dependencies of the first occurrence of the final theorem.
  return live(Q,Q.lines.length-1);
 }
 const hole=(sort,i)=>["?",sort,i];
 function fixedTemplates(){
  const p=hole("F",0),q=hole("F",1),r=hole("F",2),a=hole("T",0),b=hole("T",1),c=hole("T",2);
  const f=(name,sig,t)=>({name,sort:"F",sig,tree:t}),t=(name,sig,x)=>({name,sort:"T",sig,tree:x});
  return [
   f("K","FF",I(p,I(q,p))),
   f("S","FFF",I(I(p,I(q,r)),I(I(p,q),I(p,r)))),
   f("classical","FF",I(I(N(q),N(p)),I(p,q))),
   f("identity","F",I(p,p)),f("double-neg-elim","F",I(N(N(p)),p)),
   f("conj-intro","FF",I(p,I(q,LC(p,q)))),
   f("conj-left","FF",I(LC(p,q),p)),f("conj-right","FF",I(LC(p,q),q)),
   f("contrapose","FF",I(I(p,q),I(N(q),N(p)))),
   f("lift-MP","FFF",I(I(p,I(q,r)),I(I(p,q),I(p,r)))),
   f("eq-reflexive","T",E(a,a)),
   f("eq-sym","TT",I(E(a,b),E(b,a))),
   f("eq-trans","TTT",I(E(b,c),I(E(a,b),E(a,c)))),
   f("eq-trans-replace","TTT",I(E(b,c),I(E(a,b),E(a,c)))),
   f("eq-cong-add","TTT",I(E(a,b),I(E(A(a,c),A(a,c)),E(A(a,c),A(b,c))))),
   f("eq-cong-mul","TTT",I(E(a,b),I(E(M(a,c),M(a,c)),E(M(a,c),M(b,c))))),
   f("eq-cong-succ","TT",I(E(a,b),I(E(S(a),S(a)),E(S(a),S(b))))),
   f("eq-add-assoc","TTT",E(A(A(a,b),c),A(a,A(b,c)))),
   f("eq-add-comm","TT",E(A(a,b),A(b,a))),
   f("eq-mul-dist","TTT",E(M(a,A(b,c)),A(M(a,b),M(a,c)))),
   t("double","T",A(a,a)),t("triple","T",A(A(a,a),a))
  ];
 }
 function templateText(t){
  if(t[0]==="?")return "?"+bin(t[2]);
  return t[0]==="v"?"0"+bin(t[1]):(termTags[t[0]]??formTags[t[0]])+t.slice(1).map(templateText).join("");
 }
 function matchTemplate(t,p,args){
  if(p[0]==="?"){
   if((isTerm(t)?"T":"F")!==p[1])return false;
   const i=p[2];if(args[i]!==undefined)return eq(t,args[i]);args[i]=t;return true;
  }
  if(t[0]!==p[0]||t.length!==p.length)return false;
  if(p[0]==="v")return t[1]===p[1];
  return p.slice(1).every((x,i)=>matchTemplate(t[i+1],x,args));
 }
 // Template bodies contain only ordinary constructors and typed holes;
 // no binders or free variables in the fixed bank. Applications can occur
 // below a binder because all substitution sites are at body depth zero.
 function withTemplates(P,plan){
  const seen=new Set(),defs=[],byRoot=new Map();
  for(const d of fixedTemplates()){
   const body=templateText(d.tree),key=d.sort+d.sig+":"+body;if(seen.has(key))continue;seen.add(key);
   const m={...d,body,id:defs.length};defs.push(m);
   if(!byRoot.has(d.tree[0]))byRoot.set(d.tree[0],[]);byRoot.get(d.tree[0]).push(m);
  }
  const offset=defs.length;
  let memo=new WeakMap();
  function encode(t,available,underBinder=false){
   const key=(isTerm(t)?"T":"F")+enc(t),old=plan.ids.get(key);
   if(old!==undefined&&old+offset<available&&(!underBinder||scope(t)===0))return "~"+bin(old+offset);
   // Cache within one available-declaration level.
   let pair=memo.get(t);if(pair?.[underBinder?1:0]!==undefined)return pair[underBinder?1:0];
   let best=t[0]==="v"?"0"+bin(t[1]):(termTags[t[0]]??formTags[t[0]])+t.slice(1).map(x=>encode(x,available,underBinder||t[0]==="u"||t[0]==="x")).join("");
   for(const m of byRoot.get(t[0])||[]){
    const args=[];if(!matchTemplate(t,m.tree,args)||args.length!==m.sig.length||!args.every(x=>x!==undefined))continue;
    const w="~"+bin(m.id)+args.map(x=>encode(x,available,underBinder)).join("");
    if(w.length<best.length)best=w;
   }
   if(!pair){pair=[];memo.set(t,pair)}pair[underBinder?1:0]=best;return best;
  }
  for(const d of plan.defs){memo=new WeakMap();const body=encode(d.ast,defs.length);defs.push({...d,body})}
  memo=new WeakMap();const records=P.lines.map(a=>{
   if(a.k==="A")return {prefix:"A"+bin(a.j)+bin(a.args.length),fields:[...a.args.map((t,i)=>SIG[a.j][i]==="V"?t.toString(2):encode(t,defs.length)),encode(a.f,defs.length)]};
   if(a.k==="M")return {prefix:"M"+bin(a.i)+bin(a.j),fields:[encode(a.f,defs.length)]};
   return {prefix:"G"+bin(a.i)+bin(a.v),fields:[encode(a.f,defs.length)]};
  });
  return {defs,records,lines:P.lines.length};
 }
 function payloadVariants(P){
  const base=legacyPlan(P),Q=share(P),small=legacyPlan(Q);
  return [
   ["legacy",assemble(base)],
   ["pruned",assemble(prune(base))],
   ["shared-pruned",assemble(prune(small))],
   ["templates-pruned",assemble(prune(withTemplates(P,base)))],
   ["shared-templates",assemble(prune(withTemplates(Q,small)))]
  ];
 }
 function serialize(P,limit){
  if(options.mode==="legacy"){
   const r=assemble(legacyPlan(P));need(r.payload.length<=limit,"payload byte cap");return r;
  }
  const variants=payloadVariants(P);
  const best=variants.reduce((a,b)=>a[1].payload.length<=b[1].payload.length?a:b);
  if(best[1].payload.length>limit)throw new Cap("payload byte cap");
  return best[1];
 }
 const MAXVAL=32n,MAXWORD=options.baseBytes??2000000,MAXBATCH=options.batchBytes??4000000;
 const unary=v=>{need(v>=0n&&v<=MAXVAL,"unary bound");let t=Z;while(v--)t=S(t);return t};
 function value(t){
  let v;
  switch(t[0]){case "z":v=0n;break;case "s":v=value(t[1])+1n;break;
   case "a":v=value(t[1])+value(t[2]);break;case "m":v=value(t[1])*value(t[2]);break;
   default:throw new Refuse("non-ground arithmetic")}
  if(v>MAXVAL)throw new Cap("ground arithmetic unary value cap");return v;
 }
 // Explicit ordinary PA equality proofs, using recursion axioms and replacement.
 function arithmetic(P){
  const memo=new Map();
  function trans(i,j){
   const a=P.f(i),b=P.f(j);need(a[0]==="e"&&b[0]==="e"&&eq(a[2],b[1]),"trans mismatch");
   return P.mp(P.mp(P.ax(6,0,E(a[1],V(0)),b[1],b[2]),j),i);
  }
  function sym(i){
   const [_,a,b]=P.f(i);return P.mp(P.mp(P.ax(6,0,E(V(0),a),a,b),i),P.ax(5,a));
  }
  function cong(i,context){
   const [_,a,b]=P.f(i),x=context(a);
   return P.mp(P.mp(P.ax(6,0,E(x,context(V(0))),a,b),i),P.ax(5,x));
  }
  function plus(a,b){
   const u=unary(a),v=unary(b);
   if(!b)return P.ax(9,u);
   const prev=plus(a,b-1n),step=P.ax(10,u,unary(b-1n));
   return trans(step,cong(prev,S));
  }
  function times(a,b){
   const u=unary(a),v=unary(b);
   if(!b)return P.ax(11,u);
   const p=times(a,b-1n),step=P.ax(12,u,unary(b-1n));
   return trans(trans(step,cong(p,t=>A(t,u))),plus(a*(b-1n),a));
  }
  function evalProof(t){
   const key=enc(t);if(memo.has(key))return memo.get(key);
   const v=value(t);let i;
   if(eq(t,unary(v)))i=P.ax(5,t);
   else if(t[0]==="s")i=cong(evalProof(t[1]),S);
   else {
    const a=t[1],b=t[2],av=value(a),bv=value(b),op=t[0]==="a"?A:M;
    const first=cong(evalProof(a),u=>op(u,b)),second=cong(evalProof(b),u=>op(unary(av),u));
    i=trans(trans(first,second),t[0]==="a"?plus(av,bv):times(av,bv));
   }
   need(eq(P.f(i),E(t,unary(v))),"wrong arithmetic normalization");memo.set(key,i);return i;
  }
  function equality(f){
   need(f[0]==="e"&&value(f[1])===value(f[2]),"false ground equality");
   return trans(evalProof(f[1]),sym(evalProof(f[2])));
  }
  function open(target,ws){
   const outer=[];for(const w of ws){need(target[0]==="x","expected existential");outer.push([target,w]);target=inst(target[1],w)}
   return {outer,body:target};
  }
  function close(outer,i){for(const [f,w] of outer.reverse())i=introEx(P,f,w,i);return i}
  function order(f){
   need(f[0]==="l"&&value(f[1])<value(f[2]),"false strict order");
   const w=unary(value(f[2])-value(f[1])-1n),ex=X(E(A(shift(f[1],1),S(V(0))),shift(f[2],1)));
   return introEx(P,ex,w,equality(inst(ex[1],w)));
  }
  function proveGraph(t){
   const g=inst(graph(t),unary(value(t)));
   if(t[0]==="z")return equality(g);
   const ch=t.slice(1),{outer,body}=open(g,ch.map(x=>unary(value(x))));
   let core=body;const proofs=[];
   for(const c of ch){need(core[0]==="c","graph shape");const p=proveGraph(c);need(eq(P.f(p),lower(core[1])),"graph child translation");proofs.push(p);core=core[2]}
   let i=equality(core);for(const p of proofs.reverse())i=combine(P,p,i);
   return close(outer,i);
  }
  function atom(f){
   const [_,a,b]=f;value(a);value(b);
   const {outer,body}=open(tr(f),[unary(value(a)),unary(value(b))]);
   need(body[0]==="c"&&body[2][0]==="c","atom graph shape");
   const i=proveGraph(a),j=proveGraph(b),core=body[2][2],k=core[0]==="e"?equality(core):order(core);
   need(eq(P.f(i),lower(body[1]))&&eq(P.f(j),lower(body[2][1])),"atom graph mismatch");
   const p=close(outer,combine(P,i,combine(P,j,k)));
   need(eq(P.f(p),translated(f)),"atom erasure mismatch");return p;
  }
  return {atom};
 }
 // Source-derived reader/checker independent of the proof producer's line objects.
 // Ordinary terms, open/closed nullaries and the typed template subset below.
 // upstream syntax, padded mode and quotation nodes are explicitly unsupported.
 class Reader{
  constructor(s){this.s=s;this.p=0}
  eof(){return this.p===this.s.length}
  char(){need(this.p<this.s.length,"unexpected eof");return this.s[this.p++]}
  field(){const j=this.s.indexOf(".",this.p);need(j>=0,"unterminated field");const a=this.s.slice(this.p,j);this.p=j+1;return a}
  int(){const s=this.field();need(/^(0|1[01]*)$/.test(s)&&s.length<=24,"bad binary field");return parseInt(s,2)}
  hex(){const s=this.field();need(/^(?:[0-9a-f]{2})*$/.test(s),"bad hex");let w="";for(let j=0;j<s.length;j+=2)w+=String.fromCharCode(parseInt(s.slice(j,j+2),16));return w}
  ast(sort,ds=[],depth=0,binder=0){
   need(depth<12000,"reader depth");const k=this.char();
   if(k==="~"){
    const j=this.int(),a=ds[j];need(a&&a.sort===sort,"unsupported declaration");
    if(a.sig?.length){
     const args=Array.from(a.sig,s=>this.ast(s,ds,depth+1,binder));
     return plugPlain(a.tree,args);
    }
    return binder===0||scope(a.body)===0?a.body:shift(a.body,binder);
   }
   if(sort==="T"){
    if(k==="0")return V(this.int());if(k==="1")return Z;if(k==="2")return S(this.ast("T",ds,depth+1,binder));
    if(k==="3"||k==="4")return (k==="3"?A:M)(this.ast("T",ds,depth+1,binder),this.ast("T",ds,depth+1,binder));
   }else{
    if(k==="0"||k==="1")return (k==="0"?E:L)(this.ast("T",ds,depth+1,binder),this.ast("T",ds,depth+1,binder));
    if(k==="2")return B;
    if(k==="3"||k==="4"||k==="5")return (k==="3"?I:k==="4"?C:O)(this.ast("F",ds,depth+1,binder),this.ast("F",ds,depth+1,binder));
    if(k==="6"||k==="7")return (k==="6"?U:X)(this.ast("F",ds,depth+1,binder+1));
   }throw new Refuse("unsupported syntax");
  }
 }
 function readTemplate(raw,sort,sig){
  const r=new Reader(raw);
  function rec(sort,depth=0){
   need(depth<128,"template depth");const k=r.char();
   if(k==="?"){const j=r.int();need(sig[j]===sort,"template argument sort");return hole(sort,j)}
   if(sort==="T"){
    if(k==="1")return Z;if(k==="2")return S(rec("T",depth+1));
    if(k==="3"||k==="4")return (k==="3"?A:M)(rec("T",depth+1),rec("T",depth+1));
   }else{
    if(k==="0")return E(rec("T",depth+1),rec("T",depth+1));
    if(k==="2")return B;if(k==="3")return I(rec("F",depth+1),rec("F",depth+1));
   }
   throw new Refuse("unsupported template body");
  }
  const t=rec(sort);need(r.eof(),"trailing template");return t;
 }
 function plugPlain(t,args){
  if(t[0]==="?"){const a=args[t[2]];need(a&&(isTerm(a)?"T":"F")===t[1],"bad template argument");return a}
  if(t.length===1)return t;
  return [t[0],...t.slice(1).map(x=>plugPlain(x,args))];
 }
 function readAll(s,sort,ds=[]){const r=new Reader(s),a=r.ast(sort,ds);need(r.eof(),"trailing syntax");return a}
 function payloadCheck(s,target,stats){
  const r=new Reader(s),ds=[],ls=[];
  while(!r.eof()){
   const k=r.char();
   if(k==="D"){
    const sort=r.char();need(sort==="F"||sort==="T","bad declaration sort");
    const sig=r.hex();need(/^[FT]{0,4}$/.test(sig),"unsupported declaration signature");
    const raw=r.hex();
    if(sig){ds.push({sort,sig,tree:readTemplate(raw,sort,sig)});stats.templates=(stats.templates||0)+1}
    else{const a=readAll(raw,sort,ds);need(ordinary(a),"nonordinary declaration");ds.push({sort,body:a,sig:""})}
    stats.decls++;continue;
   }
   const i=r.int(),j=r.int();let expect;
   if(k==="A"){
    need(i<SIG.length&&j===SIG[i].length,"bad scheme");
    const args=Array.from(SIG[i],sort=>{
     const raw=r.hex();if(sort==="V"){need(/^(0|1[01]*)$/.test(raw)&&raw.length<=24,"bad variable argument");return parseInt(raw,2)}
     const a=readAll(raw,sort,ds);need(ordinary(a),"nonordinary argument");return a;
    });
    expect=scheme(i,args);
   }else if(k==="M"){need(i<ls.length&&j<ls.length&&ls[i][0]==="i"&&eq(ls[i][1],ls[j]),"bad payload MP");expect=ls[i][2]}
   else if(k==="G"){need(i<ls.length,"bad generalization");expect=general(ls[i],j)}
   else throw new Refuse("unknown record");
   const actual=readAll(r.hex(),"F",ds);need(ordinary(actual)&&eq(actual,expect),"payload line mismatch");ls.push(actual);stats.lines++;
  }
  need(ls.length&&eq(ls.at(-1),target),"wrong payload target");
 }
 function verify(word,target,budget=MAXBATCH){
  const stats={nodes:0,lines:0,decls:0,tags:[0,0,0,0,0,0]};
  try{
   need(typeof word==="string"&&word.length>0&&word.length<=budget,"budget/empty");
   const r=new Reader(word);
   function node(d=0){
    need(d<1024,"certificate depth");const tag=r.char();need(/^[0-3]$/.test(tag),"unsupported certificate tag");
    const f=readAll(r.hex(),"F");need(scope(f)===0,"open certificate end");stats.nodes++;stats.tags[Number(tag)]++;
    if(tag==="0")payloadCheck(r.hex(),translated(f),stats);
    else if(tag==="1"){const a=node(d+1),b=node(d+1);need(a[0]==="i"&&eq(a[1],b)&&eq(a[2],f),"certificate MP")}
    else if(tag==="2"){const t=readAll(r.hex(),"T");need(scope(t)===0,"open specialization");const a=node(d+1);need(a[0]==="u"&&eq(inst(a[1],t),f),"certificate specialization")}
    else{const a=readAll(r.hex(),"T"),b=readAll(r.hex(),"T");need(numer(a)<numer(b)&&eq(L(a,b),f),"comparison mismatch")}
    return f;
   }
   const got=node();need(r.eof()&&eq(got,target),"wrong certificate end");return {ok:true,...stats};
  }catch(e){if(e instanceof Refuse||e instanceof RangeError)return {ok:false,reason:e.message,...stats};throw e}
 }
 function base(f,P){
  need(scope(f)===0&&eq(P.f(P.lines.length-1),translated(f)),"base compiler end");
  const q=serialize(P,Math.floor(MAXWORD/2));
  const w="0"+hex(enc(f))+hex(q.payload);if(w.length>MAXWORD)throw new Cap("base byte cap");
  return {f,w};
 }
 function cmp(a,b){
  need(a<b,"false literal comparison");const x=num(a),y=num(b),f=L(x,y);
  return {f,w:"3"+hex(enc(f))+hex(enc(x))+hex(enc(y))};
 }
 function ground(f){const P=new Proof();arithmetic(P).atom(f);return base(f,P)}
 function mp(p,q){need(p.f[0]==="i"&&eq(p.f[1],q.f),"MP compiler");const f=p.f[2],w="1"+hex(enc(f))+p.w+q.w;
  if(w.length>MAXBATCH)throw new Cap("bundle byte cap");return {f,w}}
 function specialize(p,t){need(p.f[0]==="u"&&scope(t)===0,"specialization compiler");const f=inst(p.f[1],t);
  const w="2"+hex(enc(f))+hex(enc(t))+p.w;if(w.length>MAXBATCH)throw new Cap("specialization byte cap");return {f,w}}
 function join(p,q){const f=I(p.f,I(q.f,C(p.f,q.f))),rule=base(f,conjunctionRule(translated(p.f),translated(q.f)));
  return mp(mp(rule,p),q)}
 function bundle(xs){need(xs.length,"empty bundle");if(xs.length===1)return xs[0];const k=Math.floor(xs.length/2);return join(bundle(xs.slice(0,k)),bundle(xs.slice(k)))}
 function universalProjection(row,extra,n){
  const f=I(row,I(extra,row)),P=new Proof();P.ax(0,translated(row),translated(extra));
  let k=P.lines.length-1;for(let j=0;j<n;j++)k=P.gen(k,j);
  return base(nest(n,f,U),P);
 }
 const addAll=ts=>ts.reduce((a,b)=>A(a,b),Z);
 // Actual arithmetic terms for signed coverage after moving negative
 // contributions across the inequality. Constant multiplication uses Horner numerals.
 function checks(d,compactNumerals=false){
  const lit=v=>compactNumerals?unary(v):num(v);
  const D=BigInt(d.D);need(D>0n&&d.rows.every(r=>BigInt(r.p)>0n),"bad sparse witness");
  const out=[{name:"positive-denominator",lhs:Z,rhs:lit(D),strict:true}];
  function pair(left,right,v){
   if(v[1]===0)return;
   const t=M(lit(BigInt(v[0])),lit(BigInt(Math.abs(v[1]))));
   (v[1]>=0?right:left).push(t);
  }
  for(let j=0;j<d.n;j++){
   const left=[],right=[];
   for(const r of d.rows){const a=r.a.find(([i])=>i===j);if(a)pair(left,right,[r.p,a[1]])}
   pair(right,left,[d.D,d.c[j]]);
   out.push({name:"column-"+j,lhs:addAll(left),rhs:addAll(right),strict:false});
  }
  const left=[],right=[];
  for(const r of d.rows)pair(right,left,[r.p,r.b]);pair(left,right,[d.D,d.cap]);
  out.push({name:"cap",lhs:addAll(left),rhs:addAll(right),strict:false});return out;
 }
 function bigValue(t){switch(t[0]){case "z":return 0n;case "s":return bigValue(t[1])+1n;case "a":return bigValue(t[1])+bigValue(t[2]);case "m":return bigValue(t[1])*bigValue(t[2]);default:throw new Refuse("not ground")}}
 function facts(d,mode){
  return checks(d).map(c=>{
   const a=bigValue(c.lhs),b=bigValue(c.rhs),n=c.strict?b:b+1n;
   need(a<n,"unsafe arithmetic condition "+c.name);
   const p=mode==="literal"?cmp(a,n):ground(L(c.lhs,c.strict?c.rhs:S(c.rhs)));
   return {name:c.name,a:a.toString(),b:b.toString(),p};
  });
 }

 // PA equational proofs with free variables. Every inference is serialized.
 function calculus(P){
  function trans(i,j){
   const a=P.f(i),b=P.f(j);need(a[0]==="e"&&b[0]==="e"&&eq(a[2],b[1]),"symbolic trans");
   const v=Math.max(scope(a),scope(b));return P.mp(P.mp(P.ax(6,v,E(a[1],V(v)),b[1],b[2]),j),i);
  }
  function sym(i){const a=P.f(i),v=scope(a),x=a[1],y=a[2];return P.mp(P.mp(P.ax(6,v,E(V(v),x),x,y),i),P.ax(5,x))}
  function cong(i,ctx){
   const a=P.f(i),x=a[1],y=a[2],cx=ctx(x),cy=ctx(y),v=Math.max(scope(a),scope(cx),scope(cy));
   return P.mp(P.mp(P.ax(6,v,E(cx,ctx(V(v))),x,y),i),P.ax(5,cx));
  }
  const chain=(...xs)=>xs.reduce(trans);
  function spec(i,t){
   const f=P.f(i);need(f[0]==="u","raw specialization");
   const v=Math.max(scope(f),scope(t)),h=inst(f[1],V(v));
   need(eq(general(h,v),f),"raw specialization abstraction");
   return P.mp(P.ax(3,v,h,t),i);
  }
  function induction(v,h,base,Q){
   need(eq(P.f(base),subst(h,v,Z,0)),"induction base mismatch");
   need(eq(Q.f(Q.lines.length-1),subst(h,v,S(V(v)),0)),"induction step mismatch");
   const conditional=P.append(deduct(Q,h)),g=P.gen(conditional,v);
   return P.mp(P.ax(13,v,h),combine(P,base,g));
  }
  return {trans,sym,cong,chain,spec,induction};
 }
 function symbolicGraph(P){
  function open(target,ws){
   const outer=[];for(const w of ws){need(target[0]==="x","symbolic existential");outer.push([target,w]);target=inst(target[1],w)}
   return {outer,body:target};
  }
  function close(outer,i){for(const [f,w] of outer.reverse())i=introEx(P,f,w,i);return i}
  const cache=new Map();
  // Literal symbolic terms serve as their own graph values.
  function term(t){
   const key=enc(t);if(cache.has(key))return cache.get(key);
   const g=inst(graph(t),t);let i;
   if(t[0]==="v"||t[0]==="z"){need(eq(g,E(t,t)),"symbolic graph leaf");i=P.ax(5,t)}
   else{
    const children=t.slice(1),{outer,body}=open(g,children),proofs=[];let c=body;
    for(const a of children){need(c[0]==="c","symbolic graph shape");const j=term(a);
     need(eq(P.f(j),lower(c[1])),"symbolic child mismatch");proofs.push(j);c=c[2]}
    need(c[0]==="e"&&eq(c[1],c[2]),"symbolic graph core");i=P.ax(5,c[1]);
    for(const j of proofs.reverse())i=combine(P,j,i);i=close(outer,i);
   }
   need(eq(P.f(i),lower(g)),"symbolic graph proof end");cache.set(key,i);return i;
  }
  function lift(f,raw){
   const {outer,body}=open(tr(f),f.slice(1));
   const i=term(f[1]),j=term(f[2]);need(eq(P.f(i),lower(body[1]))&&eq(P.f(j),lower(body[2][1])),"lift graph shape");
   need(eq(P.f(raw),lower(body[2][2])),"lift raw atom mismatch");
   const p=close(outer,combine(P,i,combine(P,j,raw)));
   need(eq(P.f(p),translated(f)),"lifted atom mismatch");return p;
  }
  function order(a,b,w,i){
   const f=L(a,b),ex=X(E(A(shift(a,1),S(V(0))),shift(b,1)));
   need(eq(P.f(i),E(A(a,S(w)),b)),"strict-order witness mismatch");
   const j=introEx(P,ex,w,i);need(eq(P.f(j),lower(f)),"order lowering mismatch");return lift(f,j);
  }
  return {term,lift,order};
 }
 const x=V(0),y=V(1),z=V(2);
 const names=["refl","add-zero-right","add-succ-right","mul-zero-right","mul-succ-right",
  "add-zero-left","mul-zero-left","add-succ-left","add-assoc","add-comm","mul-one-right",
  "lt-succ","lt-add-succ","lt-comm-succ"];
 function rawRule(name,P){
  const K=calculus(P);
  function leftZero(){
   const h=E(A(Z,x),x),b=P.ax(9,Z),Q=new Proof(),T=calculus(Q),q=Q.hyp(h);
   T.trans(Q.ax(10,Z,x),T.cong(q,S));return {h,closed:K.induction(0,h,b,Q)};
  }
  function succLeft(){
   const h=E(A(S(x),y),S(A(x,y))),b=K.trans(P.ax(9,S(x)),K.sym(K.cong(P.ax(9,x),S)));
   const Q=new Proof(),T=calculus(Q),q=Q.hyp(h);
   T.chain(Q.ax(10,S(x),y),T.cong(q,S),T.sym(T.cong(Q.ax(10,x,y),S)));
   return {h,closed:K.induction(1,h,b,Q)};
  }
  function assoc(){
   const h=E(A(A(x,y),z),A(x,A(y,z))),b=K.trans(P.ax(9,A(x,y)),K.sym(K.cong(P.ax(9,y),u=>A(x,u))));
   const Q=new Proof(),T=calculus(Q),q=Q.hyp(h);
   T.chain(Q.ax(10,A(x,y),z),T.cong(q,S),T.sym(Q.ax(10,x,A(y,z))),T.sym(T.cong(Q.ax(10,y,z),u=>A(x,u))));
   return {h,closed:K.induction(2,h,b,Q)};
  }
  function comm(){
   const l=leftZero(),s=succLeft(),h=E(A(x,y),A(y,x)),b=K.trans(P.ax(9,x),K.sym(K.spec(l.closed,x)));
   const su=P.gen(s.closed,0),twice=K.spec(K.spec(su,y),x);
   need(eq(P.f(twice),E(A(S(y),x),S(A(y,x)))),"succ-left specialization");
   const ih=ident(P,h),v=scope(h);
   const ca=P.ax(6,v,E(S(A(x,y)),S(V(v))),A(x,y),A(y,x));
   const cg=underMP(P,h,underMP(P,h,under(P,h,ca),ih),under(P,h,P.ax(5,S(A(x,y)))));
   function utr(i,j){
    const u=P.f(i)[2],w=P.f(j)[2],f=Math.max(scope(h),scope(u),scope(w));need(eq(u[2],w[1]),"under trans mismatch");
    return underMP(P,h,underMP(P,h,under(P,h,P.ax(6,f,E(u[1],V(f)),w[1],w[2])),j),i);
   }
   const step=utr(utr(under(P,h,P.ax(10,x,y)),cg),under(P,h,K.sym(twice)));
   need(eq(P.f(step),I(h,subst(h,1,S(y),0))),"comm induction step");
   return {h,closed:P.mp(P.ax(13,1,h),combine(P,b,P.gen(step,1)))};
  }
  let f,i,n;
  switch(name){
   case "refl":f=E(x,x);i=P.ax(5,x);n=1;break;
   case "add-zero-right":f=E(A(x,Z),x);i=P.ax(9,x);n=1;break;
   case "add-succ-right":f=E(A(x,S(y)),S(A(x,y)));i=P.ax(10,x,y);n=2;break;
   case "mul-zero-right":f=E(M(x,Z),Z);i=P.ax(11,x);n=1;break;
   case "mul-succ-right":f=E(M(x,S(y)),A(M(x,y),x));i=P.ax(12,x,y);n=2;break;
   case "add-zero-left":{const a=leftZero();f=a.h;i=K.spec(a.closed,x);n=1;break}
   case "mul-zero-left":{
    const h=E(M(Z,x),Z),b=P.ax(11,Z),Q=new Proof(),T=calculus(Q),q=Q.hyp(h);
    T.chain(Q.ax(12,Z,x),T.cong(q,u=>A(u,Z)),Q.ax(9,Z));const c=K.induction(0,h,b,Q);f=h;i=K.spec(c,x);n=1;break
   }
   case "add-succ-left":{const a=succLeft();f=a.h;i=K.spec(a.closed,y);n=2;break}
   case "add-assoc":{const a=assoc();f=a.h;i=K.spec(a.closed,z);n=3;break}
   case "add-comm":{const a=comm();f=a.h;i=K.spec(a.closed,y);n=2;break}
   case "mul-one-right":{
    const a=leftZero();f=E(M(x,S(Z)),x);i=K.chain(P.ax(12,x,Z),K.cong(P.ax(11,x),u=>A(u,x)),K.spec(a.closed,x));n=1;break
   }
   case "lt-succ":f=L(x,S(x));i=K.trans(P.ax(10,x,Z),K.cong(P.ax(9,x),S));n=1;break;
   case "lt-add-succ":f=L(x,A(x,S(y)));i=P.ax(5,f[2]);n=2;break;
   case "lt-comm-succ":{
    const a=comm(),i0=K.spec(a.closed,y),b=K.cong(i0,S);
    f=L(A(x,y),S(A(y,x)));i=K.chain(P.ax(10,A(x,y),Z),K.cong(P.ax(9,A(x,y)),S),b);n=2;break
   }
   default:throw new Refuse("unknown rule");
  }
  return {f,i,n};
 }

 // Elimination of an equality between variables through the actual
 // value-graph translation. The logical rules reduce to A/M/G records.
 function explode(P,f){
  const i=P.mp(P.ax(0,N(B),N(f)),ident(P,B));
  return P.mp(P.ax(2,B,f),i);
 }
 function projectionRule(p,q,side){
  const c=LC(p,q),g=side===0?p:q,ng=N(g),Q0=new Proof(),h=Q0.hyp(ng);
  let Q,k;
  if(side===0){
   const a=Q0.hyp(p),f=Q0.mp(h,a);
   Q0.mp(explode(Q0,N(q)),f);
   Q=deduct(Q0,p);k=Q.lines.length-1;
  }else{Q=Q0;k=Q.mp(Q.ax(0,ng,p),h)}
  Q.mp(Q.hyp(c),k);
  const T=deduct(deduct(Q,c),ng),i=T.lines.length-1;
  T.mp(T.ax(2,c,g),i);return T;
 }
 function project(P,i,p,q,side){
  need(eq(P.f(i),LC(p,q)),"projection premise");
  return P.mp(P.append(projectionRule(p,q,side)),i);
 }
 function eliminateEx(P,ex,v,i){
  need(ex[0]==="x"&&!free(ex,v),"existential elimination variable");
  const a=lower(inst(ex[1],V(v))),h=P.f(i),t=h[2],nt=N(t);
  need(h[0]==="i"&&eq(h[1],a)&&!free(t,v),"existential elimination premise");
  const j=P.ax(0,nt,a),ax=P.ax(1,a,t,B),k=underMP(P,nt,under(P,nt,ax),j);
  const contra=underMP(P,nt,k,under(P,nt,i));
  need(eq(P.f(contra),I(nt,N(a))),"contrapositive");
  const quantified=P.gen(contra,v),u=P.mp(P.ax(4,v,nt,N(a)),quantified),all=P.f(u)[2];
  need(eq(N(all),lower(ex)),"existential elimination abstraction");
  const Q=new Proof(),p=Q.hyp(all),q=Q.hyp(N(all));Q.mp(q,p);
  const dd=P.append(deduct(deduct(Q,N(all)),all)),result=underMP(P,nt,under(P,nt,dd),u);
  return P.mp(P.ax(2,lower(ex),t),result);
 }
 function conditionalRule(name){
  const n=name==="eq-sym"?2:3,ante=E(x,y),goal=name==="eq-sym"?E(y,x):E(A(x,z),A(y,z));
  const f=I(ante,goal),trA=tr(ante),a=V(n),b=V(n+1),inner=inst(trA[1],a),body=inst(inner[1],b);
  need(body[0]==="c"&&body[2][0]==="c","variable graph form");
  const p=lower(body[1]),q=lower(body[2][1]),r=lower(body[2][2]),Q=new Proof(),K=calculus(Q);
  const i=Q.hyp(lower(body)),pa=project(Q,i,p,LC(q,r),0),qr=project(Q,i,p,LC(q,r),1);
  const qb=project(Q,qr,q,r,0),ab=project(Q,qr,q,r,1),e=K.chain(K.sym(pa),ab,qb);
  need(eq(Q.f(e),ante),"graph equality elimination");
  const raw=name==="eq-sym"?K.sym(e):K.cong(e,t=>A(t,z));
  symbolicGraph(Q).lift(goal,raw);
  const P=deduct(Q,lower(body)),ii=P.lines.length-1;
  let j=eliminateEx(P,inner,n+1,ii);j=eliminateEx(P,trA,n,j);
  need(eq(P.f(j),translated(f)),"conditional graph end");
  for(let k=0;k<n;k++)j=P.gen(j,k);
  return {...base(nest(n,f,U),P),arity:n};
 }
 function trueClosed(f){
  if(f[0]==="e")return bigValue(f[1])===bigValue(f[2]);
  if(f[0]==="l")return bigValue(f[1])<bigValue(f[2]);
  if(f[0]==="b")return false;
  if(f[0]==="i")return !trueClosed(f[1])||trueClosed(f[2]);
  throw new Refuse("unsupported semantic instance");
 }
 function universalRule(name){
  if(name==="eq-sym"||name==="eq-add-cong")return conditionalRule(name);
  const P=new Proof(),r=rawRule(name,P),G=symbolicGraph(P);
  let i=r.f[0]==="l"?G.order(r.f[1],r.f[2],name==="lt-add-succ"?y:Z,r.i):G.lift(r.f,r.i);
  for(let j=0;j<r.n;j++)i=P.gen(i,j);
  const f=nest(r.n,r.f,U);need(eq(P.f(i),translated(f)),"generalized rule end");
  return {...base(f,P),arity:r.n};
 }
 function instantiate(rule,args){
  need(args.length===rule.arity,"arity mismatch");let c=rule;
  for(const a of args.slice().reverse())c=specialize(c,a);
  need(scope(c.f)===0,"instance scope");return c;
 }

 // Scoped natural-deduction conveniences compiled entirely into upstream
 // Hilbert records. Track temporary hypotheses by LINE ID, not formula.
 const depCache=new WeakMap();
 function dependencies(P,i){
  let m=depCache.get(P);if(!m){m=new Map();depCache.set(P,m)}
  if(m.has(i))return m.get(i);
  const a=P.lines[i];let d;
  if(a.k==="H")d=new Set([i]);
  else if(a.k==="M")d=new Set([...dependencies(P,a.i),...dependencies(P,a.j)]);
  else if(a.k==="G"){
   d=dependencies(P,a.i);for(const h of d)need(!free(P.f(h),a.v),"generalization with free hypothesis");
  }else d=new Set();
  m.set(i,d);return d;
 }
 function checkedGen(P,i,v){
  for(const h of dependencies(P,i))need(!free(P.f(h),v),"generalization freshness");
  return P.gen(i,v);
 }
 function discharge(P,h,i){
  const a=P.f(h),memo=new Map();
  need(P.lines[h].k==="H","discharge requires assumption");
  function go(j){
   if(memo.has(j))return memo.get(j);
   const row=P.lines[j];let k;
   if(!dependencies(P,j).has(h))k=under(P,a,j);
   else if(j===h)k=ident(P,a);
   else if(row.k==="M")k=underMP(P,a,go(row.i),go(row.j));
   else if(row.k==="G"){
    need(!free(a,row.v),"discharge generalization freshness");
    const q=checkedGen(P,go(row.i),row.v);k=P.mp(P.ax(4,row.v,a,P.f(row.i)),q);
   }else throw new Refuse("dependent rule unsupported");
   need(eq(P.f(k),I(a,P.f(j))),"discharge end mismatch");memo.set(j,k);return k;
  }
  return go(i);
 }
 function suppose(P,f,fn){const h=P.hyp(f);return discharge(P,h,fn(h))}
 function live(P,last){
  need(dependencies(P,last).size===0,"live assumptions");const keep=new Set();
  function go(i){if(keep.has(i))return;keep.add(i);const a=P.lines[i];if(a.k==="M"){go(a.i);go(a.j)}else if(a.k==="G")go(a.i);else need(a.k==="A","unclosed line")}
  go(last);
  const Q=new Proof(),m=new Map();
  for(let i=0;i<=last;i++)if(keep.has(i)){
   const a=P.lines[i];const j=a.k==="M"?Q.put({...a,i:m.get(a.i),j:m.get(a.j)}):a.k==="G"?Q.put({...a,i:m.get(a.i)}):Q.put(a);m.set(i,j);
  }return Q;
 }
 function fastProject(P,i,p,q,side){
  need(eq(P.f(i),LC(p,q)),"projection shape");
  const goal=side===0?p:q,ng=N(goal),c=LC(p,q);
  const d=suppose(P,ng,h=>{
   let t;
   if(side===0)t=suppose(P,p,a=>P.mp(explode(P,N(q)),P.mp(h,a)));
   else t=P.mp(P.ax(0,ng,p),h);
   return suppose(P,c,b=>P.mp(b,t));
  });
  return P.mp(P.mp(P.ax(2,c,goal),d),i);
 }
 // Elimination of an existential under arbitrary surrounding hypotheses,
 // provided the eigenvariable occurs free in none of them.
 function elim(P,ex,v,imp){
  const body=lower(inst(ex[1],V(v))),g=P.f(imp)[2];
  need(ex[0]==="x"&&!free(ex,v)&&!free(g,v)&&eq(P.f(imp),I(body,g)),"existential elimination shape");
  for(const h of dependencies(P,imp))need(!free(P.f(h),v),"existential eigenvariable in hypothesis");
  const ng=N(g);
  const contra=suppose(P,ng,h=>suppose(P,body,a=>P.mp(h,P.mp(imp,a))));
  const gen=checkedGen(P,contra,v),u=P.mp(P.ax(4,v,ng,N(body)),gen),all=P.f(u)[2];
  need(eq(N(all),lower(ex)),"existential negated universal");
  const d=suppose(P,ng,h=>suppose(P,lower(ex),a=>P.mp(a,P.mp(u,h))));
  return P.mp(P.ax(2,lower(ex),g),d);
 }
 function engine(P,n){
  const K=calculus(P),G=symbolicGraph(P),lemmas=new Map();let next=n+3;
  const fresh=()=>V(next++);
  function rule(name,args){
   if(!lemmas.has(name)){
    const r=rawRule(name,P);let i=r.i;
    for(let j=0;j<r.n;j++)i=checkedGen(P,i,j);
    lemmas.set(name,{i,n:r.n});
   }
   const r=lemmas.get(name);need(args.length===r.n,"ordinary rule arity");
   let j=r.i;for(const t of args.slice().reverse())j=K.spec(j,t);return j;
  }
  function replaceRel(i,e,ctx){
   const [_,a,b]=P.f(e),f=P.f(i),v=Math.max(scope(f),scope(P.f(e)),scope(ctx(b)));
   need(eq(f,ctx(a)),"formula replacement source");
   return P.mp(P.mp(P.ax(6,v,ctx(V(v)),a,b),e),i);
  }
  function useEx(ex,i,fn){
   need(ex[0]==="x"&&eq(P.f(i),lower(ex)),"existential premise");
   const v=fresh(),body=inst(ex[1],v);
   const d=suppose(P,lower(body),h=>fn(v,body,h));return P.mp(elim(P,ex,v[1],d),i);
  }
  function splitConj(f,i){
   need(f[0]==="c"&&eq(P.f(i),lower(f)),"conjunction premise");
   return [fastProject(P,i,lower(f[1]),lower(f[2]),0),fastProject(P,i,lower(f[1]),lower(f[2]),1)];
  }
  // The equality of a term and its graph value is derivable from the
  // graph itself, recursively eliminating each child witness.
  const graphLemmas=new Map();
  function graphImp(t,v){
   const g=inst(graph(t),v),want=E(v,t),key=enc(g)+":"+enc(want);
   if(graphLemmas.has(key))return graphLemmas.get(key);
   const j=suppose(P,lower(g),h=>{
    if(t[0]==="v"||t[0]==="z"){need(eq(P.f(h),want),"graph leaf");return h}
    const child=t.slice(1),w=[];
    function go(f,i,k){
     if(k<child.length)return useEx(f,i,(a,b,h)=>{w.push(a);const r=go(b,h,k+1);w.pop();return r});
     let c=f,h=i,es=[];
     for(let u=0;u<child.length;u++){
      const [a,b]=splitConj(c,h);es.push(P.mp(graphImp(child[u],w[u]),a));c=c[2];h=b;
     }
     // Core: v=op(w...). Replace each witness by the actual child term.
     let cur=w.slice();
     for(let u=0;u<child.length;u++){
      const j=u;h=replaceRel(h,es[u],a=>E(v,[t[0],...cur.map((b,k)=>k===j?a:b)]));cur[u]=child[u];
     }
     need(eq(P.f(h),want),"composite graph core");return h;
    }
    return go(g,h,0);
   });graphLemmas.set(key,j);return j;
  }
  function atomImp(f){
   const t=tr(f),want=lower(f);
   return suppose(P,lower(t),h=>useEx(t,h,(a,u,i)=>useEx(u,i,(b,c,j)=>{
    const [ga,rest]=splitConj(c,j),[gb,rel]=splitConj(c[2],rest);
    const ea=P.mp(graphImp(f[1],a),ga),eb=P.mp(graphImp(f[2],b),gb);
    const op=f[0]==="e"?E:L;
    return replaceRel(replaceRel(rel,ea,x=>lower(op(x,b))),eb,y=>lower(op(f[1],y)));
   })));
  }
  const add=(a,b)=>A(a,b);
  const atomEq=(a,b)=>E(a,b);
  const as=(a,b,c)=>rule("add-assoc",[a,b,c]),co=(a,b)=>rule("add-comm",[a,b]),
   ar=(a,b)=>P.ax(10,a,b),al=(a,b)=>rule("add-succ-left",[a,b]),zr=a=>P.ax(9,a),zl=a=>rule("add-zero-left",[a]);
  // Normalize additive expressions to a sorted right-associated sum of
  // variable/opaque atoms and unary successors. Every rewrite has a PA proof.
  const one=S(Z);
  function flat(t){
   if(t[0]==="z")return [];
   if(t[0]==="s")return [...flat(t[1]),one];
   if(t[0]==="a")return [...flat(t[1]),...flat(t[2])];
   return [t];
  }
  const sum=xs=>xs.reduceRight((b,a)=>A(a,b),Z);
  function appendProof(xs,ys){
   if(!xs.length)return zl(sum(ys));
   const a=xs[0],tail=xs.slice(1);
   return K.chain(as(a,sum(tail),sum(ys)),K.cong(appendProof(tail,ys),u=>A(a,u)));
  }
  function norm(t){
   if(t[0]==="z")return P.ax(5,Z);
   if(t[0]==="s"){
    const a=t[1],f=flat(a),i=norm(a);
    const toPlus=K.sym(K.chain(ar(a,Z),K.cong(zr(a),S)));
    return K.chain(toPlus,K.cong(i,u=>A(u,one)),K.cong(K.sym(zr(one)),u=>A(sum(f),u)),appendProof(f,[one]));
   }
   if(t[0]==="a"){
    const a=t[1],b=t[2],fa=flat(a),fb=flat(b);
    return K.chain(K.cong(norm(a),u=>A(u,b)),K.cong(norm(b),u=>A(sum(fa),u)),appendProof(fa,fb));
   }
   return K.sym(zr(t));
  }
  function swap(xs,j){
   if(j>0)return K.cong(swap(xs.slice(1),j-1),u=>A(xs[0],u));
   const [a,b,...tail]=xs,t=sum(tail);
   return K.chain(K.sym(as(a,b,t)),K.cong(co(a,b),u=>A(u,t)),as(b,a,t));
  }
  function sorted(t){
   const xs=flat(t),cur=xs.slice();let i=norm(t);
   for(let k=1;k<cur.length;k++)for(let j=k;j>0&&enc(cur[j-1])>enc(cur[j]);j--){
    i=K.trans(i,swap(cur,j-1));[cur[j-1],cur[j]]=[cur[j],cur[j-1]];
   }
   return {i,term:sum(cur)};
  }
  function additiveEq(a,b){
   if(eq(a,b))return P.ax(5,a);const u=sorted(a),v=sorted(b);
   need(eq(u.term,v.term),"additive normal forms differ");return K.trans(u.i,K.sym(v.i));
  }
  // For <= use a<S(b). Lowering exposes a+S(w)=S(b);
  // recursion axiom 10 and injectivity recover a+w=b.
  function withLe(f,i,fn){
   need(f[0]==="l"&&f[2][0]==="s","expected successor bound");
   const a=f[1],b=f[2][1],ex=X(E(A(shift(a,1),S(V(0))),S(shift(b,1))));
   return useEx(ex,i,(w,body,h)=>{
    const e=K.trans(K.sym(ar(a,w)),h);
    const j=P.mp(P.ax(7,A(a,w),b),e);return fn(w,j);
   });
  }
  function proveLe(a,b,w,i){
   need(eq(P.f(i),E(A(a,w),b)),"non-strict witness");
   const e=K.trans(ar(a,w),K.cong(i,S));return G.order(a,S(b),w,e);
  }
  function withLt(f,i,fn){
   const a=f[1],b=f[2],ex=X(E(A(shift(a,1),S(V(0))),shift(b,1)));
   return useEx(ex,i,(w,body,h)=>fn(w,h));
  }

  function fixed(name,args,build){
   if(!lemmas.has(name)){
    const {i,n:r}=build();let j=i;for(let k=0;k<r;k++)j=checkedGen(P,j,k);
    lemmas.set(name,{i:j,n:r});
   }
   const r=lemmas.get(name);need(args.length===r.n,"fixed lemma arity");
   let j=r.i;for(const t of args.slice().reverse())j=K.spec(j,t);return j;
  }
  function induct(v,h,b,step){
   need(eq(P.f(b),subst(h,v,Z,0)),"scoped induction base");
   const i=suppose(P,h,step);need(eq(P.f(i),I(h,subst(h,v,S(V(v)),0))),"scoped induction step");
   return P.mp(P.ax(13,v,h),combine(P,b,checkedGen(P,i,v)));
  }
  function dist(k,a,b){
   return fixed("mul-dist",[k,a,b],()=>{
    const h=E(M(x,A(y,z)),A(M(x,y),M(x,z)));
    const base=K.chain(K.cong(zr(y),u=>M(x,u)),K.sym(zr(M(x,y))),
     K.sym(K.cong(P.ax(11,x),u=>A(M(x,y),u))));
    const p=induct(2,h,base,ih=>K.chain(
     K.cong(ar(y,z),u=>M(x,u)),P.ax(12,x,A(y,z)),K.cong(ih,u=>A(u,x)),
     as(M(x,y),M(x,z),x),K.sym(K.cong(P.ax(12,x,z),u=>A(M(x,y),u)))));
    return {i:K.spec(p,z),n:3};
   });
  }
  function cancel(a,b,c){
   return fixed("add-cancel",[a,b,c],()=>{
    const h=I(E(A(x,z),A(y,z)),E(x,y));
    const base=suppose(P,E(A(x,Z),A(y,Z)),i=>K.chain(K.sym(zr(x)),i,zr(y)));
    const p=induct(2,h,base,ih=>suppose(P,E(A(x,S(z)),A(y,S(z))),i=>{
     const e=K.chain(K.sym(ar(x,z)),i,ar(y,z));
     return P.mp(ih,P.mp(P.ax(7,A(x,z),A(y,z)),e));
    }));
    return {i:K.spec(p,z),n:3};
   });
  }

  function raa(goal,fn){
   const nn=suppose(P,N(goal),fn);need(eq(P.f(nn),N(N(goal))),"contradiction shape");
   const d=suppose(P,N(goal),h=>suppose(P,N(N(goal)),k=>P.mp(k,h)));
   return P.mp(P.mp(P.ax(2,N(N(goal)),goal),d),nn);
  }
  function predecessor(t){
   const shape=a=>X(E(shift(a,1),S(V(0))));
   return fixed("predecessor",[t],()=>{
    const h=I(N(E(x,Z)),lower(shape(x)));
    const base=suppose(P,N(E(Z,Z)),bad=>P.mp(explode(P,lower(shape(Z))),P.mp(bad,P.ax(5,Z))));
    const p=induct(0,h,base,_=>under(P,N(E(S(x),Z)),introEx(P,shape(S(x)),x,P.ax(5,S(x)))));
    return {i:K.spec(p,x),n:1};
   });
  }
  function twice(t){
   const two=S(S(Z));
   return fixed("twice",[t],()=>{
    const h=E(M(two,x),A(x,x)),b=K.trans(P.ax(11,two),K.sym(zr(Z)));
    const j=induct(0,h,b,ih=>K.chain(P.ax(12,two,x),K.cong(ih,u=>A(u,two)),additiveEq(A(A(x,x),two),A(S(x),S(x)))));
    return {i:K.spec(j,x),n:1};
   });
  }
  const suc=(t,n)=>{while(n--)t=S(t);return t};

  // Pull successor symbols outside additions without expanding and sorting
  // a multiset of unary ones. Each move uses recursion axiom 10 or the
  // already constructed left-successor identity.
  function pullSucc(t){
   if(t[0]==="s"){
    const r=pullSucc(t[1]);return {base:r.base,count:r.count+1,i:K.cong(r.i,S)};
   }
   if(t[0]!=="a")return {base:t,count:0,i:P.ax(5,t)};
   const a=pullSucc(t[1]),b=pullSucc(t[2]),a1=suc(a.base,a.count),b1=suc(b.base,b.count);
   function move(i,j){
    if(j)return K.trans(ar(suc(a.base,i),suc(b.base,j-1)),K.cong(move(i,j-1),S));
    if(i)return K.trans(al(suc(a.base,i-1),b.base),K.cong(move(i-1,0),S));
    return P.ax(5,A(a.base,b.base));
   }
   return {base:A(a.base,b.base),count:a.count+b.count,
    i:K.chain(K.cong(a.i,u=>A(u,t[2])),K.cong(b.i,u=>A(a1,u)),move(a.count,b.count))};
  }
  function constantAdd(t,want){
   const r=pullSucc(t);need(eq(r.base,A(Z,Z))&&eq(suc(Z,r.count),want),"constant addition form");
   return K.trans(r.i,K.cong(zr(Z),u=>suc(u,r.count)));
  }
  // Fixed-cap arithmetic lemma: 3*t + (u+v) = 10 -> t < 5.
  // The predecessor lemma, iterated five times, gives the exhaustive
  // cases t=0..4 or t=S^5(q); no numerical evaluation of symbolic terms.
  function capFour(t,u,v){
   const ten=unary(10n),four=unary(4n),five=S(four);
   const triple=a=>A(A(a,a),a),lhs=(a,b,c)=>A(triple(a),A(b,c));
   return fixed("cap-four",[t,u,v],()=>{
    const pre=E(lhs(x,y,z),ten),goal=lower(L(x,five));
    const out=suppose(P,pre,h=>{
     function peel(q,k,identity,ng){
      need(eq(P.f(identity),E(x,suc(q,k))),"predecessor chain");
      if(k===5){
       const a=suc(q,k),sum=lhs(a,y,z),rest=lhs(q,y,z);
       const pulled=pullSucc(sum);need(eq(pulled.base,rest)&&pulled.count===15,"triple successor pull");
       let j=K.chain(K.sym(pulled.i),K.sym(K.cong(identity,r=>lhs(r,y,z))),h);
       for(let l=0;l<10;l++){
        const e=P.f(j);need(e[1][0]==="s"&&e[2][0]==="s","successor cancellation shape");
        j=P.mp(P.ax(7,e[1][1],e[2][1]),j);
       }
       const e=P.f(j);need(e[1][0]==="s"&&eq(e[2],Z),"nonzero contradiction shape");
       return P.mp(P.ax(8,e[1][1]),j);
      }
      const e0=E(q,Z),ex=X(E(shift(q,1),S(V(0))));
      const noZero=suppose(P,e0,eq0=>{
        const a=K.trans(identity,K.cong(eq0,r=>suc(r,k))),sl=unary(BigInt(4-k));
        const lhsEq=K.chain(K.cong(a,r=>A(r,S(sl))),constantAdd(A(suc(Z,k),S(sl)),five));
        const raw=X(E(A(shift(x,1),S(V(0))),shift(five,1)));
        return P.mp(ng,introEx(P,raw,sl,lhsEq));
       });
       const nz=P.mp(predecessor(q),noZero);
       return useEx(ex,nz,(next,body,j)=>peel(next,k+1,K.trans(identity,K.cong(j,r=>suc(r,k))),ng));
     }
     return raa(goal,ng=>peel(x,0,P.ax(5,x),ng));
    });
    return {i:out,n:3};
   });
  }

  // Raw (lowered) order goals, without the extra surface value graph.
  function rawLt(a,b,w,i){
   const ex=X(E(A(shift(a,1),S(V(0))),shift(b,1)));
   need(eq(P.f(i),E(A(a,S(w)),b)),"raw strict witness");
   return introEx(P,ex,w,i);
  }
  function rawLe(a,b,w,i){
   need(eq(P.f(i),E(A(a,w),b)),"raw weak witness");
   return rawLt(a,S(b),w,K.trans(ar(a,w),K.cong(i,S)));
  }
  const le=(a,b)=>L(a,S(b));
  // Prove not(a<=b) -> b<a by induction on b, with a universally
  // quantified in the induction predicate. Every predecessor case is
  // constructive under a temporary negated bound.
  function complement(a,b){
   return fixed("order-complement",[a,b],()=>{
    const form=(a,b)=>I(N(lower(le(a,b))),lower(L(b,a)));
    const h=general(form(x,y),0);
    const base=suppose(P,N(lower(le(x,Z))),bad=>{
     const nz=suppose(P,E(x,Z),e=>{
      const j=K.trans(K.cong(e,t=>A(t,Z)),zr(Z));
      return P.mp(bad,rawLe(x,Z,Z,j));
     });
     const ex=X(E(shift(x,1),S(V(0))));
     return useEx(ex,P.mp(predecessor(x),nz),(v,body,j)=>rawLt(Z,x,v,K.trans(zl(S(v)),K.sym(j))));
    });
    const b0=checkedGen(P,base,0);
    const step=induct(1,h,b0,ih=>{
     const r=suppose(P,N(lower(le(x,S(y)))),bad=>{
      const nz=suppose(P,E(x,Z),e=>{
       const j=K.trans(K.cong(e,t=>A(t,S(y))),zl(S(y)));
       return P.mp(bad,rawLe(x,S(y),S(y),j));
      });
      const ex=X(E(shift(x,1),S(V(0))));
      return useEx(ex,P.mp(predecessor(x),nz),(v,body,j)=>{
       const badV=suppose(P,lower(le(v,y)),lv=>P.mp(bad,withLe(le(v,y),lv,(w,e)=>{
        const e1=K.chain(K.cong(j,t=>A(t,w)),al(v,w),K.cong(e,S));
        return rawLe(x,S(y),w,e1);
       })));
       const gt=P.mp(K.spec(ih,v),badV);
       return withLt(L(y,v),gt,(w,e)=>rawLt(S(y),x,w,K.chain(al(y,S(w)),K.cong(e,S),K.sym(j))));
      });
     });
     return checkedGen(P,r,0);
    });
    return {i:K.spec(K.spec(step,y),x),n:2};
   });
  }
  // Prove cancellation of positive scaling in the natural domain. If
  // a>b, use an explicit strict slack witness and distributivity to show
  // that the opposite scaled inequality would make a successor zero.
  function positiveCancel(a,b,k){
   return fixed("positive-factor-cancel",[a,b,k],()=>{
    const m=S(z),pre=le(M(m,x),M(m,y)),goal=lower(le(x,y));
    const i=suppose(P,lower(pre),h=>raa(goal,bad=>{
     const gt=P.mp(complement(x,y),bad);
     return withLt(L(y,x),gt,(v,e)=>withLe(pre,h,(w,f)=>{
      const u=M(m,v),d=A(u,z),my=M(m,y),mx=M(m,x);
      const e1=K.chain(K.sym(dist(m,y,S(v))),K.cong(e,t=>M(m,t)));
      const e2=K.chain(K.cong(K.sym(P.ax(12,m,v)),t=>A(my,t)),e1);
      // e2: my + (u+m) = mx. u+m = S(u+z).
      const e3=K.trans(K.cong(K.sym(ar(u,z)),t=>A(my,t)),e2);
      let j=K.chain(K.sym(as(my,S(d),w)),K.cong(e3,t=>A(t,w)),f,K.sym(zr(my)));
      // j: my+(S(d)+w)=my+0; commute the common my to the right.
      j=K.chain(co(A(S(d),w),my),j,co(my,Z));
      j=P.mp(cancel(A(S(d),w),Z,my),j);
      const q=K.trans(K.sym(al(d,w)),j);
      return P.mp(P.ax(8,A(d,w)),q);
     }));
    }));
    return {i,n:3};
   });
  }

  function mulSuccLeft(a,b){
   return fixed("mul-succ-left",[a,b],()=>{
    const h=E(M(S(x),y),A(M(x,y),y)),
      b0=K.chain(P.ax(11,S(x)),K.sym(zr(Z)),K.sym(K.cong(P.ax(11,x),t=>A(t,Z))));
    const j=induct(1,h,b0,ih=>K.chain(P.ax(12,S(x),y),K.cong(ih,t=>A(t,S(x))),
      additiveEq(A(A(M(x,y),y),S(x)),A(A(M(x,y),x),S(y))),
      K.cong(K.sym(P.ax(12,x,y)),t=>A(t,S(y)))));
    return {i:K.spec(j,y),n:2};
   });
  }
  function repeated(k,t){
   if(k===0)return {term:Z,i:rule("mul-zero-left",[t])};
   const r=repeated(k-1,t),a=unary(BigInt(k-1));
   return {term:A(r.term,t),i:K.chain(mulSuccLeft(a,t),K.cong(r.i,u=>A(u,t)))};
  }
  function numeralValue(t){
   let k=0;while(t[0]==="s"){k++;t=t[1]}
   need(t[0]==="z"&&k<=16,"unsupported coefficient numeral");return k;
  }
  function expand(t){
   if(t[0]==="a"){const a=expand(t[1]),b=expand(t[2]);return {term:A(a.term,b.term),i:K.chain(K.cong(a.i,u=>A(u,t[2])),K.cong(b.i,u=>A(a.term,u)))}}
   if(t[0]==="m"){
    const k=numeralValue(t[1]),r=expand(t[2]),q=repeated(k,r.term);
    return {term:q.term,i:K.chain(K.cong(r.i,u=>M(t[1],u)),q.i)};
   }
   return {term:t,i:P.ax(5,t)};
  }
  function compactEq(a,b){
   if(eq(a,b))return P.ax(5,a);
   const u=pullSucc(a),v=pullSucc(b);need(u.count===v.count,"constant count mismatch");
   const r=additiveEq(u.base,v.base);
   return K.chain(u.i,K.cong(r,t=>suc(t,u.count)),K.sym(v.i));
  }
  return {K,G,rule,fresh,replaceRel,useEx,splitConj,graphImp,atomImp,additiveEq,withLe,proveLe,withLt,as,co,ar,al,zr,zl,dist,cancel,capFour,twice,rawLe,rawLt,complement,positiveCancel,expand,compactEq};
 }
 const FIXTURES=[
  {name:"fractional-generic",n:2,rows:[{a:[2,1],b:5,p:1},{a:[1,2],b:5,p:1}],c:[1,1],cap:4,D:3},
  {name:"signed-generic",n:2,rows:[{a:[2,-1],b:2,p:1},{a:[0,1],b:3,p:1}],c:[1,0],cap:3,D:2},
  {name:"signed-objective",n:2,rows:[{a:[1,-1],b:1,p:1}],c:[1,-1],cap:1,D:1},
  {name:"surplus-generic",n:2,rows:[{a:[1,0],b:2,p:2}],c:[1,0],cap:4,D:1},
  {name:"negative-rhs",n:1,rows:[{a:[-1],b:-2,p:1}],c:[-1],cap:-1,D:1},
  {name:"three-var",n:3,rows:[{a:[1,1,0],b:3,p:1},{a:[0,-1,1],b:2,p:1}],c:[1,0,1],cap:5,D:1},
  {name:"padding",n:2,rows:[{a:[1,0],b:2,p:1}],c:[1,-1],cap:2,D:1},
  {name:"weighted",n:2,rows:[{a:[1,1],b:2,p:2}],c:[1,0],cap:2,D:2},
  {name:"empty-zero",n:1,rows:[],c:[0],cap:0,D:1}
 ];
 const fixtureMap=new Map([...FIXTURES,...(options.fixtures||[])].map(f=>[f.name,f]));
 const homogeneous=new Map();
 if(options.homogeneous)for(const name of ["signed-objective","fractional-generic"]){
  const f=fixtureMap.get(name),label=name==="signed-objective"?"homogeneous-signed":"homogeneous-fractional";
  const g={name:label,n:f.n+1,rows:f.rows.map(r=>({a:[...r.a,-r.b],b:0,p:r.p})),c:[...f.c,-f.cap],cap:0,D:f.D};
  homogeneous.set(label,f);fixtureMap.set(label,g);
 }
 const ruleNames=["positive-factor-cancel"];
 function construct(name){
  const P=new Proof(),n=fixtureMap.has(name)?fixtureMap.get(name).n:name==="le-add"||name==="lt-add"?4:name==="fractional"||name==="eq-sym"?2:3,E0=engine(P,n),K=E0.K,w=V(3);
  const le=(a,b)=>L(a,S(b));
  let pre,goal,body;
  if(fixtureMap.has(name)){
   const f=fixtureMap.get(name),D=f.D;
   need(Number.isSafeInteger(D)&&D>=1&&D<=4&&f.n>=1&&f.n<=4&&f.rows.length<=4,"fixture resource bounds");
   const integer=v=>Number.isSafeInteger(v)&&Math.abs(v)<=16;
   need(f.c.length===n&&f.c.every(integer)&&integer(f.cap),"goal dimensions");
   for(const r of f.rows)need(r.a.length===n&&r.a.every(integer)&&integer(r.b)&&Number.isSafeInteger(r.p)&&r.p>0&&r.p<=4,"row dimensions");
   const parts=(a,b)=>[a.map(x=>Math.max(x,0)).concat(Math.max(-b,0)),a.map(x=>Math.max(-x,0)).concat(Math.max(b,0))];
   const [CL,CR]=parts(f.c,f.cap),rs=f.rows.map(r=>parts(r.a,r.b));
   const sum=ts=>ts.length?ts.reduce((a,b)=>A(a,b)):Z;
   const make=(coeff,products=true)=>{
    const terms=[];for(let j=0;j<n;j++){
     if(!coeff[j])continue;
     if(products)terms.push(coeff[j]===1?V(j):M(unary(BigInt(coeff[j])),V(j)));
     else for(let k=0;k<coeff[j];k++)terms.push(V(j));
    }
    if(coeff[n])terms.push(unary(BigInt(coeff[n])));return sum(terms);
   };
   const Ls=rs.map(r=>make(r[0])),Rs=rs.map(r=>make(r[1])),cl=make(CL),cr=make(CR);
   const L0=Array(n+1).fill(0),R0=L0.slice();
   for(let i=0;i<rs.length;i++)for(let j=0;j<=n;j++){L0[j]+=f.rows[i].p*rs[i][0][j];R0[j]+=f.rows[i].p*rs[i][1][j]}
   const surplus=L0.map((a,j)=>a-R0[j]-D*(CL[j]-CR[j]));
   need(surplus.every(v=>v>=0),"invalid sparse witness coverage/cap");
   const common=R0.map((a,j)=>Math.max(0,a-D*CR[j])),padding=R0.map((a,j)=>common[j]-(a-D*CR[j]));
   need([...L0,...R0,...surplus,...common,...padding].every(v=>v<=32),"linear expansion bound");
   pre=Ls.map((l,i)=>le(l,Rs[i]));goal=le(cl,cr);
   function solve(is,ws,es,i){
    if(i<pre.length)return E0.withLe(pre[i],is[i],(w,e)=>solve(is,[...ws,w],[...es,e],i+1));
    // Lift each row slack equality by its positive integer multiplier;
    // combine them, then add the same padding to both sides.
    const scale=(k,t)=>k===1?t:M(unary(BigInt(k)),t);
    const weighted=es.map((e,i)=>f.rows[i].p===1?e:K.cong(e,t=>scale(f.rows[i].p,t)));
    let left=weighted.map(e=>P.f(e)[1]),right=weighted.map(e=>P.f(e)[2]),j=P.ax(5,sum(left)),cur=left.slice();
    for(let i=0;i<weighted.length;i++){j=K.trans(j,K.cong(weighted[i],t=>sum(cur.map((q,k)=>k===i?t:q))));cur[i]=right[i]}
    const pad=make(padding,false),commonTerm=make(common,false);
    j=K.cong(j,t=>A(t,pad));
    const slackTerms=ws.map((w,i)=>scale(f.rows[i].p,w)),slack=A(sum(slackTerms),make(surplus,false));
    const dl=scale(D,cl),dr=scale(D,cr),lhs=A(A(dl,slack),commonTerm),rhs=A(dr,commonTerm);
    function proveEq(a,b){const aa=E0.expand(a),bb=E0.expand(b);return K.chain(aa.i,E0.compactEq(aa.term,bb.term),K.sym(bb.i))}
    const q=K.chain(proveEq(lhs,P.f(j)[1]),j,proveEq(P.f(j)[2],rhs));
    const cancelled=P.mp(E0.cancel(A(dl,slack),dr,commonTerm),q);
    if(D===1)return E0.proveLe(cl,cr,slack,cancelled);
    const raw=E0.rawLe(dl,dr,slack,cancelled);
    return E0.G.lift(goal,P.mp(E0.positiveCancel(cl,cr,unary(BigInt(D-1))),raw));
   }
   body=is=>solve(is,[],[],0);
  }
  else if(name==="eq-sym"){pre=[E(x,y)];goal=E(y,x);body=is=>E0.G.lift(goal,K.sym(is[0]))}
  else if(name==="eq-add-cong"){pre=[E(x,y)];goal=E(A(x,z),A(y,z));body=is=>E0.G.lift(goal,K.cong(is[0],j=>A(j,z)))}
  else if(name==="eq-composite-sym"){pre=[E(A(x,z),y)];goal=E(y,A(x,z));body=(is)=>E0.G.lift(goal,K.sym(is[0]))}
  else if(name==="le-add"||name==="lt-add"){
   const weak=name==="le-add";pre=weak?[le(x,y),le(z,w)]:[L(x,y),L(z,w)];goal=weak?le(A(x,z),A(y,w)):L(A(x,z),A(y,w));
   const use=weak?E0.withLe:E0.withLt;
   body=is=>use(pre[0],is[0],(u,e)=>use(pre[1],is[1],(v,f)=>{
    const a=A(x,z),b=A(y,w),t=weak?A(u,v):S(A(u,v)),sl=weak?t:S(t);
    let i=E0.additiveEq(A(a,sl),A(A(x,weak?u:S(u)),A(z,weak?v:S(v))));
    i=K.chain(i,K.cong(e,j=>A(j,A(z,weak?v:S(v)))),K.cong(f,j=>A(y,j)));
    return weak?E0.proveLe(a,b,t,i):E0.G.order(a,b,t,i);
   }));
  }else if(name==="le-trans"||name==="lt-trans"){
   const weak=name==="le-trans";pre=weak?[le(x,y),le(y,z)]:[L(x,y),L(y,z)];goal=weak?le(x,z):L(x,z);const use=weak?E0.withLe:E0.withLt;
   body=is=>use(pre[0],is[0],(u,e)=>use(pre[1],is[1],(v,f)=>{
    const t=weak?A(u,v):S(A(u,v)),sl=weak?t:S(t);
    let i=K.chain(E0.additiveEq(A(x,sl),A(A(x,weak?u:S(u)),weak?v:S(v))),K.cong(e,j=>A(j,weak?v:S(v))),f);
    return weak?E0.proveLe(x,z,t,i):E0.G.order(x,z,t,i);
   }));
  }else if(name==="le-add-right"||name==="lt-add-right"){
   const weak=name==="le-add-right";pre=[weak?le(x,y):L(x,y)];goal=weak?le(A(x,z),A(y,z)):L(A(x,z),A(y,z));const use=weak?E0.withLe:E0.withLt;
   body=is=>use(pre[0],is[0],(u,e)=>{
    const sl=weak?u:S(u),i=K.chain(E0.additiveEq(A(A(x,z),sl),A(A(x,sl),z)),K.cong(e,j=>A(j,z)));
    return weak?E0.proveLe(A(x,z),A(y,z),u,i):E0.G.order(A(x,z),A(y,z),u,i);
   });
  }else if(name==="le-scale"||name==="lt-scale-positive"){
   const weak=name==="le-scale",k=weak?z:S(z);
   pre=[weak?le(x,y):L(x,y)];goal=weak?le(M(k,x),M(k,y)):L(M(k,x),M(k,y));const use=weak?E0.withLe:E0.withLt;
   body=is=>use(pre[0],is[0],(u,e)=>{
    const sl=weak?u:S(u);
    let i=K.chain(K.sym(E0.dist(k,x,sl)),K.cong(e,j=>M(k,j)));
    if(weak)return E0.proveLe(M(k,x),M(k,y),M(k,u),i);
    const t=A(M(k,u),z);
    const sk=K.chain(P.ax(12,k,u),E0.ar(M(k,u),z));
    i=K.trans(K.cong(K.sym(sk),j=>A(M(k,x),j)),i);
    return E0.G.order(M(k,x),M(k,y),t,i);
   });
  }else if(name==="le-cancel-right"||name==="lt-cancel-right"){
   const weak=name==="le-cancel-right",a=A(x,z),b=A(y,z);
   pre=[weak?le(a,b):L(a,b)];goal=weak?le(x,y):L(x,y);const use=weak?E0.withLe:E0.withLt;
   body=is=>use(pre[0],is[0],(u,e)=>{
    const sl=weak?u:S(u),i=K.chain(E0.additiveEq(A(A(x,sl),z),A(a,sl)),e);
    const j=P.mp(E0.cancel(A(x,sl),y,z),i);
    return weak?E0.proveLe(x,y,u,j):E0.G.order(x,y,u,j);
   });
  }else if(name==="positive-factor-cancel"){
   pre=[le(M(S(z),x),M(S(z),y))];goal=le(x,y);
   body=is=>E0.G.lift(goal,P.mp(E0.positiveCancel(x,y,z),is[0]));
  }else if(name==="fractional"){
   const two=unary(2n),five=unary(5n),four=unary(4n),a=A(M(two,x),y),b=A(x,M(two,y)),t=A(x,y);
   pre=[le(a,five),le(b,five)];goal=le(t,four);
   body=is=>E0.withLe(pre[0],is[0],(u,e)=>E0.withLe(pre[1],is[1],(v,f)=>{
    const a0=A(A(x,x),y),b0=A(x,A(y,y)),triple=A(A(t,t),t),start=A(triple,A(u,v));
    const ae=K.cong(E0.twice(x),j=>A(j,y)),be=K.cong(E0.twice(y),j=>A(x,j));
    let j=K.chain(E0.additiveEq(start,A(A(a0,u),A(b0,v))),
     K.cong(K.sym(ae),j=>A(A(j,u),A(b0,v))),K.cong(K.sym(be),j=>A(A(a,u),A(j,v))),
     K.cong(e,j=>A(j,A(b,v))),K.cong(f,j=>A(five,j)),E0.additiveEq(A(five,five),unary(10n)));
    return E0.G.lift(goal,P.mp(E0.capFour(t,u,v),j));
   }));
  }else throw new Refuse("unknown rule");
  const chain=pre.reduceRight((f,a)=>I(a,f),goal);
  // Prove graph-to-raw implications before introducing rule premises.
  const bridge=pre.map(f=>E0.atomImp(f));
  function prove(k,hs){
   if(k===pre.length)return body(hs);
   return suppose(P,translated(pre[k]),h=>prove(k+1,[...hs,P.mp(bridge[k],h)]));
  }
  let j=prove(0,[]);
  need(eq(P.f(j),translated(chain)),"rule end mismatch");
  for(let k=0;k<n;k++)j=checkedGen(P,j,k);
  const f=nest(n,chain,U),Q=live(P,j);
  need(eq(Q.f(Q.lines.length-1),translated(f)),"closed rule end");
  if(options.variants){
   const choices=payloadVariants(Q),variants=[];
   let chosen=null;
   for(const [mode,v] of choices){
    const w="0"+hex(enc(f))+hex(v.payload),ver=verify(w,f,Math.max(MAXBATCH,w.length));
    assert(ver.ok,"variant serialized rejection "+mode+":"+ver.reason);
    options.onVariant?.(name,mode,w,enc(f));
    variants.push({mode,bytes:w.length,lines:v.lines,decls:v.decls,templates:v.templates,templateApplications:v.applications,withinCap:w.length<=MAXWORD,formula:enc(f)});
    if(!chosen||w.length<chosen.w.length)chosen={f,w,mode};
   }
   if(chosen.w.length>MAXWORD)throw new Cap("base byte cap");
   return {...chosen,variants,arity:n,discoveryLines:P.lines.length,liveLines:Q.lines.length};
  }
  return {...base(f,Q),arity:n,discoveryLines:P.lines.length,liveLines:Q.lines.length};
 }
 const rules=[],words=[],tests=[],compositions=[],finite=[],rationalChecks=[],invalid=[],negative={budget:0,target:0,trailing:0,wrongMP:0,invalidWitness:0},stored=new Map();
 function audit(label,c,keep){
  const r=verify(c.w,c.f,c.w.length);assert(r.ok,"serialized replay: "+label+" "+r.reason);
  for(const [k,w,f,b] of [["budget",c.w,c.f,c.w.length-1],["target",c.w,B,c.w.length],["trailing",c.w+".",c.f,c.w.length+1]]){
   assert(!verify(w,f,b).ok,"malformed word "+k);negative[k]++;
  }
  if(keep)words.push({label,formula:enc(c.f),word:c.w,bytes:c.w.length,stats:r});
  return {bytes:c.w.length,lines:r.lines,decls:r.decls,nodes:r.nodes};
 }
 for(const name of options.names||ruleNames){
  try{
   const c=construct(name),a=audit(name,c,true);
   rules.push({name,status:"PASS",arity:c.arity,discoveryLines:c.discoveryLines,liveLines:c.liveLines,...a,...(c.variants?{variants:c.variants,selected:c.mode}:{})});stored.set(name,c);
   // Exercise nonvacuous true hypotheses. First operand has the named bit
   // width for the large tests; other operands can be slightly wider.
   const vals=name==="eq-sym"?[2n,2n]:name==="eq-add-cong"?[2n,2n,8n]:
    name==="eq-composite-sym"?[2n,7n,5n]:c.arity===4?[2n,5n,4n,7n]:[2n,5n,8n];
   if(name!=="fractional"&&!fixtureMap.has(name))for(const bits of options.bits||[8,128]){
    const factor=1n<<BigInt(bits-2),args=vals.map(v=>num(v*factor)),k=instantiate(c,args);
    assert(trueClosed(k.f),"false specialized theorem");
    let g=k.f,antecedents=0;while(g[0]==="i"){assert(trueClosed(g[1]),"expected true premise");antecedents++;g=g[2]}
    assert(trueClosed(g),"false consequent");
    tests.push({name,bits,antecedents,status:"PASS",...audit(name+":"+bits,k,false)});
   }
   if(fixtureMap.has(name)&&options.fixtureInstances){
    const f=fixtureMap.get(name),dot=(a,b)=>a.reduce((s,v,j)=>s+v*b[j],0);
    let total=0,feasible=0,point=null;
    function enumerate(v){
     if(v.length<f.n) {for(let k=0;k<=5;k++)enumerate([...v,k]);return}
     total++;if(f.rows.every(r=>dot(r.a,v)<=r.b)){
      feasible++;assert(dot(f.c,v)<=f.cap,"finite oracle violates bound");if(!point)point=v;
     }
    }
    enumerate([]);
    finite.push({name,total,feasible,point});
    if(point){const k=instantiate(c,point.map(v=>unary(BigInt(v))));let g=k.f;
     while(g[0]==="i"){assert(trueClosed(g[1]),"false feasible premise");g=g[2]}
     assert(trueClosed(g),"false feasible conclusion");
     tests.push({name,point,status:"PASS",...audit(name+":feasible",k,false)});
    }
   }
   if(homogeneous.has(name)){
    const original=homogeneous.get(name),f=fixtureMap.get(name),dot=(a,v)=>a.reduce((s,x,i)=>s+x*v[i],0);
    let grid=0,feasible=0,rowMatches=0;
    function testGrid(v){
     if(v.length<original.n){for(let k=0;k<=5;k++)testGrid([...v,k]);return}
     for(let q=1;q<=5;q++){
      const z=[...v,q];grid++;
      original.rows.forEach((r,i)=>{
       assert((dot(r.a,v)<=r.b*q)===(dot(f.rows[i].a,z)<=0),"homogenization row mismatch");rowMatches++;
      });
      const lhs=dot(original.c,v)<=original.cap*q;
      assert(lhs===(dot(f.c,z)<=0),"homogenization goal mismatch");
      if(original.rows.every(r=>dot(r.a,v)<=r.b*q)){feasible++;assert(lhs,"rational fixture violation")}
     }
    }
    testGrid([]);
    const point=name==="homogeneous-fractional"?[5,5,3]:[3,1,2];
    const k=instantiate(c,point.map(v=>unary(BigInt(v))));let g=k.f,antecedents=0;
    while(g[0]==="i"){assert(trueClosed(g[1]),"nonzero-denominator premise false");antecedents++;g=g[2]}
    assert(trueClosed(g),"nonzero-denominator conclusion false");
    rationalChecks.push({name,grid,feasible,rowMatches,point,antecedents,...audit(name+":rational-instance",k,false)});
   }
   if(name==="fractional"&&options.fixtureInstances){
    for(const [label,vals,allTrue] of [["feasible",[1n,2n],true],["infeasible",[3n,3n],false]]){
     const k=instantiate(c,vals.map(unary)),p=trueClosed(k.f[1])&&trueClosed(k.f[2][1]);
     assert(p===allTrue&&trueClosed(k.f),"fractional semantic control");
     tests.push({name,label,antecedentsTrue:p,status:"PASS",...audit(name+":"+label,k,false)});
    }
   }
  }catch(e){if(!(e instanceof Refuse)&&!(e instanceof RangeError))throw e;rules.push({name,status:"UNKNOWN",reason:e.message})}
 }

 function applyChecked(label,premiseProofs,c){
  let k=c;for(const p of premiseProofs)k=mp(k,p);
  assert(trueClosed(k.f),"false applied goal");
  const wrong=cmp(0n,1n);
  const w="1"+hex(enc(k.f))+c.w+wrong.w;
  assert(!verify(w,k.f,MAXBATCH).ok,"wrong MP accepted");negative.wrongMP++;
  compositions.push({label,ruleInstanceBytes:c.w.length,premiseBytes:premiseProofs.reduce((a,p)=>a+p.w.length,0),...audit(label,k,true)});
 }
 if(options.compose==="orders"){
  const premise=universalRule("lt-succ"),a=num((1n<<127n)+3n),b=num((1n<<127n)+5n),
   p=instantiate(premise,[a]);
  if(stored.has("lt-add-right"))applyChecked("mp-lt-add-right-128",[p],instantiate(stored.get("lt-add-right"),[a,S(a),b]));
  if(stored.has("le-add-right"))applyChecked("mp-le-add-right-128",[p],instantiate(stored.get("le-add-right"),[a,a,b]));
 }
 if(options.compose==="generic"){
  const name="fractional-generic",rule=stored.get(name);need(rule,"generic fixture not qualified");
  const c=instantiate(rule,[unary(1n),unary(2n)]),p=ground(c.f[1]),q=ground(c.f[2][1]);
  applyChecked("mp-fractional-generic-1-2",[p,q],c);
 }
 if(options.invalidControls){
  const b=fixtureMap.get("fractional-generic");
  for(const [label,patch,reason] of [
   ["zero-denominator",{D:0},"fixture resource bounds"],
   ["negative-multiplier",{rows:[{...b.rows[0],p:-1},b.rows[1]]},"row dimensions"],
   ["missing-row",{rows:[b.rows[0]]},"invalid sparse witness coverage/cap"],
   ["unsafe-cap",{cap:3},"invalid sparse witness coverage/cap"],
   ["stronger-objective",{c:[2,1]},"invalid sparse witness coverage/cap"],
   ["unsupported-denominator",{D:5},"fixture resource bounds"]
  ]){
   const name="invalid-"+label;fixtureMap.set(name,{...b,...patch,name});
   let why=null;try{construct(name)}catch(e){if(e instanceof Refuse)why=e.message;else throw e}
   assert(why===reason,"wrong invalid witness outcome "+label+":"+why);
   invalid.push({label,reason:why});negative.invalidWitness++;
  }
 }
 if(options.compose==="fractional"){
  const rule=stored.get("fractional");need(rule,"fractional rule not qualified");
  const c=instantiate(rule,[unary(1n),unary(2n)]),p=ground(c.f[1]),q=ground(c.f[2][1]);
  applyChecked("mp-fractional-1-2",[p,q],c);
 }
 const templateControls={positive:0,negative:0};
 if(options.templateControls){
  const ds=[{sort:"F",sig:"T",tree:readTemplate("0?0.?0.","F","T")},{sort:"T",sig:"T",tree:readTemplate("3?0.?0.","T","T")}];
  const cases=[
   [readAll("~0.00.","F",ds),E(V(0),V(0))],
   [readAll("6~0.00.","F",ds),U(E(V(0),V(0)))],
   [readAll("60~1.00.00.","F",ds),U(E(A(V(0),V(0)),V(0)))],
   [readAll("~0.~1.01.","F",ds),E(A(V(1),V(1)),A(V(1),V(1)))]
  ];
  for(const [a,b] of cases){assert(eq(a,b),"template expansion");templateControls.positive++}
  for(const fn of [
   ()=>readTemplate("0?0.?0.","F","F"),()=>readTemplate("0?1.?0.","F","T"),
   ()=>readTemplate("6?0.","F","F"),()=>readTemplate("~0.","F","T"),
   ()=>readAll("~0.","F",ds),()=>readAll("~1.00.","F",ds),
   ()=>readAll("~0.00.1","F",ds),()=>readAll("~10.00.","F",ds)
  ]){
   let fail=false;try{fn()}catch(e){if(e instanceof Refuse)fail=true;else throw e}
   assert(fail,"malformed template accepted");templateControls.negative++;
  }
 }
  const K256=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const asciiBytes=s=>Uint8Array.from(s,c=>{const k=c.charCodeAt(0);if(k>127)throw new Refuse("non-ASCII word");return k});
 const hexDigest=a=>Array.from(a,x=>x.toString(16).padStart(2,"0")).join("");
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

 assert(hexDigest(sha256(asciiBytes("abc")))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","manifest hash self-test");


 const manifest=words.map(x=>({label:x.label,formula:x.formula,bytes:x.bytes,sha256:hexDigest(sha256(asciiBytes(x.word)))}));
 return {status:rules.every(x=>x.status==="PASS")?"PASS_RESTRICTED":"PARTIAL_RESTRICTED",rules,tests,compositions,finite,rationalChecks,invalid,negative,templateControls,manifest,words,
 limits:{baseBytes:MAXWORD,batchBytes:MAXBATCH,lines:80000,astVisits:1000000}};
}
export {run};
