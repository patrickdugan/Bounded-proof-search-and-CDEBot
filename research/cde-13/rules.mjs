// CDE-13: constructive universal PA arithmetic rule certificates.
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
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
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
 function serialize(P,limit){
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
  const ids=new Map();let out="";
  function encode(t,skip=false,depth=0){
   const tag=termTags[t[0]]??formTags[t[0]],key=(isTerm(t)?"T":"F")+enc(t);
   if(!skip&&ids.has(key)&&(depth===0||scope(t)===0))return "~"+bin(ids.get(key));
   return t[0]==="v"?tag+bin(t[1]):tag+t.slice(1).map(x=>encode(x,false,depth+(t[0]==="u"||t[0]==="x"?1:0))).join("");
  }
  function push(w){if(out.length+w.length>limit)throw new Cap("payload byte cap");out+=w}
  for(const a of eligible){
   const body=encode(a.t,true),ref="~"+bin(ids.size);
   if((body.length-ref.length)*a.count<=body.length+8)continue;
   push("D"+a.key[0]+hex("")+hex(body));ids.set(a.key,ids.size);
  }
  for(const a of P.lines){
   if(a.k==="A")push("A"+bin(a.j)+bin(a.args.length)+a.args.map((t,i)=>hex(SIG[a.j][i]==="V"?t.toString(2):encode(t))).join("")+hex(encode(a.f)));
   else if(a.k==="M")push("M"+bin(a.i)+bin(a.j)+hex(encode(a.f)));
   else if(a.k==="G")push("G"+bin(a.i)+bin(a.v)+hex(encode(a.f)));
   else throw new Refuse("unknown proof line");
  }
  return {payload:out,lines:P.lines.length,decls:ids.size};
 }
 const MAXVAL=32n,MAXWORD=1500000,MAXBATCH=3000000;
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
 // Only ordinary terms and nullary closed declarations are supported. Other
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
   if(k==="~"){const j=this.int(),a=ds[j];need(a&&a.sort===sort,"unsupported declaration");return binder===0||scope(a.body)===0?a.body:shift(a.body,binder)}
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
 function readAll(s,sort,ds=[]){const r=new Reader(s),a=r.ast(sort,ds);need(r.eof(),"trailing syntax");return a}
 function payloadCheck(s,target,stats){
  const r=new Reader(s),ds=[],ls=[];
  while(!r.eof()){
   const k=r.char();
   if(k==="D"){
    const sort=r.char();need(sort==="F"||sort==="T","bad declaration sort");need(r.hex()==="","template declarations unsupported");
    const a=readAll(r.hex(),sort,ds);need(ordinary(a),"nonordinary declaration");ds.push({sort,body:a});stats.decls++;continue;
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
  return {f,w:"2"+hex(enc(f))+hex(enc(t))+p.w}}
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
 const rules=[],instances=[],words=[],negatives={budget:0,target:0,trailing:0,wrongSpecialization:0};
 function audit(label,c,keep=true){
  const r=verify(c.w,c.f,c.w.length);assert(r.ok,"wire replay "+label+": "+r.reason);
  for(const [key,w,f,b] of [["budget",c.w,c.f,c.w.length-1],["target",c.w,B,c.w.length],["trailing",c.w+".",c.f,c.w.length+1]]){
   assert(!verify(w,f,b).ok,"bad word "+key);negatives[key]++;
  }
  if(keep)words.push({label,formula:enc(c.f),word:c.w,bytes:c.w.length,stats:r});
  return {bytes:c.w.length,lines:r.lines,nodes:r.nodes,decls:r.decls,tags:r.tags};
 }
 const operandBits=options.bits||[1,8,32,128,256],stored=new Map();
 for(const name of options.names||names){
  let rule;
  try{rule=universalRule(name);const result=audit(name,rule);stored.set(name,rule);rules.push({name,status:"PASS",arity:rule.arity,...result})}
  catch(e){if(!(e instanceof Refuse)&&!(e instanceof RangeError))throw e;rules.push({name,status:"UNKNOWN",reason:e.message});continue}
  for(const bits of operandBits){
   const args=range(rule.arity).map(j=>num((1n<<BigInt(bits-1))+BigInt(j)));
   try{
    const c=instantiate(rule,args),r=audit(name+":"+bits,c,false);
    assert(trueClosed(c.f),"false arithmetic instance");
    instances.push({name,bits,status:"PASS",...r,increment:r.bytes-rule.w.length});
   }catch(e){if(!(e instanceof Refuse)&&!(e instanceof RangeError))throw e;instances.push({name,bits,status:"UNKNOWN",reason:e.message})}
  }
 }
 const comparisons=[];
 for(const name of ["add-zero-right","add-succ-right","mul-zero-right","lt-succ","lt-add-succ"]){
  const rule=stored.get(name);if(!rule)continue;
  const args=range(rule.arity).map(j=>unary(BigInt(j+2))),c=instantiate(rule,args);
  let cold=null;try{const raw=ground(c.f);cold=audit(name+":cold",raw,false)}catch(e){if(!(e instanceof Refuse)&&!(e instanceof RangeError))throw e;cold={status:"UNKNOWN",reason:e.message}}
  comparisons.push({name,reuse:audit(name+":small-specialization",c,false),cold});
 }
 const rr=stored.get("add-zero-right");
 if(rr){
  const c=instantiate(rr,[A(num(3n),M(num(2n),num(5n)))]);audit("nested-expression",c);
  const wrong="2"+hex(enc(c.f))+hex(enc(num(4n)))+rr.w;
  assert(!verify(wrong,c.f,c.w.length+100).ok,"wrong specialization accepted");negatives.wrongSpecialization++;
 }

 const compositions=[];
 if(options.compose){
  const eqAdd=stored.get("eq-add-cong"),eqSym=stored.get("eq-sym"),zeroRule=universalRule("add-zero-right");
  assert(eqAdd&&eqSym,"conditional library missing");
  for(const bits of [8,128]){
   const a=num((1n<<BigInt(bits-1))+3n),b=num((1n<<BigInt(bits-1))+5n),left=A(a,Z);
   const premise=instantiate(zeroRule,[a]),addInst=instantiate(eqAdd,[left,a,b]),
    symInst=instantiate(eqSym,[left,a]),addResult=mp(addInst,premise),symResult=mp(symInst,premise);
   assert(eq(addResult.f,E(A(left,b),A(a,b)))&&trueClosed(addResult.f),"MP addition goal");
   assert(eq(symResult.f,E(a,left))&&trueClosed(symResult.f),"MP symmetry goal");
   const wrong=instantiate(zeroRule,[num(7n)]);
   assert(!verify("1"+hex(enc(addResult.f))+addInst.w+wrong.w,addResult.f,MAXBATCH).ok,"wrong MP premise accepted");
   negatives.wrongMP=(negatives.wrongMP||0)+1;
   compositions.push({bits,kind:"add-congruence",premiseBytes:premise.w.length,ruleInstanceBytes:addInst.w.length,...audit("mp-add-"+bits,addResult)});
   compositions.push({bits,kind:"symmetry",premiseBytes:premise.w.length,ruleInstanceBytes:symInst.w.length,...audit("mp-sym-"+bits,symResult)});
  }
  // Upstream nullary declarations shift free variables by binder depth, not
  // raw syntax-tree recursion depth. Three precise reader controls.
  const fd=[{sort:"F",body:E(V(0),V(0))}],td=[{sort:"T",body:A(V(0),Z)}];
  const bindTests=[
   eq(readAll("6~0.","F",fd),U(E(V(1),V(1)))),
   eq(readAll("3~0.~0.","F",fd),I(E(V(0),V(0)),E(V(0),V(0)))),
   eq(readAll("60~0.1","F",td),U(E(A(V(1),Z),Z)))
  ];
  assert(bindTests.every(Boolean),"binder-aware abbreviation controls");
  negatives.binderControls=bindTests.length;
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
 return {status:rules.every(r=>r.status==="PASS")&&instances.every(r=>r.status==="PASS")?"PASS_RESTRICTED":"PARTIAL_RESTRICTED",
 rules,instances,comparisons,negatives,manifest,words,...(options.compose?{compositions}:{}),limits:{maxWord:MAXWORD,maxBatch:MAXBATCH,lines:80000,astVisits:1000000},operandBits};
}
export {run};
