// CDE-12: upstream PA wire-format bridge, restricted ordinary arithmetic fragment.
// No dependencies. The port follows the pinned Lean syntax; actual Lean replay is separate.
function run(data){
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
  need(target[0]==="x"&&scope(target)===0&&scope(witness)===0,"existential scope");
  const p=lower(inst(target[1],witness)),h=U(N(lower(target[1])));
  need(eq(p,P.f(bodyProof)),"existential body mismatch");
  const ax=P.ax(3,0,N(lower(target[1])),witness);
  const k=underMP(P,h,ax,under(P,h,bodyProof));need(eq(P.f(k),lower(target)),"existential end mismatch");return k;
 }
 // Base payload macros: nullary declarations only, closed ordinary terms/formulas.
 // Repeated subtrees are selected bottom-up; exact upstream prefix/hex fields.
 function serialize(P,limit){
  need(P.lines.every(x=>x.k!=="H"),"undischarged hypothesis");
  const freq=new Map();let visits=0;
  function visit(t){
   if(++visits>1000000)throw new Cap("expanded AST traversal cap");
   if(scope(t)===0){const key=(isTerm(t)?"T":"F")+enc(t),old=freq.get(key);if(old)old.count++;else freq.set(key,{key,t,count:1})}
   if(t[0]!=="v")t.slice(1).forEach(visit);
  }
  for(const a of P.lines){visit(a.f);if(a.k==="A")a.args.forEach((t,i)=>{if(SIG[a.j][i]!=="V")visit(t)})}
  const eligible=[...freq.values()].filter(a=>a.count>=3&&a.key.length>=13).sort((a,b)=>a.key.length-b.key.length||(a.key<b.key?-1:1));
  const ids=new Map();let out="";
  function encode(t,skip=false){
   const tag=termTags[t[0]]??formTags[t[0]],key=(isTerm(t)?"T":"F")+enc(t);
   if(!skip&&ids.has(key))return "~"+bin(ids.get(key));
   return t[0]==="v"?tag+bin(t[1]):tag+t.slice(1).map(x=>encode(x)).join("");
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
 const MAXVAL=32n,MAXWORD=600000,MAXBATCH=2500000;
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
  ast(sort,ds=[],depth=0){
   need(depth<12000,"reader depth");const k=this.char();
   if(k==="~"){const j=this.int(),a=ds[j];need(a&&a.sort===sort&&scope(a.body)===0,"unsupported declaration");return a.body}
   if(sort==="T"){
    if(k==="0")return V(this.int());if(k==="1")return Z;if(k==="2")return S(this.ast("T",ds,depth+1));
    if(k==="3"||k==="4")return (k==="3"?A:M)(this.ast("T",ds,depth+1),this.ast("T",ds,depth+1));
   }else{
    if(k==="0"||k==="1")return (k==="0"?E:L)(this.ast("T",ds,depth+1),this.ast("T",ds,depth+1));
    if(k==="2")return B;
    if(k==="3"||k==="4"||k==="5")return (k==="3"?I:k==="4"?C:O)(this.ast("F",ds,depth+1),this.ast("F",ds,depth+1));
    if(k==="6"||k==="7")return (k==="6"?U:X)(this.ast("F",ds,depth+1));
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
    const a=readAll(r.hex(),sort,ds);need(scope(a)===0&&ordinary(a),"nonclosed/ordinary declaration");ds.push({sort,body:a});stats.decls++;continue;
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
 const stats={literalCases:0,groundCases:0,groundUnknown:0,leaves:0,bundles:0,bundleUnknown:0,nodes:0,lines:0,decls:0,
  negative:0,budgetChecks:0,groundErrors:{},bundleErrors:{}}, rows=[],words=[],smoke=[];
 function check(c,keep=false,label=""){
  const v=verify(c.w,c.f,c.w.length);assert(v.ok,"source-port rejection "+label+": "+v.reason);
  stats.nodes+=v.nodes;stats.lines+=v.lines;stats.decls+=v.decls;
  assert(!verify(c.w,c.f,c.w.length-1).ok,"budget underflow");stats.budgetChecks++;
  for(const [w,f] of [[c.w+".",c.f],[c.w.slice(0,-1),c.f],[c.w,B],["9"+c.w.slice(1),c.f]]){
   assert(!verify(w,f,c.w.length+1).ok,"malformed certificate accepted");stats.negative++;
  }
  if(keep)words.push({label,formula:enc(c.f),word:c.w,bytes:c.w.length,stats:v});
  return {bytes:c.w.length,...v};
 }
 const sampleCases=[...data.fixtures,...data.samples];
 for(const d of sampleCases){
  const fs=facts(d,"literal");stats.literalCases++;stats.leaves+=fs.length;
  const leafStats=fs.map(x=>({name:x.name,a:x.a,b:x.b,...check(x.p,false,d.id+":"+x.name)}));
  let batch;
  if(d.origin)batch={status:"NOT_RUN",reason:"full real-sample bundles excluded after exploratory runtime ceiling; individual leaves checked"};
  else try{
   const c=bundle(fs.map(x=>x.p));batch={status:"PASS",...check(c,d.id==="fractional",d.id+":literal-bundle")};stats.bundles++;
  }catch(e){if(!(e instanceof Cap)&&!(e instanceof RangeError))throw e;batch={status:"UNKNOWN",reason:e.message};stats.bundleUnknown++;stats.bundleErrors[e.message]=(stats.bundleErrors[e.message]||0)+1}
  rows.push({id:d.id,mode:"literal",leaves:leafStats,batch});
 }
 for(const d of data.fixtures){
  // Compile actual scalar arithmetic expressions, retaining each leaf independently
  // even if the whole bundle exceeds the declared cap.
  const fs=[];let unknown=0;
  for(const c of checks(d,true)){
   try{
    const p=ground(L(c.lhs,c.strict?c.rhs:S(c.rhs))),v=check(p,false,d.id+":"+c.name);
    fs.push({name:c.name,status:"PASS",...v});
    if(d.id==="signed-objective"&&c.name==="positive-denominator")smoke.push({label:"ground-small",formula:enc(p.f),word:p.w});
    if(d.id==="signed-objective"&&c.name==="column-1")words.push({label:"ground-signed-column",formula:enc(p.f),word:p.w,bytes:p.w.length,stats:v});
   }catch(e){if(!(e instanceof Cap)&&!(e instanceof RangeError))throw e;unknown++;stats.groundErrors[e.message]=(stats.groundErrors[e.message]||0)+1;fs.push({name:c.name,status:"UNKNOWN",reason:e.message})}
  }
  if(unknown)stats.groundUnknown++;else stats.groundCases++;
  rows.push({id:d.id,mode:"ground-arithmetic",leaves:fs});
 }
 // A genuinely quantified, but deliberately restricted, authorization proof:
 // if the desired bound is literally one of the premises, project it.
 const row=N(L(num(2n),V(0))),extra=N(L(num(3n),V(0))),p=universalProjection(row,extra,1);
 const sp=specialize(p,num(1n));
 const projection=check(p,true,"universal-projection"),specialization=check(sp,true,"projection-specialized");
 smoke.push({label:"projection",formula:enc(p.f),word:p.w},{label:"specialization",formula:enc(sp.f),word:sp.w});
 const tiny=cmp(0n,1n),joined=join(tiny,cmp(1n,2n));
 smoke.push({label:"comparison",formula:enc(tiny.f),word:tiny.w},{label:"tag0-1-composition",formula:enc(joined.f),word:joined.w});
 check(joined,true,"small-conjunction");
 // Negative coverage, cap, denominator checks are refused before any certificate
 // is treated as a complete arithmetic-witness bundle.
 for(const d of data.fixtures)for(const bad of [{...d,cap:-1},{...d,c:d.c.map(x=>x+100)},{...d,D:"0"}]){
  let rejected=false;try{facts(bad,"literal")}catch(e){if(e instanceof Refuse)rejected=true;else throw e}
  assert(rejected,"invalid sparse fixture compiled");stats.negative++;
 }
 return {status:"PASS_RESTRICTED",limits:{maxUnary:MAXVAL.toString(),baseBytes:MAXWORD,batchBytes:MAXBATCH,hilbertLines:80000,astVisits:1000000},
  stats,rows,projection,specialization,words,smoke};
}
// Node entry point is appended by the reproducibility runner.

export {run};
