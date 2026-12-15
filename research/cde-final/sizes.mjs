// Count syntax on the already authenticated ordinary words. No proof checking
// here. A declaration's expanded node count is affine in the sizes of its
// arguments. De Bruijn shifts change labels but never constructor counts.
import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir=new URL('../cde-16/generated/',import.meta.url);
const types=['FF','FFF','FF','VFT','VFF','T','VFTT','TT','T','T','TT','T','TT','VF'];
const arity={F:['TT','TT','','FF','FF','FF','F','F'], T:['','','T','TT','TT']};
class Cursor {
  constructor(s){this.s=s;this.i=0}
  end(){return this.i===this.s.length}
  take(){assert(this.i<this.s.length);return this.s[this.i++]}
  field(){
    const j=this.s.indexOf('.',this.i);
    assert(j>=0);
    const v=this.s.slice(this.i,j);
    this.i=j+1;
    return v;
  }
  nat(){const v=this.field();assert(/^(0|1[01]*)$/.test(v));return parseInt(v,2)}
  hex(){const v=this.field();assert(/^(?:[0-9a-f]{2})*$/.test(v));return Buffer.from(v,'hex').toString('latin1')}
}

function sizes(label){
  const read=ext=>readFileSync(new URL(label+'.'+ext,dir),'latin1');
  const word=read('word'), r=new Cursor(word);
  const info={label,bytes:word.length,sha256:createHash('sha256').update(word,'latin1').digest('hex'),
    formula:read('formula'),tags:[0,0,0],records:0,decls:0,parameterized:0,uses:0,templateUses:0,
    printedNodes:0,expandedNodes:0,declarationBytes:0};
  function payload(raw){
    const p=new Cursor(raw),ds=[];
    function syntax(s,sort,sig=''){
      const t=new Cursor(s);
      function visit(type){
        info.printedNodes++;
        const code=t.take();
        if(code==='?'){
          const j=t.nat();assert.equal(sig[j],type);
          return [0,...Array.from(sig,(_,k)=>Number(j===k))];
        }
        if(code==='~'){
          const dec=ds[t.nat()];
          assert(dec && dec.sort===type && !sig);
          info.uses++;
          if(dec.sig)info.templateUses++;
          const args=Array.from(dec.sig,visit);
          return [args.reduce((n,v,i)=>n+v[0]*dec.size[i+1],dec.size[0])];
        }
        if(type==='T' && code==='0')t.nat();
        const dims=[1,...Array(sig.length).fill(0)];
        for(const a of arity[type][code]){
          visit(a).forEach((v,i)=>dims[i]+=v);
        }
        return dims;
      }
      const n=visit(sort);
      assert(t.end());
      return n;
    }
    while(!p.end()){
      const start=p.i, k=p.take();
      if(k==='D'){
        const sort=p.take(), sig=p.hex();
        ds.push({sort,sig,size:syntax(p.hex(),sort,sig)});
        info.declarationBytes+=p.i-start;
        info.decls++;
        if(sig)info.parameterized++;
      }else{
        assert('AMG'.includes(k));
        const j=p.nat(),h=p.nat();
        if(k==='A'){
          assert.equal(h,types[j].length);
          for(const a of types[j]){
            const s=p.hex();
            if(a!=='V')info.expandedNodes+=syntax(s,a)[0];
          }
        }
        info.expandedNodes+=syntax(p.hex(),'F')[0];
        info.records++;
      }
    }
  }
  function node(){
    const tag=r.take();assert('012'.includes(tag));
    info.tags[+tag]++;
    const end=r.hex();
    if(tag==='0')payload(r.hex());
    if(tag==='1'){node();node()}
    if(tag==='2'){r.hex();node()}
    return end;
  }
  assert.equal(node(),info.formula);
  assert(r.end() && Number.isSafeInteger(info.expandedNodes));
  return info;
}
const rows=readdirSync(dir).filter(n=>n.endsWith('.word')).sort().map(n=>sizes(n.slice(0,-5)));
for(const profile of ['core','small','fractional','rational']){
  const {manifest,rules,compositions}=JSON.parse(readFileSync(new URL('../'+profile+'-results.json',dir)));
  for(const m of manifest){
    const s=rows.find(x=>x.label===m.label);
    for(const k of Object.keys(m))assert.equal(s[k],m[k]);
    const rec=[...rules,...compositions].find(r=>(r.label??r.name)===m.label);
    assert.equal(s.records,rec.lines);
    assert.equal(s.decls,rec.decls);
    for(const x of rows.filter(x=>x.label.startsWith(m.label+'--'))){
      const variant=rec.variants.find(v=>v.mode===x.label.split('--')[1]);
      assert.equal(x.bytes,variant.bytes);
      assert.equal(x.templateUses,variant.templateApplications);
      assert.equal(x.records,variant.lines);
      assert.equal(x.formula,m.formula);
    }
  }
}
assert.equal(rows.length,35);
console.log(JSON.stringify(rows,null,2));
