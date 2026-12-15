// From the repository root. Compare parsed JSON, including the split artifacts.
import {execFileSync} from 'node:child_process';
import {readFileSync,readdirSync} from 'node:fs';
import {isDeepStrictEqual as same} from 'node:util';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

function compareWeights(label,a,b){
  assert.equal(a.length,b.length);
  const delta=Math.max(...a.map((v,k)=>Math.abs(v-b[k])));
  console.log(label,'max |weight delta|',delta);
  assert(delta<1e-5);
}

for (let i=1;i<=15;i++){
  const dir='research/cde-'+String(i).padStart(2,'0')+'/';
  const read=name=>JSON.parse(readFileSync(dir+name,'utf8'));
  const campaigns=i<13?['results.json']:readdirSync(dir).filter(x=>x.endsWith('results.json'));
  for(const file of campaigns){
    const mode=file.split('-')[0];
    const cmd=i<=11?'audit':mode==='conditional'?'conditional':'run';
    const out=JSON.parse(execFileSync(process.execPath,[dir+cmd+'.mjs',...(i>=14?[mode]:[])],
      {maxBuffer:128*1024**2,timeout:180000}));
    function split(k,expected){
      assert(same(out[k],expected),dir+k);
      delete out[k];
    }
    if(i===3)split('certificates',read('quotient-certificates.json'));
    if(i===4)split('certs',Object.assign({},...readdirSync(dir+'certificates').map(n=>read('certificates/'+n))));
    if(i===5){
      const weights=read('weights.json');
      assert.equal(weights.length,out.weights.length);
      for(const [j,{seed,recurrent,p}] of weights.entries()){
        const w=out.weights[j];
        assert(w.seed===seed && w.recurrent===recurrent && w.p.length===p.length);
        compareWeights('CDE-05 model '+j,p,w.p);
      }
      delete out.weights; // Compare all published metrics exactly below.
    }
    if(i===11){
      const a=read('ledger-rhs.json'),b=read('ledger-structural.json');
      assert(same(a.keys,b.keys));
      assert(same(out.keys,a.keys));
      const archived=[...a.rows,...b.rows];
      assert.equal(archived.length,out.ledger.length);
      let changed=0;
      for(const [j,{outcomes,...ref}] of archived.entries()){
        const {outcomes:now,...actual}=out.ledger[j];
        assert(same(ref,actual));
        assert.equal(now.length,outcomes.length);
        changed+=now.filter((v,k)=>v[0]!==outcomes[k][0]).length;
      }
      console.log('CDE-11 status changes across ledger',changed);
      assert.equal(changed,0);
      delete out.ledger;
    }
    if(i>=12){
      if(i===12){
        split('smoke',read('smoke-words.json'));
        for(const sample of read('sample-words.json')){
          const w=out.words.find(w=>w.label===sample.label);
          assert(w && w.formula===sample.formula && w.word===sample.word);
        }
      }
      for(const w of out.words){
        const m=out.manifest.find(m=>m.label===w.label);
        assert(m.formula===w.formula && Buffer.byteLength(w.word)===m.bytes &&
          createHash('sha256').update(w.word).digest('hex')===m.sha256,w.label);
      }
      delete out.words;
    }
    const expected=read(file);
    if(i===6||i===7){
      const key=i===7?"p":"weights";
      compareWeights(dir,out.model[key],expected.model[key]);
      delete out.model[key];
      delete expected.model[key];
    }
    if(i>=7 && i<=11){
      assert(same(out.reference,expected.reference) && same(out.status,expected.status));
      assert(same(Object.keys(out.arms),Object.keys(expected.arms)));
      console.log(dir,'differing fields',Object.keys(out).filter(k=>!same(out[k],expected[k])).join(','));
      for(const [key,v] of Object.entries(out.arms)){
        assert(v.falseNO===0 && v.unsafePermits===0);
        const metrics=a=>[a.yes,a.no,a.unknown,a.work];
        const old=metrics(expected.arms[key]), local=metrics(v);
        assert(same(old.slice(0,3),local.slice(0,3)),dir+key+' decision totals');
        if(!same(old,local))console.log(key,JSON.stringify({old,local}));
      }
      console.log('PASS reference, decision totals and safety checks',dir+file);
      continue;
    }
    assert(same(out,expected),dir+file+' '+[...new Set([...Object.keys(out),...Object.keys(expected)])]
      .filter(k=>!same(out[k],expected[k])).join(','));
    console.log('PASS',dir+file);
  }
}
