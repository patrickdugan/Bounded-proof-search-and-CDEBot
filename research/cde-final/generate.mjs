// One CLI invocation per case. Timings include the five-way search, JS
// validation, negative controls and hashing. File writes are outside the timer.
import {run} from '../cde-16/compress.mjs';
import {readFileSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const label=process.argv[2];
const mp=label==='mp-fractional-generic-1-2';
const name=mp?'fractional-generic':label;
const profile={'eq-sym':'core','positive-factor-cancel':'core','fractional-generic':'fractional',
  'homogeneous-fractional':'rational'}[name];
assert(profile);
const root=new URL('../cde-16/',import.meta.url);
const expected=JSON.parse(readFileSync(new URL(profile+'-results.json',root)));
const variants=[];
const start=performance.now();
const result=run({names:[name],bits:[],variants:true,homogeneous:profile==='rational',
  compose:mp?'generic':undefined,onVariant:(...args)=>variants.push(args)});
const ms=performance.now()-start;
const manifest=result.manifest.find(m=>m.label===label);
assert.deepEqual(manifest,expected.manifest.find(m=>m.label===label));
assert(manifest);
assert.equal(result.rules[0].status,'PASS');
console.log(JSON.stringify({label,generationMs:Math.round(ms),peakRSSKiB:process.resourceUsage().maxRSS}));
if(!mp)for(const [id,mode,word,formula] of variants){
  assert.equal(id,name);
  assert.equal(formula,manifest.formula);
  assert.equal(word.length,expected.rules.find(r=>r.name===id).variants.find(v=>v.mode===mode).bytes);
  for(const [ext,data] of Object.entries({word,formula}))
    writeFileSync(new URL('generated/'+name+'--'+mode+'.'+ext,root),data,'ascii');
}
