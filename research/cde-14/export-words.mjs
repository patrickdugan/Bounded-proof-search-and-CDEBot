import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {run} from './order.mjs';
const root=new URL('./',import.meta.url),dir=new URL('./generated/',root);
mkdirSync(dir,{recursive:true});
const campaigns=[
 ['core',{compose:'orders'}],
 ['capped',{names:['fractional'],bits:[]}],
 ['expanded',{names:['fractional'],bits:[],baseBytes:4000000,batchBytes:8000000,fixtureInstances:true,compose:'fractional'}]
];
let count=0;
for(const [mode,opt] of campaigns){
 const {words,...summary}=run(opt);
 const expected=JSON.parse(readFileSync(new URL(mode+'-results.json',root),'utf8'));
 if(JSON.stringify(summary)!==JSON.stringify(expected))throw Error('result mismatch: '+mode);
 for(const w of words){
  const e=expected.manifest.find(x=>x.label===w.label);
  if(!e||e.formula!==w.formula||Buffer.byteLength(w.word,'ascii')!==e.bytes||
   createHash('sha256').update(w.word,'ascii').digest('hex')!==e.sha256)throw Error('manifest mismatch: '+w.label);
  writeFileSync(new URL(w.label+'.word',dir),w.word,'ascii');
  writeFileSync(new URL(w.label+'.formula',dir),w.formula,'ascii');
  count++;
 }
}
console.log('PASS: all campaign results and '+count+' word manifests; capped failure preserved');
