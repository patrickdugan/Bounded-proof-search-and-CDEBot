import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {run} from './compress.mjs';
import {profiles} from './profiles.mjs';
const root=new URL('./',import.meta.url),dir=new URL('./generated/',root);
mkdirSync(dir,{recursive:true});
let count=0;
for(const [name,opts] of Object.entries(profiles)){
 const {words,...summary}=run(opts);
 const expected=JSON.parse(readFileSync(new URL(name+'-results.json',root),'utf8'));
 if(JSON.stringify(summary)!==JSON.stringify(expected))throw Error('result mismatch: '+name);
 for(const w of words){
  const e=expected.manifest.find(x=>x.label===w.label);
  if(!e||e.formula!==w.formula||Buffer.byteLength(w.word,'ascii')!==e.bytes||createHash('sha256').update(w.word,'ascii').digest('hex')!==e.sha256)throw Error('manifest mismatch '+w.label);
  writeFileSync(new URL(w.label+'.word',dir),w.word,'ascii');
  writeFileSync(new URL(w.label+'.formula',dir),w.formula,'ascii');
  count++;
 }
}
console.log('PASS: all five campaign results and '+count+' word manifests; legacy cap failures preserved');
