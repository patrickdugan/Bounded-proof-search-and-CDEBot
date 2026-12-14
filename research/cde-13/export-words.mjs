import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {run} from './rules.mjs';
const root=new URL('./',import.meta.url),dir=new URL('./generated/',root);
mkdirSync(dir,{recursive:true});
const runs=[
 [run(), 'results.json'],
 [run({names:['eq-sym','eq-add-cong'],bits:[1,8,32,128,256],compose:true}), 'conditional-results.json']
];
for(const [actual,file] of runs){
 const {words,...summary}=actual;
 const expected=JSON.parse(readFileSync(new URL(file,root),'utf8'));
 if(JSON.stringify(summary)!==JSON.stringify(expected))throw Error('result mismatch: '+file);
 for(const w of words){
  const e=expected.manifest.find(x=>x.label===w.label);
  if(!e||e.formula!==w.formula||Buffer.byteLength(w.word,'ascii')!==e.bytes||
    createHash('sha256').update(w.word,'ascii').digest('hex')!==e.sha256)throw Error('manifest mismatch '+w.label);
  writeFileSync(new URL(w.label+'.word',dir),w.word,'ascii');
  writeFileSync(new URL(w.label+'.formula',dir),w.formula,'ascii');
 }
}
console.log('PASS manifests, exported '+runs.reduce((s,[r])=>s+r.words.length,0)+' words');
