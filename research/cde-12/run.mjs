import {readFileSync} from 'node:fs';
import {run} from './bridge.mjs';
console.log(JSON.stringify(run(JSON.parse(readFileSync(new URL('./fixtures.json',import.meta.url),'utf8'))),null,2));
