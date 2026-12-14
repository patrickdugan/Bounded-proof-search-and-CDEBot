import {run} from './rules.mjs';
console.log(JSON.stringify(run({names:['eq-sym','eq-add-cong'],bits:[1,8,32,128,256],compose:true}),null,2));
