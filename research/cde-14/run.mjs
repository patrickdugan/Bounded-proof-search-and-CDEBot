import {run} from './order.mjs';
const mode=process.argv[2]??'core';
const campaigns={core:{compose:'orders'},capped:{names:['fractional'],bits:[]},expanded:{names:['fractional'],bits:[],baseBytes:4000000,batchBytes:8000000,fixtureInstances:true,compose:'fractional'}};
if(!(mode in campaigns))throw Error('use core, capped, or expanded');
console.log(JSON.stringify(run(campaigns[mode]),null,2));
