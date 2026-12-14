import {run} from './linear.mjs';
const profiles={
 core:{bits:[8,128],invalidControls:true},
 small:{names:['signed-objective','negative-rhs','surplus-generic','padding','empty-zero','three-var'],bits:[],baseBytes:4000000,batchBytes:8000000,fixtureInstances:true},
 fractional:{names:['fractional-generic','signed-generic','weighted'],bits:[],baseBytes:4000000,batchBytes:8000000,fixtureInstances:true,compose:'generic'},
 capped:{names:['fractional-generic'],bits:[]}
};
const mode=process.argv[2]??'core';if(!Object.hasOwn(profiles,mode))throw Error('unknown campaign');
console.log(JSON.stringify(run(profiles[mode]),null,2));
