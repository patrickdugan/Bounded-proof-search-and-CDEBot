import {run} from './linear.mjs';
import {profiles} from './profiles.mjs';
const mode=process.argv[2]??'core';if(!Object.hasOwn(profiles,mode))throw Error('unknown campaign');
console.log(JSON.stringify(run(profiles[mode]),null,2));
