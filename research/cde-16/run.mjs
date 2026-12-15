import {run} from './compress.mjs';
import {profiles} from './profiles.mjs';
const name=process.argv[2]??'core';if(!Object.hasOwn(profiles,name))throw Error('unknown campaign');
console.log(JSON.stringify(run(profiles[name]),null,2));
