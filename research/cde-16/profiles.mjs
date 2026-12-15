export const profiles={
 core:{names:['eq-sym','eq-add-cong','positive-factor-cancel'],bits:[8,128],variants:true,templateControls:true,invalidControls:true},
 small:{names:['signed-objective','negative-rhs','surplus-generic','padding','empty-zero','three-var'],bits:[],variants:true,fixtureInstances:true},
 fractional:{names:['fractional-generic','signed-generic','weighted'],bits:[],variants:true,fixtureInstances:true,compose:'generic'},
 rational:{names:['homogeneous-signed','homogeneous-fractional'],homogeneous:true,bits:[],variants:true},
 legacyCapped:{names:['fractional-generic','homogeneous-fractional'],homogeneous:true,bits:[],mode:'legacy'}
};
