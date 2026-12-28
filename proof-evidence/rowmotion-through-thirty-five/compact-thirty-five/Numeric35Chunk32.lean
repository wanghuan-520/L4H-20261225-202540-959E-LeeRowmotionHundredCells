import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4096 : Bucket := ([3246, 348, 1194], [[10, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4096 : b4096.2.all (fun w => decide (numericShortKey w = b4096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4096 : (mixedCheck b4096 || distinguishes numericPairs b4096) = true := by
  rw [show mixedCheck b4096 = true from (numericMixedCheck_eq b4096).symm.trans (by decide +kernel : numericMixedCheck b4096 = true), Bool.true_or]

private theorem pass4096 : (mixedCheck b4096 || distinguishes numericPairs b4096 || distinguishes (singletonReturnSignature [10,15]) b4096) = true := by
  rw [baseline4096, Bool.true_or]

def b4097 : Bucket := ([3247, 323, 1063], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4097 : b4097.2.all (fun w => decide (numericShortKey w = b4097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4097 : (mixedCheck b4097 || distinguishes numericPairs b4097) = true := by
  rw [show mixedCheck b4097 = true from (numericMixedCheck_eq b4097).symm.trans (by decide +kernel : numericMixedCheck b4097 = true), Bool.true_or]

private theorem pass4097 : (mixedCheck b4097 || distinguishes numericPairs b4097 || distinguishes (singletonReturnSignature [10,15]) b4097) = true := by
  rw [baseline4097, Bool.true_or]

def b4098 : Bucket := ([3247, 333, 1108], [[9, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4098 : b4098.2.all (fun w => decide (numericShortKey w = b4098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4098 : (mixedCheck b4098 || distinguishes numericPairs b4098) = true := by
  rw [show mixedCheck b4098 = true from (numericMixedCheck_eq b4098).symm.trans (by decide +kernel : numericMixedCheck b4098 = true), Bool.true_or]

private theorem pass4098 : (mixedCheck b4098 || distinguishes numericPairs b4098 || distinguishes (singletonReturnSignature [10,15]) b4098) = true := by
  rw [baseline4098, Bool.true_or]

def b4099 : Bucket := ([3248, 317, 1020], [[7, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4099 : b4099.2.all (fun w => decide (numericShortKey w = b4099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4099 : (mixedCheck b4099 || distinguishes numericPairs b4099) = true := by
  rw [show mixedCheck b4099 = true from (numericMixedCheck_eq b4099).symm.trans (by decide +kernel : numericMixedCheck b4099 = true), Bool.true_or]

private theorem pass4099 : (mixedCheck b4099 || distinguishes numericPairs b4099 || distinguishes (singletonReturnSignature [10,15]) b4099) = true := by
  rw [baseline4099, Bool.true_or]

def b4100 : Bucket := ([3249, 309, 984], [[7, 7, 6, 4, 4, 4, 1, 1, 1]])

private theorem hs4100 : b4100.2.all (fun w => decide (numericShortKey w = b4100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4100 : (mixedCheck b4100 || distinguishes numericPairs b4100) = true := by
  rw [show mixedCheck b4100 = true from (numericMixedCheck_eq b4100).symm.trans (by decide +kernel : numericMixedCheck b4100 = true), Bool.true_or]

private theorem pass4100 : (mixedCheck b4100 || distinguishes numericPairs b4100 || distinguishes (singletonReturnSignature [10,15]) b4100) = true := by
  rw [baseline4100, Bool.true_or]

def b4101 : Bucket := ([3249, 318, 1005], [[7, 7, 7, 3, 3, 3, 2, 2, 1]])

private theorem hs4101 : b4101.2.all (fun w => decide (numericShortKey w = b4101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4101 : (mixedCheck b4101 || distinguishes numericPairs b4101) = true := by
  rw [show mixedCheck b4101 = true from (numericMixedCheck_eq b4101).symm.trans (by decide +kernel : numericMixedCheck b4101 = true), Bool.true_or]

private theorem pass4101 : (mixedCheck b4101 || distinguishes numericPairs b4101 || distinguishes (singletonReturnSignature [10,15]) b4101) = true := by
  rw [baseline4101, Bool.true_or]

def b4102 : Bucket := ([3249, 321, 1060], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4102 : b4102.2.all (fun w => decide (numericShortKey w = b4102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4102 : (mixedCheck b4102 || distinguishes numericPairs b4102) = true := by
  rw [show mixedCheck b4102 = true from (numericMixedCheck_eq b4102).symm.trans (by decide +kernel : numericMixedCheck b4102 = true), Bool.true_or]

private theorem pass4102 : (mixedCheck b4102 || distinguishes numericPairs b4102 || distinguishes (singletonReturnSignature [10,15]) b4102) = true := by
  rw [baseline4102, Bool.true_or]

def b4103 : Bucket := ([3249, 337, 1128], [[8, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4103 : b4103.2.all (fun w => decide (numericShortKey w = b4103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4103 : (mixedCheck b4103 || distinguishes numericPairs b4103) = true := by
  rw [show mixedCheck b4103 = true from (numericMixedCheck_eq b4103).symm.trans (by decide +kernel : numericMixedCheck b4103 = true), Bool.true_or]

private theorem pass4103 : (mixedCheck b4103 || distinguishes numericPairs b4103 || distinguishes (singletonReturnSignature [10,15]) b4103) = true := by
  rw [baseline4103, Bool.true_or]

def b4104 : Bucket := ([3250, 357, 1258], [[12, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4104 : b4104.2.all (fun w => decide (numericShortKey w = b4104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4104 : (mixedCheck b4104 || distinguishes numericPairs b4104) = true := by
  rw [show mixedCheck b4104 = true from (numericMixedCheck_eq b4104).symm.trans (by decide +kernel : numericMixedCheck b4104 = true), Bool.true_or]

private theorem pass4104 : (mixedCheck b4104 || distinguishes numericPairs b4104 || distinguishes (singletonReturnSignature [10,15]) b4104) = true := by
  rw [baseline4104, Bool.true_or]

def b4105 : Bucket := ([3251, 316, 1003], [[6, 6, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs4105 : b4105.2.all (fun w => decide (numericShortKey w = b4105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4105 : (mixedCheck b4105 || distinguishes numericPairs b4105) = true := by
  rw [show mixedCheck b4105 = true from (numericMixedCheck_eq b4105).symm.trans (by decide +kernel : numericMixedCheck b4105 = true), Bool.true_or]

private theorem pass4105 : (mixedCheck b4105 || distinguishes numericPairs b4105 || distinguishes (singletonReturnSignature [10,15]) b4105) = true := by
  rw [baseline4105, Bool.true_or]

def b4106 : Bucket := ([3251, 330, 1076], [[6, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4106 : b4106.2.all (fun w => decide (numericShortKey w = b4106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4106 : (mixedCheck b4106 || distinguishes numericPairs b4106) = true := by
  rw [show mixedCheck b4106 = true from (numericMixedCheck_eq b4106).symm.trans (by decide +kernel : numericMixedCheck b4106 = true), Bool.true_or]

private theorem pass4106 : (mixedCheck b4106 || distinguishes numericPairs b4106 || distinguishes (singletonReturnSignature [10,15]) b4106) = true := by
  rw [baseline4106, Bool.true_or]

def b4107 : Bucket := ([3251, 349, 1171], [[9, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4107 : b4107.2.all (fun w => decide (numericShortKey w = b4107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4107 : (mixedCheck b4107 || distinguishes numericPairs b4107) = true := by
  rw [show mixedCheck b4107 = true from (numericMixedCheck_eq b4107).symm.trans (by decide +kernel : numericMixedCheck b4107 = true), Bool.true_or]

private theorem pass4107 : (mixedCheck b4107 || distinguishes numericPairs b4107 || distinguishes (singletonReturnSignature [10,15]) b4107) = true := by
  rw [baseline4107, Bool.true_or]

def b4108 : Bucket := ([3252, 329, 1082], [[8, 8, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4108 : b4108.2.all (fun w => decide (numericShortKey w = b4108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4108 : (mixedCheck b4108 || distinguishes numericPairs b4108) = true := by
  rw [show mixedCheck b4108 = true from (numericMixedCheck_eq b4108).symm.trans (by decide +kernel : numericMixedCheck b4108 = true), Bool.true_or]

private theorem pass4108 : (mixedCheck b4108 || distinguishes numericPairs b4108 || distinguishes (singletonReturnSignature [10,15]) b4108) = true := by
  rw [baseline4108, Bool.true_or]

def b4109 : Bucket := ([3254, 313, 991], [[8, 7, 6, 6, 2, 2, 2, 2], [8, 8, 4, 4, 4, 4, 2, 1]])

private theorem hs4109 : b4109.2.all (fun w => decide (numericShortKey w = b4109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4109 : (mixedCheck b4109 || distinguishes numericPairs b4109) = true := by
  rw [show mixedCheck b4109 = true from (numericMixedCheck_eq b4109).symm.trans (by decide +kernel : numericMixedCheck b4109 = true), Bool.true_or]

private theorem pass4109 : (mixedCheck b4109 || distinguishes numericPairs b4109 || distinguishes (singletonReturnSignature [10,15]) b4109) = true := by
  rw [baseline4109, Bool.true_or]

def b4110 : Bucket := ([3254, 344, 1156], [[11, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4110 : b4110.2.all (fun w => decide (numericShortKey w = b4110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4110 : (mixedCheck b4110 || distinguishes numericPairs b4110) = true := by
  rw [show mixedCheck b4110 = true from (numericMixedCheck_eq b4110).symm.trans (by decide +kernel : numericMixedCheck b4110 = true), Bool.true_or]

private theorem pass4110 : (mixedCheck b4110 || distinguishes numericPairs b4110 || distinguishes (singletonReturnSignature [10,15]) b4110) = true := by
  rw [baseline4110, Bool.true_or]

def b4111 : Bucket := ([3254, 347, 1179], [[9, 9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4111 : b4111.2.all (fun w => decide (numericShortKey w = b4111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4111 : (mixedCheck b4111 || distinguishes numericPairs b4111) = true := by
  rw [show mixedCheck b4111 = true from (numericMixedCheck_eq b4111).symm.trans (by decide +kernel : numericMixedCheck b4111 = true), Bool.true_or]

private theorem pass4111 : (mixedCheck b4111 || distinguishes numericPairs b4111 || distinguishes (singletonReturnSignature [10,15]) b4111) = true := by
  rw [baseline4111, Bool.true_or]

def b4112 : Bucket := ([3255, 305, 962], [[7, 6, 4, 4, 4, 3, 3, 3, 1]])

private theorem hs4112 : b4112.2.all (fun w => decide (numericShortKey w = b4112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4112 : (mixedCheck b4112 || distinguishes numericPairs b4112) = true := by
  rw [show mixedCheck b4112 = true from (numericMixedCheck_eq b4112).symm.trans (by decide +kernel : numericMixedCheck b4112 = true), Bool.true_or]

private theorem pass4112 : (mixedCheck b4112 || distinguishes numericPairs b4112 || distinguishes (singletonReturnSignature [10,15]) b4112) = true := by
  rw [baseline4112, Bool.true_or]

def b4113 : Bucket := ([3256, 338, 1140], [[7, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4113 : b4113.2.all (fun w => decide (numericShortKey w = b4113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4113 : (mixedCheck b4113 || distinguishes numericPairs b4113) = true := by
  rw [show mixedCheck b4113 = true from (numericMixedCheck_eq b4113).symm.trans (by decide +kernel : numericMixedCheck b4113 = true), Bool.true_or]

private theorem pass4113 : (mixedCheck b4113 || distinguishes numericPairs b4113 || distinguishes (singletonReturnSignature [10,15]) b4113) = true := by
  rw [baseline4113, Bool.true_or]

def b4114 : Bucket := ([3256, 338, 1150], [[8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4114 : b4114.2.all (fun w => decide (numericShortKey w = b4114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4114 : (mixedCheck b4114 || distinguishes numericPairs b4114) = true := by
  rw [show mixedCheck b4114 = true from (numericMixedCheck_eq b4114).symm.trans (by decide +kernel : numericMixedCheck b4114 = true), Bool.true_or]

private theorem pass4114 : (mixedCheck b4114 || distinguishes numericPairs b4114 || distinguishes (singletonReturnSignature [10,15]) b4114) = true := by
  rw [baseline4114, Bool.true_or]

def b4115 : Bucket := ([3257, 318, 1031], [[6, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4115 : b4115.2.all (fun w => decide (numericShortKey w = b4115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4115 : (mixedCheck b4115 || distinguishes numericPairs b4115) = true := by
  rw [show mixedCheck b4115 = true from (numericMixedCheck_eq b4115).symm.trans (by decide +kernel : numericMixedCheck b4115 = true), Bool.true_or]

private theorem pass4115 : (mixedCheck b4115 || distinguishes numericPairs b4115 || distinguishes (singletonReturnSignature [10,15]) b4115) = true := by
  rw [baseline4115, Bool.true_or]

def b4116 : Bucket := ([3257, 332, 1090], [[6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4116 : b4116.2.all (fun w => decide (numericShortKey w = b4116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4116 : (mixedCheck b4116 || distinguishes numericPairs b4116) = true := by
  rw [show mixedCheck b4116 = true from (numericMixedCheck_eq b4116).symm.trans (by decide +kernel : numericMixedCheck b4116 = true), Bool.true_or]

private theorem pass4116 : (mixedCheck b4116 || distinguishes numericPairs b4116 || distinguishes (singletonReturnSignature [10,15]) b4116) = true := by
  rw [baseline4116, Bool.true_or]

def b4117 : Bucket := ([3258, 306, 955], [[7, 6, 6, 5, 4, 3, 2, 2]])

private theorem hs4117 : b4117.2.all (fun w => decide (numericShortKey w = b4117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4117 : (mixedCheck b4117 || distinguishes numericPairs b4117) = true := by
  rw [show mixedCheck b4117 = true from (numericMixedCheck_eq b4117).symm.trans (by decide +kernel : numericMixedCheck b4117 = true), Bool.true_or]

private theorem pass4117 : (mixedCheck b4117 || distinguishes numericPairs b4117 || distinguishes (singletonReturnSignature [10,15]) b4117) = true := by
  rw [baseline4117, Bool.true_or]

def b4118 : Bucket := ([3258, 319, 1046], [[6, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4118 : b4118.2.all (fun w => decide (numericShortKey w = b4118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4118 : (mixedCheck b4118 || distinguishes numericPairs b4118) = true := by
  rw [show mixedCheck b4118 = true from (numericMixedCheck_eq b4118).symm.trans (by decide +kernel : numericMixedCheck b4118 = true), Bool.true_or]

private theorem pass4118 : (mixedCheck b4118 || distinguishes numericPairs b4118 || distinguishes (singletonReturnSignature [10,15]) b4118) = true := by
  rw [baseline4118, Bool.true_or]

def b4119 : Bucket := ([3258, 320, 1062], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4119 : b4119.2.all (fun w => decide (numericShortKey w = b4119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4119 : (mixedCheck b4119 || distinguishes numericPairs b4119) = true := by
  rw [show mixedCheck b4119 = true from (numericMixedCheck_eq b4119).symm.trans (by decide +kernel : numericMixedCheck b4119 = true), Bool.true_or]

private theorem pass4119 : (mixedCheck b4119 || distinguishes numericPairs b4119 || distinguishes (singletonReturnSignature [10,15]) b4119) = true := by
  rw [baseline4119, Bool.true_or]

def b4120 : Bucket := ([3258, 324, 1033], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4120 : b4120.2.all (fun w => decide (numericShortKey w = b4120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4120 : (mixedCheck b4120 || distinguishes numericPairs b4120) = true := by
  rw [show mixedCheck b4120 = true from (numericMixedCheck_eq b4120).symm.trans (by decide +kernel : numericMixedCheck b4120 = true), Bool.true_or]

private theorem pass4120 : (mixedCheck b4120 || distinguishes numericPairs b4120 || distinguishes (singletonReturnSignature [10,15]) b4120) = true := by
  rw [baseline4120, Bool.true_or]

def b4121 : Bucket := ([3259, 318, 1054], [[7, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4121 : b4121.2.all (fun w => decide (numericShortKey w = b4121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4121 : (mixedCheck b4121 || distinguishes numericPairs b4121) = true := by
  rw [show mixedCheck b4121 = true from (numericMixedCheck_eq b4121).symm.trans (by decide +kernel : numericMixedCheck b4121 = true), Bool.true_or]

private theorem pass4121 : (mixedCheck b4121 || distinguishes numericPairs b4121 || distinguishes (singletonReturnSignature [10,15]) b4121) = true := by
  rw [baseline4121, Bool.true_or]

def b4122 : Bucket := ([3259, 329, 1080], [[7, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4122 : b4122.2.all (fun w => decide (numericShortKey w = b4122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4122 : (mixedCheck b4122 || distinguishes numericPairs b4122) = true := by
  rw [show mixedCheck b4122 = true from (numericMixedCheck_eq b4122).symm.trans (by decide +kernel : numericMixedCheck b4122 = true), Bool.true_or]

private theorem pass4122 : (mixedCheck b4122 || distinguishes numericPairs b4122 || distinguishes (singletonReturnSignature [10,15]) b4122) = true := by
  rw [baseline4122, Bool.true_or]

def b4123 : Bucket := ([3259, 337, 1127], [[9, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4123 : b4123.2.all (fun w => decide (numericShortKey w = b4123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4123 : (mixedCheck b4123 || distinguishes numericPairs b4123) = true := by
  rw [show mixedCheck b4123 = true from (numericMixedCheck_eq b4123).symm.trans (by decide +kernel : numericMixedCheck b4123 = true), Bool.true_or]

private theorem pass4123 : (mixedCheck b4123 || distinguishes numericPairs b4123 || distinguishes (singletonReturnSignature [10,15]) b4123) = true := by
  rw [baseline4123, Bool.true_or]

def b4124 : Bucket := ([3260, 318, 1056], [[7, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4124 : b4124.2.all (fun w => decide (numericShortKey w = b4124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4124 : (mixedCheck b4124 || distinguishes numericPairs b4124) = true := by
  rw [show mixedCheck b4124 = true from (numericMixedCheck_eq b4124).symm.trans (by decide +kernel : numericMixedCheck b4124 = true), Bool.true_or]

private theorem pass4124 : (mixedCheck b4124 || distinguishes numericPairs b4124 || distinguishes (singletonReturnSignature [10,15]) b4124) = true := by
  rw [baseline4124, Bool.true_or]

def b4125 : Bucket := ([3260, 334, 1090], [[8, 8, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4125 : b4125.2.all (fun w => decide (numericShortKey w = b4125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4125 : (mixedCheck b4125 || distinguishes numericPairs b4125) = true := by
  rw [show mixedCheck b4125 = true from (numericMixedCheck_eq b4125).symm.trans (by decide +kernel : numericMixedCheck b4125 = true), Bool.true_or]

private theorem pass4125 : (mixedCheck b4125 || distinguishes numericPairs b4125 || distinguishes (singletonReturnSignature [10,15]) b4125) = true := by
  rw [baseline4125, Bool.true_or]

def b4126 : Bucket := ([3260, 337, 1152], [[8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4126 : b4126.2.all (fun w => decide (numericShortKey w = b4126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4126 : (mixedCheck b4126 || distinguishes numericPairs b4126) = true := by
  rw [show mixedCheck b4126 = true from (numericMixedCheck_eq b4126).symm.trans (by decide +kernel : numericMixedCheck b4126 = true), Bool.true_or]

private theorem pass4126 : (mixedCheck b4126 || distinguishes numericPairs b4126 || distinguishes (singletonReturnSignature [10,15]) b4126) = true := by
  rw [baseline4126, Bool.true_or]

def b4127 : Bucket := ([3260, 343, 1157], [[7, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4127 : b4127.2.all (fun w => decide (numericShortKey w = b4127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4127 : (mixedCheck b4127 || distinguishes numericPairs b4127) = true := by
  rw [show mixedCheck b4127 = true from (numericMixedCheck_eq b4127).symm.trans (by decide +kernel : numericMixedCheck b4127 = true), Bool.true_or]

private theorem pass4127 : (mixedCheck b4127 || distinguishes numericPairs b4127 || distinguishes (singletonReturnSignature [10,15]) b4127) = true := by
  rw [baseline4127, Bool.true_or]

def b4128 : Bucket := ([3261, 340, 1145], [[9, 9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4128 : b4128.2.all (fun w => decide (numericShortKey w = b4128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4128 : (mixedCheck b4128 || distinguishes numericPairs b4128) = true := by
  rw [show mixedCheck b4128 = true from (numericMixedCheck_eq b4128).symm.trans (by decide +kernel : numericMixedCheck b4128 = true), Bool.true_or]

private theorem pass4128 : (mixedCheck b4128 || distinguishes numericPairs b4128 || distinguishes (singletonReturnSignature [10,15]) b4128) = true := by
  rw [baseline4128, Bool.true_or]

def b4129 : Bucket := ([3261, 351, 1211], [[12, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4129 : b4129.2.all (fun w => decide (numericShortKey w = b4129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4129 : (mixedCheck b4129 || distinguishes numericPairs b4129) = true := by
  rw [show mixedCheck b4129 = true from (numericMixedCheck_eq b4129).symm.trans (by decide +kernel : numericMixedCheck b4129 = true), Bool.true_or]

private theorem pass4129 : (mixedCheck b4129 || distinguishes numericPairs b4129 || distinguishes (singletonReturnSignature [10,15]) b4129) = true := by
  rw [baseline4129, Bool.true_or]

def b4130 : Bucket := ([3262, 309, 984], [[7, 7, 6, 6, 3, 3, 1, 1, 1]])

private theorem hs4130 : b4130.2.all (fun w => decide (numericShortKey w = b4130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4130 : (mixedCheck b4130 || distinguishes numericPairs b4130) = true := by
  rw [show mixedCheck b4130 = true from (numericMixedCheck_eq b4130).symm.trans (by decide +kernel : numericMixedCheck b4130 = true), Bool.true_or]

private theorem pass4130 : (mixedCheck b4130 || distinguishes numericPairs b4130 || distinguishes (singletonReturnSignature [10,15]) b4130) = true := by
  rw [baseline4130, Bool.true_or]

def b4131 : Bucket := ([3262, 319, 1067], [[8, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs4131 : b4131.2.all (fun w => decide (numericShortKey w = b4131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4131 : (mixedCheck b4131 || distinguishes numericPairs b4131) = true := by
  rw [show mixedCheck b4131 = true from (numericMixedCheck_eq b4131).symm.trans (by decide +kernel : numericMixedCheck b4131 = true), Bool.true_or]

private theorem pass4131 : (mixedCheck b4131 || distinguishes numericPairs b4131 || distinguishes (singletonReturnSignature [10,15]) b4131) = true := by
  rw [baseline4131, Bool.true_or]

def b4132 : Bucket := ([3262, 325, 1100], [[10, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs4132 : b4132.2.all (fun w => decide (numericShortKey w = b4132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4132 : (mixedCheck b4132 || distinguishes numericPairs b4132) = true := by
  rw [show mixedCheck b4132 = true from (numericMixedCheck_eq b4132).symm.trans (by decide +kernel : numericMixedCheck b4132 = true), Bool.true_or]

private theorem pass4132 : (mixedCheck b4132 || distinguishes numericPairs b4132 || distinguishes (singletonReturnSignature [10,15]) b4132) = true := by
  rw [baseline4132, Bool.true_or]

def b4133 : Bucket := ([3262, 327, 1109], [[10, 4, 4, 4, 4, 4, 2, 1, 1, 1], [10, 7, 6, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs4133 : b4133.2.all (fun w => decide (numericShortKey w = b4133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4133 : (mixedCheck b4133 || distinguishes numericPairs b4133) = true := by
  rw [show mixedCheck b4133 = true from (numericMixedCheck_eq b4133).symm.trans (by decide +kernel : numericMixedCheck b4133 = true), Bool.true_or]

private theorem pass4133 : (mixedCheck b4133 || distinguishes numericPairs b4133 || distinguishes (singletonReturnSignature [10,15]) b4133) = true := by
  rw [baseline4133, Bool.true_or]

def b4134 : Bucket := ([3262, 340, 1115], [[10, 9, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4134 : b4134.2.all (fun w => decide (numericShortKey w = b4134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4134 : (mixedCheck b4134 || distinguishes numericPairs b4134) = true := by
  rw [show mixedCheck b4134 = true from (numericMixedCheck_eq b4134).symm.trans (by decide +kernel : numericMixedCheck b4134 = true), Bool.true_or]

private theorem pass4134 : (mixedCheck b4134 || distinguishes numericPairs b4134 || distinguishes (singletonReturnSignature [10,15]) b4134) = true := by
  rw [baseline4134, Bool.true_or]

def b4135 : Bucket := ([3263, 306, 974], [[7, 7, 6, 5, 5, 2, 1, 1, 1]])

private theorem hs4135 : b4135.2.all (fun w => decide (numericShortKey w = b4135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4135 : (mixedCheck b4135 || distinguishes numericPairs b4135) = true := by
  rw [show mixedCheck b4135 = true from (numericMixedCheck_eq b4135).symm.trans (by decide +kernel : numericMixedCheck b4135 = true), Bool.true_or]

private theorem pass4135 : (mixedCheck b4135 || distinguishes numericPairs b4135 || distinguishes (singletonReturnSignature [10,15]) b4135) = true := by
  rw [baseline4135, Bool.true_or]

def b4136 : Bucket := ([3263, 309, 977], [[7, 5, 5, 5, 4, 3, 2, 2, 2]])

private theorem hs4136 : b4136.2.all (fun w => decide (numericShortKey w = b4136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4136 : (mixedCheck b4136 || distinguishes numericPairs b4136) = true := by
  rw [show mixedCheck b4136 = true from (numericMixedCheck_eq b4136).symm.trans (by decide +kernel : numericMixedCheck b4136 = true), Bool.true_or]

private theorem pass4136 : (mixedCheck b4136 || distinguishes numericPairs b4136 || distinguishes (singletonReturnSignature [10,15]) b4136) = true := by
  rw [baseline4136, Bool.true_or]

def b4137 : Bucket := ([3263, 309, 983], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4137 : b4137.2.all (fun w => decide (numericShortKey w = b4137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4137 : (mixedCheck b4137 || distinguishes numericPairs b4137) = true := by
  rw [show mixedCheck b4137 = true from (numericMixedCheck_eq b4137).symm.trans (by decide +kernel : numericMixedCheck b4137 = true), Bool.true_or]

private theorem pass4137 : (mixedCheck b4137 || distinguishes numericPairs b4137 || distinguishes (singletonReturnSignature [10,15]) b4137) = true := by
  rw [baseline4137, Bool.true_or]

def b4138 : Bucket := ([3263, 322, 1037], [[6, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4138 : b4138.2.all (fun w => decide (numericShortKey w = b4138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4138 : (mixedCheck b4138 || distinguishes numericPairs b4138) = true := by
  rw [show mixedCheck b4138 = true from (numericMixedCheck_eq b4138).symm.trans (by decide +kernel : numericMixedCheck b4138 = true), Bool.true_or]

private theorem pass4138 : (mixedCheck b4138 || distinguishes numericPairs b4138 || distinguishes (singletonReturnSignature [10,15]) b4138) = true := by
  rw [baseline4138, Bool.true_or]

def b4139 : Bucket := ([3263, 328, 1108], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4139 : b4139.2.all (fun w => decide (numericShortKey w = b4139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4139 : (mixedCheck b4139 || distinguishes numericPairs b4139) = true := by
  rw [show mixedCheck b4139 = true from (numericMixedCheck_eq b4139).symm.trans (by decide +kernel : numericMixedCheck b4139 = true), Bool.true_or]

private theorem pass4139 : (mixedCheck b4139 || distinguishes numericPairs b4139 || distinguishes (singletonReturnSignature [10,15]) b4139) = true := by
  rw [baseline4139, Bool.true_or]

def b4140 : Bucket := ([3263, 343, 1153], [[10, 10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4140 : b4140.2.all (fun w => decide (numericShortKey w = b4140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4140 : (mixedCheck b4140 || distinguishes numericPairs b4140) = true := by
  rw [show mixedCheck b4140 = true from (numericMixedCheck_eq b4140).symm.trans (by decide +kernel : numericMixedCheck b4140 = true), Bool.true_or]

private theorem pass4140 : (mixedCheck b4140 || distinguishes numericPairs b4140 || distinguishes (singletonReturnSignature [10,15]) b4140) = true := by
  rw [baseline4140, Bool.true_or]

def b4141 : Bucket := ([3264, 312, 993], [[7, 7, 7, 4, 4, 3, 1, 1, 1]])

private theorem hs4141 : b4141.2.all (fun w => decide (numericShortKey w = b4141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4141 : (mixedCheck b4141 || distinguishes numericPairs b4141) = true := by
  rw [show mixedCheck b4141 = true from (numericMixedCheck_eq b4141).symm.trans (by decide +kernel : numericMixedCheck b4141 = true), Bool.true_or]

private theorem pass4141 : (mixedCheck b4141 || distinguishes numericPairs b4141 || distinguishes (singletonReturnSignature [10,15]) b4141) = true := by
  rw [baseline4141, Bool.true_or]

def b4142 : Bucket := ([3264, 328, 1096], [[7, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4142 : b4142.2.all (fun w => decide (numericShortKey w = b4142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4142 : (mixedCheck b4142 || distinguishes numericPairs b4142) = true := by
  rw [show mixedCheck b4142 = true from (numericMixedCheck_eq b4142).symm.trans (by decide +kernel : numericMixedCheck b4142 = true), Bool.true_or]

private theorem pass4142 : (mixedCheck b4142 || distinguishes numericPairs b4142 || distinguishes (singletonReturnSignature [10,15]) b4142) = true := by
  rw [baseline4142, Bool.true_or]

def b4143 : Bucket := ([3264, 331, 1089], [[7, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4143 : b4143.2.all (fun w => decide (numericShortKey w = b4143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4143 : (mixedCheck b4143 || distinguishes numericPairs b4143) = true := by
  rw [show mixedCheck b4143 = true from (numericMixedCheck_eq b4143).symm.trans (by decide +kernel : numericMixedCheck b4143 = true), Bool.true_or]

private theorem pass4143 : (mixedCheck b4143 || distinguishes numericPairs b4143 || distinguishes (singletonReturnSignature [10,15]) b4143) = true := by
  rw [baseline4143, Bool.true_or]

def b4144 : Bucket := ([3264, 339, 1117], [[8, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4144 : b4144.2.all (fun w => decide (numericShortKey w = b4144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4144 : (mixedCheck b4144 || distinguishes numericPairs b4144) = true := by
  rw [show mixedCheck b4144 = true from (numericMixedCheck_eq b4144).symm.trans (by decide +kernel : numericMixedCheck b4144 = true), Bool.true_or]

private theorem pass4144 : (mixedCheck b4144 || distinguishes numericPairs b4144 || distinguishes (singletonReturnSignature [10,15]) b4144) = true := by
  rw [baseline4144, Bool.true_or]

def b4145 : Bucket := ([3264, 339, 1158], [[8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4145 : b4145.2.all (fun w => decide (numericShortKey w = b4145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4145 : (mixedCheck b4145 || distinguishes numericPairs b4145) = true := by
  rw [show mixedCheck b4145 = true from (numericMixedCheck_eq b4145).symm.trans (by decide +kernel : numericMixedCheck b4145 = true), Bool.true_or]

private theorem pass4145 : (mixedCheck b4145 || distinguishes numericPairs b4145 || distinguishes (singletonReturnSignature [10,15]) b4145) = true := by
  rw [baseline4145, Bool.true_or]

def b4146 : Bucket := ([3264, 345, 1138], [[8, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4146 : b4146.2.all (fun w => decide (numericShortKey w = b4146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4146 : (mixedCheck b4146 || distinguishes numericPairs b4146) = true := by
  rw [show mixedCheck b4146 = true from (numericMixedCheck_eq b4146).symm.trans (by decide +kernel : numericMixedCheck b4146 = true), Bool.true_or]

private theorem pass4146 : (mixedCheck b4146 || distinguishes numericPairs b4146 || distinguishes (singletonReturnSignature [10,15]) b4146) = true := by
  rw [baseline4146, Bool.true_or]

def b4147 : Bucket := ([3265, 314, 1010], [[8, 8, 8, 4, 3, 1, 1, 1, 1]])

private theorem hs4147 : b4147.2.all (fun w => decide (numericShortKey w = b4147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4147 : (mixedCheck b4147 || distinguishes numericPairs b4147) = true := by
  rw [show mixedCheck b4147 = true from (numericMixedCheck_eq b4147).symm.trans (by decide +kernel : numericMixedCheck b4147 = true), Bool.true_or]

private theorem pass4147 : (mixedCheck b4147 || distinguishes numericPairs b4147 || distinguishes (singletonReturnSignature [10,15]) b4147) = true := by
  rw [baseline4147, Bool.true_or]

def b4148 : Bucket := ([3265, 326, 1090], [[10, 4, 4, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4148 : b4148.2.all (fun w => decide (numericShortKey w = b4148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4148 : (mixedCheck b4148 || distinguishes numericPairs b4148) = true := by
  rw [show mixedCheck b4148 = true from (numericMixedCheck_eq b4148).symm.trans (by decide +kernel : numericMixedCheck b4148 = true), Bool.true_or]

private theorem pass4148 : (mixedCheck b4148 || distinguishes numericPairs b4148 || distinguishes (singletonReturnSignature [10,15]) b4148) = true := by
  rw [baseline4148, Bool.true_or]

def b4149 : Bucket := ([3265, 342, 1155], [[10, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4149 : b4149.2.all (fun w => decide (numericShortKey w = b4149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4149 : (mixedCheck b4149 || distinguishes numericPairs b4149) = true := by
  rw [show mixedCheck b4149 = true from (numericMixedCheck_eq b4149).symm.trans (by decide +kernel : numericMixedCheck b4149 = true), Bool.true_or]

private theorem pass4149 : (mixedCheck b4149 || distinguishes numericPairs b4149 || distinguishes (singletonReturnSignature [10,15]) b4149) = true := by
  rw [baseline4149, Bool.true_or]

def b4150 : Bucket := ([3265, 358, 1265], [[13, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4150 : b4150.2.all (fun w => decide (numericShortKey w = b4150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4150 : (mixedCheck b4150 || distinguishes numericPairs b4150) = true := by
  rw [show mixedCheck b4150 = true from (numericMixedCheck_eq b4150).symm.trans (by decide +kernel : numericMixedCheck b4150 = true), Bool.true_or]

private theorem pass4150 : (mixedCheck b4150 || distinguishes numericPairs b4150 || distinguishes (singletonReturnSignature [10,15]) b4150) = true := by
  rw [baseline4150, Bool.true_or]

def b4151 : Bucket := ([3266, 355, 1251], [[11, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4151 : b4151.2.all (fun w => decide (numericShortKey w = b4151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4151 : (mixedCheck b4151 || distinguishes numericPairs b4151) = true := by
  rw [show mixedCheck b4151 = true from (numericMixedCheck_eq b4151).symm.trans (by decide +kernel : numericMixedCheck b4151 = true), Bool.true_or]

private theorem pass4151 : (mixedCheck b4151 || distinguishes numericPairs b4151 || distinguishes (singletonReturnSignature [10,15]) b4151) = true := by
  rw [baseline4151, Bool.true_or]

def b4152 : Bucket := ([3267, 316, 1022], [[6, 6, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4152 : b4152.2.all (fun w => decide (numericShortKey w = b4152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4152 : (mixedCheck b4152 || distinguishes numericPairs b4152) = true := by
  rw [show mixedCheck b4152 = true from (numericMixedCheck_eq b4152).symm.trans (by decide +kernel : numericMixedCheck b4152 = true), Bool.true_or]

private theorem pass4152 : (mixedCheck b4152 || distinguishes numericPairs b4152 || distinguishes (singletonReturnSignature [10,15]) b4152) = true := by
  rw [baseline4152, Bool.true_or]

def b4153 : Bucket := ([3267, 329, 1106], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4153 : b4153.2.all (fun w => decide (numericShortKey w = b4153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4153 : (mixedCheck b4153 || distinguishes numericPairs b4153) = true := by
  rw [show mixedCheck b4153 = true from (numericMixedCheck_eq b4153).symm.trans (by decide +kernel : numericMixedCheck b4153 = true), Bool.true_or]

private theorem pass4153 : (mixedCheck b4153 || distinguishes numericPairs b4153 || distinguishes (singletonReturnSignature [10,15]) b4153) = true := by
  rw [baseline4153, Bool.true_or]

def b4154 : Bucket := ([3267, 330, 1085], [[6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4154 : b4154.2.all (fun w => decide (numericShortKey w = b4154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4154 : (mixedCheck b4154 || distinguishes numericPairs b4154) = true := by
  rw [show mixedCheck b4154 = true from (numericMixedCheck_eq b4154).symm.trans (by decide +kernel : numericMixedCheck b4154 = true), Bool.true_or]

private theorem pass4154 : (mixedCheck b4154 || distinguishes numericPairs b4154 || distinguishes (singletonReturnSignature [10,15]) b4154) = true := by
  rw [baseline4154, Bool.true_or]

def b4155 : Bucket := ([3269, 358, 1261], [[12, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4155 : b4155.2.all (fun w => decide (numericShortKey w = b4155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4155 : (mixedCheck b4155 || distinguishes numericPairs b4155) = true := by
  rw [show mixedCheck b4155 = true from (numericMixedCheck_eq b4155).symm.trans (by decide +kernel : numericMixedCheck b4155 = true), Bool.true_or]

private theorem pass4155 : (mixedCheck b4155 || distinguishes numericPairs b4155 || distinguishes (singletonReturnSignature [10,15]) b4155) = true := by
  rw [baseline4155, Bool.true_or]

def b4156 : Bucket := ([3270, 328, 1086], [[6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], [9, 7, 3, 3, 3, 3, 3, 2, 2], [9, 9, 7, 2, 2, 2, 2, 1, 1]])

private theorem hs4156 : b4156.2.all (fun w => decide (numericShortKey w = b4156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4156 : (mixedCheck b4156 || distinguishes numericPairs b4156) = true := by
  have pass : numericMixedCheck b4156 = true :=
    numericMixedCheck_of_triple (a := [6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]) (b := [9, 7, 3, 3, 3, 3, 3, 2, 2]) (c := [9, 9, 7, 2, 2, 2, 2, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1] [9, 7, 3, 3, 3, 3, 3, 2, 2] 220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (numericEmptyRows_ne_of_return [6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1] [9, 9, 7, 2, 2, 2, 2, 1, 1] 220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  rw [← numericMixedCheck_eq b4156, pass, Bool.true_or]

private theorem pass4156 : (mixedCheck b4156 || distinguishes numericPairs b4156 || distinguishes (singletonReturnSignature [10,15]) b4156) = true := by
  rw [baseline4156, Bool.true_or]

def b4157 : Bucket := ([3270, 332, 1136], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4157 : b4157.2.all (fun w => decide (numericShortKey w = b4157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4157 : (mixedCheck b4157 || distinguishes numericPairs b4157) = true := by
  rw [show mixedCheck b4157 = true from (numericMixedCheck_eq b4157).symm.trans (by decide +kernel : numericMixedCheck b4157 = true), Bool.true_or]

private theorem pass4157 : (mixedCheck b4157 || distinguishes numericPairs b4157 || distinguishes (singletonReturnSignature [10,15]) b4157) = true := by
  rw [baseline4157, Bool.true_or]

def b4158 : Bucket := ([3270, 338, 1166], [[9, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4158 : b4158.2.all (fun w => decide (numericShortKey w = b4158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4158 : (mixedCheck b4158 || distinguishes numericPairs b4158) = true := by
  rw [show mixedCheck b4158 = true from (numericMixedCheck_eq b4158).symm.trans (by decide +kernel : numericMixedCheck b4158 = true), Bool.true_or]

private theorem pass4158 : (mixedCheck b4158 || distinguishes numericPairs b4158 || distinguishes (singletonReturnSignature [10,15]) b4158) = true := by
  rw [baseline4158, Bool.true_or]

def b4159 : Bucket := ([3270, 339, 1147], [[7, 7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4159 : b4159.2.all (fun w => decide (numericShortKey w = b4159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4159 : (mixedCheck b4159 || distinguishes numericPairs b4159) = true := by
  rw [show mixedCheck b4159 = true from (numericMixedCheck_eq b4159).symm.trans (by decide +kernel : numericMixedCheck b4159 = true), Bool.true_or]

private theorem pass4159 : (mixedCheck b4159 || distinguishes numericPairs b4159 || distinguishes (singletonReturnSignature [10,15]) b4159) = true := by
  rw [baseline4159, Bool.true_or]

def b4160 : Bucket := ([3270, 345, 1164], [[8, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4160 : b4160.2.all (fun w => decide (numericShortKey w = b4160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4160 : (mixedCheck b4160 || distinguishes numericPairs b4160) = true := by
  rw [show mixedCheck b4160 = true from (numericMixedCheck_eq b4160).symm.trans (by decide +kernel : numericMixedCheck b4160 = true), Bool.true_or]

private theorem pass4160 : (mixedCheck b4160 || distinguishes numericPairs b4160 || distinguishes (singletonReturnSignature [10,15]) b4160) = true := by
  rw [baseline4160, Bool.true_or]

def b4161 : Bucket := ([3270, 358, 1236], [[13, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4161 : b4161.2.all (fun w => decide (numericShortKey w = b4161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4161 : (mixedCheck b4161 || distinguishes numericPairs b4161) = true := by
  rw [show mixedCheck b4161 = true from (numericMixedCheck_eq b4161).symm.trans (by decide +kernel : numericMixedCheck b4161 = true), Bool.true_or]

private theorem pass4161 : (mixedCheck b4161 || distinguishes numericPairs b4161 || distinguishes (singletonReturnSignature [10,15]) b4161) = true := by
  rw [baseline4161, Bool.true_or]

def b4162 : Bucket := ([3271, 319, 1031], [[6, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4162 : b4162.2.all (fun w => decide (numericShortKey w = b4162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4162 : (mixedCheck b4162 || distinguishes numericPairs b4162) = true := by
  rw [show mixedCheck b4162 = true from (numericMixedCheck_eq b4162).symm.trans (by decide +kernel : numericMixedCheck b4162 = true), Bool.true_or]

private theorem pass4162 : (mixedCheck b4162 || distinguishes numericPairs b4162 || distinguishes (singletonReturnSignature [10,15]) b4162) = true := by
  rw [baseline4162, Bool.true_or]

def b4163 : Bucket := ([3273, 316, 1015], [[6, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4163 : b4163.2.all (fun w => decide (numericShortKey w = b4163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4163 : (mixedCheck b4163 || distinguishes numericPairs b4163) = true := by
  rw [show mixedCheck b4163 = true from (numericMixedCheck_eq b4163).symm.trans (by decide +kernel : numericMixedCheck b4163 = true), Bool.true_or]

private theorem pass4163 : (mixedCheck b4163 || distinguishes numericPairs b4163 || distinguishes (singletonReturnSignature [10,15]) b4163) = true := by
  rw [baseline4163, Bool.true_or]

def b4164 : Bucket := ([3273, 356, 1267], [[12, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4164 : b4164.2.all (fun w => decide (numericShortKey w = b4164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4164 : (mixedCheck b4164 || distinguishes numericPairs b4164) = true := by
  rw [show mixedCheck b4164 = true from (numericMixedCheck_eq b4164).symm.trans (by decide +kernel : numericMixedCheck b4164 = true), Bool.true_or]

private theorem pass4164 : (mixedCheck b4164 || distinguishes numericPairs b4164 || distinguishes (singletonReturnSignature [10,15]) b4164) = true := by
  rw [baseline4164, Bool.true_or]

def b4165 : Bucket := ([3274, 334, 1114], [[8, 8, 7, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4165 : b4165.2.all (fun w => decide (numericShortKey w = b4165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4165 : (mixedCheck b4165 || distinguishes numericPairs b4165) = true := by
  rw [show mixedCheck b4165 = true from (numericMixedCheck_eq b4165).symm.trans (by decide +kernel : numericMixedCheck b4165 = true), Bool.true_or]

private theorem pass4165 : (mixedCheck b4165 || distinguishes numericPairs b4165 || distinguishes (singletonReturnSignature [10,15]) b4165) = true := by
  rw [baseline4165, Bool.true_or]

def b4166 : Bucket := ([3274, 339, 1119], [[7, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4166 : b4166.2.all (fun w => decide (numericShortKey w = b4166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4166 : (mixedCheck b4166 || distinguishes numericPairs b4166) = true := by
  rw [show mixedCheck b4166 = true from (numericMixedCheck_eq b4166).symm.trans (by decide +kernel : numericMixedCheck b4166 = true), Bool.true_or]

private theorem pass4166 : (mixedCheck b4166 || distinguishes numericPairs b4166 || distinguishes (singletonReturnSignature [10,15]) b4166) = true := by
  rw [baseline4166, Bool.true_or]

def b4167 : Bucket := ([3275, 318, 1064], [[8, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs4167 : b4167.2.all (fun w => decide (numericShortKey w = b4167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4167 : (mixedCheck b4167 || distinguishes numericPairs b4167) = true := by
  rw [show mixedCheck b4167 = true from (numericMixedCheck_eq b4167).symm.trans (by decide +kernel : numericMixedCheck b4167 = true), Bool.true_or]

private theorem pass4167 : (mixedCheck b4167 || distinguishes numericPairs b4167 || distinguishes (singletonReturnSignature [10,15]) b4167) = true := by
  rw [baseline4167, Bool.true_or]

def b4168 : Bucket := ([3275, 360, 1267], [[13, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4168 : b4168.2.all (fun w => decide (numericShortKey w = b4168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4168 : (mixedCheck b4168 || distinguishes numericPairs b4168) = true := by
  rw [show mixedCheck b4168 = true from (numericMixedCheck_eq b4168).symm.trans (by decide +kernel : numericMixedCheck b4168 = true), Bool.true_or]

private theorem pass4168 : (mixedCheck b4168 || distinguishes numericPairs b4168 || distinguishes (singletonReturnSignature [10,15]) b4168) = true := by
  rw [baseline4168, Bool.true_or]

def b4169 : Bucket := ([3276, 316, 1005], [[7, 6, 6, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs4169 : b4169.2.all (fun w => decide (numericShortKey w = b4169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4169 : (mixedCheck b4169 || distinguishes numericPairs b4169) = true := by
  rw [show mixedCheck b4169 = true from (numericMixedCheck_eq b4169).symm.trans (by decide +kernel : numericMixedCheck b4169 = true), Bool.true_or]

private theorem pass4169 : (mixedCheck b4169 || distinguishes numericPairs b4169 || distinguishes (singletonReturnSignature [10,15]) b4169) = true := by
  rw [baseline4169, Bool.true_or]

def b4170 : Bucket := ([3277, 312, 995], [[6, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs4170 : b4170.2.all (fun w => decide (numericShortKey w = b4170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4170 : (mixedCheck b4170 || distinguishes numericPairs b4170) = true := by
  rw [show mixedCheck b4170 = true from (numericMixedCheck_eq b4170).symm.trans (by decide +kernel : numericMixedCheck b4170 = true), Bool.true_or]

private theorem pass4170 : (mixedCheck b4170 || distinguishes numericPairs b4170 || distinguishes (singletonReturnSignature [10,15]) b4170) = true := by
  rw [baseline4170, Bool.true_or]

def b4171 : Bucket := ([3277, 314, 999], [[6, 6, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs4171 : b4171.2.all (fun w => decide (numericShortKey w = b4171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4171 : (mixedCheck b4171 || distinguishes numericPairs b4171) = true := by
  rw [show mixedCheck b4171 = true from (numericMixedCheck_eq b4171).symm.trans (by decide +kernel : numericMixedCheck b4171 = true), Bool.true_or]

private theorem pass4171 : (mixedCheck b4171 || distinguishes numericPairs b4171 || distinguishes (singletonReturnSignature [10,15]) b4171) = true := by
  rw [baseline4171, Bool.true_or]

def b4172 : Bucket := ([3278, 330, 1097], [[7, 7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4172 : b4172.2.all (fun w => decide (numericShortKey w = b4172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4172 : (mixedCheck b4172 || distinguishes numericPairs b4172) = true := by
  rw [show mixedCheck b4172 = true from (numericMixedCheck_eq b4172).symm.trans (by decide +kernel : numericMixedCheck b4172 = true), Bool.true_or]

private theorem pass4172 : (mixedCheck b4172 || distinguishes numericPairs b4172 || distinguishes (singletonReturnSignature [10,15]) b4172) = true := by
  rw [baseline4172, Bool.true_or]

def b4173 : Bucket := ([3278, 342, 1150], [[7, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4173 : b4173.2.all (fun w => decide (numericShortKey w = b4173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4173 : (mixedCheck b4173 || distinguishes numericPairs b4173) = true := by
  rw [show mixedCheck b4173 = true from (numericMixedCheck_eq b4173).symm.trans (by decide +kernel : numericMixedCheck b4173 = true), Bool.true_or]

private theorem pass4173 : (mixedCheck b4173 || distinguishes numericPairs b4173 || distinguishes (singletonReturnSignature [10,15]) b4173) = true := by
  rw [baseline4173, Bool.true_or]

def b4174 : Bucket := ([3278, 349, 1214], [[11, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4174 : b4174.2.all (fun w => decide (numericShortKey w = b4174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4174 : (mixedCheck b4174 || distinguishes numericPairs b4174) = true := by
  rw [show mixedCheck b4174 = true from (numericMixedCheck_eq b4174).symm.trans (by decide +kernel : numericMixedCheck b4174 = true), Bool.true_or]

private theorem pass4174 : (mixedCheck b4174 || distinguishes numericPairs b4174 || distinguishes (singletonReturnSignature [10,15]) b4174) = true := by
  rw [baseline4174, Bool.true_or]

def b4175 : Bucket := ([3279, 337, 1139], [[9, 7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4175 : b4175.2.all (fun w => decide (numericShortKey w = b4175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4175 : (mixedCheck b4175 || distinguishes numericPairs b4175) = true := by
  rw [show mixedCheck b4175 = true from (numericMixedCheck_eq b4175).symm.trans (by decide +kernel : numericMixedCheck b4175 = true), Bool.true_or]

private theorem pass4175 : (mixedCheck b4175 || distinguishes numericPairs b4175 || distinguishes (singletonReturnSignature [10,15]) b4175) = true := by
  rw [baseline4175, Bool.true_or]

def b4176 : Bucket := ([3280, 315, 1019], [[8, 7, 7, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs4176 : b4176.2.all (fun w => decide (numericShortKey w = b4176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4176 : (mixedCheck b4176 || distinguishes numericPairs b4176) = true := by
  rw [show mixedCheck b4176 = true from (numericMixedCheck_eq b4176).symm.trans (by decide +kernel : numericMixedCheck b4176 = true), Bool.true_or]

private theorem pass4176 : (mixedCheck b4176 || distinguishes numericPairs b4176 || distinguishes (singletonReturnSignature [10,15]) b4176) = true := by
  rw [baseline4176, Bool.true_or]

def b4177 : Bucket := ([3280, 319, 1032], [[8, 8, 8, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs4177 : b4177.2.all (fun w => decide (numericShortKey w = b4177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4177 : (mixedCheck b4177 || distinguishes numericPairs b4177) = true := by
  rw [show mixedCheck b4177 = true from (numericMixedCheck_eq b4177).symm.trans (by decide +kernel : numericMixedCheck b4177 = true), Bool.true_or]

private theorem pass4177 : (mixedCheck b4177 || distinguishes numericPairs b4177 || distinguishes (singletonReturnSignature [10,15]) b4177) = true := by
  rw [baseline4177, Bool.true_or]

def b4178 : Bucket := ([3281, 307, 978], [[7, 7, 6, 6, 4, 2, 1, 1, 1]])

private theorem hs4178 : b4178.2.all (fun w => decide (numericShortKey w = b4178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4178 : (mixedCheck b4178 || distinguishes numericPairs b4178) = true := by
  rw [show mixedCheck b4178 = true from (numericMixedCheck_eq b4178).symm.trans (by decide +kernel : numericMixedCheck b4178 = true), Bool.true_or]

private theorem pass4178 : (mixedCheck b4178 || distinguishes numericPairs b4178 || distinguishes (singletonReturnSignature [10,15]) b4178) = true := by
  rw [baseline4178, Bool.true_or]

def b4179 : Bucket := ([3281, 312, 986], [[7, 7, 6, 5, 3, 3, 2, 2]])

private theorem hs4179 : b4179.2.all (fun w => decide (numericShortKey w = b4179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4179 : (mixedCheck b4179 || distinguishes numericPairs b4179) = true := by
  rw [show mixedCheck b4179 = true from (numericMixedCheck_eq b4179).symm.trans (by decide +kernel : numericMixedCheck b4179 = true), Bool.true_or]

private theorem pass4179 : (mixedCheck b4179 || distinguishes numericPairs b4179 || distinguishes (singletonReturnSignature [10,15]) b4179) = true := by
  rw [baseline4179, Bool.true_or]

def b4180 : Bucket := ([3281, 339, 1163], [[8, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4180 : b4180.2.all (fun w => decide (numericShortKey w = b4180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4180 : (mixedCheck b4180 || distinguishes numericPairs b4180) = true := by
  rw [show mixedCheck b4180 = true from (numericMixedCheck_eq b4180).symm.trans (by decide +kernel : numericMixedCheck b4180 = true), Bool.true_or]

private theorem pass4180 : (mixedCheck b4180 || distinguishes numericPairs b4180 || distinguishes (singletonReturnSignature [10,15]) b4180) = true := by
  rw [baseline4180, Bool.true_or]

def b4181 : Bucket := ([3281, 351, 1237], [[10, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4181 : b4181.2.all (fun w => decide (numericShortKey w = b4181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4181 : (mixedCheck b4181 || distinguishes numericPairs b4181) = true := by
  rw [show mixedCheck b4181 = true from (numericMixedCheck_eq b4181).symm.trans (by decide +kernel : numericMixedCheck b4181 = true), Bool.true_or]

private theorem pass4181 : (mixedCheck b4181 || distinguishes numericPairs b4181 || distinguishes (singletonReturnSignature [10,15]) b4181) = true := by
  rw [baseline4181, Bool.true_or]

def b4182 : Bucket := ([3282, 309, 986], [[6, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs4182 : b4182.2.all (fun w => decide (numericShortKey w = b4182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4182 : (mixedCheck b4182 || distinguishes numericPairs b4182) = true := by
  rw [show mixedCheck b4182 = true from (numericMixedCheck_eq b4182).symm.trans (by decide +kernel : numericMixedCheck b4182 = true), Bool.true_or]

private theorem pass4182 : (mixedCheck b4182 || distinguishes numericPairs b4182 || distinguishes (singletonReturnSignature [10,15]) b4182) = true := by
  rw [baseline4182, Bool.true_or]

def b4183 : Bucket := ([3282, 333, 1120], [[8, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4183 : b4183.2.all (fun w => decide (numericShortKey w = b4183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4183 : (mixedCheck b4183 || distinguishes numericPairs b4183) = true := by
  rw [show mixedCheck b4183 = true from (numericMixedCheck_eq b4183).symm.trans (by decide +kernel : numericMixedCheck b4183 = true), Bool.true_or]

private theorem pass4183 : (mixedCheck b4183 || distinguishes numericPairs b4183 || distinguishes (singletonReturnSignature [10,15]) b4183) = true := by
  rw [baseline4183, Bool.true_or]

def b4184 : Bucket := ([3283, 310, 995], [[7, 5, 5, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs4184 : b4184.2.all (fun w => decide (numericShortKey w = b4184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4184 : (mixedCheck b4184 || distinguishes numericPairs b4184) = true := by
  rw [show mixedCheck b4184 = true from (numericMixedCheck_eq b4184).symm.trans (by decide +kernel : numericMixedCheck b4184 = true), Bool.true_or]

private theorem pass4184 : (mixedCheck b4184 || distinguishes numericPairs b4184 || distinguishes (singletonReturnSignature [10,15]) b4184) = true := by
  rw [baseline4184, Bool.true_or]

def b4185 : Bucket := ([3283, 333, 1123], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4185 : b4185.2.all (fun w => decide (numericShortKey w = b4185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4185 : (mixedCheck b4185 || distinguishes numericPairs b4185) = true := by
  rw [show mixedCheck b4185 = true from (numericMixedCheck_eq b4185).symm.trans (by decide +kernel : numericMixedCheck b4185 = true), Bool.true_or]

private theorem pass4185 : (mixedCheck b4185 || distinguishes numericPairs b4185 || distinguishes (singletonReturnSignature [10,15]) b4185) = true := by
  rw [baseline4185, Bool.true_or]

def b4186 : Bucket := ([3283, 348, 1162], [[9, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4186 : b4186.2.all (fun w => decide (numericShortKey w = b4186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4186 : (mixedCheck b4186 || distinguishes numericPairs b4186) = true := by
  rw [show mixedCheck b4186 = true from (numericMixedCheck_eq b4186).symm.trans (by decide +kernel : numericMixedCheck b4186 = true), Bool.true_or]

private theorem pass4186 : (mixedCheck b4186 || distinguishes numericPairs b4186 || distinguishes (singletonReturnSignature [10,15]) b4186) = true := by
  rw [baseline4186, Bool.true_or]

def b4187 : Bucket := ([3284, 312, 996], [[7, 7, 7, 5, 3, 3, 1, 1, 1]])

private theorem hs4187 : b4187.2.all (fun w => decide (numericShortKey w = b4187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4187 : (mixedCheck b4187 || distinguishes numericPairs b4187) = true := by
  rw [show mixedCheck b4187 = true from (numericMixedCheck_eq b4187).symm.trans (by decide +kernel : numericMixedCheck b4187 = true), Bool.true_or]

private theorem pass4187 : (mixedCheck b4187 || distinguishes numericPairs b4187 || distinguishes (singletonReturnSignature [10,15]) b4187) = true := by
  rw [baseline4187, Bool.true_or]

def b4188 : Bucket := ([3284, 328, 1088], [[6, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4188 : b4188.2.all (fun w => decide (numericShortKey w = b4188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4188 : (mixedCheck b4188 || distinguishes numericPairs b4188) = true := by
  rw [show mixedCheck b4188 = true from (numericMixedCheck_eq b4188).symm.trans (by decide +kernel : numericMixedCheck b4188 = true), Bool.true_or]

private theorem pass4188 : (mixedCheck b4188 || distinguishes numericPairs b4188 || distinguishes (singletonReturnSignature [10,15]) b4188) = true := by
  rw [baseline4188, Bool.true_or]

def b4189 : Bucket := ([3284, 331, 1092], [[6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4189 : b4189.2.all (fun w => decide (numericShortKey w = b4189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4189 : (mixedCheck b4189 || distinguishes numericPairs b4189) = true := by
  rw [show mixedCheck b4189 = true from (numericMixedCheck_eq b4189).symm.trans (by decide +kernel : numericMixedCheck b4189 = true), Bool.true_or]

private theorem pass4189 : (mixedCheck b4189 || distinguishes numericPairs b4189 || distinguishes (singletonReturnSignature [10,15]) b4189) = true := by
  rw [baseline4189, Bool.true_or]

def b4190 : Bucket := ([3285, 339, 1115], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4190 : b4190.2.all (fun w => decide (numericShortKey w = b4190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4190 : (mixedCheck b4190 || distinguishes numericPairs b4190) = true := by
  rw [show mixedCheck b4190 = true from (numericMixedCheck_eq b4190).symm.trans (by decide +kernel : numericMixedCheck b4190 = true), Bool.true_or]

private theorem pass4190 : (mixedCheck b4190 || distinguishes numericPairs b4190 || distinguishes (singletonReturnSignature [10,15]) b4190) = true := by
  rw [baseline4190, Bool.true_or]

def b4191 : Bucket := ([3285, 340, 1153], [[8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4191 : b4191.2.all (fun w => decide (numericShortKey w = b4191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4191 : (mixedCheck b4191 || distinguishes numericPairs b4191) = true := by
  rw [show mixedCheck b4191 = true from (numericMixedCheck_eq b4191).symm.trans (by decide +kernel : numericMixedCheck b4191 = true), Bool.true_or]

private theorem pass4191 : (mixedCheck b4191 || distinguishes numericPairs b4191 || distinguishes (singletonReturnSignature [10,15]) b4191) = true := by
  rw [baseline4191, Bool.true_or]

def b4192 : Bucket := ([3286, 330, 1110], [[7, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4192 : b4192.2.all (fun w => decide (numericShortKey w = b4192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4192 : (mixedCheck b4192 || distinguishes numericPairs b4192) = true := by
  rw [show mixedCheck b4192 = true from (numericMixedCheck_eq b4192).symm.trans (by decide +kernel : numericMixedCheck b4192 = true), Bool.true_or]

private theorem pass4192 : (mixedCheck b4192 || distinguishes numericPairs b4192 || distinguishes (singletonReturnSignature [10,15]) b4192) = true := by
  rw [baseline4192, Bool.true_or]

def b4193 : Bucket := ([3288, 318, 1058], [[8, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4193 : b4193.2.all (fun w => decide (numericShortKey w = b4193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4193 : (mixedCheck b4193 || distinguishes numericPairs b4193) = true := by
  rw [show mixedCheck b4193 = true from (numericMixedCheck_eq b4193).symm.trans (by decide +kernel : numericMixedCheck b4193 = true), Bool.true_or]

private theorem pass4193 : (mixedCheck b4193 || distinguishes numericPairs b4193 || distinguishes (singletonReturnSignature [10,15]) b4193) = true := by
  rw [baseline4193, Bool.true_or]

def b4194 : Bucket := ([3288, 344, 1178], [[11, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4194 : b4194.2.all (fun w => decide (numericShortKey w = b4194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4194 : (mixedCheck b4194 || distinguishes numericPairs b4194) = true := by
  rw [show mixedCheck b4194 = true from (numericMixedCheck_eq b4194).symm.trans (by decide +kernel : numericMixedCheck b4194 = true), Bool.true_or]

private theorem pass4194 : (mixedCheck b4194 || distinguishes numericPairs b4194 || distinguishes (singletonReturnSignature [10,15]) b4194) = true := by
  rw [baseline4194, Bool.true_or]

def b4195 : Bucket := ([3290, 336, 1142], [[9, 9, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4195 : b4195.2.all (fun w => decide (numericShortKey w = b4195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4195 : (mixedCheck b4195 || distinguishes numericPairs b4195) = true := by
  rw [show mixedCheck b4195 = true from (numericMixedCheck_eq b4195).symm.trans (by decide +kernel : numericMixedCheck b4195 = true), Bool.true_or]

private theorem pass4195 : (mixedCheck b4195 || distinguishes numericPairs b4195 || distinguishes (singletonReturnSignature [10,15]) b4195) = true := by
  rw [baseline4195, Bool.true_or]

def b4196 : Bucket := ([3290, 345, 1163], [[9, 9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4196 : b4196.2.all (fun w => decide (numericShortKey w = b4196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4196 : (mixedCheck b4196 || distinguishes numericPairs b4196) = true := by
  rw [show mixedCheck b4196 = true from (numericMixedCheck_eq b4196).symm.trans (by decide +kernel : numericMixedCheck b4196 = true), Bool.true_or]

private theorem pass4196 : (mixedCheck b4196 || distinguishes numericPairs b4196 || distinguishes (singletonReturnSignature [10,15]) b4196) = true := by
  rw [baseline4196, Bool.true_or]

def b4197 : Bucket := ([3291, 310, 982], [[7, 7, 5, 5, 4, 3, 2, 2]])

private theorem hs4197 : b4197.2.all (fun w => decide (numericShortKey w = b4197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4197 : (mixedCheck b4197 || distinguishes numericPairs b4197) = true := by
  rw [show mixedCheck b4197 = true from (numericMixedCheck_eq b4197).symm.trans (by decide +kernel : numericMixedCheck b4197 = true), Bool.true_or]

private theorem pass4197 : (mixedCheck b4197 || distinguishes numericPairs b4197 || distinguishes (singletonReturnSignature [10,15]) b4197) = true := by
  rw [baseline4197, Bool.true_or]

def b4198 : Bucket := ([3291, 314, 1030], [[8, 6, 6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs4198 : b4198.2.all (fun w => decide (numericShortKey w = b4198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4198 : (mixedCheck b4198 || distinguishes numericPairs b4198) = true := by
  rw [show mixedCheck b4198 = true from (numericMixedCheck_eq b4198).symm.trans (by decide +kernel : numericMixedCheck b4198 = true), Bool.true_or]

private theorem pass4198 : (mixedCheck b4198 || distinguishes numericPairs b4198 || distinguishes (singletonReturnSignature [10,15]) b4198) = true := by
  rw [baseline4198, Bool.true_or]

def b4199 : Bucket := ([3291, 335, 1120], [[10, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4199 : b4199.2.all (fun w => decide (numericShortKey w = b4199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4199 : (mixedCheck b4199 || distinguishes numericPairs b4199) = true := by
  rw [show mixedCheck b4199 = true from (numericMixedCheck_eq b4199).symm.trans (by decide +kernel : numericMixedCheck b4199 = true), Bool.true_or]

private theorem pass4199 : (mixedCheck b4199 || distinguishes numericPairs b4199 || distinguishes (singletonReturnSignature [10,15]) b4199) = true := by
  rw [baseline4199, Bool.true_or]

def b4200 : Bucket := ([3291, 358, 1249], [[12, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4200 : b4200.2.all (fun w => decide (numericShortKey w = b4200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4200 : (mixedCheck b4200 || distinguishes numericPairs b4200) = true := by
  rw [show mixedCheck b4200 = true from (numericMixedCheck_eq b4200).symm.trans (by decide +kernel : numericMixedCheck b4200 = true), Bool.true_or]

private theorem pass4200 : (mixedCheck b4200 || distinguishes numericPairs b4200 || distinguishes (singletonReturnSignature [10,15]) b4200) = true := by
  rw [baseline4200, Bool.true_or]

def b4201 : Bucket := ([3292, 311, 1004], [[6, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4201 : b4201.2.all (fun w => decide (numericShortKey w = b4201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4201 : (mixedCheck b4201 || distinguishes numericPairs b4201) = true := by
  rw [show mixedCheck b4201 = true from (numericMixedCheck_eq b4201).symm.trans (by decide +kernel : numericMixedCheck b4201 = true), Bool.true_or]

private theorem pass4201 : (mixedCheck b4201 || distinguishes numericPairs b4201 || distinguishes (singletonReturnSignature [10,15]) b4201) = true := by
  rw [baseline4201, Bool.true_or]

def b4202 : Bucket := ([3293, 341, 1146], [[7, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4202 : b4202.2.all (fun w => decide (numericShortKey w = b4202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4202 : (mixedCheck b4202 || distinguishes numericPairs b4202) = true := by
  rw [show mixedCheck b4202 = true from (numericMixedCheck_eq b4202).symm.trans (by decide +kernel : numericMixedCheck b4202 = true), Bool.true_or]

private theorem pass4202 : (mixedCheck b4202 || distinguishes numericPairs b4202 || distinguishes (singletonReturnSignature [10,15]) b4202) = true := by
  rw [baseline4202, Bool.true_or]

def b4203 : Bucket := ([3293, 349, 1183], [[10, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4203 : b4203.2.all (fun w => decide (numericShortKey w = b4203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4203 : (mixedCheck b4203 || distinguishes numericPairs b4203) = true := by
  rw [show mixedCheck b4203 = true from (numericMixedCheck_eq b4203).symm.trans (by decide +kernel : numericMixedCheck b4203 = true), Bool.true_or]

private theorem pass4203 : (mixedCheck b4203 || distinguishes numericPairs b4203 || distinguishes (singletonReturnSignature [10,15]) b4203) = true := by
  rw [baseline4203, Bool.true_or]

def b4204 : Bucket := ([3293, 350, 1184], [[10, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4204 : b4204.2.all (fun w => decide (numericShortKey w = b4204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4204 : (mixedCheck b4204 || distinguishes numericPairs b4204) = true := by
  rw [show mixedCheck b4204 = true from (numericMixedCheck_eq b4204).symm.trans (by decide +kernel : numericMixedCheck b4204 = true), Bool.true_or]

private theorem pass4204 : (mixedCheck b4204 || distinguishes numericPairs b4204 || distinguishes (singletonReturnSignature [10,15]) b4204) = true := by
  rw [baseline4204, Bool.true_or]

def b4205 : Bucket := ([3293, 356, 1272], [[12, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4205 : b4205.2.all (fun w => decide (numericShortKey w = b4205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4205 : (mixedCheck b4205 || distinguishes numericPairs b4205) = true := by
  rw [show mixedCheck b4205 = true from (numericMixedCheck_eq b4205).symm.trans (by decide +kernel : numericMixedCheck b4205 = true), Bool.true_or]

private theorem pass4205 : (mixedCheck b4205 || distinguishes numericPairs b4205 || distinguishes (singletonReturnSignature [10,15]) b4205) = true := by
  rw [baseline4205, Bool.true_or]

def b4206 : Bucket := ([3294, 310, 989], [[7, 7, 7, 5, 4, 2, 1, 1, 1]])

private theorem hs4206 : b4206.2.all (fun w => decide (numericShortKey w = b4206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4206 : (mixedCheck b4206 || distinguishes numericPairs b4206) = true := by
  rw [show mixedCheck b4206 = true from (numericMixedCheck_eq b4206).symm.trans (by decide +kernel : numericMixedCheck b4206 = true), Bool.true_or]

private theorem pass4206 : (mixedCheck b4206 || distinguishes numericPairs b4206 || distinguishes (singletonReturnSignature [10,15]) b4206) = true := by
  rw [baseline4206, Bool.true_or]

def b4207 : Bucket := ([3294, 314, 983], [[8, 7, 7, 3, 3, 3, 3, 1]])

private theorem hs4207 : b4207.2.all (fun w => decide (numericShortKey w = b4207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4207 : (mixedCheck b4207 || distinguishes numericPairs b4207) = true := by
  rw [show mixedCheck b4207 = true from (numericMixedCheck_eq b4207).symm.trans (by decide +kernel : numericMixedCheck b4207 = true), Bool.true_or]

private theorem pass4207 : (mixedCheck b4207 || distinguishes numericPairs b4207 || distinguishes (singletonReturnSignature [10,15]) b4207) = true := by
  rw [baseline4207, Bool.true_or]

def b4208 : Bucket := ([3294, 330, 1089], [[6, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4208 : b4208.2.all (fun w => decide (numericShortKey w = b4208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4208 : (mixedCheck b4208 || distinguishes numericPairs b4208) = true := by
  rw [show mixedCheck b4208 = true from (numericMixedCheck_eq b4208).symm.trans (by decide +kernel : numericMixedCheck b4208 = true), Bool.true_or]

private theorem pass4208 : (mixedCheck b4208 || distinguishes numericPairs b4208 || distinguishes (singletonReturnSignature [10,15]) b4208) = true := by
  rw [baseline4208, Bool.true_or]

def b4209 : Bucket := ([3295, 320, 1017], [[7, 6, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs4209 : b4209.2.all (fun w => decide (numericShortKey w = b4209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4209 : (mixedCheck b4209 || distinguishes numericPairs b4209) = true := by
  rw [show mixedCheck b4209 = true from (numericMixedCheck_eq b4209).symm.trans (by decide +kernel : numericMixedCheck b4209 = true), Bool.true_or]

private theorem pass4209 : (mixedCheck b4209 || distinguishes numericPairs b4209 || distinguishes (singletonReturnSignature [10,15]) b4209) = true := by
  rw [baseline4209, Bool.true_or]

def b4210 : Bucket := ([3295, 327, 1105], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4210 : b4210.2.all (fun w => decide (numericShortKey w = b4210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4210 : (mixedCheck b4210 || distinguishes numericPairs b4210) = true := by
  rw [show mixedCheck b4210 = true from (numericMixedCheck_eq b4210).symm.trans (by decide +kernel : numericMixedCheck b4210 = true), Bool.true_or]

private theorem pass4210 : (mixedCheck b4210 || distinguishes numericPairs b4210 || distinguishes (singletonReturnSignature [10,15]) b4210) = true := by
  rw [baseline4210, Bool.true_or]

def b4211 : Bucket := ([3295, 339, 1138], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4211 : b4211.2.all (fun w => decide (numericShortKey w = b4211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4211 : (mixedCheck b4211 || distinguishes numericPairs b4211) = true := by
  rw [show mixedCheck b4211 = true from (numericMixedCheck_eq b4211).symm.trans (by decide +kernel : numericMixedCheck b4211 = true), Bool.true_or]

private theorem pass4211 : (mixedCheck b4211 || distinguishes numericPairs b4211 || distinguishes (singletonReturnSignature [10,15]) b4211) = true := by
  rw [baseline4211, Bool.true_or]

def b4212 : Bucket := ([3295, 348, 1165], [[9, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4212 : b4212.2.all (fun w => decide (numericShortKey w = b4212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4212 : (mixedCheck b4212 || distinguishes numericPairs b4212) = true := by
  rw [show mixedCheck b4212 = true from (numericMixedCheck_eq b4212).symm.trans (by decide +kernel : numericMixedCheck b4212 = true), Bool.true_or]

private theorem pass4212 : (mixedCheck b4212 || distinguishes numericPairs b4212 || distinguishes (singletonReturnSignature [10,15]) b4212) = true := by
  rw [baseline4212, Bool.true_or]

def b4213 : Bucket := ([3296, 328, 1084], [[8, 7, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs4213 : b4213.2.all (fun w => decide (numericShortKey w = b4213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4213 : (mixedCheck b4213 || distinguishes numericPairs b4213) = true := by
  rw [show mixedCheck b4213 = true from (numericMixedCheck_eq b4213).symm.trans (by decide +kernel : numericMixedCheck b4213 = true), Bool.true_or]

private theorem pass4213 : (mixedCheck b4213 || distinguishes numericPairs b4213 || distinguishes (singletonReturnSignature [10,15]) b4213) = true := by
  rw [baseline4213, Bool.true_or]

def b4214 : Bucket := ([3296, 348, 1187], [[9, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4214 : b4214.2.all (fun w => decide (numericShortKey w = b4214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4214 : (mixedCheck b4214 || distinguishes numericPairs b4214) = true := by
  rw [show mixedCheck b4214 = true from (numericMixedCheck_eq b4214).symm.trans (by decide +kernel : numericMixedCheck b4214 = true), Bool.true_or]

private theorem pass4214 : (mixedCheck b4214 || distinguishes numericPairs b4214 || distinguishes (singletonReturnSignature [10,15]) b4214) = true := by
  rw [baseline4214, Bool.true_or]

def b4215 : Bucket := ([3296, 356, 1242], [[12, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4215 : b4215.2.all (fun w => decide (numericShortKey w = b4215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4215 : (mixedCheck b4215 || distinguishes numericPairs b4215) = true := by
  rw [show mixedCheck b4215 = true from (numericMixedCheck_eq b4215).symm.trans (by decide +kernel : numericMixedCheck b4215 = true), Bool.true_or]

private theorem pass4215 : (mixedCheck b4215 || distinguishes numericPairs b4215 || distinguishes (singletonReturnSignature [10,15]) b4215) = true := by
  rw [baseline4215, Bool.true_or]

def b4216 : Bucket := ([3297, 322, 1056], [[7, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4216 : b4216.2.all (fun w => decide (numericShortKey w = b4216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4216 : (mixedCheck b4216 || distinguishes numericPairs b4216) = true := by
  rw [show mixedCheck b4216 = true from (numericMixedCheck_eq b4216).symm.trans (by decide +kernel : numericMixedCheck b4216 = true), Bool.true_or]

private theorem pass4216 : (mixedCheck b4216 || distinguishes numericPairs b4216 || distinguishes (singletonReturnSignature [10,15]) b4216) = true := by
  rw [baseline4216, Bool.true_or]

def b4217 : Bucket := ([3297, 325, 1075], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4217 : b4217.2.all (fun w => decide (numericShortKey w = b4217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4217 : (mixedCheck b4217 || distinguishes numericPairs b4217) = true := by
  rw [show mixedCheck b4217 = true from (numericMixedCheck_eq b4217).symm.trans (by decide +kernel : numericMixedCheck b4217 = true), Bool.true_or]

private theorem pass4217 : (mixedCheck b4217 || distinguishes numericPairs b4217 || distinguishes (singletonReturnSignature [10,15]) b4217) = true := by
  rw [baseline4217, Bool.true_or]

def b4218 : Bucket := ([3297, 334, 1135], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4218 : b4218.2.all (fun w => decide (numericShortKey w = b4218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4218 : (mixedCheck b4218 || distinguishes numericPairs b4218) = true := by
  rw [show mixedCheck b4218 = true from (numericMixedCheck_eq b4218).symm.trans (by decide +kernel : numericMixedCheck b4218 = true), Bool.true_or]

private theorem pass4218 : (mixedCheck b4218 || distinguishes numericPairs b4218 || distinguishes (singletonReturnSignature [10,15]) b4218) = true := by
  rw [baseline4218, Bool.true_or]

def b4219 : Bucket := ([3297, 342, 1162], [[10, 10, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4219 : b4219.2.all (fun w => decide (numericShortKey w = b4219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4219 : (mixedCheck b4219 || distinguishes numericPairs b4219) = true := by
  rw [show mixedCheck b4219 = true from (numericMixedCheck_eq b4219).symm.trans (by decide +kernel : numericMixedCheck b4219 = true), Bool.true_or]

private theorem pass4219 : (mixedCheck b4219 || distinguishes numericPairs b4219 || distinguishes (singletonReturnSignature [10,15]) b4219) = true := by
  rw [baseline4219, Bool.true_or]

def b4220 : Bucket := ([3298, 312, 1003], [[6, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs4220 : b4220.2.all (fun w => decide (numericShortKey w = b4220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4220 : (mixedCheck b4220 || distinguishes numericPairs b4220) = true := by
  rw [show mixedCheck b4220 = true from (numericMixedCheck_eq b4220).symm.trans (by decide +kernel : numericMixedCheck b4220 = true), Bool.true_or]

private theorem pass4220 : (mixedCheck b4220 || distinguishes numericPairs b4220 || distinguishes (singletonReturnSignature [10,15]) b4220) = true := by
  rw [baseline4220, Bool.true_or]

def b4221 : Bucket := ([3298, 331, 1132], [[8, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4221 : b4221.2.all (fun w => decide (numericShortKey w = b4221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4221 : (mixedCheck b4221 || distinguishes numericPairs b4221) = true := by
  rw [show mixedCheck b4221 = true from (numericMixedCheck_eq b4221).symm.trans (by decide +kernel : numericMixedCheck b4221 = true), Bool.true_or]

private theorem pass4221 : (mixedCheck b4221 || distinguishes numericPairs b4221 || distinguishes (singletonReturnSignature [10,15]) b4221) = true := by
  rw [baseline4221, Bool.true_or]

def b4222 : Bucket := ([3298, 334, 1120], [[7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4222 : b4222.2.all (fun w => decide (numericShortKey w = b4222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4222 : (mixedCheck b4222 || distinguishes numericPairs b4222) = true := by
  rw [show mixedCheck b4222 = true from (numericMixedCheck_eq b4222).symm.trans (by decide +kernel : numericMixedCheck b4222 = true), Bool.true_or]

private theorem pass4222 : (mixedCheck b4222 || distinguishes numericPairs b4222 || distinguishes (singletonReturnSignature [10,15]) b4222) = true := by
  rw [baseline4222, Bool.true_or]

def b4223 : Bucket := ([3298, 342, 1162], [[7, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4223 : b4223.2.all (fun w => decide (numericShortKey w = b4223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4223 : (mixedCheck b4223 || distinguishes numericPairs b4223) = true := by
  rw [show mixedCheck b4223 = true from (numericMixedCheck_eq b4223).symm.trans (by decide +kernel : numericMixedCheck b4223 = true), Bool.true_or]

private theorem pass4223 : (mixedCheck b4223 || distinguishes numericPairs b4223 || distinguishes (singletonReturnSignature [10,15]) b4223) = true := by
  rw [baseline4223, Bool.true_or]

def chunk32 : List Bucket := [b4096, b4097, b4098, b4099, b4100, b4101, b4102, b4103, b4104, b4105, b4106, b4107, b4108, b4109, b4110, b4111, b4112, b4113, b4114, b4115, b4116, b4117, b4118, b4119, b4120, b4121, b4122, b4123, b4124, b4125, b4126, b4127, b4128, b4129, b4130, b4131, b4132, b4133, b4134, b4135, b4136, b4137, b4138, b4139, b4140, b4141, b4142, b4143, b4144, b4145, b4146, b4147, b4148, b4149, b4150, b4151, b4152, b4153, b4154, b4155, b4156, b4157, b4158, b4159, b4160, b4161, b4162, b4163, b4164, b4165, b4166, b4167, b4168, b4169, b4170, b4171, b4172, b4173, b4174, b4175, b4176, b4177, b4178, b4179, b4180, b4181, b4182, b4183, b4184, b4185, b4186, b4187, b4188, b4189, b4190, b4191, b4192, b4193, b4194, b4195, b4196, b4197, b4198, b4199, b4200, b4201, b4202, b4203, b4204, b4205, b4206, b4207, b4208, b4209, b4210, b4211, b4212, b4213, b4214, b4215, b4216, b4217, b4218, b4219, b4220, b4221, b4222, b4223]

theorem chunk32_checks : chunk32.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, pass4096, pass4097, pass4098, pass4099, pass4100, pass4101, pass4102, pass4103, pass4104, pass4105, pass4106, pass4107, pass4108, pass4109, pass4110, pass4111, pass4112, pass4113, pass4114, pass4115, pass4116, pass4117, pass4118, pass4119, pass4120, pass4121, pass4122, pass4123, pass4124, pass4125, pass4126, pass4127, pass4128, pass4129, pass4130, pass4131, pass4132, pass4133, pass4134, pass4135, pass4136, pass4137, pass4138, pass4139, pass4140, pass4141, pass4142, pass4143, pass4144, pass4145, pass4146, pass4147, pass4148, pass4149, pass4150, pass4151, pass4152, pass4153, pass4154, pass4155, pass4156, pass4157, pass4158, pass4159, pass4160, pass4161, pass4162, pass4163, pass4164, pass4165, pass4166, pass4167, pass4168, pass4169, pass4170, pass4171, pass4172, pass4173, pass4174, pass4175, pass4176, pass4177, pass4178, pass4179, pass4180, pass4181, pass4182, pass4183, pass4184, pass4185, pass4186, pass4187, pass4188, pass4189, pass4190, pass4191, pass4192, pass4193, pass4194, pass4195, pass4196, pass4197, pass4198, pass4199, pass4200, pass4201, pass4202, pass4203, pass4204, pass4205, pass4206, pass4207, pass4208, pass4209, pass4210, pass4211, pass4212, pass4213, pass4214, pass4215, pass4216, pass4217, pass4218, pass4219, pass4220, pass4221, pass4222, pass4223]

theorem chunk32_keys : chunk32.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, hs4096, hs4097, hs4098, hs4099, hs4100, hs4101, hs4102, hs4103, hs4104, hs4105, hs4106, hs4107, hs4108, hs4109, hs4110, hs4111, hs4112, hs4113, hs4114, hs4115, hs4116, hs4117, hs4118, hs4119, hs4120, hs4121, hs4122, hs4123, hs4124, hs4125, hs4126, hs4127, hs4128, hs4129, hs4130, hs4131, hs4132, hs4133, hs4134, hs4135, hs4136, hs4137, hs4138, hs4139, hs4140, hs4141, hs4142, hs4143, hs4144, hs4145, hs4146, hs4147, hs4148, hs4149, hs4150, hs4151, hs4152, hs4153, hs4154, hs4155, hs4156, hs4157, hs4158, hs4159, hs4160, hs4161, hs4162, hs4163, hs4164, hs4165, hs4166, hs4167, hs4168, hs4169, hs4170, hs4171, hs4172, hs4173, hs4174, hs4175, hs4176, hs4177, hs4178, hs4179, hs4180, hs4181, hs4182, hs4183, hs4184, hs4185, hs4186, hs4187, hs4188, hs4189, hs4190, hs4191, hs4192, hs4193, hs4194, hs4195, hs4196, hs4197, hs4198, hs4199, hs4200, hs4201, hs4202, hs4203, hs4204, hs4205, hs4206, hs4207, hs4208, hs4209, hs4210, hs4211, hs4212, hs4213, hs4214, hs4215, hs4216, hs4217, hs4218, hs4219, hs4220, hs4221, hs4222, hs4223]

end AllDiagrams.NumericCompact35
