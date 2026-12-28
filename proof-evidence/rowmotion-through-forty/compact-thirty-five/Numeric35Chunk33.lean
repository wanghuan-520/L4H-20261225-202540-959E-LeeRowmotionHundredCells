import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4224 : Bucket := ([3298, 356, 1219], [[12, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4224 : b4224.2.all (fun w => decide (numericShortKey w = b4224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4224 : (mixedCheck b4224 || distinguishes numericPairs b4224) = true := by
  rw [show mixedCheck b4224 = true from (numericMixedCheck_eq b4224).symm.trans (by decide +kernel : numericMixedCheck b4224 = true), Bool.true_or]

private theorem pass4224 : (mixedCheck b4224 || distinguishes numericPairs b4224 || distinguishes (singletonReturnSignature [10,15]) b4224) = true := by
  rw [baseline4224, Bool.true_or]

def b4225 : Bucket := ([3299, 305, 970], [[7, 6, 4, 4, 4, 4, 3, 2, 1]])

private theorem hs4225 : b4225.2.all (fun w => decide (numericShortKey w = b4225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4225 : (mixedCheck b4225 || distinguishes numericPairs b4225) = true := by
  rw [show mixedCheck b4225 = true from (numericMixedCheck_eq b4225).symm.trans (by decide +kernel : numericMixedCheck b4225 = true), Bool.true_or]

private theorem pass4225 : (mixedCheck b4225 || distinguishes numericPairs b4225 || distinguishes (singletonReturnSignature [10,15]) b4225) = true := by
  rw [baseline4225, Bool.true_or]

def b4226 : Bucket := ([3299, 312, 1001], [[7, 7, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs4226 : b4226.2.all (fun w => decide (numericShortKey w = b4226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4226 : (mixedCheck b4226 || distinguishes numericPairs b4226) = true := by
  rw [show mixedCheck b4226 = true from (numericMixedCheck_eq b4226).symm.trans (by decide +kernel : numericMixedCheck b4226 = true), Bool.true_or]

private theorem pass4226 : (mixedCheck b4226 || distinguishes numericPairs b4226 || distinguishes (singletonReturnSignature [10,15]) b4226) = true := by
  rw [baseline4226, Bool.true_or]

def b4227 : Bucket := ([3299, 330, 1091], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4227 : b4227.2.all (fun w => decide (numericShortKey w = b4227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4227 : (mixedCheck b4227 || distinguishes numericPairs b4227) = true := by
  rw [show mixedCheck b4227 = true from (numericMixedCheck_eq b4227).symm.trans (by decide +kernel : numericMixedCheck b4227 = true), Bool.true_or]

private theorem pass4227 : (mixedCheck b4227 || distinguishes numericPairs b4227 || distinguishes (singletonReturnSignature [10,15]) b4227) = true := by
  rw [baseline4227, Bool.true_or]

def b4228 : Bucket := ([3299, 340, 1162], [[9, 8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4228 : b4228.2.all (fun w => decide (numericShortKey w = b4228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4228 : (mixedCheck b4228 || distinguishes numericPairs b4228) = true := by
  rw [show mixedCheck b4228 = true from (numericMixedCheck_eq b4228).symm.trans (by decide +kernel : numericMixedCheck b4228 = true), Bool.true_or]

private theorem pass4228 : (mixedCheck b4228 || distinguishes numericPairs b4228 || distinguishes (singletonReturnSignature [10,15]) b4228) = true := by
  rw [baseline4228, Bool.true_or]

def b4229 : Bucket := ([3300, 318, 1020], [[7, 7, 5, 3, 3, 3, 3, 2, 2]])

private theorem hs4229 : b4229.2.all (fun w => decide (numericShortKey w = b4229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4229 : (mixedCheck b4229 || distinguishes numericPairs b4229) = true := by
  rw [show mixedCheck b4229 = true from (numericMixedCheck_eq b4229).symm.trans (by decide +kernel : numericMixedCheck b4229 = true), Bool.true_or]

private theorem pass4229 : (mixedCheck b4229 || distinguishes numericPairs b4229 || distinguishes (singletonReturnSignature [10,15]) b4229) = true := by
  rw [baseline4229, Bool.true_or]

def b4230 : Bucket := ([3300, 338, 1110], [[7, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4230 : b4230.2.all (fun w => decide (numericShortKey w = b4230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4230 : (mixedCheck b4230 || distinguishes numericPairs b4230) = true := by
  rw [show mixedCheck b4230 = true from (numericMixedCheck_eq b4230).symm.trans (by decide +kernel : numericMixedCheck b4230 = true), Bool.true_or]

private theorem pass4230 : (mixedCheck b4230 || distinguishes numericPairs b4230 || distinguishes (singletonReturnSignature [10,15]) b4230) = true := by
  rw [baseline4230, Bool.true_or]

def b4231 : Bucket := ([3300, 360, 1273], [[13, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4231 : b4231.2.all (fun w => decide (numericShortKey w = b4231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4231 : (mixedCheck b4231 || distinguishes numericPairs b4231) = true := by
  rw [show mixedCheck b4231 = true from (numericMixedCheck_eq b4231).symm.trans (by decide +kernel : numericMixedCheck b4231 = true), Bool.true_or]

private theorem pass4231 : (mixedCheck b4231 || distinguishes numericPairs b4231 || distinguishes (singletonReturnSignature [10,15]) b4231) = true := by
  rw [baseline4231, Bool.true_or]

def b4232 : Bucket := ([3301, 314, 1006], [[6, 6, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs4232 : b4232.2.all (fun w => decide (numericShortKey w = b4232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4232 : (mixedCheck b4232 || distinguishes numericPairs b4232) = true := by
  rw [show mixedCheck b4232 = true from (numericMixedCheck_eq b4232).symm.trans (by decide +kernel : numericMixedCheck b4232 = true), Bool.true_or]

private theorem pass4232 : (mixedCheck b4232 || distinguishes numericPairs b4232 || distinguishes (singletonReturnSignature [10,15]) b4232) = true := by
  rw [baseline4232, Bool.true_or]

def b4233 : Bucket := ([3301, 314, 1012], [[7, 5, 5, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs4233 : b4233.2.all (fun w => decide (numericShortKey w = b4233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4233 : (mixedCheck b4233 || distinguishes numericPairs b4233) = true := by
  rw [show mixedCheck b4233 = true from (numericMixedCheck_eq b4233).symm.trans (by decide +kernel : numericMixedCheck b4233 = true), Bool.true_or]

private theorem pass4233 : (mixedCheck b4233 || distinguishes numericPairs b4233 || distinguishes (singletonReturnSignature [10,15]) b4233) = true := by
  rw [baseline4233, Bool.true_or]

def b4234 : Bucket := ([3301, 320, 1069], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4234 : b4234.2.all (fun w => decide (numericShortKey w = b4234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4234 : (mixedCheck b4234 || distinguishes numericPairs b4234) = true := by
  rw [show mixedCheck b4234 = true from (numericMixedCheck_eq b4234).symm.trans (by decide +kernel : numericMixedCheck b4234 = true), Bool.true_or]

private theorem pass4234 : (mixedCheck b4234 || distinguishes numericPairs b4234 || distinguishes (singletonReturnSignature [10,15]) b4234) = true := by
  rw [baseline4234, Bool.true_or]

def b4235 : Bucket := ([3301, 342, 1188], [[10, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4235 : b4235.2.all (fun w => decide (numericShortKey w = b4235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4235 : (mixedCheck b4235 || distinguishes numericPairs b4235) = true := by
  rw [show mixedCheck b4235 = true from (numericMixedCheck_eq b4235).symm.trans (by decide +kernel : numericMixedCheck b4235 = true), Bool.true_or]

private theorem pass4235 : (mixedCheck b4235 || distinguishes numericPairs b4235 || distinguishes (singletonReturnSignature [10,15]) b4235) = true := by
  rw [baseline4235, Bool.true_or]

def b4236 : Bucket := ([3302, 308, 980], [[7, 5, 5, 4, 4, 3, 3, 2, 2]])

private theorem hs4236 : b4236.2.all (fun w => decide (numericShortKey w = b4236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4236 : (mixedCheck b4236 || distinguishes numericPairs b4236) = true := by
  rw [show mixedCheck b4236 = true from (numericMixedCheck_eq b4236).symm.trans (by decide +kernel : numericMixedCheck b4236 = true), Bool.true_or]

private theorem pass4236 : (mixedCheck b4236 || distinguishes numericPairs b4236 || distinguishes (singletonReturnSignature [10,15]) b4236) = true := by
  rw [baseline4236, Bool.true_or]

def b4237 : Bucket := ([3302, 333, 1094], [[9, 8, 6, 2, 2, 2, 2, 2, 2], [9, 9, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs4237 : b4237.2.all (fun w => decide (numericShortKey w = b4237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4237 : (mixedCheck b4237 || distinguishes numericPairs b4237) = true := by
  rw [show mixedCheck b4237 = true from (numericMixedCheck_eq b4237).symm.trans (by decide +kernel : numericMixedCheck b4237 = true), Bool.true_or]

private theorem pass4237 : (mixedCheck b4237 || distinguishes numericPairs b4237 || distinguishes (singletonReturnSignature [10,15]) b4237) = true := by
  rw [baseline4237, Bool.true_or]

def b4238 : Bucket := ([3303, 321, 1045], [[7, 7, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4238 : b4238.2.all (fun w => decide (numericShortKey w = b4238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4238 : (mixedCheck b4238 || distinguishes numericPairs b4238) = true := by
  rw [show mixedCheck b4238 = true from (numericMixedCheck_eq b4238).symm.trans (by decide +kernel : numericMixedCheck b4238 = true), Bool.true_or]

private theorem pass4238 : (mixedCheck b4238 || distinguishes numericPairs b4238 || distinguishes (singletonReturnSignature [10,15]) b4238) = true := by
  rw [baseline4238, Bool.true_or]

def b4239 : Bucket := ([3304, 333, 1127], [[9, 8, 7, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4239 : b4239.2.all (fun w => decide (numericShortKey w = b4239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4239 : (mixedCheck b4239 || distinguishes numericPairs b4239) = true := by
  rw [show mixedCheck b4239 = true from (numericMixedCheck_eq b4239).symm.trans (by decide +kernel : numericMixedCheck b4239 = true), Bool.true_or]

private theorem pass4239 : (mixedCheck b4239 || distinguishes numericPairs b4239 || distinguishes (singletonReturnSignature [10,15]) b4239) = true := by
  rw [baseline4239, Bool.true_or]

def b4240 : Bucket := ([3305, 342, 1166], [[9, 9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4240 : b4240.2.all (fun w => decide (numericShortKey w = b4240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4240 : (mixedCheck b4240 || distinguishes numericPairs b4240) = true := by
  rw [show mixedCheck b4240 = true from (numericMixedCheck_eq b4240).symm.trans (by decide +kernel : numericMixedCheck b4240 = true), Bool.true_or]

private theorem pass4240 : (mixedCheck b4240 || distinguishes numericPairs b4240 || distinguishes (singletonReturnSignature [10,15]) b4240) = true := by
  rw [baseline4240, Bool.true_or]

def b4241 : Bucket := ([3305, 347, 1173], [[10, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4241 : b4241.2.all (fun w => decide (numericShortKey w = b4241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4241 : (mixedCheck b4241 || distinguishes numericPairs b4241) = true := by
  rw [show mixedCheck b4241 = true from (numericMixedCheck_eq b4241).symm.trans (by decide +kernel : numericMixedCheck b4241 = true), Bool.true_or]

private theorem pass4241 : (mixedCheck b4241 || distinguishes numericPairs b4241 || distinguishes (singletonReturnSignature [10,15]) b4241) = true := by
  rw [baseline4241, Bool.true_or]

def b4242 : Bucket := ([3305, 358, 1266], [[12, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4242 : b4242.2.all (fun w => decide (numericShortKey w = b4242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4242 : (mixedCheck b4242 || distinguishes numericPairs b4242) = true := by
  rw [show mixedCheck b4242 = true from (numericMixedCheck_eq b4242).symm.trans (by decide +kernel : numericMixedCheck b4242 = true), Bool.true_or]

private theorem pass4242 : (mixedCheck b4242 || distinguishes numericPairs b4242 || distinguishes (singletonReturnSignature [10,15]) b4242) = true := by
  rw [baseline4242, Bool.true_or]

def b4243 : Bucket := ([3306, 312, 989], [[7, 7, 6, 4, 4, 3, 2, 2]])

private theorem hs4243 : b4243.2.all (fun w => decide (numericShortKey w = b4243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4243 : (mixedCheck b4243 || distinguishes numericPairs b4243) = true := by
  rw [show mixedCheck b4243 = true from (numericMixedCheck_eq b4243).symm.trans (by decide +kernel : numericMixedCheck b4243 = true), Bool.true_or]

private theorem pass4243 : (mixedCheck b4243 || distinguishes numericPairs b4243 || distinguishes (singletonReturnSignature [10,15]) b4243) = true := by
  rw [baseline4243, Bool.true_or]

def b4244 : Bucket := ([3306, 315, 1034], [[8, 6, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs4244 : b4244.2.all (fun w => decide (numericShortKey w = b4244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4244 : (mixedCheck b4244 || distinguishes numericPairs b4244) = true := by
  rw [show mixedCheck b4244 = true from (numericMixedCheck_eq b4244).symm.trans (by decide +kernel : numericMixedCheck b4244 = true), Bool.true_or]

private theorem pass4244 : (mixedCheck b4244 || distinguishes numericPairs b4244 || distinguishes (singletonReturnSignature [10,15]) b4244) = true := by
  rw [baseline4244, Bool.true_or]

def b4245 : Bucket := ([3306, 339, 1138], [[8, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4245 : b4245.2.all (fun w => decide (numericShortKey w = b4245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4245 : (mixedCheck b4245 || distinguishes numericPairs b4245) = true := by
  rw [show mixedCheck b4245 = true from (numericMixedCheck_eq b4245).symm.trans (by decide +kernel : numericMixedCheck b4245 = true), Bool.true_or]

private theorem pass4245 : (mixedCheck b4245 || distinguishes numericPairs b4245 || distinguishes (singletonReturnSignature [10,15]) b4245) = true := by
  rw [baseline4245, Bool.true_or]

def b4246 : Bucket := ([3307, 313, 1013], [[6, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs4246 : b4246.2.all (fun w => decide (numericShortKey w = b4246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4246 : (mixedCheck b4246 || distinguishes numericPairs b4246) = true := by
  rw [show mixedCheck b4246 = true from (numericMixedCheck_eq b4246).symm.trans (by decide +kernel : numericMixedCheck b4246 = true), Bool.true_or]

private theorem pass4246 : (mixedCheck b4246 || distinguishes numericPairs b4246 || distinguishes (singletonReturnSignature [10,15]) b4246) = true := by
  rw [baseline4246, Bool.true_or]

def b4247 : Bucket := ([3308, 338, 1163], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4247 : b4247.2.all (fun w => decide (numericShortKey w = b4247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4247 : (mixedCheck b4247 || distinguishes numericPairs b4247) = true := by
  rw [show mixedCheck b4247 = true from (numericMixedCheck_eq b4247).symm.trans (by decide +kernel : numericMixedCheck b4247 = true), Bool.true_or]

private theorem pass4247 : (mixedCheck b4247 || distinguishes numericPairs b4247 || distinguishes (singletonReturnSignature [10,15]) b4247) = true := by
  rw [baseline4247, Bool.true_or]

def b4248 : Bucket := ([3309, 327, 1086], [[6, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4248 : b4248.2.all (fun w => decide (numericShortKey w = b4248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4248 : (mixedCheck b4248 || distinguishes numericPairs b4248) = true := by
  rw [show mixedCheck b4248 = true from (numericMixedCheck_eq b4248).symm.trans (by decide +kernel : numericMixedCheck b4248 = true), Bool.true_or]

private theorem pass4248 : (mixedCheck b4248 || distinguishes numericPairs b4248 || distinguishes (singletonReturnSignature [10,15]) b4248) = true := by
  rw [baseline4248, Bool.true_or]

def b4249 : Bucket := ([3309, 327, 1115], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4249 : b4249.2.all (fun w => decide (numericShortKey w = b4249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4249 : (mixedCheck b4249 || distinguishes numericPairs b4249) = true := by
  rw [show mixedCheck b4249 = true from (numericMixedCheck_eq b4249).symm.trans (by decide +kernel : numericMixedCheck b4249 = true), Bool.true_or]

private theorem pass4249 : (mixedCheck b4249 || distinguishes numericPairs b4249 || distinguishes (singletonReturnSignature [10,15]) b4249) = true := by
  rw [baseline4249, Bool.true_or]

def b4250 : Bucket := ([3309, 333, 1135], [[10, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4250 : b4250.2.all (fun w => decide (numericShortKey w = b4250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4250 : (mixedCheck b4250 || distinguishes numericPairs b4250) = true := by
  rw [show mixedCheck b4250 = true from (numericMixedCheck_eq b4250).symm.trans (by decide +kernel : numericMixedCheck b4250 = true), Bool.true_or]

private theorem pass4250 : (mixedCheck b4250 || distinguishes numericPairs b4250 || distinguishes (singletonReturnSignature [10,15]) b4250) = true := by
  rw [baseline4250, Bool.true_or]

def b4251 : Bucket := ([3311, 316, 1007], [[8, 7, 7, 5, 2, 2, 2, 2], [8, 8, 4, 4, 4, 3, 3, 1]])

private theorem hs4251 : b4251.2.all (fun w => decide (numericShortKey w = b4251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4251 : (mixedCheck b4251 || distinguishes numericPairs b4251) = true := by
  rw [show mixedCheck b4251 = true from (numericMixedCheck_eq b4251).symm.trans (by decide +kernel : numericMixedCheck b4251 = true), Bool.true_or]

private theorem pass4251 : (mixedCheck b4251 || distinguishes numericPairs b4251 || distinguishes (singletonReturnSignature [10,15]) b4251) = true := by
  rw [baseline4251, Bool.true_or]

def b4252 : Bucket := ([3312, 319, 1036], [[6, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4252 : b4252.2.all (fun w => decide (numericShortKey w = b4252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4252 : (mixedCheck b4252 || distinguishes numericPairs b4252) = true := by
  rw [show mixedCheck b4252 = true from (numericMixedCheck_eq b4252).symm.trans (by decide +kernel : numericMixedCheck b4252 = true), Bool.true_or]

private theorem pass4252 : (mixedCheck b4252 || distinguishes numericPairs b4252 || distinguishes (singletonReturnSignature [10,15]) b4252) = true := by
  rw [baseline4252, Bool.true_or]

def b4253 : Bucket := ([3312, 341, 1130], [[8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4253 : b4253.2.all (fun w => decide (numericShortKey w = b4253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4253 : (mixedCheck b4253 || distinguishes numericPairs b4253) = true := by
  rw [show mixedCheck b4253 = true from (numericMixedCheck_eq b4253).symm.trans (by decide +kernel : numericMixedCheck b4253 = true), Bool.true_or]

private theorem pass4253 : (mixedCheck b4253 || distinguishes numericPairs b4253 || distinguishes (singletonReturnSignature [10,15]) b4253) = true := by
  rw [baseline4253, Bool.true_or]

def b4254 : Bucket := ([3312, 358, 1248], [[13, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4254 : b4254.2.all (fun w => decide (numericShortKey w = b4254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4254 : (mixedCheck b4254 || distinguishes numericPairs b4254) = true := by
  rw [show mixedCheck b4254 = true from (numericMixedCheck_eq b4254).symm.trans (by decide +kernel : numericMixedCheck b4254 = true), Bool.true_or]

private theorem pass4254 : (mixedCheck b4254 || distinguishes numericPairs b4254 || distinguishes (singletonReturnSignature [10,15]) b4254) = true := by
  rw [baseline4254, Bool.true_or]

def b4255 : Bucket := ([3313, 331, 1106], [[7, 7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4255 : b4255.2.all (fun w => decide (numericShortKey w = b4255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4255 : (mixedCheck b4255 || distinguishes numericPairs b4255) = true := by
  rw [show mixedCheck b4255 = true from (numericMixedCheck_eq b4255).symm.trans (by decide +kernel : numericMixedCheck b4255 = true), Bool.true_or]

private theorem pass4255 : (mixedCheck b4255 || distinguishes numericPairs b4255 || distinguishes (singletonReturnSignature [10,15]) b4255) = true := by
  rw [baseline4255, Bool.true_or]

def b4256 : Bucket := ([3313, 332, 1129], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4256 : b4256.2.all (fun w => decide (numericShortKey w = b4256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4256 : (mixedCheck b4256 || distinguishes numericPairs b4256) = true := by
  rw [show mixedCheck b4256 = true from (numericMixedCheck_eq b4256).symm.trans (by decide +kernel : numericMixedCheck b4256 = true), Bool.true_or]

private theorem pass4256 : (mixedCheck b4256 || distinguishes numericPairs b4256 || distinguishes (singletonReturnSignature [10,15]) b4256) = true := by
  rw [baseline4256, Bool.true_or]

def b4257 : Bucket := ([3316, 331, 1088], [[7, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4257 : b4257.2.all (fun w => decide (numericShortKey w = b4257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4257 : (mixedCheck b4257 || distinguishes numericPairs b4257) = true := by
  rw [show mixedCheck b4257 = true from (numericMixedCheck_eq b4257).symm.trans (by decide +kernel : numericMixedCheck b4257 = true), Bool.true_or]

private theorem pass4257 : (mixedCheck b4257 || distinguishes numericPairs b4257 || distinguishes (singletonReturnSignature [10,15]) b4257) = true := by
  rw [baseline4257, Bool.true_or]

def b4258 : Bucket := ([3316, 352, 1234], [[11, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4258 : b4258.2.all (fun w => decide (numericShortKey w = b4258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4258 : (mixedCheck b4258 || distinguishes numericPairs b4258) = true := by
  rw [show mixedCheck b4258 = true from (numericMixedCheck_eq b4258).symm.trans (by decide +kernel : numericMixedCheck b4258 = true), Bool.true_or]

private theorem pass4258 : (mixedCheck b4258 || distinguishes numericPairs b4258 || distinguishes (singletonReturnSignature [10,15]) b4258) = true := by
  rw [baseline4258, Bool.true_or]

def b4259 : Bucket := ([3317, 316, 1026], [[6, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4259 : b4259.2.all (fun w => decide (numericShortKey w = b4259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4259 : (mixedCheck b4259 || distinguishes numericPairs b4259) = true := by
  rw [show mixedCheck b4259 = true from (numericMixedCheck_eq b4259).symm.trans (by decide +kernel : numericMixedCheck b4259 = true), Bool.true_or]

private theorem pass4259 : (mixedCheck b4259 || distinguishes numericPairs b4259 || distinguishes (singletonReturnSignature [10,15]) b4259) = true := by
  rw [baseline4259, Bool.true_or]

def b4260 : Bucket := ([3317, 318, 1037], [[6, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4260 : b4260.2.all (fun w => decide (numericShortKey w = b4260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4260 : (mixedCheck b4260 || distinguishes numericPairs b4260) = true := by
  rw [show mixedCheck b4260 = true from (numericMixedCheck_eq b4260).symm.trans (by decide +kernel : numericMixedCheck b4260 = true), Bool.true_or]

private theorem pass4260 : (mixedCheck b4260 || distinguishes numericPairs b4260 || distinguishes (singletonReturnSignature [10,15]) b4260) = true := by
  rw [baseline4260, Bool.true_or]

def b4261 : Bucket := ([3317, 352, 1237], [[12, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4261 : b4261.2.all (fun w => decide (numericShortKey w = b4261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4261 : (mixedCheck b4261 || distinguishes numericPairs b4261) = true := by
  rw [show mixedCheck b4261 = true from (numericMixedCheck_eq b4261).symm.trans (by decide +kernel : numericMixedCheck b4261 = true), Bool.true_or]

private theorem pass4261 : (mixedCheck b4261 || distinguishes numericPairs b4261 || distinguishes (singletonReturnSignature [10,15]) b4261) = true := by
  rw [baseline4261, Bool.true_or]

def b4262 : Bucket := ([3318, 321, 1061], [[7, 7, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs4262 : b4262.2.all (fun w => decide (numericShortKey w = b4262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4262 : (mixedCheck b4262 || distinguishes numericPairs b4262) = true := by
  rw [show mixedCheck b4262 = true from (numericMixedCheck_eq b4262).symm.trans (by decide +kernel : numericMixedCheck b4262 = true), Bool.true_or]

private theorem pass4262 : (mixedCheck b4262 || distinguishes numericPairs b4262 || distinguishes (singletonReturnSignature [10,15]) b4262) = true := by
  rw [baseline4262, Bool.true_or]

def b4263 : Bucket := ([3318, 326, 1079], [[9, 8, 8, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4263 : b4263.2.all (fun w => decide (numericShortKey w = b4263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4263 : (mixedCheck b4263 || distinguishes numericPairs b4263) = true := by
  rw [show mixedCheck b4263 = true from (numericMixedCheck_eq b4263).symm.trans (by decide +kernel : numericMixedCheck b4263 = true), Bool.true_or]

private theorem pass4263 : (mixedCheck b4263 || distinguishes numericPairs b4263 || distinguishes (singletonReturnSignature [10,15]) b4263) = true := by
  rw [baseline4263, Bool.true_or]

def b4264 : Bucket := ([3318, 333, 1121], [[7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4264 : b4264.2.all (fun w => decide (numericShortKey w = b4264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4264 : (mixedCheck b4264 || distinguishes numericPairs b4264) = true := by
  rw [show mixedCheck b4264 = true from (numericMixedCheck_eq b4264).symm.trans (by decide +kernel : numericMixedCheck b4264 = true), Bool.true_or]

private theorem pass4264 : (mixedCheck b4264 || distinguishes numericPairs b4264 || distinguishes (singletonReturnSignature [10,15]) b4264) = true := by
  rw [baseline4264, Bool.true_or]

def b4265 : Bucket := ([3319, 333, 1130], [[7, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4265 : b4265.2.all (fun w => decide (numericShortKey w = b4265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4265 : (mixedCheck b4265 || distinguishes numericPairs b4265) = true := by
  rw [show mixedCheck b4265 = true from (numericMixedCheck_eq b4265).symm.trans (by decide +kernel : numericMixedCheck b4265 = true), Bool.true_or]

private theorem pass4265 : (mixedCheck b4265 || distinguishes numericPairs b4265 || distinguishes (singletonReturnSignature [10,15]) b4265) = true := by
  rw [baseline4265, Bool.true_or]

def b4266 : Bucket := ([3320, 327, 1103], [[9, 4, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs4266 : b4266.2.all (fun w => decide (numericShortKey w = b4266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4266 : (mixedCheck b4266 || distinguishes numericPairs b4266) = true := by
  rw [show mixedCheck b4266 = true from (numericMixedCheck_eq b4266).symm.trans (by decide +kernel : numericMixedCheck b4266 = true), Bool.true_or]

private theorem pass4266 : (mixedCheck b4266 || distinguishes numericPairs b4266 || distinguishes (singletonReturnSignature [10,15]) b4266) = true := by
  rw [baseline4266, Bool.true_or]

def b4267 : Bucket := ([3320, 350, 1175], [[10, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4267 : b4267.2.all (fun w => decide (numericShortKey w = b4267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4267 : (mixedCheck b4267 || distinguishes numericPairs b4267) = true := by
  rw [show mixedCheck b4267 = true from (numericMixedCheck_eq b4267).symm.trans (by decide +kernel : numericMixedCheck b4267 = true), Bool.true_or]

private theorem pass4267 : (mixedCheck b4267 || distinguishes numericPairs b4267 || distinguishes (singletonReturnSignature [10,15]) b4267) = true := by
  rw [baseline4267, Bool.true_or]

def b4268 : Bucket := ([3320, 356, 1238], [[13, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4268 : b4268.2.all (fun w => decide (numericShortKey w = b4268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4268 : (mixedCheck b4268 || distinguishes numericPairs b4268) = true := by
  rw [show mixedCheck b4268 = true from (numericMixedCheck_eq b4268).symm.trans (by decide +kernel : numericMixedCheck b4268 = true), Bool.true_or]

private theorem pass4268 : (mixedCheck b4268 || distinguishes numericPairs b4268 || distinguishes (singletonReturnSignature [10,15]) b4268) = true := by
  rw [baseline4268, Bool.true_or]

def b4269 : Bucket := ([3321, 340, 1123], [[7, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4269 : b4269.2.all (fun w => decide (numericShortKey w = b4269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4269 : (mixedCheck b4269 || distinguishes numericPairs b4269) = true := by
  rw [show mixedCheck b4269 = true from (numericMixedCheck_eq b4269).symm.trans (by decide +kernel : numericMixedCheck b4269 = true), Bool.true_or]

private theorem pass4269 : (mixedCheck b4269 || distinguishes numericPairs b4269 || distinguishes (singletonReturnSignature [10,15]) b4269) = true := by
  rw [baseline4269, Bool.true_or]

def b4270 : Bucket := ([3322, 354, 1238], [[12, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4270 : b4270.2.all (fun w => decide (numericShortKey w = b4270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4270 : (mixedCheck b4270 || distinguishes numericPairs b4270) = true := by
  rw [show mixedCheck b4270 = true from (numericMixedCheck_eq b4270).symm.trans (by decide +kernel : numericMixedCheck b4270 = true), Bool.true_or]

private theorem pass4270 : (mixedCheck b4270 || distinguishes numericPairs b4270 || distinguishes (singletonReturnSignature [10,15]) b4270) = true := by
  rw [baseline4270, Bool.true_or]

def b4271 : Bucket := ([3323, 310, 1003], [[8, 7, 7, 6, 3, 1, 1, 1, 1]])

private theorem hs4271 : b4271.2.all (fun w => decide (numericShortKey w = b4271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4271 : (mixedCheck b4271 || distinguishes numericPairs b4271) = true := by
  rw [show mixedCheck b4271 = true from (numericMixedCheck_eq b4271).symm.trans (by decide +kernel : numericMixedCheck b4271 = true), Bool.true_or]

private theorem pass4271 : (mixedCheck b4271 || distinguishes numericPairs b4271 || distinguishes (singletonReturnSignature [10,15]) b4271) = true := by
  rw [baseline4271, Bool.true_or]

def b4272 : Bucket := ([3323, 334, 1139], [[9, 8, 6, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4272 : b4272.2.all (fun w => decide (numericShortKey w = b4272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4272 : (mixedCheck b4272 || distinguishes numericPairs b4272) = true := by
  rw [show mixedCheck b4272 = true from (numericMixedCheck_eq b4272).symm.trans (by decide +kernel : numericMixedCheck b4272 = true), Bool.true_or]

private theorem pass4272 : (mixedCheck b4272 || distinguishes numericPairs b4272 || distinguishes (singletonReturnSignature [10,15]) b4272) = true := by
  rw [baseline4272, Bool.true_or]

def b4273 : Bucket := ([3325, 323, 1042], [[7, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4273 : b4273.2.all (fun w => decide (numericShortKey w = b4273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4273 : (mixedCheck b4273 || distinguishes numericPairs b4273) = true := by
  rw [show mixedCheck b4273 = true from (numericMixedCheck_eq b4273).symm.trans (by decide +kernel : numericMixedCheck b4273 = true), Bool.true_or]

private theorem pass4273 : (mixedCheck b4273 || distinguishes numericPairs b4273 || distinguishes (singletonReturnSignature [10,15]) b4273) = true := by
  rw [baseline4273, Bool.true_or]

def b4274 : Bucket := ([3325, 326, 1113], [[8, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1], [9, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs4274 : b4274.2.all (fun w => decide (numericShortKey w = b4274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4274 : (mixedCheck b4274 || distinguishes numericPairs b4274) = true := by
  have pass : numericMixedCheck b4274 = true :=
    numericMixedCheck_of_doubleton (a := [8, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]) (b := [9, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [8, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1] [9, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1] 177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b4274, pass, Bool.true_or]

private theorem pass4274 : (mixedCheck b4274 || distinguishes numericPairs b4274 || distinguishes (singletonReturnSignature [10,15]) b4274) = true := by
  rw [baseline4274, Bool.true_or]

def b4275 : Bucket := ([3325, 336, 1159], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4275 : b4275.2.all (fun w => decide (numericShortKey w = b4275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4275 : (mixedCheck b4275 || distinguishes numericPairs b4275) = true := by
  rw [show mixedCheck b4275 = true from (numericMixedCheck_eq b4275).symm.trans (by decide +kernel : numericMixedCheck b4275 = true), Bool.true_or]

private theorem pass4275 : (mixedCheck b4275 || distinguishes numericPairs b4275 || distinguishes (singletonReturnSignature [10,15]) b4275) = true := by
  rw [baseline4275, Bool.true_or]

def b4276 : Bucket := ([3326, 322, 1076], [[7, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4276 : b4276.2.all (fun w => decide (numericShortKey w = b4276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4276 : (mixedCheck b4276 || distinguishes numericPairs b4276) = true := by
  rw [show mixedCheck b4276 = true from (numericMixedCheck_eq b4276).symm.trans (by decide +kernel : numericMixedCheck b4276 = true), Bool.true_or]

private theorem pass4276 : (mixedCheck b4276 || distinguishes numericPairs b4276 || distinguishes (singletonReturnSignature [10,15]) b4276) = true := by
  rw [baseline4276, Bool.true_or]

def b4277 : Bucket := ([3326, 328, 1102], [[9, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4277 : b4277.2.all (fun w => decide (numericShortKey w = b4277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4277 : (mixedCheck b4277 || distinguishes numericPairs b4277) = true := by
  rw [show mixedCheck b4277 = true from (numericMixedCheck_eq b4277).symm.trans (by decide +kernel : numericMixedCheck b4277 = true), Bool.true_or]

private theorem pass4277 : (mixedCheck b4277 || distinguishes numericPairs b4277 || distinguishes (singletonReturnSignature [10,15]) b4277) = true := by
  rw [baseline4277, Bool.true_or]

def b4278 : Bucket := ([3326, 342, 1142], [[7, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4278 : b4278.2.all (fun w => decide (numericShortKey w = b4278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4278 : (mixedCheck b4278 || distinguishes numericPairs b4278) = true := by
  rw [show mixedCheck b4278 = true from (numericMixedCheck_eq b4278).symm.trans (by decide +kernel : numericMixedCheck b4278 = true), Bool.true_or]

private theorem pass4278 : (mixedCheck b4278 || distinguishes numericPairs b4278 || distinguishes (singletonReturnSignature [10,15]) b4278) = true := by
  rw [baseline4278, Bool.true_or]

def b4279 : Bucket := ([3326, 355, 1224], [[11, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4279 : b4279.2.all (fun w => decide (numericShortKey w = b4279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4279 : (mixedCheck b4279 || distinguishes numericPairs b4279) = true := by
  rw [show mixedCheck b4279 = true from (numericMixedCheck_eq b4279).symm.trans (by decide +kernel : numericMixedCheck b4279 = true), Bool.true_or]

private theorem pass4279 : (mixedCheck b4279 || distinguishes numericPairs b4279 || distinguishes (singletonReturnSignature [10,15]) b4279) = true := by
  rw [baseline4279, Bool.true_or]

def b4280 : Bucket := ([3327, 317, 1032], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4280 : b4280.2.all (fun w => decide (numericShortKey w = b4280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4280 : (mixedCheck b4280 || distinguishes numericPairs b4280) = true := by
  rw [show mixedCheck b4280 = true from (numericMixedCheck_eq b4280).symm.trans (by decide +kernel : numericMixedCheck b4280 = true), Bool.true_or]

private theorem pass4280 : (mixedCheck b4280 || distinguishes numericPairs b4280 || distinguishes (singletonReturnSignature [10,15]) b4280) = true := by
  rw [baseline4280, Bool.true_or]

def b4281 : Bucket := ([3327, 332, 1099], [[6, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4281 : b4281.2.all (fun w => decide (numericShortKey w = b4281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4281 : (mixedCheck b4281 || distinguishes numericPairs b4281) = true := by
  rw [show mixedCheck b4281 = true from (numericMixedCheck_eq b4281).symm.trans (by decide +kernel : numericMixedCheck b4281 = true), Bool.true_or]

private theorem pass4281 : (mixedCheck b4281 || distinguishes numericPairs b4281 || distinguishes (singletonReturnSignature [10,15]) b4281) = true := by
  rw [baseline4281, Bool.true_or]

def b4282 : Bucket := ([3329, 332, 1101], [[8, 8, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4282 : b4282.2.all (fun w => decide (numericShortKey w = b4282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4282 : (mixedCheck b4282 || distinguishes numericPairs b4282) = true := by
  rw [show mixedCheck b4282 = true from (numericMixedCheck_eq b4282).symm.trans (by decide +kernel : numericMixedCheck b4282 = true), Bool.true_or]

private theorem pass4282 : (mixedCheck b4282 || distinguishes numericPairs b4282 || distinguishes (singletonReturnSignature [10,15]) b4282) = true := by
  rw [baseline4282, Bool.true_or]

def b4283 : Bucket := ([3330, 309, 990], [[6, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs4283 : b4283.2.all (fun w => decide (numericShortKey w = b4283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4283 : (mixedCheck b4283 || distinguishes numericPairs b4283) = true := by
  rw [show mixedCheck b4283 = true from (numericMixedCheck_eq b4283).symm.trans (by decide +kernel : numericMixedCheck b4283 = true), Bool.true_or]

private theorem pass4283 : (mixedCheck b4283 || distinguishes numericPairs b4283 || distinguishes (singletonReturnSignature [10,15]) b4283) = true := by
  rw [baseline4283, Bool.true_or]

def b4284 : Bucket := ([3330, 329, 1090], [[6, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4284 : b4284.2.all (fun w => decide (numericShortKey w = b4284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4284 : (mixedCheck b4284 || distinguishes numericPairs b4284) = true := by
  rw [show mixedCheck b4284 = true from (numericMixedCheck_eq b4284).symm.trans (by decide +kernel : numericMixedCheck b4284 = true), Bool.true_or]

private theorem pass4284 : (mixedCheck b4284 || distinguishes numericPairs b4284 || distinguishes (singletonReturnSignature [10,15]) b4284) = true := by
  rw [baseline4284, Bool.true_or]

def b4285 : Bucket := ([3330, 329, 1094], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4285 : b4285.2.all (fun w => decide (numericShortKey w = b4285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4285 : (mixedCheck b4285 || distinguishes numericPairs b4285) = true := by
  rw [show mixedCheck b4285 = true from (numericMixedCheck_eq b4285).symm.trans (by decide +kernel : numericMixedCheck b4285 = true), Bool.true_or]

private theorem pass4285 : (mixedCheck b4285 || distinguishes numericPairs b4285 || distinguishes (singletonReturnSignature [10,15]) b4285) = true := by
  rw [baseline4285, Bool.true_or]

def b4286 : Bucket := ([3330, 334, 1103], [[6, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4286 : b4286.2.all (fun w => decide (numericShortKey w = b4286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4286 : (mixedCheck b4286 || distinguishes numericPairs b4286) = true := by
  rw [show mixedCheck b4286 = true from (numericMixedCheck_eq b4286).symm.trans (by decide +kernel : numericMixedCheck b4286 = true), Bool.true_or]

private theorem pass4286 : (mixedCheck b4286 || distinguishes numericPairs b4286 || distinguishes (singletonReturnSignature [10,15]) b4286) = true := by
  rw [baseline4286, Bool.true_or]

def b4287 : Bucket := ([3331, 313, 1007], [[8, 7, 4, 4, 4, 4, 2, 2], [8, 8, 6, 6, 2, 2, 2, 1]])

private theorem hs4287 : b4287.2.all (fun w => decide (numericShortKey w = b4287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4287 : (mixedCheck b4287 || distinguishes numericPairs b4287) = true := by
  rw [show mixedCheck b4287 = true from (numericMixedCheck_eq b4287).symm.trans (by decide +kernel : numericMixedCheck b4287 = true), Bool.true_or]

private theorem pass4287 : (mixedCheck b4287 || distinguishes numericPairs b4287 || distinguishes (singletonReturnSignature [10,15]) b4287) = true := by
  rw [baseline4287, Bool.true_or]

def b4288 : Bucket := ([3332, 306, 972], [[7, 5, 5, 5, 4, 3, 3, 2, 1]])

private theorem hs4288 : b4288.2.all (fun w => decide (numericShortKey w = b4288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4288 : (mixedCheck b4288 || distinguishes numericPairs b4288) = true := by
  rw [show mixedCheck b4288 = true from (numericMixedCheck_eq b4288).symm.trans (by decide +kernel : numericMixedCheck b4288 = true), Bool.true_or]

private theorem pass4288 : (mixedCheck b4288 || distinguishes numericPairs b4288 || distinguishes (singletonReturnSignature [10,15]) b4288) = true := by
  rw [baseline4288, Bool.true_or]

def b4289 : Bucket := ([3332, 330, 1090], [[9, 8, 3, 3, 3, 3, 3, 2, 1], [9, 8, 7, 2, 2, 2, 2, 2, 1]])

private theorem hs4289 : b4289.2.all (fun w => decide (numericShortKey w = b4289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4289 : (mixedCheck b4289 || distinguishes numericPairs b4289) = true := by
  rw [show mixedCheck b4289 = true from (numericMixedCheck_eq b4289).symm.trans (by decide +kernel : numericMixedCheck b4289 = true), Bool.true_or]

private theorem pass4289 : (mixedCheck b4289 || distinguishes numericPairs b4289 || distinguishes (singletonReturnSignature [10,15]) b4289) = true := by
  rw [baseline4289, Bool.true_or]

def b4290 : Bucket := ([3332, 332, 1101], [[6, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4290 : b4290.2.all (fun w => decide (numericShortKey w = b4290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4290 : (mixedCheck b4290 || distinguishes numericPairs b4290) = true := by
  rw [show mixedCheck b4290 = true from (numericMixedCheck_eq b4290).symm.trans (by decide +kernel : numericMixedCheck b4290 = true), Bool.true_or]

private theorem pass4290 : (mixedCheck b4290 || distinguishes numericPairs b4290 || distinguishes (singletonReturnSignature [10,15]) b4290) = true := by
  rw [baseline4290, Bool.true_or]

def b4291 : Bucket := ([3332, 343, 1169], [[8, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4291 : b4291.2.all (fun w => decide (numericShortKey w = b4291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4291 : (mixedCheck b4291 || distinguishes numericPairs b4291) = true := by
  rw [show mixedCheck b4291 = true from (numericMixedCheck_eq b4291).symm.trans (by decide +kernel : numericMixedCheck b4291 = true), Bool.true_or]

private theorem pass4291 : (mixedCheck b4291 || distinguishes numericPairs b4291 || distinguishes (singletonReturnSignature [10,15]) b4291) = true := by
  rw [baseline4291, Bool.true_or]

def b4292 : Bucket := ([3332, 343, 1175], [[9, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4292 : b4292.2.all (fun w => decide (numericShortKey w = b4292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4292 : (mixedCheck b4292 || distinguishes numericPairs b4292) = true := by
  rw [show mixedCheck b4292 = true from (numericMixedCheck_eq b4292).symm.trans (by decide +kernel : numericMixedCheck b4292 = true), Bool.true_or]

private theorem pass4292 : (mixedCheck b4292 || distinguishes numericPairs b4292 || distinguishes (singletonReturnSignature [10,15]) b4292) = true := by
  rw [baseline4292, Bool.true_or]

def b4293 : Bucket := ([3333, 317, 1024], [[6, 5, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4293 : b4293.2.all (fun w => decide (numericShortKey w = b4293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4293 : (mixedCheck b4293 || distinguishes numericPairs b4293) = true := by
  rw [show mixedCheck b4293 = true from (numericMixedCheck_eq b4293).symm.trans (by decide +kernel : numericMixedCheck b4293 = true), Bool.true_or]

private theorem pass4293 : (mixedCheck b4293 || distinguishes numericPairs b4293 || distinguishes (singletonReturnSignature [10,15]) b4293) = true := by
  rw [baseline4293, Bool.true_or]

def b4294 : Bucket := ([3333, 324, 1061], [[7, 7, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4294 : b4294.2.all (fun w => decide (numericShortKey w = b4294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4294 : (mixedCheck b4294 || distinguishes numericPairs b4294) = true := by
  rw [show mixedCheck b4294 = true from (numericMixedCheck_eq b4294).symm.trans (by decide +kernel : numericMixedCheck b4294 = true), Bool.true_or]

private theorem pass4294 : (mixedCheck b4294 || distinguishes numericPairs b4294 || distinguishes (singletonReturnSignature [10,15]) b4294) = true := by
  rw [baseline4294, Bool.true_or]

def b4295 : Bucket := ([3333, 327, 1071], [[6, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4295 : b4295.2.all (fun w => decide (numericShortKey w = b4295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4295 : (mixedCheck b4295 || distinguishes numericPairs b4295) = true := by
  rw [show mixedCheck b4295 = true from (numericMixedCheck_eq b4295).symm.trans (by decide +kernel : numericMixedCheck b4295 = true), Bool.true_or]

private theorem pass4295 : (mixedCheck b4295 || distinguishes numericPairs b4295 || distinguishes (singletonReturnSignature [10,15]) b4295) = true := by
  rw [baseline4295, Bool.true_or]

def b4296 : Bucket := ([3333, 358, 1258], [[12, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4296 : b4296.2.all (fun w => decide (numericShortKey w = b4296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4296 : (mixedCheck b4296 || distinguishes numericPairs b4296) = true := by
  rw [show mixedCheck b4296 = true from (numericMixedCheck_eq b4296).symm.trans (by decide +kernel : numericMixedCheck b4296 = true), Bool.true_or]

private theorem pass4296 : (mixedCheck b4296 || distinguishes numericPairs b4296 || distinguishes (singletonReturnSignature [10,15]) b4296) = true := by
  rw [baseline4296, Bool.true_or]

def b4297 : Bucket := ([3335, 313, 1016], [[6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4297 : b4297.2.all (fun w => decide (numericShortKey w = b4297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4297 : (mixedCheck b4297 || distinguishes numericPairs b4297) = true := by
  rw [show mixedCheck b4297 = true from (numericMixedCheck_eq b4297).symm.trans (by decide +kernel : numericMixedCheck b4297 = true), Bool.true_or]

private theorem pass4297 : (mixedCheck b4297 || distinguishes numericPairs b4297 || distinguishes (singletonReturnSignature [10,15]) b4297) = true := by
  rw [baseline4297, Bool.true_or]

def b4298 : Bucket := ([3335, 339, 1105], [[7, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4298 : b4298.2.all (fun w => decide (numericShortKey w = b4298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4298 : (mixedCheck b4298 || distinguishes numericPairs b4298) = true := by
  rw [show mixedCheck b4298 = true from (numericMixedCheck_eq b4298).symm.trans (by decide +kernel : numericMixedCheck b4298 = true), Bool.true_or]

private theorem pass4298 : (mixedCheck b4298 || distinguishes numericPairs b4298 || distinguishes (singletonReturnSignature [10,15]) b4298) = true := by
  rw [baseline4298, Bool.true_or]

def b4299 : Bucket := ([3336, 319, 1033], [[6, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4299 : b4299.2.all (fun w => decide (numericShortKey w = b4299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4299 : (mixedCheck b4299 || distinguishes numericPairs b4299) = true := by
  rw [show mixedCheck b4299 = true from (numericMixedCheck_eq b4299).symm.trans (by decide +kernel : numericMixedCheck b4299 = true), Bool.true_or]

private theorem pass4299 : (mixedCheck b4299 || distinguishes numericPairs b4299 || distinguishes (singletonReturnSignature [10,15]) b4299) = true := by
  rw [baseline4299, Bool.true_or]

def b4300 : Bucket := ([3336, 321, 1032], [[7, 7, 6, 3, 3, 3, 2, 2, 2]])

private theorem hs4300 : b4300.2.all (fun w => decide (numericShortKey w = b4300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4300 : (mixedCheck b4300 || distinguishes numericPairs b4300) = true := by
  rw [show mixedCheck b4300 = true from (numericMixedCheck_eq b4300).symm.trans (by decide +kernel : numericMixedCheck b4300 = true), Bool.true_or]

private theorem pass4300 : (mixedCheck b4300 || distinguishes numericPairs b4300 || distinguishes (singletonReturnSignature [10,15]) b4300) = true := by
  rw [baseline4300, Bool.true_or]

def b4301 : Bucket := ([3336, 331, 1123], [[9, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4301 : b4301.2.all (fun w => decide (numericShortKey w = b4301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4301 : (mixedCheck b4301 || distinguishes numericPairs b4301) = true := by
  rw [show mixedCheck b4301 = true from (numericMixedCheck_eq b4301).symm.trans (by decide +kernel : numericMixedCheck b4301 = true), Bool.true_or]

private theorem pass4301 : (mixedCheck b4301 || distinguishes numericPairs b4301 || distinguishes (singletonReturnSignature [10,15]) b4301) = true := by
  rw [baseline4301, Bool.true_or]

def b4302 : Bucket := ([3336, 342, 1168], [[7, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4302 : b4302.2.all (fun w => decide (numericShortKey w = b4302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4302 : (mixedCheck b4302 || distinguishes numericPairs b4302) = true := by
  rw [show mixedCheck b4302 = true from (numericMixedCheck_eq b4302).symm.trans (by decide +kernel : numericMixedCheck b4302 = true), Bool.true_or]

private theorem pass4302 : (mixedCheck b4302 || distinguishes numericPairs b4302 || distinguishes (singletonReturnSignature [10,15]) b4302) = true := by
  rw [baseline4302, Bool.true_or]

def b4303 : Bucket := ([3338, 341, 1166], [[8, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4303 : b4303.2.all (fun w => decide (numericShortKey w = b4303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4303 : (mixedCheck b4303 || distinguishes numericPairs b4303) = true := by
  rw [show mixedCheck b4303 = true from (numericMixedCheck_eq b4303).symm.trans (by decide +kernel : numericMixedCheck b4303 = true), Bool.true_or]

private theorem pass4303 : (mixedCheck b4303 || distinguishes numericPairs b4303 || distinguishes (singletonReturnSignature [10,15]) b4303) = true := by
  rw [baseline4303, Bool.true_or]

def b4304 : Bucket := ([3339, 320, 1026], [[8, 8, 4, 4, 3, 3, 3, 2], [8, 8, 7, 4, 2, 2, 2, 2]])

private theorem hs4304 : b4304.2.all (fun w => decide (numericShortKey w = b4304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4304 : (mixedCheck b4304 || distinguishes numericPairs b4304) = true := by
  rw [show mixedCheck b4304 = true from (numericMixedCheck_eq b4304).symm.trans (by decide +kernel : numericMixedCheck b4304 = true), Bool.true_or]

private theorem pass4304 : (mixedCheck b4304 || distinguishes numericPairs b4304 || distinguishes (singletonReturnSignature [10,15]) b4304) = true := by
  rw [baseline4304, Bool.true_or]

def b4305 : Bucket := ([3339, 322, 1026], [[7, 6, 6, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs4305 : b4305.2.all (fun w => decide (numericShortKey w = b4305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4305 : (mixedCheck b4305 || distinguishes numericPairs b4305) = true := by
  rw [show mixedCheck b4305 = true from (numericMixedCheck_eq b4305).symm.trans (by decide +kernel : numericMixedCheck b4305 = true), Bool.true_or]

private theorem pass4305 : (mixedCheck b4305 || distinguishes numericPairs b4305 || distinguishes (singletonReturnSignature [10,15]) b4305) = true := by
  rw [baseline4305, Bool.true_or]

def b4306 : Bucket := ([3339, 324, 1057], [[8, 5, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs4306 : b4306.2.all (fun w => decide (numericShortKey w = b4306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4306 : (mixedCheck b4306 || distinguishes numericPairs b4306) = true := by
  rw [show mixedCheck b4306 = true from (numericMixedCheck_eq b4306).symm.trans (by decide +kernel : numericMixedCheck b4306 = true), Bool.true_or]

private theorem pass4306 : (mixedCheck b4306 || distinguishes numericPairs b4306 || distinguishes (singletonReturnSignature [10,15]) b4306) = true := by
  rw [baseline4306, Bool.true_or]

def b4307 : Bucket := ([3339, 338, 1156], [[9, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4307 : b4307.2.all (fun w => decide (numericShortKey w = b4307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4307 : (mixedCheck b4307 || distinguishes numericPairs b4307) = true := by
  rw [show mixedCheck b4307 = true from (numericMixedCheck_eq b4307).symm.trans (by decide +kernel : numericMixedCheck b4307 = true), Bool.true_or]

private theorem pass4307 : (mixedCheck b4307 || distinguishes numericPairs b4307 || distinguishes (singletonReturnSignature [10,15]) b4307) = true := by
  rw [baseline4307, Bool.true_or]

def b4308 : Bucket := ([3339, 350, 1195], [[10, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4308 : b4308.2.all (fun w => decide (numericShortKey w = b4308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4308 : (mixedCheck b4308 || distinguishes numericPairs b4308) = true := by
  rw [show mixedCheck b4308 = true from (numericMixedCheck_eq b4308).symm.trans (by decide +kernel : numericMixedCheck b4308 = true), Bool.true_or]

private theorem pass4308 : (mixedCheck b4308 || distinguishes numericPairs b4308 || distinguishes (singletonReturnSignature [10,15]) b4308) = true := by
  rw [baseline4308, Bool.true_or]

def b4309 : Bucket := ([3340, 317, 1021], [[7, 7, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs4309 : b4309.2.all (fun w => decide (numericShortKey w = b4309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4309 : (mixedCheck b4309 || distinguishes numericPairs b4309) = true := by
  rw [show mixedCheck b4309 = true from (numericMixedCheck_eq b4309).symm.trans (by decide +kernel : numericMixedCheck b4309 = true), Bool.true_or]

private theorem pass4309 : (mixedCheck b4309 || distinguishes numericPairs b4309 || distinguishes (singletonReturnSignature [10,15]) b4309) = true := by
  rw [baseline4309, Bool.true_or]

def b4310 : Bucket := ([3340, 318, 1034], [[7, 7, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs4310 : b4310.2.all (fun w => decide (numericShortKey w = b4310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4310 : (mixedCheck b4310 || distinguishes numericPairs b4310) = true := by
  rw [show mixedCheck b4310 = true from (numericMixedCheck_eq b4310).symm.trans (by decide +kernel : numericMixedCheck b4310 = true), Bool.true_or]

private theorem pass4310 : (mixedCheck b4310 || distinguishes numericPairs b4310 || distinguishes (singletonReturnSignature [10,15]) b4310) = true := by
  rw [baseline4310, Bool.true_or]

def b4311 : Bucket := ([3340, 326, 1098], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4311 : b4311.2.all (fun w => decide (numericShortKey w = b4311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4311 : (mixedCheck b4311 || distinguishes numericPairs b4311) = true := by
  rw [show mixedCheck b4311 = true from (numericMixedCheck_eq b4311).symm.trans (by decide +kernel : numericMixedCheck b4311 = true), Bool.true_or]

private theorem pass4311 : (mixedCheck b4311 || distinguishes numericPairs b4311 || distinguishes (singletonReturnSignature [10,15]) b4311) = true := by
  rw [baseline4311, Bool.true_or]

def b4312 : Bucket := ([3340, 333, 1106], [[9, 8, 3, 3, 3, 3, 2, 2, 2], [9, 9, 6, 2, 2, 2, 2, 2, 1]])

private theorem hs4312 : b4312.2.all (fun w => decide (numericShortKey w = b4312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4312 : (mixedCheck b4312 || distinguishes numericPairs b4312) = true := by
  rw [show mixedCheck b4312 = true from (numericMixedCheck_eq b4312).symm.trans (by decide +kernel : numericMixedCheck b4312 = true), Bool.true_or]

private theorem pass4312 : (mixedCheck b4312 || distinguishes numericPairs b4312 || distinguishes (singletonReturnSignature [10,15]) b4312) = true := by
  rw [baseline4312, Bool.true_or]

def b4313 : Bucket := ([3340, 339, 1185], [[9, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4313 : b4313.2.all (fun w => decide (numericShortKey w = b4313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4313 : (mixedCheck b4313 || distinguishes numericPairs b4313) = true := by
  rw [show mixedCheck b4313 = true from (numericMixedCheck_eq b4313).symm.trans (by decide +kernel : numericMixedCheck b4313 = true), Bool.true_or]

private theorem pass4313 : (mixedCheck b4313 || distinguishes numericPairs b4313 || distinguishes (singletonReturnSignature [10,15]) b4313) = true := by
  rw [baseline4313, Bool.true_or]

def b4314 : Bucket := ([3340, 352, 1242], [[11, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4314 : b4314.2.all (fun w => decide (numericShortKey w = b4314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4314 : (mixedCheck b4314 || distinguishes numericPairs b4314) = true := by
  rw [show mixedCheck b4314 = true from (numericMixedCheck_eq b4314).symm.trans (by decide +kernel : numericMixedCheck b4314 = true), Bool.true_or]

private theorem pass4314 : (mixedCheck b4314 || distinguishes numericPairs b4314 || distinguishes (singletonReturnSignature [10,15]) b4314) = true := by
  rw [baseline4314, Bool.true_or]

def b4315 : Bucket := ([3341, 335, 1121], [[6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4315 : b4315.2.all (fun w => decide (numericShortKey w = b4315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4315 : (mixedCheck b4315 || distinguishes numericPairs b4315) = true := by
  rw [show mixedCheck b4315 = true from (numericMixedCheck_eq b4315).symm.trans (by decide +kernel : numericMixedCheck b4315 = true), Bool.true_or]

private theorem pass4315 : (mixedCheck b4315 || distinguishes numericPairs b4315 || distinguishes (singletonReturnSignature [10,15]) b4315) = true := by
  rw [baseline4315, Bool.true_or]

def b4316 : Bucket := ([3341, 352, 1214], [[10, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4316 : b4316.2.all (fun w => decide (numericShortKey w = b4316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4316 : (mixedCheck b4316 || distinguishes numericPairs b4316) = true := by
  rw [show mixedCheck b4316 = true from (numericMixedCheck_eq b4316).symm.trans (by decide +kernel : numericMixedCheck b4316 = true), Bool.true_or]

private theorem pass4316 : (mixedCheck b4316 || distinguishes numericPairs b4316 || distinguishes (singletonReturnSignature [10,15]) b4316) = true := by
  rw [baseline4316, Bool.true_or]

def b4317 : Bucket := ([3341, 358, 1276], [[12, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4317 : b4317.2.all (fun w => decide (numericShortKey w = b4317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4317 : (mixedCheck b4317 || distinguishes numericPairs b4317) = true := by
  rw [show mixedCheck b4317 = true from (numericMixedCheck_eq b4317).symm.trans (by decide +kernel : numericMixedCheck b4317 = true), Bool.true_or]

private theorem pass4317 : (mixedCheck b4317 || distinguishes numericPairs b4317 || distinguishes (singletonReturnSignature [10,15]) b4317) = true := by
  rw [baseline4317, Bool.true_or]

def b4318 : Bucket := ([3342, 330, 1100], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4318 : b4318.2.all (fun w => decide (numericShortKey w = b4318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4318 : (mixedCheck b4318 || distinguishes numericPairs b4318) = true := by
  rw [show mixedCheck b4318 = true from (numericMixedCheck_eq b4318).symm.trans (by decide +kernel : numericMixedCheck b4318 = true), Bool.true_or]

private theorem pass4318 : (mixedCheck b4318 || distinguishes numericPairs b4318 || distinguishes (singletonReturnSignature [10,15]) b4318) = true := by
  rw [baseline4318, Bool.true_or]

def b4319 : Bucket := ([3343, 330, 1133], [[10, 4, 4, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs4319 : b4319.2.all (fun w => decide (numericShortKey w = b4319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4319 : (mixedCheck b4319 || distinguishes numericPairs b4319) = true := by
  rw [show mixedCheck b4319 = true from (numericMixedCheck_eq b4319).symm.trans (by decide +kernel : numericMixedCheck b4319 = true), Bool.true_or]

private theorem pass4319 : (mixedCheck b4319 || distinguishes numericPairs b4319 || distinguishes (singletonReturnSignature [10,15]) b4319) = true := by
  rw [baseline4319, Bool.true_or]

def b4320 : Bucket := ([3344, 334, 1124], [[8, 8, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4320 : b4320.2.all (fun w => decide (numericShortKey w = b4320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4320 : (mixedCheck b4320 || distinguishes numericPairs b4320) = true := by
  rw [show mixedCheck b4320 = true from (numericMixedCheck_eq b4320).symm.trans (by decide +kernel : numericMixedCheck b4320 = true), Bool.true_or]

private theorem pass4320 : (mixedCheck b4320 || distinguishes numericPairs b4320 || distinguishes (singletonReturnSignature [10,15]) b4320) = true := by
  rw [baseline4320, Bool.true_or]

def b4321 : Bucket := ([3345, 322, 1090], [[8, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4321 : b4321.2.all (fun w => decide (numericShortKey w = b4321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4321 : (mixedCheck b4321 || distinguishes numericPairs b4321) = true := by
  rw [show mixedCheck b4321 = true from (numericMixedCheck_eq b4321).symm.trans (by decide +kernel : numericMixedCheck b4321 = true), Bool.true_or]

private theorem pass4321 : (mixedCheck b4321 || distinguishes numericPairs b4321 || distinguishes (singletonReturnSignature [10,15]) b4321) = true := by
  rw [baseline4321, Bool.true_or]

def b4322 : Bucket := ([3345, 328, 1069], [[6, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4322 : b4322.2.all (fun w => decide (numericShortKey w = b4322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4322 : (mixedCheck b4322 || distinguishes numericPairs b4322) = true := by
  rw [show mixedCheck b4322 = true from (numericMixedCheck_eq b4322).symm.trans (by decide +kernel : numericMixedCheck b4322 = true), Bool.true_or]

private theorem pass4322 : (mixedCheck b4322 || distinguishes numericPairs b4322 || distinguishes (singletonReturnSignature [10,15]) b4322) = true := by
  rw [baseline4322, Bool.true_or]

def b4323 : Bucket := ([3345, 329, 1095], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4323 : b4323.2.all (fun w => decide (numericShortKey w = b4323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4323 : (mixedCheck b4323 || distinguishes numericPairs b4323) = true := by
  rw [show mixedCheck b4323 = true from (numericMixedCheck_eq b4323).symm.trans (by decide +kernel : numericMixedCheck b4323 = true), Bool.true_or]

private theorem pass4323 : (mixedCheck b4323 || distinguishes numericPairs b4323 || distinguishes (singletonReturnSignature [10,15]) b4323) = true := by
  rw [baseline4323, Bool.true_or]

def b4324 : Bucket := ([3345, 342, 1135], [[8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4324 : b4324.2.all (fun w => decide (numericShortKey w = b4324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4324 : (mixedCheck b4324 || distinguishes numericPairs b4324) = true := by
  rw [show mixedCheck b4324 = true from (numericMixedCheck_eq b4324).symm.trans (by decide +kernel : numericMixedCheck b4324 = true), Bool.true_or]

private theorem pass4324 : (mixedCheck b4324 || distinguishes numericPairs b4324 || distinguishes (singletonReturnSignature [10,15]) b4324) = true := by
  rw [baseline4324, Bool.true_or]

def b4325 : Bucket := ([3346, 310, 995], [[7, 5, 5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs4325 : b4325.2.all (fun w => decide (numericShortKey w = b4325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4325 : (mixedCheck b4325 || distinguishes numericPairs b4325) = true := by
  rw [show mixedCheck b4325 = true from (numericMixedCheck_eq b4325).symm.trans (by decide +kernel : numericMixedCheck b4325 = true), Bool.true_or]

private theorem pass4325 : (mixedCheck b4325 || distinguishes numericPairs b4325 || distinguishes (singletonReturnSignature [10,15]) b4325) = true := by
  rw [baseline4325, Bool.true_or]

def b4326 : Bucket := ([3346, 313, 1004], [[6, 6, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs4326 : b4326.2.all (fun w => decide (numericShortKey w = b4326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4326 : (mixedCheck b4326 || distinguishes numericPairs b4326) = true := by
  rw [show mixedCheck b4326 = true from (numericMixedCheck_eq b4326).symm.trans (by decide +kernel : numericMixedCheck b4326 = true), Bool.true_or]

private theorem pass4326 : (mixedCheck b4326 || distinguishes numericPairs b4326 || distinguishes (singletonReturnSignature [10,15]) b4326) = true := by
  rw [baseline4326, Bool.true_or]

def b4327 : Bucket := ([3347, 336, 1118], [[6, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4327 : b4327.2.all (fun w => decide (numericShortKey w = b4327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4327 : (mixedCheck b4327 || distinguishes numericPairs b4327) = true := by
  rw [show mixedCheck b4327 = true from (numericMixedCheck_eq b4327).symm.trans (by decide +kernel : numericMixedCheck b4327 = true), Bool.true_or]

private theorem pass4327 : (mixedCheck b4327 || distinguishes numericPairs b4327 || distinguishes (singletonReturnSignature [10,15]) b4327) = true := by
  rw [baseline4327, Bool.true_or]

def b4328 : Bucket := ([3347, 352, 1199], [[10, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4328 : b4328.2.all (fun w => decide (numericShortKey w = b4328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4328 : (mixedCheck b4328 || distinguishes numericPairs b4328) = true := by
  rw [show mixedCheck b4328 = true from (numericMixedCheck_eq b4328).symm.trans (by decide +kernel : numericMixedCheck b4328 = true), Bool.true_or]

private theorem pass4328 : (mixedCheck b4328 || distinguishes numericPairs b4328 || distinguishes (singletonReturnSignature [10,15]) b4328) = true := by
  rw [baseline4328, Bool.true_or]

def b4329 : Bucket := ([3349, 318, 1021], [[7, 7, 6, 3, 3, 3, 3, 2, 1]])

private theorem hs4329 : b4329.2.all (fun w => decide (numericShortKey w = b4329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4329 : (mixedCheck b4329 || distinguishes numericPairs b4329) = true := by
  rw [show mixedCheck b4329 = true from (numericMixedCheck_eq b4329).symm.trans (by decide +kernel : numericMixedCheck b4329 = true), Bool.true_or]

private theorem pass4329 : (mixedCheck b4329 || distinguishes numericPairs b4329 || distinguishes (singletonReturnSignature [10,15]) b4329) = true := by
  rw [baseline4329, Bool.true_or]

def b4330 : Bucket := ([3350, 321, 1043], [[6, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4330 : b4330.2.all (fun w => decide (numericShortKey w = b4330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4330 : (mixedCheck b4330 || distinguishes numericPairs b4330) = true := by
  rw [show mixedCheck b4330 = true from (numericMixedCheck_eq b4330).symm.trans (by decide +kernel : numericMixedCheck b4330 = true), Bool.true_or]

private theorem pass4330 : (mixedCheck b4330 || distinguishes numericPairs b4330 || distinguishes (singletonReturnSignature [10,15]) b4330) = true := by
  rw [baseline4330, Bool.true_or]

def b4331 : Bucket := ([3350, 339, 1144], [[7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4331 : b4331.2.all (fun w => decide (numericShortKey w = b4331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4331 : (mixedCheck b4331 || distinguishes numericPairs b4331) = true := by
  rw [show mixedCheck b4331 = true from (numericMixedCheck_eq b4331).symm.trans (by decide +kernel : numericMixedCheck b4331 = true), Bool.true_or]

private theorem pass4331 : (mixedCheck b4331 || distinguishes numericPairs b4331 || distinguishes (singletonReturnSignature [10,15]) b4331) = true := by
  rw [baseline4331, Bool.true_or]

def b4332 : Bucket := ([3350, 344, 1192], [[9, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4332 : b4332.2.all (fun w => decide (numericShortKey w = b4332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4332 : (mixedCheck b4332 || distinguishes numericPairs b4332) = true := by
  rw [show mixedCheck b4332 = true from (numericMixedCheck_eq b4332).symm.trans (by decide +kernel : numericMixedCheck b4332 = true), Bool.true_or]

private theorem pass4332 : (mixedCheck b4332 || distinguishes numericPairs b4332 || distinguishes (singletonReturnSignature [10,15]) b4332) = true := by
  rw [baseline4332, Bool.true_or]

def b4333 : Bucket := ([3351, 330, 1099], [[7, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4333 : b4333.2.all (fun w => decide (numericShortKey w = b4333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4333 : (mixedCheck b4333 || distinguishes numericPairs b4333) = true := by
  rw [show mixedCheck b4333 = true from (numericMixedCheck_eq b4333).symm.trans (by decide +kernel : numericMixedCheck b4333 = true), Bool.true_or]

private theorem pass4333 : (mixedCheck b4333 || distinguishes numericPairs b4333 || distinguishes (singletonReturnSignature [10,15]) b4333) = true := by
  rw [baseline4333, Bool.true_or]

def b4334 : Bucket := ([3351, 331, 1086], [[6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4334 : b4334.2.all (fun w => decide (numericShortKey w = b4334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4334 : (mixedCheck b4334 || distinguishes numericPairs b4334) = true := by
  rw [show mixedCheck b4334 = true from (numericMixedCheck_eq b4334).symm.trans (by decide +kernel : numericMixedCheck b4334 = true), Bool.true_or]

private theorem pass4334 : (mixedCheck b4334 || distinguishes numericPairs b4334 || distinguishes (singletonReturnSignature [10,15]) b4334) = true := by
  rw [baseline4334, Bool.true_or]

def b4335 : Bucket := ([3351, 348, 1237], [[10, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4335 : b4335.2.all (fun w => decide (numericShortKey w = b4335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4335 : (mixedCheck b4335 || distinguishes numericPairs b4335) = true := by
  rw [show mixedCheck b4335 = true from (numericMixedCheck_eq b4335).symm.trans (by decide +kernel : numericMixedCheck b4335 = true), Bool.true_or]

private theorem pass4335 : (mixedCheck b4335 || distinguishes numericPairs b4335 || distinguishes (singletonReturnSignature [10,15]) b4335) = true := by
  rw [baseline4335, Bool.true_or]

def b4336 : Bucket := ([3352, 311, 1006], [[8, 5, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs4336 : b4336.2.all (fun w => decide (numericShortKey w = b4336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4336 : (mixedCheck b4336 || distinguishes numericPairs b4336) = true := by
  rw [show mixedCheck b4336 = true from (numericMixedCheck_eq b4336).symm.trans (by decide +kernel : numericMixedCheck b4336 = true), Bool.true_or]

private theorem pass4336 : (mixedCheck b4336 || distinguishes numericPairs b4336 || distinguishes (singletonReturnSignature [10,15]) b4336) = true := by
  rw [baseline4336, Bool.true_or]

def b4337 : Bucket := ([3352, 355, 1246], [[12, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4337 : b4337.2.all (fun w => decide (numericShortKey w = b4337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4337 : (mixedCheck b4337 || distinguishes numericPairs b4337) = true := by
  rw [show mixedCheck b4337 = true from (numericMixedCheck_eq b4337).symm.trans (by decide +kernel : numericMixedCheck b4337 = true), Bool.true_or]

private theorem pass4337 : (mixedCheck b4337 || distinguishes numericPairs b4337 || distinguishes (singletonReturnSignature [10,15]) b4337) = true := by
  rw [baseline4337, Bool.true_or]

def b4338 : Bucket := ([3353, 335, 1098], [[7, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4338 : b4338.2.all (fun w => decide (numericShortKey w = b4338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4338 : (mixedCheck b4338 || distinguishes numericPairs b4338) = true := by
  rw [show mixedCheck b4338 = true from (numericMixedCheck_eq b4338).symm.trans (by decide +kernel : numericMixedCheck b4338 = true), Bool.true_or]

private theorem pass4338 : (mixedCheck b4338 || distinguishes numericPairs b4338 || distinguishes (singletonReturnSignature [10,15]) b4338) = true := by
  rw [baseline4338, Bool.true_or]

def b4339 : Bucket := ([3353, 341, 1127], [[7, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4339 : b4339.2.all (fun w => decide (numericShortKey w = b4339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4339 : (mixedCheck b4339 || distinguishes numericPairs b4339) = true := by
  rw [show mixedCheck b4339 = true from (numericMixedCheck_eq b4339).symm.trans (by decide +kernel : numericMixedCheck b4339 = true), Bool.true_or]

private theorem pass4339 : (mixedCheck b4339 || distinguishes numericPairs b4339 || distinguishes (singletonReturnSignature [10,15]) b4339) = true := by
  rw [baseline4339, Bool.true_or]

def b4340 : Bucket := ([3354, 335, 1127], [[6, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4340 : b4340.2.all (fun w => decide (numericShortKey w = b4340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4340 : (mixedCheck b4340 || distinguishes numericPairs b4340) = true := by
  rw [show mixedCheck b4340 = true from (numericMixedCheck_eq b4340).symm.trans (by decide +kernel : numericMixedCheck b4340 = true), Bool.true_or]

private theorem pass4340 : (mixedCheck b4340 || distinguishes numericPairs b4340 || distinguishes (singletonReturnSignature [10,15]) b4340) = true := by
  rw [baseline4340, Bool.true_or]

def b4341 : Bucket := ([3354, 346, 1179], [[8, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4341 : b4341.2.all (fun w => decide (numericShortKey w = b4341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4341 : (mixedCheck b4341 || distinguishes numericPairs b4341) = true := by
  rw [show mixedCheck b4341 = true from (numericMixedCheck_eq b4341).symm.trans (by decide +kernel : numericMixedCheck b4341 = true), Bool.true_or]

private theorem pass4341 : (mixedCheck b4341 || distinguishes numericPairs b4341 || distinguishes (singletonReturnSignature [10,15]) b4341) = true := by
  rw [baseline4341, Bool.true_or]

def b4342 : Bucket := ([3354, 359, 1281], [[13, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4342 : b4342.2.all (fun w => decide (numericShortKey w = b4342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4342 : (mixedCheck b4342 || distinguishes numericPairs b4342) = true := by
  rw [show mixedCheck b4342 = true from (numericMixedCheck_eq b4342).symm.trans (by decide +kernel : numericMixedCheck b4342 = true), Bool.true_or]

private theorem pass4342 : (mixedCheck b4342 || distinguishes numericPairs b4342 || distinguishes (singletonReturnSignature [10,15]) b4342) = true := by
  rw [baseline4342, Bool.true_or]

def b4343 : Bucket := ([3355, 332, 1117], [[6, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4343 : b4343.2.all (fun w => decide (numericShortKey w = b4343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4343 : (mixedCheck b4343 || distinguishes numericPairs b4343) = true := by
  rw [show mixedCheck b4343 = true from (numericMixedCheck_eq b4343).symm.trans (by decide +kernel : numericMixedCheck b4343 = true), Bool.true_or]

private theorem pass4343 : (mixedCheck b4343 || distinguishes numericPairs b4343 || distinguishes (singletonReturnSignature [10,15]) b4343) = true := by
  rw [baseline4343, Bool.true_or]

def b4344 : Bucket := ([3355, 339, 1130], [[8, 7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4344 : b4344.2.all (fun w => decide (numericShortKey w = b4344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4344 : (mixedCheck b4344 || distinguishes numericPairs b4344) = true := by
  rw [show mixedCheck b4344 = true from (numericMixedCheck_eq b4344).symm.trans (by decide +kernel : numericMixedCheck b4344 = true), Bool.true_or]

private theorem pass4344 : (mixedCheck b4344 || distinguishes numericPairs b4344 || distinguishes (singletonReturnSignature [10,15]) b4344) = true := by
  rw [baseline4344, Bool.true_or]

def b4345 : Bucket := ([3356, 350, 1224], [[10, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4345 : b4345.2.all (fun w => decide (numericShortKey w = b4345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4345 : (mixedCheck b4345 || distinguishes numericPairs b4345) = true := by
  rw [show mixedCheck b4345 = true from (numericMixedCheck_eq b4345).symm.trans (by decide +kernel : numericMixedCheck b4345 = true), Bool.true_or]

private theorem pass4345 : (mixedCheck b4345 || distinguishes numericPairs b4345 || distinguishes (singletonReturnSignature [10,15]) b4345) = true := by
  rw [baseline4345, Bool.true_or]

def b4346 : Bucket := ([3358, 336, 1103], [[9, 8, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4346 : b4346.2.all (fun w => decide (numericShortKey w = b4346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4346 : (mixedCheck b4346 || distinguishes numericPairs b4346) = true := by
  rw [show mixedCheck b4346 = true from (numericMixedCheck_eq b4346).symm.trans (by decide +kernel : numericMixedCheck b4346 = true), Bool.true_or]

private theorem pass4346 : (mixedCheck b4346 || distinguishes numericPairs b4346 || distinguishes (singletonReturnSignature [10,15]) b4346) = true := by
  rw [baseline4346, Bool.true_or]

def b4347 : Bucket := ([3359, 310, 1010], [[8, 7, 6, 5, 5, 1, 1, 1, 1]])

private theorem hs4347 : b4347.2.all (fun w => decide (numericShortKey w = b4347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4347 : (mixedCheck b4347 || distinguishes numericPairs b4347) = true := by
  rw [show mixedCheck b4347 = true from (numericMixedCheck_eq b4347).symm.trans (by decide +kernel : numericMixedCheck b4347 = true), Bool.true_or]

private theorem pass4347 : (mixedCheck b4347 || distinguishes numericPairs b4347 || distinguishes (singletonReturnSignature [10,15]) b4347) = true := by
  rw [baseline4347, Bool.true_or]

def b4348 : Bucket := ([3359, 328, 1123], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4348 : b4348.2.all (fun w => decide (numericShortKey w = b4348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4348 : (mixedCheck b4348 || distinguishes numericPairs b4348) = true := by
  rw [show mixedCheck b4348 = true from (numericMixedCheck_eq b4348).symm.trans (by decide +kernel : numericMixedCheck b4348 = true), Bool.true_or]

private theorem pass4348 : (mixedCheck b4348 || distinguishes numericPairs b4348 || distinguishes (singletonReturnSignature [10,15]) b4348) = true := by
  rw [baseline4348, Bool.true_or]

def b4349 : Bucket := ([3359, 341, 1170], [[8, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4349 : b4349.2.all (fun w => decide (numericShortKey w = b4349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4349 : (mixedCheck b4349 || distinguishes numericPairs b4349) = true := by
  rw [show mixedCheck b4349 = true from (numericMixedCheck_eq b4349).symm.trans (by decide +kernel : numericMixedCheck b4349 = true), Bool.true_or]

private theorem pass4349 : (mixedCheck b4349 || distinguishes numericPairs b4349 || distinguishes (singletonReturnSignature [10,15]) b4349) = true := by
  rw [baseline4349, Bool.true_or]

def b4350 : Bucket := ([3360, 347, 1207], [[9, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4350 : b4350.2.all (fun w => decide (numericShortKey w = b4350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4350 : (mixedCheck b4350 || distinguishes numericPairs b4350) = true := by
  rw [show mixedCheck b4350 = true from (numericMixedCheck_eq b4350).symm.trans (by decide +kernel : numericMixedCheck b4350 = true), Bool.true_or]

private theorem pass4350 : (mixedCheck b4350 || distinguishes numericPairs b4350 || distinguishes (singletonReturnSignature [10,15]) b4350) = true := by
  rw [baseline4350, Bool.true_or]

def b4351 : Bucket := ([3360, 350, 1202], [[10, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4351 : b4351.2.all (fun w => decide (numericShortKey w = b4351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4351 : (mixedCheck b4351 || distinguishes numericPairs b4351) = true := by
  rw [show mixedCheck b4351 = true from (numericMixedCheck_eq b4351).symm.trans (by decide +kernel : numericMixedCheck b4351 = true), Bool.true_or]

private theorem pass4351 : (mixedCheck b4351 || distinguishes numericPairs b4351 || distinguishes (singletonReturnSignature [10,15]) b4351) = true := by
  rw [baseline4351, Bool.true_or]

def chunk33 : List Bucket := [b4224, b4225, b4226, b4227, b4228, b4229, b4230, b4231, b4232, b4233, b4234, b4235, b4236, b4237, b4238, b4239, b4240, b4241, b4242, b4243, b4244, b4245, b4246, b4247, b4248, b4249, b4250, b4251, b4252, b4253, b4254, b4255, b4256, b4257, b4258, b4259, b4260, b4261, b4262, b4263, b4264, b4265, b4266, b4267, b4268, b4269, b4270, b4271, b4272, b4273, b4274, b4275, b4276, b4277, b4278, b4279, b4280, b4281, b4282, b4283, b4284, b4285, b4286, b4287, b4288, b4289, b4290, b4291, b4292, b4293, b4294, b4295, b4296, b4297, b4298, b4299, b4300, b4301, b4302, b4303, b4304, b4305, b4306, b4307, b4308, b4309, b4310, b4311, b4312, b4313, b4314, b4315, b4316, b4317, b4318, b4319, b4320, b4321, b4322, b4323, b4324, b4325, b4326, b4327, b4328, b4329, b4330, b4331, b4332, b4333, b4334, b4335, b4336, b4337, b4338, b4339, b4340, b4341, b4342, b4343, b4344, b4345, b4346, b4347, b4348, b4349, b4350, b4351]

theorem chunk33_checks : chunk33.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, Bool.true_and, pass4224, pass4225, pass4226, pass4227, pass4228, pass4229, pass4230, pass4231, pass4232, pass4233, pass4234, pass4235, pass4236, pass4237, pass4238, pass4239, pass4240, pass4241, pass4242, pass4243, pass4244, pass4245, pass4246, pass4247, pass4248, pass4249, pass4250, pass4251, pass4252, pass4253, pass4254, pass4255, pass4256, pass4257, pass4258, pass4259, pass4260, pass4261, pass4262, pass4263, pass4264, pass4265, pass4266, pass4267, pass4268, pass4269, pass4270, pass4271, pass4272, pass4273, pass4274, pass4275, pass4276, pass4277, pass4278, pass4279, pass4280, pass4281, pass4282, pass4283, pass4284, pass4285, pass4286, pass4287, pass4288, pass4289, pass4290, pass4291, pass4292, pass4293, pass4294, pass4295, pass4296, pass4297, pass4298, pass4299, pass4300, pass4301, pass4302, pass4303, pass4304, pass4305, pass4306, pass4307, pass4308, pass4309, pass4310, pass4311, pass4312, pass4313, pass4314, pass4315, pass4316, pass4317, pass4318, pass4319, pass4320, pass4321, pass4322, pass4323, pass4324, pass4325, pass4326, pass4327, pass4328, pass4329, pass4330, pass4331, pass4332, pass4333, pass4334, pass4335, pass4336, pass4337, pass4338, pass4339, pass4340, pass4341, pass4342, pass4343, pass4344, pass4345, pass4346, pass4347, pass4348, pass4349, pass4350, pass4351]

theorem chunk33_keys : chunk33.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, Bool.true_and, hs4224, hs4225, hs4226, hs4227, hs4228, hs4229, hs4230, hs4231, hs4232, hs4233, hs4234, hs4235, hs4236, hs4237, hs4238, hs4239, hs4240, hs4241, hs4242, hs4243, hs4244, hs4245, hs4246, hs4247, hs4248, hs4249, hs4250, hs4251, hs4252, hs4253, hs4254, hs4255, hs4256, hs4257, hs4258, hs4259, hs4260, hs4261, hs4262, hs4263, hs4264, hs4265, hs4266, hs4267, hs4268, hs4269, hs4270, hs4271, hs4272, hs4273, hs4274, hs4275, hs4276, hs4277, hs4278, hs4279, hs4280, hs4281, hs4282, hs4283, hs4284, hs4285, hs4286, hs4287, hs4288, hs4289, hs4290, hs4291, hs4292, hs4293, hs4294, hs4295, hs4296, hs4297, hs4298, hs4299, hs4300, hs4301, hs4302, hs4303, hs4304, hs4305, hs4306, hs4307, hs4308, hs4309, hs4310, hs4311, hs4312, hs4313, hs4314, hs4315, hs4316, hs4317, hs4318, hs4319, hs4320, hs4321, hs4322, hs4323, hs4324, hs4325, hs4326, hs4327, hs4328, hs4329, hs4330, hs4331, hs4332, hs4333, hs4334, hs4335, hs4336, hs4337, hs4338, hs4339, hs4340, hs4341, hs4342, hs4343, hs4344, hs4345, hs4346, hs4347, hs4348, hs4349, hs4350, hs4351]

end AllDiagrams.NumericCompact35
