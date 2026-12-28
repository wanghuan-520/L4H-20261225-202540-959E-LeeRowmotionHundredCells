import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3200 : Bucket := ([3066, 360, 1145], [[5, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3200 : b3200.2.all (fun w => decide (numericShortKey w = b3200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3200 : (mixedCheck b3200 || distinguishes numericPairs b3200) = true := by
  rw [show mixedCheck b3200 = true from (numericMixedCheck_eq b3200).symm.trans (by decide +kernel : numericMixedCheck b3200 = true), Bool.true_or]

private theorem pass3200 : (mixedCheck b3200 || distinguishes numericPairs b3200 || distinguishes (singletonReturnSignature [32]) b3200) = true := by
  rw [baseline3200, Bool.true_or]

def b3201 : Bucket := ([3066, 361, 1116], [[6, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3201 : b3201.2.all (fun w => decide (numericShortKey w = b3201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3201 : (mixedCheck b3201 || distinguishes numericPairs b3201) = true := by
  rw [show mixedCheck b3201 = true from (numericMixedCheck_eq b3201).symm.trans (by decide +kernel : numericMixedCheck b3201 = true), Bool.true_or]

private theorem pass3201 : (mixedCheck b3201 || distinguishes numericPairs b3201 || distinguishes (singletonReturnSignature [32]) b3201) = true := by
  rw [baseline3201, Bool.true_or]

def b3202 : Bucket := ([3067, 389, 1320], [[12, 10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3202 : b3202.2.all (fun w => decide (numericShortKey w = b3202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3202 : (mixedCheck b3202 || distinguishes numericPairs b3202) = true := by
  rw [show mixedCheck b3202 = true from (numericMixedCheck_eq b3202).symm.trans (by decide +kernel : numericMixedCheck b3202 = true), Bool.true_or]

private theorem pass3202 : (mixedCheck b3202 || distinguishes numericPairs b3202 || distinguishes (singletonReturnSignature [32]) b3202) = true := by
  rw [baseline3202, Bool.true_or]

def b3203 : Bucket := ([3067, 391, 1342], [[12, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3203 : b3203.2.all (fun w => decide (numericShortKey w = b3203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3203 : (mixedCheck b3203 || distinguishes numericPairs b3203) = true := by
  rw [show mixedCheck b3203 = true from (numericMixedCheck_eq b3203).symm.trans (by decide +kernel : numericMixedCheck b3203 = true), Bool.true_or]

private theorem pass3203 : (mixedCheck b3203 || distinguishes numericPairs b3203 || distinguishes (singletonReturnSignature [32]) b3203) = true := by
  rw [baseline3203, Bool.true_or]

def b3204 : Bucket := ([3068, 352, 1116], [[5, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3204 : b3204.2.all (fun w => decide (numericShortKey w = b3204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3204 : (mixedCheck b3204 || distinguishes numericPairs b3204) = true := by
  rw [show mixedCheck b3204 = true from (numericMixedCheck_eq b3204).symm.trans (by decide +kernel : numericMixedCheck b3204 = true), Bool.true_or]

private theorem pass3204 : (mixedCheck b3204 || distinguishes numericPairs b3204 || distinguishes (singletonReturnSignature [32]) b3204) = true := by
  rw [baseline3204, Bool.true_or]

def b3205 : Bucket := ([3069, 349, 1100], [[5, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3205 : b3205.2.all (fun w => decide (numericShortKey w = b3205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3205 : (mixedCheck b3205 || distinguishes numericPairs b3205) = true := by
  rw [show mixedCheck b3205 = true from (numericMixedCheck_eq b3205).symm.trans (by decide +kernel : numericMixedCheck b3205 = true), Bool.true_or]

private theorem pass3205 : (mixedCheck b3205 || distinguishes numericPairs b3205 || distinguishes (singletonReturnSignature [32]) b3205) = true := by
  rw [baseline3205, Bool.true_or]

def b3206 : Bucket := ([3070, 329, 1032], [[6, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3206 : b3206.2.all (fun w => decide (numericShortKey w = b3206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3206 : (mixedCheck b3206 || distinguishes numericPairs b3206) = true := by
  rw [show mixedCheck b3206 = true from (numericMixedCheck_eq b3206).symm.trans (by decide +kernel : numericMixedCheck b3206 = true), Bool.true_or]

private theorem pass3206 : (mixedCheck b3206 || distinguishes numericPairs b3206 || distinguishes (singletonReturnSignature [32]) b3206) = true := by
  rw [baseline3206, Bool.true_or]

def b3207 : Bucket := ([3070, 353, 1124], [[6, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3207 : b3207.2.all (fun w => decide (numericShortKey w = b3207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3207 : (mixedCheck b3207 || distinguishes numericPairs b3207) = true := by
  rw [show mixedCheck b3207 = true from (numericMixedCheck_eq b3207).symm.trans (by decide +kernel : numericMixedCheck b3207 = true), Bool.true_or]

private theorem pass3207 : (mixedCheck b3207 || distinguishes numericPairs b3207 || distinguishes (singletonReturnSignature [32]) b3207) = true := by
  rw [baseline3207, Bool.true_or]

def b3208 : Bucket := ([3070, 382, 1300], [[12, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [12, 11, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3208 : b3208.2.all (fun w => decide (numericShortKey w = b3208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3208 : (mixedCheck b3208 || distinguishes numericPairs b3208) = true := by
  rw [show mixedCheck b3208 = true from (numericMixedCheck_eq b3208).symm.trans (by decide +kernel : numericMixedCheck b3208 = true), Bool.true_or]

private theorem pass3208 : (mixedCheck b3208 || distinguishes numericPairs b3208 || distinguishes (singletonReturnSignature [32]) b3208) = true := by
  rw [baseline3208, Bool.true_or]

def b3209 : Bucket := ([3071, 357, 1153], [[5, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3209 : b3209.2.all (fun w => decide (numericShortKey w = b3209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3209 : (mixedCheck b3209 || distinguishes numericPairs b3209) = true := by
  rw [show mixedCheck b3209 = true from (numericMixedCheck_eq b3209).symm.trans (by decide +kernel : numericMixedCheck b3209 = true), Bool.true_or]

private theorem pass3209 : (mixedCheck b3209 || distinguishes numericPairs b3209 || distinguishes (singletonReturnSignature [32]) b3209) = true := by
  rw [baseline3209, Bool.true_or]

def b3210 : Bucket := ([3071, 358, 1136], [[7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3210 : b3210.2.all (fun w => decide (numericShortKey w = b3210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3210 : (mixedCheck b3210 || distinguishes numericPairs b3210) = true := by
  rw [show mixedCheck b3210 = true from (numericMixedCheck_eq b3210).symm.trans (by decide +kernel : numericMixedCheck b3210 = true), Bool.true_or]

private theorem pass3210 : (mixedCheck b3210 || distinguishes numericPairs b3210 || distinguishes (singletonReturnSignature [32]) b3210) = true := by
  rw [baseline3210, Bool.true_or]

def b3211 : Bucket := ([3071, 371, 1163], [[8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3211 : b3211.2.all (fun w => decide (numericShortKey w = b3211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3211 : (mixedCheck b3211 || distinguishes numericPairs b3211) = true := by
  rw [show mixedCheck b3211 = true from (numericMixedCheck_eq b3211).symm.trans (by decide +kernel : numericMixedCheck b3211 = true), Bool.true_or]

private theorem pass3211 : (mixedCheck b3211 || distinguishes numericPairs b3211 || distinguishes (singletonReturnSignature [32]) b3211) = true := by
  rw [baseline3211, Bool.true_or]

def b3212 : Bucket := ([3071, 371, 1175], [[8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3212 : b3212.2.all (fun w => decide (numericShortKey w = b3212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3212 : (mixedCheck b3212 || distinguishes numericPairs b3212) = true := by
  rw [show mixedCheck b3212 = true from (numericMixedCheck_eq b3212).symm.trans (by decide +kernel : numericMixedCheck b3212 = true), Bool.true_or]

private theorem pass3212 : (mixedCheck b3212 || distinguishes numericPairs b3212 || distinguishes (singletonReturnSignature [32]) b3212) = true := by
  rw [baseline3212, Bool.true_or]

def b3213 : Bucket := ([3071, 394, 1367], [[12, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3213 : b3213.2.all (fun w => decide (numericShortKey w = b3213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3213 : (mixedCheck b3213 || distinguishes numericPairs b3213) = true := by
  rw [show mixedCheck b3213 = true from (numericMixedCheck_eq b3213).symm.trans (by decide +kernel : numericMixedCheck b3213 = true), Bool.true_or]

private theorem pass3213 : (mixedCheck b3213 || distinguishes numericPairs b3213 || distinguishes (singletonReturnSignature [32]) b3213) = true := by
  rw [baseline3213, Bool.true_or]

def b3214 : Bucket := ([3072, 358, 1150], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3214 : b3214.2.all (fun w => decide (numericShortKey w = b3214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3214 : (mixedCheck b3214 || distinguishes numericPairs b3214) = true := by
  rw [show mixedCheck b3214 = true from (numericMixedCheck_eq b3214).symm.trans (by decide +kernel : numericMixedCheck b3214 = true), Bool.true_or]

private theorem pass3214 : (mixedCheck b3214 || distinguishes numericPairs b3214 || distinguishes (singletonReturnSignature [32]) b3214) = true := by
  rw [baseline3214, Bool.true_or]

def b3215 : Bucket := ([3072, 361, 1150], [[5, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3215 : b3215.2.all (fun w => decide (numericShortKey w = b3215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3215 : (mixedCheck b3215 || distinguishes numericPairs b3215) = true := by
  rw [show mixedCheck b3215 = true from (numericMixedCheck_eq b3215).symm.trans (by decide +kernel : numericMixedCheck b3215 = true), Bool.true_or]

private theorem pass3215 : (mixedCheck b3215 || distinguishes numericPairs b3215 || distinguishes (singletonReturnSignature [32]) b3215) = true := by
  rw [baseline3215, Bool.true_or]

def b3216 : Bucket := ([3073, 375, 1323], [[10, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3216 : b3216.2.all (fun w => decide (numericShortKey w = b3216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3216 : (mixedCheck b3216 || distinguishes numericPairs b3216) = true := by
  rw [show mixedCheck b3216 = true from (numericMixedCheck_eq b3216).symm.trans (by decide +kernel : numericMixedCheck b3216 = true), Bool.true_or]

private theorem pass3216 : (mixedCheck b3216 || distinguishes numericPairs b3216 || distinguishes (singletonReturnSignature [32]) b3216) = true := by
  rw [baseline3216, Bool.true_or]

def b3217 : Bucket := ([3074, 344, 1091], [[5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3217 : b3217.2.all (fun w => decide (numericShortKey w = b3217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3217 : (mixedCheck b3217 || distinguishes numericPairs b3217) = true := by
  rw [show mixedCheck b3217 = true from (numericMixedCheck_eq b3217).symm.trans (by decide +kernel : numericMixedCheck b3217 = true), Bool.true_or]

private theorem pass3217 : (mixedCheck b3217 || distinguishes numericPairs b3217 || distinguishes (singletonReturnSignature [32]) b3217) = true := by
  rw [baseline3217, Bool.true_or]

def b3218 : Bucket := ([3074, 397, 1391], [[13, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3218 : b3218.2.all (fun w => decide (numericShortKey w = b3218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3218 : (mixedCheck b3218 || distinguishes numericPairs b3218) = true := by
  rw [show mixedCheck b3218 = true from (numericMixedCheck_eq b3218).symm.trans (by decide +kernel : numericMixedCheck b3218 = true), Bool.true_or]

private theorem pass3218 : (mixedCheck b3218 || distinguishes numericPairs b3218 || distinguishes (singletonReturnSignature [32]) b3218) = true := by
  rw [baseline3218, Bool.true_or]

def b3219 : Bucket := ([3075, 372, 1220], [[8, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3219 : b3219.2.all (fun w => decide (numericShortKey w = b3219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3219 : (mixedCheck b3219 || distinguishes numericPairs b3219) = true := by
  rw [show mixedCheck b3219 = true from (numericMixedCheck_eq b3219).symm.trans (by decide +kernel : numericMixedCheck b3219 = true), Bool.true_or]

private theorem pass3219 : (mixedCheck b3219 || distinguishes numericPairs b3219 || distinguishes (singletonReturnSignature [32]) b3219) = true := by
  rw [baseline3219, Bool.true_or]

def b3220 : Bucket := ([3076, 341, 1075], [[5, 5, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs3220 : b3220.2.all (fun w => decide (numericShortKey w = b3220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3220 : (mixedCheck b3220 || distinguishes numericPairs b3220) = true := by
  rw [show mixedCheck b3220 = true from (numericMixedCheck_eq b3220).symm.trans (by decide +kernel : numericMixedCheck b3220 = true), Bool.true_or]

private theorem pass3220 : (mixedCheck b3220 || distinguishes numericPairs b3220 || distinguishes (singletonReturnSignature [32]) b3220) = true := by
  rw [baseline3220, Bool.true_or]

def b3221 : Bucket := ([3076, 352, 1136], [[5, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3221 : b3221.2.all (fun w => decide (numericShortKey w = b3221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3221 : (mixedCheck b3221 || distinguishes numericPairs b3221) = true := by
  rw [show mixedCheck b3221 = true from (numericMixedCheck_eq b3221).symm.trans (by decide +kernel : numericMixedCheck b3221 = true), Bool.true_or]

private theorem pass3221 : (mixedCheck b3221 || distinguishes numericPairs b3221 || distinguishes (singletonReturnSignature [32]) b3221) = true := by
  rw [baseline3221, Bool.true_or]

def b3222 : Bucket := ([3076, 353, 1124], [[5, 5, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3222 : b3222.2.all (fun w => decide (numericShortKey w = b3222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3222 : (mixedCheck b3222 || distinguishes numericPairs b3222) = true := by
  rw [show mixedCheck b3222 = true from (numericMixedCheck_eq b3222).symm.trans (by decide +kernel : numericMixedCheck b3222 = true), Bool.true_or]

private theorem pass3222 : (mixedCheck b3222 || distinguishes numericPairs b3222 || distinguishes (singletonReturnSignature [32]) b3222) = true := by
  rw [baseline3222, Bool.true_or]

def b3223 : Bucket := ([3076, 362, 1166], [[8, 7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3223 : b3223.2.all (fun w => decide (numericShortKey w = b3223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3223 : (mixedCheck b3223 || distinguishes numericPairs b3223) = true := by
  rw [show mixedCheck b3223 = true from (numericMixedCheck_eq b3223).symm.trans (by decide +kernel : numericMixedCheck b3223 = true), Bool.true_or]

private theorem pass3223 : (mixedCheck b3223 || distinguishes numericPairs b3223 || distinguishes (singletonReturnSignature [32]) b3223) = true := by
  rw [baseline3223, Bool.true_or]

def b3224 : Bucket := ([3076, 378, 1330], [[10, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3224 : b3224.2.all (fun w => decide (numericShortKey w = b3224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3224 : (mixedCheck b3224 || distinguishes numericPairs b3224) = true := by
  rw [show mixedCheck b3224 = true from (numericMixedCheck_eq b3224).symm.trans (by decide +kernel : numericMixedCheck b3224 = true), Bool.true_or]

private theorem pass3224 : (mixedCheck b3224 || distinguishes numericPairs b3224 || distinguishes (singletonReturnSignature [32]) b3224) = true := by
  rw [baseline3224, Bool.true_or]

def b3225 : Bucket := ([3076, 385, 1330], [[9, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3225 : b3225.2.all (fun w => decide (numericShortKey w = b3225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3225 : (mixedCheck b3225 || distinguishes numericPairs b3225) = true := by
  rw [show mixedCheck b3225 = true from (numericMixedCheck_eq b3225).symm.trans (by decide +kernel : numericMixedCheck b3225 = true), Bool.true_or]

private theorem pass3225 : (mixedCheck b3225 || distinguishes numericPairs b3225 || distinguishes (singletonReturnSignature [32]) b3225) = true := by
  rw [baseline3225, Bool.true_or]

def b3226 : Bucket := ([3077, 337, 1065], [[6, 6, 6, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs3226 : b3226.2.all (fun w => decide (numericShortKey w = b3226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3226 : (mixedCheck b3226 || distinguishes numericPairs b3226) = true := by
  rw [show mixedCheck b3226 = true from (numericMixedCheck_eq b3226).symm.trans (by decide +kernel : numericMixedCheck b3226 = true), Bool.true_or]

private theorem pass3226 : (mixedCheck b3226 || distinguishes numericPairs b3226 || distinguishes (singletonReturnSignature [32]) b3226) = true := by
  rw [baseline3226, Bool.true_or]

def b3227 : Bucket := ([3077, 364, 1190], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3227 : b3227.2.all (fun w => decide (numericShortKey w = b3227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3227 : (mixedCheck b3227 || distinguishes numericPairs b3227) = true := by
  rw [show mixedCheck b3227 = true from (numericMixedCheck_eq b3227).symm.trans (by decide +kernel : numericMixedCheck b3227 = true), Bool.true_or]

private theorem pass3227 : (mixedCheck b3227 || distinguishes numericPairs b3227 || distinguishes (singletonReturnSignature [32]) b3227) = true := by
  rw [baseline3227, Bool.true_or]

def b3228 : Bucket := ([3077, 387, 1352], [[12, 9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3228 : b3228.2.all (fun w => decide (numericShortKey w = b3228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3228 : (mixedCheck b3228 || distinguishes numericPairs b3228) = true := by
  rw [show mixedCheck b3228 = true from (numericMixedCheck_eq b3228).symm.trans (by decide +kernel : numericMixedCheck b3228 = true), Bool.true_or]

private theorem pass3228 : (mixedCheck b3228 || distinguishes numericPairs b3228 || distinguishes (singletonReturnSignature [32]) b3228) = true := by
  rw [baseline3228, Bool.true_or]

def b3229 : Bucket := ([3078, 328, 999], [[6, 6, 5, 5, 5, 4, 2, 2, 2]])

private theorem hs3229 : b3229.2.all (fun w => decide (numericShortKey w = b3229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3229 : (mixedCheck b3229 || distinguishes numericPairs b3229) = true := by
  rw [show mixedCheck b3229 = true from (numericMixedCheck_eq b3229).symm.trans (by decide +kernel : numericMixedCheck b3229 = true), Bool.true_or]

private theorem pass3229 : (mixedCheck b3229 || distinguishes numericPairs b3229 || distinguishes (singletonReturnSignature [32]) b3229) = true := by
  rw [baseline3229, Bool.true_or]

def b3230 : Bucket := ([3080, 317, 971], [[8, 5, 5, 5, 5, 5, 3, 1], [8, 7, 7, 6, 6, 1, 1, 1]])

private theorem hs3230 : b3230.2.all (fun w => decide (numericShortKey w = b3230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3230 : (mixedCheck b3230 || distinguishes numericPairs b3230) = true := by
  rw [show mixedCheck b3230 = true from (numericMixedCheck_eq b3230).symm.trans (by decide +kernel : numericMixedCheck b3230 = true), Bool.true_or]

private theorem pass3230 : (mixedCheck b3230 || distinguishes numericPairs b3230 || distinguishes (singletonReturnSignature [32]) b3230) = true := by
  rw [baseline3230, Bool.true_or]

def b3231 : Bucket := ([3080, 328, 997], [[6, 6, 6, 4, 4, 4, 3, 3, 1]])

private theorem hs3231 : b3231.2.all (fun w => decide (numericShortKey w = b3231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3231 : (mixedCheck b3231 || distinguishes numericPairs b3231) = true := by
  rw [show mixedCheck b3231 = true from (numericMixedCheck_eq b3231).symm.trans (by decide +kernel : numericMixedCheck b3231 = true), Bool.true_or]

private theorem pass3231 : (mixedCheck b3231 || distinguishes numericPairs b3231 || distinguishes (singletonReturnSignature [32]) b3231) = true := by
  rw [baseline3231, Bool.true_or]

def b3232 : Bucket := ([3080, 337, 1076], [[7, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3232 : b3232.2.all (fun w => decide (numericShortKey w = b3232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3232 : (mixedCheck b3232 || distinguishes numericPairs b3232) = true := by
  rw [show mixedCheck b3232 = true from (numericMixedCheck_eq b3232).symm.trans (by decide +kernel : numericMixedCheck b3232 = true), Bool.true_or]

private theorem pass3232 : (mixedCheck b3232 || distinguishes numericPairs b3232 || distinguishes (singletonReturnSignature [32]) b3232) = true := by
  rw [baseline3232, Bool.true_or]

def b3233 : Bucket := ([3080, 380, 1234], [[9, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3233 : b3233.2.all (fun w => decide (numericShortKey w = b3233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3233 : (mixedCheck b3233 || distinguishes numericPairs b3233) = true := by
  rw [show mixedCheck b3233 = true from (numericMixedCheck_eq b3233).symm.trans (by decide +kernel : numericMixedCheck b3233 = true), Bool.true_or]

private theorem pass3233 : (mixedCheck b3233 || distinguishes numericPairs b3233 || distinguishes (singletonReturnSignature [32]) b3233) = true := by
  rw [baseline3233, Bool.true_or]

def b3234 : Bucket := ([3080, 380, 1252], [[9, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3234 : b3234.2.all (fun w => decide (numericShortKey w = b3234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3234 : (mixedCheck b3234 || distinguishes numericPairs b3234) = true := by
  rw [show mixedCheck b3234 = true from (numericMixedCheck_eq b3234).symm.trans (by decide +kernel : numericMixedCheck b3234 = true), Bool.true_or]

private theorem pass3234 : (mixedCheck b3234 || distinguishes numericPairs b3234 || distinguishes (singletonReturnSignature [32]) b3234) = true := by
  rw [baseline3234, Bool.true_or]

def b3235 : Bucket := ([3080, 396, 1374], [[13, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3235 : b3235.2.all (fun w => decide (numericShortKey w = b3235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3235 : (mixedCheck b3235 || distinguishes numericPairs b3235) = true := by
  rw [show mixedCheck b3235 = true from (numericMixedCheck_eq b3235).symm.trans (by decide +kernel : numericMixedCheck b3235 = true), Bool.true_or]

private theorem pass3235 : (mixedCheck b3235 || distinguishes numericPairs b3235 || distinguishes (singletonReturnSignature [32]) b3235) = true := by
  rw [baseline3235, Bool.true_or]

def b3236 : Bucket := ([3081, 323, 997], [[6, 6, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs3236 : b3236.2.all (fun w => decide (numericShortKey w = b3236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3236 : (mixedCheck b3236 || distinguishes numericPairs b3236) = true := by
  rw [show mixedCheck b3236 = true from (numericMixedCheck_eq b3236).symm.trans (by decide +kernel : numericMixedCheck b3236 = true), Bool.true_or]

private theorem pass3236 : (mixedCheck b3236 || distinguishes numericPairs b3236 || distinguishes (singletonReturnSignature [32]) b3236) = true := by
  rw [baseline3236, Bool.true_or]

def b3237 : Bucket := ([3081, 355, 1095], [[6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3237 : b3237.2.all (fun w => decide (numericShortKey w = b3237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3237 : (mixedCheck b3237 || distinguishes numericPairs b3237) = true := by
  rw [show mixedCheck b3237 = true from (numericMixedCheck_eq b3237).symm.trans (by decide +kernel : numericMixedCheck b3237 = true), Bool.true_or]

private theorem pass3237 : (mixedCheck b3237 || distinguishes numericPairs b3237 || distinguishes (singletonReturnSignature [32]) b3237) = true := by
  rw [baseline3237, Bool.true_or]

def b3238 : Bucket := ([3081, 358, 1138], [[5, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3238 : b3238.2.all (fun w => decide (numericShortKey w = b3238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3238 : (mixedCheck b3238 || distinguishes numericPairs b3238) = true := by
  rw [show mixedCheck b3238 = true from (numericMixedCheck_eq b3238).symm.trans (by decide +kernel : numericMixedCheck b3238 = true), Bool.true_or]

private theorem pass3238 : (mixedCheck b3238 || distinguishes numericPairs b3238 || distinguishes (singletonReturnSignature [32]) b3238) = true := by
  rw [baseline3238, Bool.true_or]

def b3239 : Bucket := ([3082, 356, 1146], [[7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3239 : b3239.2.all (fun w => decide (numericShortKey w = b3239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3239 : (mixedCheck b3239 || distinguishes numericPairs b3239) = true := by
  rw [show mixedCheck b3239 = true from (numericMixedCheck_eq b3239).symm.trans (by decide +kernel : numericMixedCheck b3239 = true), Bool.true_or]

private theorem pass3239 : (mixedCheck b3239 || distinguishes numericPairs b3239 || distinguishes (singletonReturnSignature [32]) b3239) = true := by
  rw [baseline3239, Bool.true_or]

def b3240 : Bucket := ([3082, 366, 1198], [[6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3240 : b3240.2.all (fun w => decide (numericShortKey w = b3240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3240 : (mixedCheck b3240 || distinguishes numericPairs b3240) = true := by
  rw [show mixedCheck b3240 = true from (numericMixedCheck_eq b3240).symm.trans (by decide +kernel : numericMixedCheck b3240 = true), Bool.true_or]

private theorem pass3240 : (mixedCheck b3240 || distinguishes numericPairs b3240 || distinguishes (singletonReturnSignature [32]) b3240) = true := by
  rw [baseline3240, Bool.true_or]

def b3241 : Bucket := ([3084, 316, 957], [[7, 7, 6, 6, 6, 3, 1, 1]])

private theorem hs3241 : b3241.2.all (fun w => decide (numericShortKey w = b3241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3241 : (mixedCheck b3241 || distinguishes numericPairs b3241) = true := by
  rw [show mixedCheck b3241 = true from (numericMixedCheck_eq b3241).symm.trans (by decide +kernel : numericMixedCheck b3241 = true), Bool.true_or]

private theorem pass3241 : (mixedCheck b3241 || distinguishes numericPairs b3241 || distinguishes (singletonReturnSignature [32]) b3241) = true := by
  rw [baseline3241, Bool.true_or]

def b3242 : Bucket := ([3084, 394, 1402], [[13, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3242 : b3242.2.all (fun w => decide (numericShortKey w = b3242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3242 : (mixedCheck b3242 || distinguishes numericPairs b3242) = true := by
  rw [show mixedCheck b3242 = true from (numericMixedCheck_eq b3242).symm.trans (by decide +kernel : numericMixedCheck b3242 = true), Bool.true_or]

private theorem pass3242 : (mixedCheck b3242 || distinguishes numericPairs b3242 || distinguishes (singletonReturnSignature [32]) b3242) = true := by
  rw [baseline3242, Bool.true_or]

def b3243 : Bucket := ([3085, 321, 977], [[7, 5, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs3243 : b3243.2.all (fun w => decide (numericShortKey w = b3243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3243 : (mixedCheck b3243 || distinguishes numericPairs b3243) = true := by
  rw [show mixedCheck b3243 = true from (numericMixedCheck_eq b3243).symm.trans (by decide +kernel : numericMixedCheck b3243 = true), Bool.true_or]

private theorem pass3243 : (mixedCheck b3243 || distinguishes numericPairs b3243 || distinguishes (singletonReturnSignature [32]) b3243) = true := by
  rw [baseline3243, Bool.true_or]

def b3244 : Bucket := ([3085, 328, 997], [[6, 6, 6, 6, 5, 3, 2, 2, 1]])

private theorem hs3244 : b3244.2.all (fun w => decide (numericShortKey w = b3244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3244 : (mixedCheck b3244 || distinguishes numericPairs b3244) = true := by
  rw [show mixedCheck b3244 = true from (numericMixedCheck_eq b3244).symm.trans (by decide +kernel : numericMixedCheck b3244 = true), Bool.true_or]

private theorem pass3244 : (mixedCheck b3244 || distinguishes numericPairs b3244 || distinguishes (singletonReturnSignature [32]) b3244) = true := by
  rw [baseline3244, Bool.true_or]

def b3245 : Bucket := ([3085, 383, 1241], [[9, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3245 : b3245.2.all (fun w => decide (numericShortKey w = b3245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3245 : (mixedCheck b3245 || distinguishes numericPairs b3245) = true := by
  rw [show mixedCheck b3245 = true from (numericMixedCheck_eq b3245).symm.trans (by decide +kernel : numericMixedCheck b3245 = true), Bool.true_or]

private theorem pass3245 : (mixedCheck b3245 || distinguishes numericPairs b3245 || distinguishes (singletonReturnSignature [32]) b3245) = true := by
  rw [baseline3245, Bool.true_or]

def b3246 : Bucket := ([3085, 387, 1337], [[9, 8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3246 : b3246.2.all (fun w => decide (numericShortKey w = b3246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3246 : (mixedCheck b3246 || distinguishes numericPairs b3246) = true := by
  rw [show mixedCheck b3246 = true from (numericMixedCheck_eq b3246).symm.trans (by decide +kernel : numericMixedCheck b3246 = true), Bool.true_or]

private theorem pass3246 : (mixedCheck b3246 || distinguishes numericPairs b3246 || distinguishes (singletonReturnSignature [32]) b3246) = true := by
  rw [baseline3246, Bool.true_or]

def b3247 : Bucket := ([3085, 391, 1358], [[12, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3247 : b3247.2.all (fun w => decide (numericShortKey w = b3247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3247 : (mixedCheck b3247 || distinguishes numericPairs b3247) = true := by
  rw [show mixedCheck b3247 = true from (numericMixedCheck_eq b3247).symm.trans (by decide +kernel : numericMixedCheck b3247 = true), Bool.true_or]

private theorem pass3247 : (mixedCheck b3247 || distinguishes numericPairs b3247 || distinguishes (singletonReturnSignature [32]) b3247) = true := by
  rw [baseline3247, Bool.true_or]

def b3248 : Bucket := ([3086, 346, 1102], [[5, 5, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs3248 : b3248.2.all (fun w => decide (numericShortKey w = b3248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3248 : (mixedCheck b3248 || distinguishes numericPairs b3248) = true := by
  rw [show mixedCheck b3248 = true from (numericMixedCheck_eq b3248).symm.trans (by decide +kernel : numericMixedCheck b3248 = true), Bool.true_or]

private theorem pass3248 : (mixedCheck b3248 || distinguishes numericPairs b3248 || distinguishes (singletonReturnSignature [32]) b3248) = true := by
  rw [baseline3248, Bool.true_or]

def b3249 : Bucket := ([3086, 367, 1175], [[9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3249 : b3249.2.all (fun w => decide (numericShortKey w = b3249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3249 : (mixedCheck b3249 || distinguishes numericPairs b3249) = true := by
  rw [show mixedCheck b3249 = true from (numericMixedCheck_eq b3249).symm.trans (by decide +kernel : numericMixedCheck b3249 = true), Bool.true_or]

private theorem pass3249 : (mixedCheck b3249 || distinguishes numericPairs b3249 || distinguishes (singletonReturnSignature [32]) b3249) = true := by
  rw [baseline3249, Bool.true_or]

def b3250 : Bucket := ([3086, 389, 1379], [[11, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3250 : b3250.2.all (fun w => decide (numericShortKey w = b3250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3250 : (mixedCheck b3250 || distinguishes numericPairs b3250) = true := by
  rw [show mixedCheck b3250 = true from (numericMixedCheck_eq b3250).symm.trans (by decide +kernel : numericMixedCheck b3250 = true), Bool.true_or]

private theorem pass3250 : (mixedCheck b3250 || distinguishes numericPairs b3250 || distinguishes (singletonReturnSignature [32]) b3250) = true := by
  rw [baseline3250, Bool.true_or]

def b3251 : Bucket := ([3087, 362, 1189], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3251 : b3251.2.all (fun w => decide (numericShortKey w = b3251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3251 : (mixedCheck b3251 || distinguishes numericPairs b3251) = true := by
  rw [show mixedCheck b3251 = true from (numericMixedCheck_eq b3251).symm.trans (by decide +kernel : numericMixedCheck b3251 = true), Bool.true_or]

private theorem pass3251 : (mixedCheck b3251 || distinguishes numericPairs b3251 || distinguishes (singletonReturnSignature [32]) b3251) = true := by
  rw [baseline3251, Bool.true_or]

def b3252 : Bucket := ([3090, 330, 1056], [[8, 4, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs3252 : b3252.2.all (fun w => decide (numericShortKey w = b3252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3252 : (mixedCheck b3252 || distinguishes numericPairs b3252) = true := by
  rw [show mixedCheck b3252 = true from (numericMixedCheck_eq b3252).symm.trans (by decide +kernel : numericMixedCheck b3252 = true), Bool.true_or]

private theorem pass3252 : (mixedCheck b3252 || distinguishes numericPairs b3252 || distinguishes (singletonReturnSignature [32]) b3252) = true := by
  rw [baseline3252, Bool.true_or]

def b3253 : Bucket := ([3090, 363, 1157], [[7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3253 : b3253.2.all (fun w => decide (numericShortKey w = b3253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3253 : (mixedCheck b3253 || distinguishes numericPairs b3253) = true := by
  rw [show mixedCheck b3253 = true from (numericMixedCheck_eq b3253).symm.trans (by decide +kernel : numericMixedCheck b3253 = true), Bool.true_or]

private theorem pass3253 : (mixedCheck b3253 || distinguishes numericPairs b3253 || distinguishes (singletonReturnSignature [32]) b3253) = true := by
  rw [baseline3253, Bool.true_or]

def b3254 : Bucket := ([3090, 375, 1205], [[8, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3254 : b3254.2.all (fun w => decide (numericShortKey w = b3254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3254 : (mixedCheck b3254 || distinguishes numericPairs b3254) = true := by
  rw [show mixedCheck b3254 = true from (numericMixedCheck_eq b3254).symm.trans (by decide +kernel : numericMixedCheck b3254 = true), Bool.true_or]

private theorem pass3254 : (mixedCheck b3254 || distinguishes numericPairs b3254 || distinguishes (singletonReturnSignature [32]) b3254) = true := by
  rw [baseline3254, Bool.true_or]

def b3255 : Bucket := ([3090, 392, 1400], [[12, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3255 : b3255.2.all (fun w => decide (numericShortKey w = b3255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3255 : (mixedCheck b3255 || distinguishes numericPairs b3255) = true := by
  rw [show mixedCheck b3255 = true from (numericMixedCheck_eq b3255).symm.trans (by decide +kernel : numericMixedCheck b3255 = true), Bool.true_or]

private theorem pass3255 : (mixedCheck b3255 || distinguishes numericPairs b3255 || distinguishes (singletonReturnSignature [32]) b3255) = true := by
  rw [baseline3255, Bool.true_or]

def b3256 : Bucket := ([3091, 325, 1000], [[6, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs3256 : b3256.2.all (fun w => decide (numericShortKey w = b3256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3256 : (mixedCheck b3256 || distinguishes numericPairs b3256) = true := by
  rw [show mixedCheck b3256 = true from (numericMixedCheck_eq b3256).symm.trans (by decide +kernel : numericMixedCheck b3256 = true), Bool.true_or]

private theorem pass3256 : (mixedCheck b3256 || distinguishes numericPairs b3256 || distinguishes (singletonReturnSignature [32]) b3256) = true := by
  rw [baseline3256, Bool.true_or]

def b3257 : Bucket := ([3091, 348, 1118], [[5, 5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3257 : b3257.2.all (fun w => decide (numericShortKey w = b3257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3257 : (mixedCheck b3257 || distinguishes numericPairs b3257) = true := by
  rw [show mixedCheck b3257 = true from (numericMixedCheck_eq b3257).symm.trans (by decide +kernel : numericMixedCheck b3257 = true), Bool.true_or]

private theorem pass3257 : (mixedCheck b3257 || distinguishes numericPairs b3257 || distinguishes (singletonReturnSignature [32]) b3257) = true := by
  rw [baseline3257, Bool.true_or]

def b3258 : Bucket := ([3093, 325, 981], [[6, 6, 5, 5, 5, 3, 3, 3, 1]])

private theorem hs3258 : b3258.2.all (fun w => decide (numericShortKey w = b3258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3258 : (mixedCheck b3258 || distinguishes numericPairs b3258) = true := by
  rw [show mixedCheck b3258 = true from (numericMixedCheck_eq b3258).symm.trans (by decide +kernel : numericMixedCheck b3258 = true), Bool.true_or]

private theorem pass3258 : (mixedCheck b3258 || distinguishes numericPairs b3258 || distinguishes (singletonReturnSignature [32]) b3258) = true := by
  rw [baseline3258, Bool.true_or]

def b3259 : Bucket := ([3093, 343, 1074], [[6, 6, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3259 : b3259.2.all (fun w => decide (numericShortKey w = b3259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3259 : (mixedCheck b3259 || distinguishes numericPairs b3259) = true := by
  rw [show mixedCheck b3259 = true from (numericMixedCheck_eq b3259).symm.trans (by decide +kernel : numericMixedCheck b3259 = true), Bool.true_or]

private theorem pass3259 : (mixedCheck b3259 || distinguishes numericPairs b3259 || distinguishes (singletonReturnSignature [32]) b3259) = true := by
  rw [baseline3259, Bool.true_or]

def b3260 : Bucket := ([3093, 348, 1113], [[5, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3260 : b3260.2.all (fun w => decide (numericShortKey w = b3260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3260 : (mixedCheck b3260 || distinguishes numericPairs b3260) = true := by
  rw [show mixedCheck b3260 = true from (numericMixedCheck_eq b3260).symm.trans (by decide +kernel : numericMixedCheck b3260 = true), Bool.true_or]

private theorem pass3260 : (mixedCheck b3260 || distinguishes numericPairs b3260 || distinguishes (singletonReturnSignature [32]) b3260) = true := by
  rw [baseline3260, Bool.true_or]

def b3261 : Bucket := ([3093, 364, 1153], [[8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3261 : b3261.2.all (fun w => decide (numericShortKey w = b3261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3261 : (mixedCheck b3261 || distinguishes numericPairs b3261) = true := by
  rw [show mixedCheck b3261 = true from (numericMixedCheck_eq b3261).symm.trans (by decide +kernel : numericMixedCheck b3261 = true), Bool.true_or]

private theorem pass3261 : (mixedCheck b3261 || distinguishes numericPairs b3261 || distinguishes (singletonReturnSignature [32]) b3261) = true := by
  rw [baseline3261, Bool.true_or]

def b3262 : Bucket := ([3093, 374, 1212], [[9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3262 : b3262.2.all (fun w => decide (numericShortKey w = b3262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3262 : (mixedCheck b3262 || distinguishes numericPairs b3262) = true := by
  rw [show mixedCheck b3262 = true from (numericMixedCheck_eq b3262).symm.trans (by decide +kernel : numericMixedCheck b3262 = true), Bool.true_or]

private theorem pass3262 : (mixedCheck b3262 || distinguishes numericPairs b3262 || distinguishes (singletonReturnSignature [32]) b3262) = true := by
  rw [baseline3262, Bool.true_or]

def b3263 : Bucket := ([3094, 319, 977], [[8, 5, 5, 5, 5, 4, 4, 1], [8, 7, 7, 7, 5, 1, 1, 1]])

private theorem hs3263 : b3263.2.all (fun w => decide (numericShortKey w = b3263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3263 : (mixedCheck b3263 || distinguishes numericPairs b3263) = true := by
  rw [show mixedCheck b3263 = true from (numericMixedCheck_eq b3263).symm.trans (by decide +kernel : numericMixedCheck b3263 = true), Bool.true_or]

private theorem pass3263 : (mixedCheck b3263 || distinguishes numericPairs b3263 || distinguishes (singletonReturnSignature [32]) b3263) = true := by
  rw [baseline3263, Bool.true_or]

def b3264 : Bucket := ([3094, 323, 986], [[6, 5, 5, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs3264 : b3264.2.all (fun w => decide (numericShortKey w = b3264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3264 : (mixedCheck b3264 || distinguishes numericPairs b3264) = true := by
  rw [show mixedCheck b3264 = true from (numericMixedCheck_eq b3264).symm.trans (by decide +kernel : numericMixedCheck b3264 = true), Bool.true_or]

private theorem pass3264 : (mixedCheck b3264 || distinguishes numericPairs b3264 || distinguishes (singletonReturnSignature [32]) b3264) = true := by
  rw [baseline3264, Bool.true_or]

def b3265 : Bucket := ([3095, 378, 1239], [[9, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3265 : b3265.2.all (fun w => decide (numericShortKey w = b3265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3265 : (mixedCheck b3265 || distinguishes numericPairs b3265) = true := by
  rw [show mixedCheck b3265 = true from (numericMixedCheck_eq b3265).symm.trans (by decide +kernel : numericMixedCheck b3265 = true), Bool.true_or]

private theorem pass3265 : (mixedCheck b3265 || distinguishes numericPairs b3265 || distinguishes (singletonReturnSignature [32]) b3265) = true := by
  rw [baseline3265, Bool.true_or]

def b3266 : Bucket := ([3095, 381, 1346], [[10, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3266 : b3266.2.all (fun w => decide (numericShortKey w = b3266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3266 : (mixedCheck b3266 || distinguishes numericPairs b3266) = true := by
  rw [show mixedCheck b3266 = true from (numericMixedCheck_eq b3266).symm.trans (by decide +kernel : numericMixedCheck b3266 = true), Bool.true_or]

private theorem pass3266 : (mixedCheck b3266 || distinguishes numericPairs b3266 || distinguishes (singletonReturnSignature [32]) b3266) = true := by
  rw [baseline3266, Bool.true_or]

def b3267 : Bucket := ([3095, 393, 1366], [[13, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3267 : b3267.2.all (fun w => decide (numericShortKey w = b3267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3267 : (mixedCheck b3267 || distinguishes numericPairs b3267) = true := by
  rw [show mixedCheck b3267 = true from (numericMixedCheck_eq b3267).symm.trans (by decide +kernel : numericMixedCheck b3267 = true), Bool.true_or]

private theorem pass3267 : (mixedCheck b3267 || distinguishes numericPairs b3267 || distinguishes (singletonReturnSignature [32]) b3267) = true := by
  rw [baseline3267, Bool.true_or]

def b3268 : Bucket := ([3096, 371, 1307], [[9, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3268 : b3268.2.all (fun w => decide (numericShortKey w = b3268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3268 : (mixedCheck b3268 || distinguishes numericPairs b3268) = true := by
  rw [show mixedCheck b3268 = true from (numericMixedCheck_eq b3268).symm.trans (by decide +kernel : numericMixedCheck b3268 = true), Bool.true_or]

private theorem pass3268 : (mixedCheck b3268 || distinguishes numericPairs b3268 || distinguishes (singletonReturnSignature [32]) b3268) = true := by
  rw [baseline3268, Bool.true_or]

def b3269 : Bucket := ([3096, 374, 1188], [[9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3269 : b3269.2.all (fun w => decide (numericShortKey w = b3269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3269 : (mixedCheck b3269 || distinguishes numericPairs b3269) = true := by
  rw [show mixedCheck b3269 = true from (numericMixedCheck_eq b3269).symm.trans (by decide +kernel : numericMixedCheck b3269 = true), Bool.true_or]

private theorem pass3269 : (mixedCheck b3269 || distinguishes numericPairs b3269 || distinguishes (singletonReturnSignature [32]) b3269) = true := by
  rw [baseline3269, Bool.true_or]

def b3270 : Bucket := ([3097, 398, 1372], [[14, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3270 : b3270.2.all (fun w => decide (numericShortKey w = b3270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3270 : (mixedCheck b3270 || distinguishes numericPairs b3270) = true := by
  rw [show mixedCheck b3270 = true from (numericMixedCheck_eq b3270).symm.trans (by decide +kernel : numericMixedCheck b3270 = true), Bool.true_or]

private theorem pass3270 : (mixedCheck b3270 || distinguishes numericPairs b3270 || distinguishes (singletonReturnSignature [32]) b3270) = true := by
  rw [baseline3270, Bool.true_or]

def b3271 : Bucket := ([3098, 360, 1143], [[7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3271 : b3271.2.all (fun w => decide (numericShortKey w = b3271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3271 : (mixedCheck b3271 || distinguishes numericPairs b3271) = true := by
  rw [show mixedCheck b3271 = true from (numericMixedCheck_eq b3271).symm.trans (by decide +kernel : numericMixedCheck b3271 = true), Bool.true_or]

private theorem pass3271 : (mixedCheck b3271 || distinguishes numericPairs b3271 || distinguishes (singletonReturnSignature [32]) b3271) = true := by
  rw [baseline3271, Bool.true_or]

def b3272 : Bucket := ([3098, 369, 1167], [[6, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3272 : b3272.2.all (fun w => decide (numericShortKey w = b3272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3272 : (mixedCheck b3272 || distinguishes numericPairs b3272) = true := by
  rw [show mixedCheck b3272 = true from (numericMixedCheck_eq b3272).symm.trans (by decide +kernel : numericMixedCheck b3272 = true), Bool.true_or]

private theorem pass3272 : (mixedCheck b3272 || distinguishes numericPairs b3272 || distinguishes (singletonReturnSignature [32]) b3272) = true := by
  rw [baseline3272, Bool.true_or]

def b3273 : Bucket := ([3099, 355, 1166], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3273 : b3273.2.all (fun w => decide (numericShortKey w = b3273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3273 : (mixedCheck b3273 || distinguishes numericPairs b3273) = true := by
  rw [show mixedCheck b3273 = true from (numericMixedCheck_eq b3273).symm.trans (by decide +kernel : numericMixedCheck b3273 = true), Bool.true_or]

private theorem pass3273 : (mixedCheck b3273 || distinguishes numericPairs b3273 || distinguishes (singletonReturnSignature [32]) b3273) = true := by
  rw [baseline3273, Bool.true_or]

def b3274 : Bucket := ([3100, 361, 1126], [[8, 8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3274 : b3274.2.all (fun w => decide (numericShortKey w = b3274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3274 : (mixedCheck b3274 || distinguishes numericPairs b3274) = true := by
  rw [show mixedCheck b3274 = true from (numericMixedCheck_eq b3274).symm.trans (by decide +kernel : numericMixedCheck b3274 = true), Bool.true_or]

private theorem pass3274 : (mixedCheck b3274 || distinguishes numericPairs b3274 || distinguishes (singletonReturnSignature [32]) b3274) = true := by
  rw [baseline3274, Bool.true_or]

def b3275 : Bucket := ([3100, 396, 1396], [[13, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3275 : b3275.2.all (fun w => decide (numericShortKey w = b3275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3275 : (mixedCheck b3275 || distinguishes numericPairs b3275) = true := by
  rw [show mixedCheck b3275 = true from (numericMixedCheck_eq b3275).symm.trans (by decide +kernel : numericMixedCheck b3275 = true), Bool.true_or]

private theorem pass3275 : (mixedCheck b3275 || distinguishes numericPairs b3275 || distinguishes (singletonReturnSignature [32]) b3275) = true := by
  rw [baseline3275, Bool.true_or]

def b3276 : Bucket := ([3100, 398, 1399], [[14, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3276 : b3276.2.all (fun w => decide (numericShortKey w = b3276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3276 : (mixedCheck b3276 || distinguishes numericPairs b3276) = true := by
  rw [show mixedCheck b3276 = true from (numericMixedCheck_eq b3276).symm.trans (by decide +kernel : numericMixedCheck b3276 = true), Bool.true_or]

private theorem pass3276 : (mixedCheck b3276 || distinguishes numericPairs b3276 || distinguishes (singletonReturnSignature [32]) b3276) = true := by
  rw [baseline3276, Bool.true_or]

def b3277 : Bucket := ([3102, 322, 972], [[7, 7, 7, 7, 4, 3, 1, 1]])

private theorem hs3277 : b3277.2.all (fun w => decide (numericShortKey w = b3277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3277 : (mixedCheck b3277 || distinguishes numericPairs b3277) = true := by
  rw [show mixedCheck b3277 = true from (numericMixedCheck_eq b3277).symm.trans (by decide +kernel : numericMixedCheck b3277 = true), Bool.true_or]

private theorem pass3277 : (mixedCheck b3277 || distinguishes numericPairs b3277 || distinguishes (singletonReturnSignature [32]) b3277) = true := by
  rw [baseline3277, Bool.true_or]

def b3278 : Bucket := ([3103, 334, 1068], [[6, 5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs3278 : b3278.2.all (fun w => decide (numericShortKey w = b3278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3278 : (mixedCheck b3278 || distinguishes numericPairs b3278) = true := by
  rw [show mixedCheck b3278 = true from (numericMixedCheck_eq b3278).symm.trans (by decide +kernel : numericMixedCheck b3278 = true), Bool.true_or]

private theorem pass3278 : (mixedCheck b3278 || distinguishes numericPairs b3278 || distinguishes (singletonReturnSignature [32]) b3278) = true := by
  rw [baseline3278, Bool.true_or]

def b3279 : Bucket := ([3103, 341, 1107], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3279 : b3279.2.all (fun w => decide (numericShortKey w = b3279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3279 : (mixedCheck b3279 || distinguishes numericPairs b3279) = true := by
  rw [show mixedCheck b3279 = true from (numericMixedCheck_eq b3279).symm.trans (by decide +kernel : numericMixedCheck b3279 = true), Bool.true_or]

private theorem pass3279 : (mixedCheck b3279 || distinguishes numericPairs b3279 || distinguishes (singletonReturnSignature [32]) b3279) = true := by
  rw [baseline3279, Bool.true_or]

def b3280 : Bucket := ([3103, 382, 1333], [[9, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3280 : b3280.2.all (fun w => decide (numericShortKey w = b3280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3280 : (mixedCheck b3280 || distinguishes numericPairs b3280) = true := by
  rw [show mixedCheck b3280 = true from (numericMixedCheck_eq b3280).symm.trans (by decide +kernel : numericMixedCheck b3280 = true), Bool.true_or]

private theorem pass3280 : (mixedCheck b3280 || distinguishes numericPairs b3280 || distinguishes (singletonReturnSignature [32]) b3280) = true := by
  rw [baseline3280, Bool.true_or]

def b3281 : Bucket := ([3105, 329, 1003], [[6, 6, 6, 6, 4, 4, 2, 2, 1]])

private theorem hs3281 : b3281.2.all (fun w => decide (numericShortKey w = b3281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3281 : (mixedCheck b3281 || distinguishes numericPairs b3281) = true := by
  rw [show mixedCheck b3281 = true from (numericMixedCheck_eq b3281).symm.trans (by decide +kernel : numericMixedCheck b3281 = true), Bool.true_or]

private theorem pass3281 : (mixedCheck b3281 || distinguishes numericPairs b3281 || distinguishes (singletonReturnSignature [32]) b3281) = true := by
  rw [baseline3281, Bool.true_or]

def b3282 : Bucket := ([3105, 334, 1044], [[6, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs3282 : b3282.2.all (fun w => decide (numericShortKey w = b3282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3282 : (mixedCheck b3282 || distinguishes numericPairs b3282) = true := by
  rw [show mixedCheck b3282 = true from (numericMixedCheck_eq b3282).symm.trans (by decide +kernel : numericMixedCheck b3282 = true), Bool.true_or]

private theorem pass3282 : (mixedCheck b3282 || distinguishes numericPairs b3282 || distinguishes (singletonReturnSignature [32]) b3282) = true := by
  rw [baseline3282, Bool.true_or]

def b3283 : Bucket := ([3105, 337, 1070], [[6, 4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs3283 : b3283.2.all (fun w => decide (numericShortKey w = b3283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3283 : (mixedCheck b3283 || distinguishes numericPairs b3283) = true := by
  rw [show mixedCheck b3283 = true from (numericMixedCheck_eq b3283).symm.trans (by decide +kernel : numericMixedCheck b3283 = true), Bool.true_or]

private theorem pass3283 : (mixedCheck b3283 || distinguishes numericPairs b3283 || distinguishes (singletonReturnSignature [32]) b3283) = true := by
  rw [baseline3283, Bool.true_or]

def b3284 : Bucket := ([3105, 346, 1111], [[6, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3284 : b3284.2.all (fun w => decide (numericShortKey w = b3284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3284 : (mixedCheck b3284 || distinguishes numericPairs b3284) = true := by
  rw [show mixedCheck b3284 = true from (numericMixedCheck_eq b3284).symm.trans (by decide +kernel : numericMixedCheck b3284 = true), Bool.true_or]

private theorem pass3284 : (mixedCheck b3284 || distinguishes numericPairs b3284 || distinguishes (singletonReturnSignature [32]) b3284) = true := by
  rw [baseline3284, Bool.true_or]

def b3285 : Bucket := ([3106, 381, 1327], [[9, 7, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3285 : b3285.2.all (fun w => decide (numericShortKey w = b3285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3285 : (mixedCheck b3285 || distinguishes numericPairs b3285) = true := by
  rw [show mixedCheck b3285 = true from (numericMixedCheck_eq b3285).symm.trans (by decide +kernel : numericMixedCheck b3285 = true), Bool.true_or]

private theorem pass3285 : (mixedCheck b3285 || distinguishes numericPairs b3285 || distinguishes (singletonReturnSignature [32]) b3285) = true := by
  rw [baseline3285, Bool.true_or]

def b3286 : Bucket := ([3106, 388, 1330], [[10, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3286 : b3286.2.all (fun w => decide (numericShortKey w = b3286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3286 : (mixedCheck b3286 || distinguishes numericPairs b3286) = true := by
  rw [show mixedCheck b3286 = true from (numericMixedCheck_eq b3286).symm.trans (by decide +kernel : numericMixedCheck b3286 = true), Bool.true_or]

private theorem pass3286 : (mixedCheck b3286 || distinguishes numericPairs b3286 || distinguishes (singletonReturnSignature [32]) b3286) = true := by
  rw [baseline3286, Bool.true_or]

def b3287 : Bucket := ([3107, 339, 1071], [[5, 5, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3287 : b3287.2.all (fun w => decide (numericShortKey w = b3287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3287 : (mixedCheck b3287 || distinguishes numericPairs b3287) = true := by
  rw [show mixedCheck b3287 = true from (numericMixedCheck_eq b3287).symm.trans (by decide +kernel : numericMixedCheck b3287 = true), Bool.true_or]

private theorem pass3287 : (mixedCheck b3287 || distinguishes numericPairs b3287 || distinguishes (singletonReturnSignature [32]) b3287) = true := by
  rw [baseline3287, Bool.true_or]

def b3288 : Bucket := ([3107, 340, 1049], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3288 : b3288.2.all (fun w => decide (numericShortKey w = b3288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3288 : (mixedCheck b3288 || distinguishes numericPairs b3288) = true := by
  rw [show mixedCheck b3288 = true from (numericMixedCheck_eq b3288).symm.trans (by decide +kernel : numericMixedCheck b3288 = true), Bool.true_or]

private theorem pass3288 : (mixedCheck b3288 || distinguishes numericPairs b3288 || distinguishes (singletonReturnSignature [32]) b3288) = true := by
  rw [baseline3288, Bool.true_or]

def b3289 : Bucket := ([3107, 373, 1316], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3289 : b3289.2.all (fun w => decide (numericShortKey w = b3289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3289 : (mixedCheck b3289 || distinguishes numericPairs b3289) = true := by
  rw [show mixedCheck b3289 = true from (numericMixedCheck_eq b3289).symm.trans (by decide +kernel : numericMixedCheck b3289 = true), Bool.true_or]

private theorem pass3289 : (mixedCheck b3289 || distinguishes numericPairs b3289 || distinguishes (singletonReturnSignature [32]) b3289) = true := by
  rw [baseline3289, Bool.true_or]

def b3290 : Bucket := ([3108, 320, 981], [[7, 5, 4, 4, 4, 4, 4, 3, 2]])

private theorem hs3290 : b3290.2.all (fun w => decide (numericShortKey w = b3290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3290 : (mixedCheck b3290 || distinguishes numericPairs b3290) = true := by
  rw [show mixedCheck b3290 = true from (numericMixedCheck_eq b3290).symm.trans (by decide +kernel : numericMixedCheck b3290 = true), Bool.true_or]

private theorem pass3290 : (mixedCheck b3290 || distinguishes numericPairs b3290 || distinguishes (singletonReturnSignature [32]) b3290) = true := by
  rw [baseline3290, Bool.true_or]

def b3291 : Bucket := ([3108, 349, 1115], [[5, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3291 : b3291.2.all (fun w => decide (numericShortKey w = b3291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3291 : (mixedCheck b3291 || distinguishes numericPairs b3291) = true := by
  rw [show mixedCheck b3291 = true from (numericMixedCheck_eq b3291).symm.trans (by decide +kernel : numericMixedCheck b3291 = true), Bool.true_or]

private theorem pass3291 : (mixedCheck b3291 || distinguishes numericPairs b3291 || distinguishes (singletonReturnSignature [32]) b3291) = true := by
  rw [baseline3291, Bool.true_or]

def b3292 : Bucket := ([3108, 360, 1160], [[7, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3292 : b3292.2.all (fun w => decide (numericShortKey w = b3292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3292 : (mixedCheck b3292 || distinguishes numericPairs b3292) = true := by
  rw [show mixedCheck b3292 = true from (numericMixedCheck_eq b3292).symm.trans (by decide +kernel : numericMixedCheck b3292 = true), Bool.true_or]

private theorem pass3292 : (mixedCheck b3292 || distinguishes numericPairs b3292 || distinguishes (singletonReturnSignature [32]) b3292) = true := by
  rw [baseline3292, Bool.true_or]

def b3293 : Bucket := ([3109, 338, 1078], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3293 : b3293.2.all (fun w => decide (numericShortKey w = b3293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3293 : (mixedCheck b3293 || distinguishes numericPairs b3293) = true := by
  rw [show mixedCheck b3293 = true from (numericMixedCheck_eq b3293).symm.trans (by decide +kernel : numericMixedCheck b3293 = true), Bool.true_or]

private theorem pass3293 : (mixedCheck b3293 || distinguishes numericPairs b3293 || distinguishes (singletonReturnSignature [32]) b3293) = true := by
  rw [baseline3293, Bool.true_or]

def b3294 : Bucket := ([3110, 376, 1328], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3294 : b3294.2.all (fun w => decide (numericShortKey w = b3294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3294 : (mixedCheck b3294 || distinguishes numericPairs b3294) = true := by
  rw [show mixedCheck b3294 = true from (numericMixedCheck_eq b3294).symm.trans (by decide +kernel : numericMixedCheck b3294 = true), Bool.true_or]

private theorem pass3294 : (mixedCheck b3294 || distinguishes numericPairs b3294 || distinguishes (singletonReturnSignature [32]) b3294) = true := by
  rw [baseline3294, Bool.true_or]

def b3295 : Bucket := ([3110, 386, 1354], [[12, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3295 : b3295.2.all (fun w => decide (numericShortKey w = b3295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3295 : (mixedCheck b3295 || distinguishes numericPairs b3295) = true := by
  rw [show mixedCheck b3295 = true from (numericMixedCheck_eq b3295).symm.trans (by decide +kernel : numericMixedCheck b3295 = true), Bool.true_or]

private theorem pass3295 : (mixedCheck b3295 || distinguishes numericPairs b3295 || distinguishes (singletonReturnSignature [32]) b3295) = true := by
  rw [baseline3295, Bool.true_or]

def b3296 : Bucket := ([3111, 349, 1115], [[5, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3296 : b3296.2.all (fun w => decide (numericShortKey w = b3296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3296 : (mixedCheck b3296 || distinguishes numericPairs b3296) = true := by
  rw [show mixedCheck b3296 = true from (numericMixedCheck_eq b3296).symm.trans (by decide +kernel : numericMixedCheck b3296 = true), Bool.true_or]

private theorem pass3296 : (mixedCheck b3296 || distinguishes numericPairs b3296 || distinguishes (singletonReturnSignature [32]) b3296) = true := by
  rw [baseline3296, Bool.true_or]

def b3297 : Bucket := ([3111, 352, 1130], [[5, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3297 : b3297.2.all (fun w => decide (numericShortKey w = b3297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3297 : (mixedCheck b3297 || distinguishes numericPairs b3297) = true := by
  rw [show mixedCheck b3297 = true from (numericMixedCheck_eq b3297).symm.trans (by decide +kernel : numericMixedCheck b3297 = true), Bool.true_or]

private theorem pass3297 : (mixedCheck b3297 || distinguishes numericPairs b3297 || distinguishes (singletonReturnSignature [32]) b3297) = true := by
  rw [baseline3297, Bool.true_or]

def b3298 : Bucket := ([3111, 355, 1139], [[5, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3298 : b3298.2.all (fun w => decide (numericShortKey w = b3298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3298 : (mixedCheck b3298 || distinguishes numericPairs b3298) = true := by
  rw [show mixedCheck b3298 = true from (numericMixedCheck_eq b3298).symm.trans (by decide +kernel : numericMixedCheck b3298 = true), Bool.true_or]

private theorem pass3298 : (mixedCheck b3298 || distinguishes numericPairs b3298 || distinguishes (singletonReturnSignature [32]) b3298) = true := by
  rw [baseline3298, Bool.true_or]

def b3299 : Bucket := ([3111, 360, 1179], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3299 : b3299.2.all (fun w => decide (numericShortKey w = b3299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3299 : (mixedCheck b3299 || distinguishes numericPairs b3299) = true := by
  rw [show mixedCheck b3299 = true from (numericMixedCheck_eq b3299).symm.trans (by decide +kernel : numericMixedCheck b3299 = true), Bool.true_or]

private theorem pass3299 : (mixedCheck b3299 || distinguishes numericPairs b3299 || distinguishes (singletonReturnSignature [32]) b3299) = true := by
  rw [baseline3299, Bool.true_or]

def b3300 : Bucket := ([3111, 390, 1333], [[10, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3300 : b3300.2.all (fun w => decide (numericShortKey w = b3300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3300 : (mixedCheck b3300 || distinguishes numericPairs b3300) = true := by
  rw [show mixedCheck b3300 = true from (numericMixedCheck_eq b3300).symm.trans (by decide +kernel : numericMixedCheck b3300 = true), Bool.true_or]

private theorem pass3300 : (mixedCheck b3300 || distinguishes numericPairs b3300 || distinguishes (singletonReturnSignature [32]) b3300) = true := by
  rw [baseline3300, Bool.true_or]

def b3301 : Bucket := ([3112, 360, 1192], [[6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3301 : b3301.2.all (fun w => decide (numericShortKey w = b3301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3301 : (mixedCheck b3301 || distinguishes numericPairs b3301) = true := by
  rw [show mixedCheck b3301 = true from (numericMixedCheck_eq b3301).symm.trans (by decide +kernel : numericMixedCheck b3301 = true), Bool.true_or]

private theorem pass3301 : (mixedCheck b3301 || distinguishes numericPairs b3301 || distinguishes (singletonReturnSignature [32]) b3301) = true := by
  rw [baseline3301, Bool.true_or]

def b3302 : Bucket := ([3113, 341, 1093], [[5, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3302 : b3302.2.all (fun w => decide (numericShortKey w = b3302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3302 : (mixedCheck b3302 || distinguishes numericPairs b3302) = true := by
  rw [show mixedCheck b3302 = true from (numericMixedCheck_eq b3302).symm.trans (by decide +kernel : numericMixedCheck b3302 = true), Bool.true_or]

private theorem pass3302 : (mixedCheck b3302 || distinguishes numericPairs b3302 || distinguishes (singletonReturnSignature [32]) b3302) = true := by
  rw [baseline3302, Bool.true_or]

def b3303 : Bucket := ([3114, 379, 1337], [[11, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3303 : b3303.2.all (fun w => decide (numericShortKey w = b3303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3303 : (mixedCheck b3303 || distinguishes numericPairs b3303) = true := by
  rw [show mixedCheck b3303 = true from (numericMixedCheck_eq b3303).symm.trans (by decide +kernel : numericMixedCheck b3303 = true), Bool.true_or]

private theorem pass3303 : (mixedCheck b3303 || distinguishes numericPairs b3303 || distinguishes (singletonReturnSignature [32]) b3303) = true := by
  rw [baseline3303, Bool.true_or]

def b3304 : Bucket := ([3115, 366, 1184], [[8, 8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3304 : b3304.2.all (fun w => decide (numericShortKey w = b3304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3304 : (mixedCheck b3304 || distinguishes numericPairs b3304) = true := by
  rw [show mixedCheck b3304 = true from (numericMixedCheck_eq b3304).symm.trans (by decide +kernel : numericMixedCheck b3304 = true), Bool.true_or]

private theorem pass3304 : (mixedCheck b3304 || distinguishes numericPairs b3304 || distinguishes (singletonReturnSignature [32]) b3304) = true := by
  rw [baseline3304, Bool.true_or]

def b3305 : Bucket := ([3115, 379, 1330], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3305 : b3305.2.all (fun w => decide (numericShortKey w = b3305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3305 : (mixedCheck b3305 || distinguishes numericPairs b3305) = true := by
  rw [show mixedCheck b3305 = true from (numericMixedCheck_eq b3305).symm.trans (by decide +kernel : numericMixedCheck b3305 = true), Bool.true_or]

private theorem pass3305 : (mixedCheck b3305 || distinguishes numericPairs b3305 || distinguishes (singletonReturnSignature [32]) b3305) = true := by
  rw [baseline3305, Bool.true_or]

def b3306 : Bucket := ([3116, 378, 1314], [[10, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3306 : b3306.2.all (fun w => decide (numericShortKey w = b3306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3306 : (mixedCheck b3306 || distinguishes numericPairs b3306) = true := by
  rw [show mixedCheck b3306 = true from (numericMixedCheck_eq b3306).symm.trans (by decide +kernel : numericMixedCheck b3306 = true), Bool.true_or]

private theorem pass3306 : (mixedCheck b3306 || distinguishes numericPairs b3306 || distinguishes (singletonReturnSignature [32]) b3306) = true := by
  rw [baseline3306, Bool.true_or]

def b3307 : Bucket := ([3116, 399, 1380], [[15, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3307 : b3307.2.all (fun w => decide (numericShortKey w = b3307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3307 : (mixedCheck b3307 || distinguishes numericPairs b3307) = true := by
  rw [show mixedCheck b3307 = true from (numericMixedCheck_eq b3307).symm.trans (by decide +kernel : numericMixedCheck b3307 = true), Bool.true_or]

private theorem pass3307 : (mixedCheck b3307 || distinguishes numericPairs b3307 || distinguishes (singletonReturnSignature [32]) b3307) = true := by
  rw [baseline3307, Bool.true_or]

def b3308 : Bucket := ([3118, 370, 1220], [[6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3308 : b3308.2.all (fun w => decide (numericShortKey w = b3308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3308 : (mixedCheck b3308 || distinguishes numericPairs b3308) = true := by
  rw [show mixedCheck b3308 = true from (numericMixedCheck_eq b3308).symm.trans (by decide +kernel : numericMixedCheck b3308 = true), Bool.true_or]

private theorem pass3308 : (mixedCheck b3308 || distinguishes numericPairs b3308 || distinguishes (singletonReturnSignature [32]) b3308) = true := by
  rw [baseline3308, Bool.true_or]

def b3309 : Bucket := ([3120, 362, 1176], [[8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3309 : b3309.2.all (fun w => decide (numericShortKey w = b3309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3309 : (mixedCheck b3309 || distinguishes numericPairs b3309) = true := by
  rw [show mixedCheck b3309 = true from (numericMixedCheck_eq b3309).symm.trans (by decide +kernel : numericMixedCheck b3309 = true), Bool.true_or]

private theorem pass3309 : (mixedCheck b3309 || distinguishes numericPairs b3309 || distinguishes (singletonReturnSignature [32]) b3309) = true := by
  rw [baseline3309, Bool.true_or]

def b3310 : Bucket := ([3120, 385, 1285], [[11, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3310 : b3310.2.all (fun w => decide (numericShortKey w = b3310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3310 : (mixedCheck b3310 || distinguishes numericPairs b3310) = true := by
  rw [show mixedCheck b3310 = true from (numericMixedCheck_eq b3310).symm.trans (by decide +kernel : numericMixedCheck b3310 = true), Bool.true_or]

private theorem pass3310 : (mixedCheck b3310 || distinguishes numericPairs b3310 || distinguishes (singletonReturnSignature [32]) b3310) = true := by
  rw [baseline3310, Bool.true_or]

def b3311 : Bucket := ([3121, 346, 1113], [[5, 5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3311 : b3311.2.all (fun w => decide (numericShortKey w = b3311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3311 : (mixedCheck b3311 || distinguishes numericPairs b3311) = true := by
  rw [show mixedCheck b3311 = true from (numericMixedCheck_eq b3311).symm.trans (by decide +kernel : numericMixedCheck b3311 = true), Bool.true_or]

private theorem pass3311 : (mixedCheck b3311 || distinguishes numericPairs b3311 || distinguishes (singletonReturnSignature [32]) b3311) = true := by
  rw [baseline3311, Bool.true_or]

def b3312 : Bucket := ([3121, 349, 1127], [[5, 5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3312 : b3312.2.all (fun w => decide (numericShortKey w = b3312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3312 : (mixedCheck b3312 || distinguishes numericPairs b3312) = true := by
  rw [show mixedCheck b3312 = true from (numericMixedCheck_eq b3312).symm.trans (by decide +kernel : numericMixedCheck b3312 = true), Bool.true_or]

private theorem pass3312 : (mixedCheck b3312 || distinguishes numericPairs b3312 || distinguishes (singletonReturnSignature [32]) b3312) = true := by
  rw [baseline3312, Bool.true_or]

def b3313 : Bucket := ([3121, 375, 1328], [[9, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3313 : b3313.2.all (fun w => decide (numericShortKey w = b3313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3313 : (mixedCheck b3313 || distinguishes numericPairs b3313) = true := by
  rw [show mixedCheck b3313 = true from (numericMixedCheck_eq b3313).symm.trans (by decide +kernel : numericMixedCheck b3313 = true), Bool.true_or]

private theorem pass3313 : (mixedCheck b3313 || distinguishes numericPairs b3313 || distinguishes (singletonReturnSignature [32]) b3313) = true := by
  rw [baseline3313, Bool.true_or]

def b3314 : Bucket := ([3121, 384, 1349], [[10, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3314 : b3314.2.all (fun w => decide (numericShortKey w = b3314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3314 : (mixedCheck b3314 || distinguishes numericPairs b3314) = true := by
  rw [show mixedCheck b3314 = true from (numericMixedCheck_eq b3314).symm.trans (by decide +kernel : numericMixedCheck b3314 = true), Bool.true_or]

private theorem pass3314 : (mixedCheck b3314 || distinguishes numericPairs b3314 || distinguishes (singletonReturnSignature [32]) b3314) = true := by
  rw [baseline3314, Bool.true_or]

def b3315 : Bucket := ([3121, 385, 1267], [[12, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3315 : b3315.2.all (fun w => decide (numericShortKey w = b3315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3315 : (mixedCheck b3315 || distinguishes numericPairs b3315) = true := by
  rw [show mixedCheck b3315 = true from (numericMixedCheck_eq b3315).symm.trans (by decide +kernel : numericMixedCheck b3315 = true), Bool.true_or]

private theorem pass3315 : (mixedCheck b3315 || distinguishes numericPairs b3315 || distinguishes (singletonReturnSignature [32]) b3315) = true := by
  rw [baseline3315, Bool.true_or]

def b3316 : Bucket := ([3122, 353, 1111], [[6, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3316 : b3316.2.all (fun w => decide (numericShortKey w = b3316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3316 : (mixedCheck b3316 || distinguishes numericPairs b3316) = true := by
  rw [show mixedCheck b3316 = true from (numericMixedCheck_eq b3316).symm.trans (by decide +kernel : numericMixedCheck b3316 = true), Bool.true_or]

private theorem pass3316 : (mixedCheck b3316 || distinguishes numericPairs b3316 || distinguishes (singletonReturnSignature [32]) b3316) = true := by
  rw [baseline3316, Bool.true_or]

def b3317 : Bucket := ([3122, 396, 1362], [[13, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3317 : b3317.2.all (fun w => decide (numericShortKey w = b3317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3317 : (mixedCheck b3317 || distinguishes numericPairs b3317) = true := by
  rw [show mixedCheck b3317 = true from (numericMixedCheck_eq b3317).symm.trans (by decide +kernel : numericMixedCheck b3317 = true), Bool.true_or]

private theorem pass3317 : (mixedCheck b3317 || distinguishes numericPairs b3317 || distinguishes (singletonReturnSignature [32]) b3317) = true := by
  rw [baseline3317, Bool.true_or]

def b3318 : Bucket := ([3123, 366, 1166], [[7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3318 : b3318.2.all (fun w => decide (numericShortKey w = b3318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3318 : (mixedCheck b3318 || distinguishes numericPairs b3318) = true := by
  rw [show mixedCheck b3318 = true from (numericMixedCheck_eq b3318).symm.trans (by decide +kernel : numericMixedCheck b3318 = true), Bool.true_or]

private theorem pass3318 : (mixedCheck b3318 || distinguishes numericPairs b3318 || distinguishes (singletonReturnSignature [32]) b3318) = true := by
  rw [baseline3318, Bool.true_or]

def b3319 : Bucket := ([3123, 386, 1327], [[10, 9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3319 : b3319.2.all (fun w => decide (numericShortKey w = b3319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3319 : (mixedCheck b3319 || distinguishes numericPairs b3319) = true := by
  rw [show mixedCheck b3319 = true from (numericMixedCheck_eq b3319).symm.trans (by decide +kernel : numericMixedCheck b3319 = true), Bool.true_or]

private theorem pass3319 : (mixedCheck b3319 || distinguishes numericPairs b3319 || distinguishes (singletonReturnSignature [32]) b3319) = true := by
  rw [baseline3319, Bool.true_or]

def b3320 : Bucket := ([3125, 336, 1066], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3320 : b3320.2.all (fun w => decide (numericShortKey w = b3320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3320 : (mixedCheck b3320 || distinguishes numericPairs b3320) = true := by
  rw [show mixedCheck b3320 = true from (numericMixedCheck_eq b3320).symm.trans (by decide +kernel : numericMixedCheck b3320 = true), Bool.true_or]

private theorem pass3320 : (mixedCheck b3320 || distinguishes numericPairs b3320 || distinguishes (singletonReturnSignature [32]) b3320) = true := by
  rw [baseline3320, Bool.true_or]

def b3321 : Bucket := ([3125, 343, 1113], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3321 : b3321.2.all (fun w => decide (numericShortKey w = b3321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3321 : (mixedCheck b3321 || distinguishes numericPairs b3321) = true := by
  rw [show mixedCheck b3321 = true from (numericMixedCheck_eq b3321).symm.trans (by decide +kernel : numericMixedCheck b3321 = true), Bool.true_or]

private theorem pass3321 : (mixedCheck b3321 || distinguishes numericPairs b3321 || distinguishes (singletonReturnSignature [32]) b3321) = true := by
  rw [baseline3321, Bool.true_or]

def b3322 : Bucket := ([3125, 355, 1139], [[6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3322 : b3322.2.all (fun w => decide (numericShortKey w = b3322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3322 : (mixedCheck b3322 || distinguishes numericPairs b3322) = true := by
  rw [show mixedCheck b3322 = true from (numericMixedCheck_eq b3322).symm.trans (by decide +kernel : numericMixedCheck b3322 = true), Bool.true_or]

private theorem pass3322 : (mixedCheck b3322 || distinguishes numericPairs b3322 || distinguishes (singletonReturnSignature [32]) b3322) = true := by
  rw [baseline3322, Bool.true_or]

def b3323 : Bucket := ([3125, 389, 1330], [[11, 10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3323 : b3323.2.all (fun w => decide (numericShortKey w = b3323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3323 : (mixedCheck b3323 || distinguishes numericPairs b3323) = true := by
  rw [show mixedCheck b3323 = true from (numericMixedCheck_eq b3323).symm.trans (by decide +kernel : numericMixedCheck b3323 = true), Bool.true_or]

private theorem pass3323 : (mixedCheck b3323 || distinguishes numericPairs b3323 || distinguishes (singletonReturnSignature [32]) b3323) = true := by
  rw [baseline3323, Bool.true_or]

def b3324 : Bucket := ([3127, 359, 1155], [[6, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3324 : b3324.2.all (fun w => decide (numericShortKey w = b3324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3324 : (mixedCheck b3324 || distinguishes numericPairs b3324) = true := by
  rw [show mixedCheck b3324 = true from (numericMixedCheck_eq b3324).symm.trans (by decide +kernel : numericMixedCheck b3324 = true), Bool.true_or]

private theorem pass3324 : (mixedCheck b3324 || distinguishes numericPairs b3324 || distinguishes (singletonReturnSignature [32]) b3324) = true := by
  rw [baseline3324, Bool.true_or]

def b3325 : Bucket := ([3127, 383, 1354], [[11, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3325 : b3325.2.all (fun w => decide (numericShortKey w = b3325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3325 : (mixedCheck b3325 || distinguishes numericPairs b3325) = true := by
  rw [show mixedCheck b3325 = true from (numericMixedCheck_eq b3325).symm.trans (by decide +kernel : numericMixedCheck b3325 = true), Bool.true_or]

private theorem pass3325 : (mixedCheck b3325 || distinguishes numericPairs b3325 || distinguishes (singletonReturnSignature [32]) b3325) = true := by
  rw [baseline3325, Bool.true_or]

def b3326 : Bucket := ([3129, 370, 1180], [[8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3326 : b3326.2.all (fun w => decide (numericShortKey w = b3326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3326 : (mixedCheck b3326 || distinguishes numericPairs b3326) = true := by
  rw [show mixedCheck b3326 = true from (numericMixedCheck_eq b3326).symm.trans (by decide +kernel : numericMixedCheck b3326 = true), Bool.true_or]

private theorem pass3326 : (mixedCheck b3326 || distinguishes numericPairs b3326 || distinguishes (singletonReturnSignature [32]) b3326) = true := by
  rw [baseline3326, Bool.true_or]

def b3327 : Bucket := ([3130, 325, 994], [[6, 5, 4, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs3327 : b3327.2.all (fun w => decide (numericShortKey w = b3327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3327 : (mixedCheck b3327 || distinguishes numericPairs b3327) = true := by
  rw [show mixedCheck b3327 = true from (numericMixedCheck_eq b3327).symm.trans (by decide +kernel : numericMixedCheck b3327 = true), Bool.true_or]

private theorem pass3327 : (mixedCheck b3327 || distinguishes numericPairs b3327 || distinguishes (singletonReturnSignature [32]) b3327) = true := by
  rw [baseline3327, Bool.true_or]

def chunk25 : List Bucket := [b3200, b3201, b3202, b3203, b3204, b3205, b3206, b3207, b3208, b3209, b3210, b3211, b3212, b3213, b3214, b3215, b3216, b3217, b3218, b3219, b3220, b3221, b3222, b3223, b3224, b3225, b3226, b3227, b3228, b3229, b3230, b3231, b3232, b3233, b3234, b3235, b3236, b3237, b3238, b3239, b3240, b3241, b3242, b3243, b3244, b3245, b3246, b3247, b3248, b3249, b3250, b3251, b3252, b3253, b3254, b3255, b3256, b3257, b3258, b3259, b3260, b3261, b3262, b3263, b3264, b3265, b3266, b3267, b3268, b3269, b3270, b3271, b3272, b3273, b3274, b3275, b3276, b3277, b3278, b3279, b3280, b3281, b3282, b3283, b3284, b3285, b3286, b3287, b3288, b3289, b3290, b3291, b3292, b3293, b3294, b3295, b3296, b3297, b3298, b3299, b3300, b3301, b3302, b3303, b3304, b3305, b3306, b3307, b3308, b3309, b3310, b3311, b3312, b3313, b3314, b3315, b3316, b3317, b3318, b3319, b3320, b3321, b3322, b3323, b3324, b3325, b3326, b3327]

theorem chunk25_checks : chunk25.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk25, List.all_cons, List.all_nil, Bool.true_and, pass3200, pass3201, pass3202, pass3203, pass3204, pass3205, pass3206, pass3207, pass3208, pass3209, pass3210, pass3211, pass3212, pass3213, pass3214, pass3215, pass3216, pass3217, pass3218, pass3219, pass3220, pass3221, pass3222, pass3223, pass3224, pass3225, pass3226, pass3227, pass3228, pass3229, pass3230, pass3231, pass3232, pass3233, pass3234, pass3235, pass3236, pass3237, pass3238, pass3239, pass3240, pass3241, pass3242, pass3243, pass3244, pass3245, pass3246, pass3247, pass3248, pass3249, pass3250, pass3251, pass3252, pass3253, pass3254, pass3255, pass3256, pass3257, pass3258, pass3259, pass3260, pass3261, pass3262, pass3263, pass3264, pass3265, pass3266, pass3267, pass3268, pass3269, pass3270, pass3271, pass3272, pass3273, pass3274, pass3275, pass3276, pass3277, pass3278, pass3279, pass3280, pass3281, pass3282, pass3283, pass3284, pass3285, pass3286, pass3287, pass3288, pass3289, pass3290, pass3291, pass3292, pass3293, pass3294, pass3295, pass3296, pass3297, pass3298, pass3299, pass3300, pass3301, pass3302, pass3303, pass3304, pass3305, pass3306, pass3307, pass3308, pass3309, pass3310, pass3311, pass3312, pass3313, pass3314, pass3315, pass3316, pass3317, pass3318, pass3319, pass3320, pass3321, pass3322, pass3323, pass3324, pass3325, pass3326, pass3327]

theorem chunk25_keys : chunk25.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk25, List.all_cons, List.all_nil, Bool.true_and, hs3200, hs3201, hs3202, hs3203, hs3204, hs3205, hs3206, hs3207, hs3208, hs3209, hs3210, hs3211, hs3212, hs3213, hs3214, hs3215, hs3216, hs3217, hs3218, hs3219, hs3220, hs3221, hs3222, hs3223, hs3224, hs3225, hs3226, hs3227, hs3228, hs3229, hs3230, hs3231, hs3232, hs3233, hs3234, hs3235, hs3236, hs3237, hs3238, hs3239, hs3240, hs3241, hs3242, hs3243, hs3244, hs3245, hs3246, hs3247, hs3248, hs3249, hs3250, hs3251, hs3252, hs3253, hs3254, hs3255, hs3256, hs3257, hs3258, hs3259, hs3260, hs3261, hs3262, hs3263, hs3264, hs3265, hs3266, hs3267, hs3268, hs3269, hs3270, hs3271, hs3272, hs3273, hs3274, hs3275, hs3276, hs3277, hs3278, hs3279, hs3280, hs3281, hs3282, hs3283, hs3284, hs3285, hs3286, hs3287, hs3288, hs3289, hs3290, hs3291, hs3292, hs3293, hs3294, hs3295, hs3296, hs3297, hs3298, hs3299, hs3300, hs3301, hs3302, hs3303, hs3304, hs3305, hs3306, hs3307, hs3308, hs3309, hs3310, hs3311, hs3312, hs3313, hs3314, hs3315, hs3316, hs3317, hs3318, hs3319, hs3320, hs3321, hs3322, hs3323, hs3324, hs3325, hs3326, hs3327]

end AllDiagrams.NumericCompact37
