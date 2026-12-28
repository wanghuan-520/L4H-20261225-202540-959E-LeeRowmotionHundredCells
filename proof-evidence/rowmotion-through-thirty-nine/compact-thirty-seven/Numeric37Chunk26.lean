import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3328 : Bucket := ([3130, 329, 1038], [[6, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs3328 : b3328.2.all (fun w => decide (numericShortKey w = b3328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3328 : (mixedCheck b3328 || distinguishes numericPairs b3328) = true := by
  rw [show mixedCheck b3328 = true from (numericMixedCheck_eq b3328).symm.trans (by decide +kernel : numericMixedCheck b3328 = true), Bool.true_or]

private theorem pass3328 : (mixedCheck b3328 || distinguishes numericPairs b3328 || distinguishes (singletonReturnSignature [32]) b3328) = true := by
  rw [baseline3328, Bool.true_or]

def b3329 : Bucket := ([3130, 330, 995], [[7, 7, 7, 7, 3, 2, 2, 2]])

private theorem hs3329 : b3329.2.all (fun w => decide (numericShortKey w = b3329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3329 : (mixedCheck b3329 || distinguishes numericPairs b3329) = true := by
  rw [show mixedCheck b3329 = true from (numericMixedCheck_eq b3329).symm.trans (by decide +kernel : numericMixedCheck b3329 = true), Bool.true_or]

private theorem pass3329 : (mixedCheck b3329 || distinguishes numericPairs b3329 || distinguishes (singletonReturnSignature [32]) b3329) = true := by
  rw [baseline3329, Bool.true_or]

def b3330 : Bucket := ([3131, 381, 1344], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3330 : b3330.2.all (fun w => decide (numericShortKey w = b3330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3330 : (mixedCheck b3330 || distinguishes numericPairs b3330) = true := by
  rw [show mixedCheck b3330 = true from (numericMixedCheck_eq b3330).symm.trans (by decide +kernel : numericMixedCheck b3330 = true), Bool.true_or]

private theorem pass3330 : (mixedCheck b3330 || distinguishes numericPairs b3330 || distinguishes (singletonReturnSignature [32]) b3330) = true := by
  rw [baseline3330, Bool.true_or]

def b3331 : Bucket := ([3132, 342, 1081], [[5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3331 : b3331.2.all (fun w => decide (numericShortKey w = b3331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3331 : (mixedCheck b3331 || distinguishes numericPairs b3331) = true := by
  rw [show mixedCheck b3331 = true from (numericMixedCheck_eq b3331).symm.trans (by decide +kernel : numericMixedCheck b3331 = true), Bool.true_or]

private theorem pass3331 : (mixedCheck b3331 || distinguishes numericPairs b3331 || distinguishes (singletonReturnSignature [32]) b3331) = true := by
  rw [baseline3331, Bool.true_or]

def b3332 : Bucket := ([3132, 358, 1204], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3332 : b3332.2.all (fun w => decide (numericShortKey w = b3332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3332 : (mixedCheck b3332 || distinguishes numericPairs b3332) = true := by
  rw [show mixedCheck b3332 = true from (numericMixedCheck_eq b3332).symm.trans (by decide +kernel : numericMixedCheck b3332 = true), Bool.true_or]

private theorem pass3332 : (mixedCheck b3332 || distinguishes numericPairs b3332 || distinguishes (singletonReturnSignature [32]) b3332) = true := by
  rw [baseline3332, Bool.true_or]

def b3333 : Bucket := ([3132, 364, 1166], [[8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3333 : b3333.2.all (fun w => decide (numericShortKey w = b3333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3333 : (mixedCheck b3333 || distinguishes numericPairs b3333) = true := by
  rw [show mixedCheck b3333 = true from (numericMixedCheck_eq b3333).symm.trans (by decide +kernel : numericMixedCheck b3333 = true), Bool.true_or]

private theorem pass3333 : (mixedCheck b3333 || distinguishes numericPairs b3333 || distinguishes (singletonReturnSignature [32]) b3333) = true := by
  rw [baseline3333, Bool.true_or]

def b3334 : Bucket := ([3132, 388, 1378], [[11, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3334 : b3334.2.all (fun w => decide (numericShortKey w = b3334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3334 : (mixedCheck b3334 || distinguishes numericPairs b3334) = true := by
  rw [show mixedCheck b3334 = true from (numericMixedCheck_eq b3334).symm.trans (by decide +kernel : numericMixedCheck b3334 = true), Bool.true_or]

private theorem pass3334 : (mixedCheck b3334 || distinguishes numericPairs b3334 || distinguishes (singletonReturnSignature [32]) b3334) = true := by
  rw [baseline3334, Bool.true_or]

def b3335 : Bucket := ([3135, 361, 1119], [[6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3335 : b3335.2.all (fun w => decide (numericShortKey w = b3335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3335 : (mixedCheck b3335 || distinguishes numericPairs b3335) = true := by
  rw [show mixedCheck b3335 = true from (numericMixedCheck_eq b3335).symm.trans (by decide +kernel : numericMixedCheck b3335 = true), Bool.true_or]

private theorem pass3335 : (mixedCheck b3335 || distinguishes numericPairs b3335 || distinguishes (singletonReturnSignature [32]) b3335) = true := by
  rw [baseline3335, Bool.true_or]

def b3336 : Bucket := ([3136, 361, 1172], [[5, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3336 : b3336.2.all (fun w => decide (numericShortKey w = b3336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3336 : (mixedCheck b3336 || distinguishes numericPairs b3336) = true := by
  rw [show mixedCheck b3336 = true from (numericMixedCheck_eq b3336).symm.trans (by decide +kernel : numericMixedCheck b3336 = true), Bool.true_or]

private theorem pass3336 : (mixedCheck b3336 || distinguishes numericPairs b3336 || distinguishes (singletonReturnSignature [32]) b3336) = true := by
  rw [baseline3336, Bool.true_or]

def b3337 : Bucket := ([3137, 360, 1162], [[5, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3337 : b3337.2.all (fun w => decide (numericShortKey w = b3337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3337 : (mixedCheck b3337 || distinguishes numericPairs b3337) = true := by
  rw [show mixedCheck b3337 = true from (numericMixedCheck_eq b3337).symm.trans (by decide +kernel : numericMixedCheck b3337 = true), Bool.true_or]

private theorem pass3337 : (mixedCheck b3337 || distinguishes numericPairs b3337 || distinguishes (singletonReturnSignature [32]) b3337) = true := by
  rw [baseline3337, Bool.true_or]

def b3338 : Bucket := ([3137, 364, 1121], [[6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3338 : b3338.2.all (fun w => decide (numericShortKey w = b3338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3338 : (mixedCheck b3338 || distinguishes numericPairs b3338) = true := by
  rw [show mixedCheck b3338 = true from (numericMixedCheck_eq b3338).symm.trans (by decide +kernel : numericMixedCheck b3338 = true), Bool.true_or]

private theorem pass3338 : (mixedCheck b3338 || distinguishes numericPairs b3338 || distinguishes (singletonReturnSignature [32]) b3338) = true := by
  rw [baseline3338, Bool.true_or]

def b3339 : Bucket := ([3138, 330, 1023], [[6, 6, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs3339 : b3339.2.all (fun w => decide (numericShortKey w = b3339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3339 : (mixedCheck b3339 || distinguishes numericPairs b3339) = true := by
  rw [show mixedCheck b3339 = true from (numericMixedCheck_eq b3339).symm.trans (by decide +kernel : numericMixedCheck b3339 = true), Bool.true_or]

private theorem pass3339 : (mixedCheck b3339 || distinguishes numericPairs b3339 || distinguishes (singletonReturnSignature [32]) b3339) = true := by
  rw [baseline3339, Bool.true_or]

def b3340 : Bucket := ([3138, 342, 1104], [[6, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3340 : b3340.2.all (fun w => decide (numericShortKey w = b3340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3340 : (mixedCheck b3340 || distinguishes numericPairs b3340) = true := by
  rw [show mixedCheck b3340 = true from (numericMixedCheck_eq b3340).symm.trans (by decide +kernel : numericMixedCheck b3340 = true), Bool.true_or]

private theorem pass3340 : (mixedCheck b3340 || distinguishes numericPairs b3340 || distinguishes (singletonReturnSignature [32]) b3340) = true := by
  rw [baseline3340, Bool.true_or]

def b3341 : Bucket := ([3138, 345, 1103], [[5, 5, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3341 : b3341.2.all (fun w => decide (numericShortKey w = b3341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3341 : (mixedCheck b3341 || distinguishes numericPairs b3341) = true := by
  rw [show mixedCheck b3341 = true from (numericMixedCheck_eq b3341).symm.trans (by decide +kernel : numericMixedCheck b3341 = true), Bool.true_or]

private theorem pass3341 : (mixedCheck b3341 || distinguishes numericPairs b3341 || distinguishes (singletonReturnSignature [32]) b3341) = true := by
  rw [baseline3341, Bool.true_or]

def b3342 : Bucket := ([3140, 335, 1023], [[6, 6, 6, 6, 4, 3, 2, 2, 2]])

private theorem hs3342 : b3342.2.all (fun w => decide (numericShortKey w = b3342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3342 : (mixedCheck b3342 || distinguishes numericPairs b3342) = true := by
  rw [show mixedCheck b3342 = true from (numericMixedCheck_eq b3342).symm.trans (by decide +kernel : numericMixedCheck b3342 = true), Bool.true_or]

private theorem pass3342 : (mixedCheck b3342 || distinguishes numericPairs b3342 || distinguishes (singletonReturnSignature [32]) b3342) = true := by
  rw [baseline3342, Bool.true_or]

def b3343 : Bucket := ([3140, 339, 1056], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3343 : b3343.2.all (fun w => decide (numericShortKey w = b3343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3343 : (mixedCheck b3343 || distinguishes numericPairs b3343) = true := by
  rw [show mixedCheck b3343 = true from (numericMixedCheck_eq b3343).symm.trans (by decide +kernel : numericMixedCheck b3343 = true), Bool.true_or]

private theorem pass3343 : (mixedCheck b3343 || distinguishes numericPairs b3343 || distinguishes (singletonReturnSignature [32]) b3343) = true := by
  rw [baseline3343, Bool.true_or]

def b3344 : Bucket := ([3140, 339, 1079], [[5, 5, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs3344 : b3344.2.all (fun w => decide (numericShortKey w = b3344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3344 : (mixedCheck b3344 || distinguishes numericPairs b3344) = true := by
  rw [show mixedCheck b3344 = true from (numericMixedCheck_eq b3344).symm.trans (by decide +kernel : numericMixedCheck b3344 = true), Bool.true_or]

private theorem pass3344 : (mixedCheck b3344 || distinguishes numericPairs b3344 || distinguishes (singletonReturnSignature [32]) b3344) = true := by
  rw [baseline3344, Bool.true_or]

def b3345 : Bucket := ([3141, 341, 1103], [[6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3345 : b3345.2.all (fun w => decide (numericShortKey w = b3345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3345 : (mixedCheck b3345 || distinguishes numericPairs b3345) = true := by
  rw [show mixedCheck b3345 = true from (numericMixedCheck_eq b3345).symm.trans (by decide +kernel : numericMixedCheck b3345 = true), Bool.true_or]

private theorem pass3345 : (mixedCheck b3345 || distinguishes numericPairs b3345 || distinguishes (singletonReturnSignature [32]) b3345) = true := by
  rw [baseline3345, Bool.true_or]

def b3346 : Bucket := ([3141, 376, 1243], [[10, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3346 : b3346.2.all (fun w => decide (numericShortKey w = b3346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3346 : (mixedCheck b3346 || distinguishes numericPairs b3346) = true := by
  rw [show mixedCheck b3346 = true from (numericMixedCheck_eq b3346).symm.trans (by decide +kernel : numericMixedCheck b3346 = true), Bool.true_or]

private theorem pass3346 : (mixedCheck b3346 || distinguishes numericPairs b3346 || distinguishes (singletonReturnSignature [32]) b3346) = true := by
  rw [baseline3346, Bool.true_or]

def b3347 : Bucket := ([3144, 328, 1009], [[6, 6, 5, 4, 4, 4, 3, 3, 2]])

private theorem hs3347 : b3347.2.all (fun w => decide (numericShortKey w = b3347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3347 : (mixedCheck b3347 || distinguishes numericPairs b3347) = true := by
  rw [show mixedCheck b3347 = true from (numericMixedCheck_eq b3347).symm.trans (by decide +kernel : numericMixedCheck b3347 = true), Bool.true_or]

private theorem pass3347 : (mixedCheck b3347 || distinguishes numericPairs b3347 || distinguishes (singletonReturnSignature [32]) b3347) = true := by
  rw [baseline3347, Bool.true_or]

def b3348 : Bucket := ([3144, 332, 1049], [[6, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs3348 : b3348.2.all (fun w => decide (numericShortKey w = b3348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3348 : (mixedCheck b3348 || distinguishes numericPairs b3348) = true := by
  rw [show mixedCheck b3348 = true from (numericMixedCheck_eq b3348).symm.trans (by decide +kernel : numericMixedCheck b3348 = true), Bool.true_or]

private theorem pass3348 : (mixedCheck b3348 || distinguishes numericPairs b3348 || distinguishes (singletonReturnSignature [32]) b3348) = true := by
  rw [baseline3348, Bool.true_or]

def b3349 : Bucket := ([3144, 336, 1030], [[7, 7, 7, 7, 2, 2, 2, 2, 1]])

private theorem hs3349 : b3349.2.all (fun w => decide (numericShortKey w = b3349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3349 : (mixedCheck b3349 || distinguishes numericPairs b3349) = true := by
  rw [show mixedCheck b3349 = true from (numericMixedCheck_eq b3349).symm.trans (by decide +kernel : numericMixedCheck b3349 = true), Bool.true_or]

private theorem pass3349 : (mixedCheck b3349 || distinguishes numericPairs b3349 || distinguishes (singletonReturnSignature [32]) b3349) = true := by
  rw [baseline3349, Bool.true_or]

def b3350 : Bucket := ([3144, 381, 1321], [[11, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3350 : b3350.2.all (fun w => decide (numericShortKey w = b3350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3350 : (mixedCheck b3350 || distinguishes numericPairs b3350) = true := by
  rw [show mixedCheck b3350 = true from (numericMixedCheck_eq b3350).symm.trans (by decide +kernel : numericMixedCheck b3350 = true), Bool.true_or]

private theorem pass3350 : (mixedCheck b3350 || distinguishes numericPairs b3350 || distinguishes (singletonReturnSignature [32]) b3350) = true := by
  rw [baseline3350, Bool.true_or]

def b3351 : Bucket := ([3145, 322, 984], [[6, 6, 5, 5, 4, 4, 4, 2, 1]])

private theorem hs3351 : b3351.2.all (fun w => decide (numericShortKey w = b3351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3351 : (mixedCheck b3351 || distinguishes numericPairs b3351) = true := by
  rw [show mixedCheck b3351 = true from (numericMixedCheck_eq b3351).symm.trans (by decide +kernel : numericMixedCheck b3351 = true), Bool.true_or]

private theorem pass3351 : (mixedCheck b3351 || distinguishes numericPairs b3351 || distinguishes (singletonReturnSignature [32]) b3351) = true := by
  rw [baseline3351, Bool.true_or]

def b3352 : Bucket := ([3145, 334, 1027], [[6, 6, 6, 4, 4, 3, 3, 3, 2]])

private theorem hs3352 : b3352.2.all (fun w => decide (numericShortKey w = b3352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3352 : (mixedCheck b3352 || distinguishes numericPairs b3352) = true := by
  rw [show mixedCheck b3352 = true from (numericMixedCheck_eq b3352).symm.trans (by decide +kernel : numericMixedCheck b3352 = true), Bool.true_or]

private theorem pass3352 : (mixedCheck b3352 || distinguishes numericPairs b3352 || distinguishes (singletonReturnSignature [32]) b3352) = true := by
  rw [baseline3352, Bool.true_or]

def b3353 : Bucket := ([3145, 356, 1146], [[6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3353 : b3353.2.all (fun w => decide (numericShortKey w = b3353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3353 : (mixedCheck b3353 || distinguishes numericPairs b3353) = true := by
  rw [show mixedCheck b3353 = true from (numericMixedCheck_eq b3353).symm.trans (by decide +kernel : numericMixedCheck b3353 = true), Bool.true_or]

private theorem pass3353 : (mixedCheck b3353 || distinguishes numericPairs b3353 || distinguishes (singletonReturnSignature [32]) b3353) = true := by
  rw [baseline3353, Bool.true_or]

def b3354 : Bucket := ([3145, 380, 1218], [[8, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3354 : b3354.2.all (fun w => decide (numericShortKey w = b3354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3354 : (mixedCheck b3354 || distinguishes numericPairs b3354) = true := by
  rw [show mixedCheck b3354 = true from (numericMixedCheck_eq b3354).symm.trans (by decide +kernel : numericMixedCheck b3354 = true), Bool.true_or]

private theorem pass3354 : (mixedCheck b3354 || distinguishes numericPairs b3354 || distinguishes (singletonReturnSignature [32]) b3354) = true := by
  rw [baseline3354, Bool.true_or]

def b3355 : Bucket := ([3146, 324, 1004], [[8, 5, 5, 4, 4, 4, 4, 3], [8, 8, 8, 7, 3, 1, 1, 1]])

private theorem hs3355 : b3355.2.all (fun w => decide (numericShortKey w = b3355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3355 : (mixedCheck b3355 || distinguishes numericPairs b3355) = true := by
  rw [show mixedCheck b3355 = true from (numericMixedCheck_eq b3355).symm.trans (by decide +kernel : numericMixedCheck b3355 = true), Bool.true_or]

private theorem pass3355 : (mixedCheck b3355 || distinguishes numericPairs b3355 || distinguishes (singletonReturnSignature [32]) b3355) = true := by
  rw [baseline3355, Bool.true_or]

def b3356 : Bucket := ([3146, 352, 1151], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3356 : b3356.2.all (fun w => decide (numericShortKey w = b3356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3356 : (mixedCheck b3356 || distinguishes numericPairs b3356) = true := by
  rw [show mixedCheck b3356 = true from (numericMixedCheck_eq b3356).symm.trans (by decide +kernel : numericMixedCheck b3356 = true), Bool.true_or]

private theorem pass3356 : (mixedCheck b3356 || distinguishes numericPairs b3356 || distinguishes (singletonReturnSignature [32]) b3356) = true := by
  rw [baseline3356, Bool.true_or]

def b3357 : Bucket := ([3146, 358, 1154], [[5, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3357 : b3357.2.all (fun w => decide (numericShortKey w = b3357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3357 : (mixedCheck b3357 || distinguishes numericPairs b3357) = true := by
  rw [show mixedCheck b3357 = true from (numericMixedCheck_eq b3357).symm.trans (by decide +kernel : numericMixedCheck b3357 = true), Bool.true_or]

private theorem pass3357 : (mixedCheck b3357 || distinguishes numericPairs b3357 || distinguishes (singletonReturnSignature [32]) b3357) = true := by
  rw [baseline3357, Bool.true_or]

def b3358 : Bucket := ([3147, 359, 1186], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3358 : b3358.2.all (fun w => decide (numericShortKey w = b3358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3358 : (mixedCheck b3358 || distinguishes numericPairs b3358) = true := by
  rw [show mixedCheck b3358 = true from (numericMixedCheck_eq b3358).symm.trans (by decide +kernel : numericMixedCheck b3358 = true), Bool.true_or]

private theorem pass3358 : (mixedCheck b3358 || distinguishes numericPairs b3358 || distinguishes (singletonReturnSignature [32]) b3358) = true := by
  rw [baseline3358, Bool.true_or]

def b3359 : Bucket := ([3147, 360, 1119], [[6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3359 : b3359.2.all (fun w => decide (numericShortKey w = b3359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3359 : (mixedCheck b3359 || distinguishes numericPairs b3359) = true := by
  rw [show mixedCheck b3359 = true from (numericMixedCheck_eq b3359).symm.trans (by decide +kernel : numericMixedCheck b3359 = true), Bool.true_or]

private theorem pass3359 : (mixedCheck b3359 || distinguishes numericPairs b3359 || distinguishes (singletonReturnSignature [32]) b3359) = true := by
  rw [baseline3359, Bool.true_or]

def b3360 : Bucket := ([3148, 363, 1219], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3360 : b3360.2.all (fun w => decide (numericShortKey w = b3360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3360 : (mixedCheck b3360 || distinguishes numericPairs b3360) = true := by
  rw [show mixedCheck b3360 = true from (numericMixedCheck_eq b3360).symm.trans (by decide +kernel : numericMixedCheck b3360 = true), Bool.true_or]

private theorem pass3360 : (mixedCheck b3360 || distinguishes numericPairs b3360 || distinguishes (singletonReturnSignature [32]) b3360) = true := by
  rw [baseline3360, Bool.true_or]

def b3361 : Bucket := ([3149, 385, 1358], [[12, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3361 : b3361.2.all (fun w => decide (numericShortKey w = b3361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3361 : (mixedCheck b3361 || distinguishes numericPairs b3361) = true := by
  rw [show mixedCheck b3361 = true from (numericMixedCheck_eq b3361).symm.trans (by decide +kernel : numericMixedCheck b3361 = true), Bool.true_or]

private theorem pass3361 : (mixedCheck b3361 || distinguishes numericPairs b3361 || distinguishes (singletonReturnSignature [32]) b3361) = true := by
  rw [baseline3361, Bool.true_or]

def b3362 : Bucket := ([3150, 316, 968], [[7, 5, 5, 5, 5, 5, 3, 1, 1]])

private theorem hs3362 : b3362.2.all (fun w => decide (numericShortKey w = b3362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3362 : (mixedCheck b3362 || distinguishes numericPairs b3362) = true := by
  rw [show mixedCheck b3362 = true from (numericMixedCheck_eq b3362).symm.trans (by decide +kernel : numericMixedCheck b3362 = true), Bool.true_or]

private theorem pass3362 : (mixedCheck b3362 || distinguishes numericPairs b3362 || distinguishes (singletonReturnSignature [32]) b3362) = true := by
  rw [baseline3362, Bool.true_or]

def b3363 : Bucket := ([3150, 322, 1001], [[8, 5, 5, 5, 5, 5, 2, 2], [8, 8, 6, 6, 6, 1, 1, 1]])

private theorem hs3363 : b3363.2.all (fun w => decide (numericShortKey w = b3363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3363 : (mixedCheck b3363 || distinguishes numericPairs b3363) = true := by
  rw [show mixedCheck b3363 = true from (numericMixedCheck_eq b3363).symm.trans (by decide +kernel : numericMixedCheck b3363 = true), Bool.true_or]

private theorem pass3363 : (mixedCheck b3363 || distinguishes numericPairs b3363 || distinguishes (singletonReturnSignature [32]) b3363) = true := by
  rw [baseline3363, Bool.true_or]

def b3364 : Bucket := ([3150, 346, 1103], [[5, 5, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3364 : b3364.2.all (fun w => decide (numericShortKey w = b3364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3364 : (mixedCheck b3364 || distinguishes numericPairs b3364) = true := by
  rw [show mixedCheck b3364 = true from (numericMixedCheck_eq b3364).symm.trans (by decide +kernel : numericMixedCheck b3364 = true), Bool.true_or]

private theorem pass3364 : (mixedCheck b3364 || distinguishes numericPairs b3364 || distinguishes (singletonReturnSignature [32]) b3364) = true := by
  rw [baseline3364, Bool.true_or]

def b3365 : Bucket := ([3150, 376, 1336], [[10, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3365 : b3365.2.all (fun w => decide (numericShortKey w = b3365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3365 : (mixedCheck b3365 || distinguishes numericPairs b3365) = true := by
  rw [show mixedCheck b3365 = true from (numericMixedCheck_eq b3365).symm.trans (by decide +kernel : numericMixedCheck b3365 = true), Bool.true_or]

private theorem pass3365 : (mixedCheck b3365 || distinguishes numericPairs b3365 || distinguishes (singletonReturnSignature [32]) b3365) = true := by
  rw [baseline3365, Bool.true_or]

def b3366 : Bucket := ([3151, 320, 969], [[7, 6, 5, 4, 4, 4, 4, 3]])

private theorem hs3366 : b3366.2.all (fun w => decide (numericShortKey w = b3366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3366 : (mixedCheck b3366 || distinguishes numericPairs b3366) = true := by
  rw [show mixedCheck b3366 = true from (numericMixedCheck_eq b3366).symm.trans (by decide +kernel : numericMixedCheck b3366 = true), Bool.true_or]

private theorem pass3366 : (mixedCheck b3366 || distinguishes numericPairs b3366 || distinguishes (singletonReturnSignature [32]) b3366) = true := by
  rw [baseline3366, Bool.true_or]

def b3367 : Bucket := ([3152, 398, 1418], [[14, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [14, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3367 : b3367.2.all (fun w => decide (numericShortKey w = b3367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3367 : (mixedCheck b3367 || distinguishes numericPairs b3367) = true := by
  rw [show mixedCheck b3367 = true from (numericMixedCheck_eq b3367).symm.trans (by decide +kernel : numericMixedCheck b3367 = true), Bool.true_or]

private theorem pass3367 : (mixedCheck b3367 || distinguishes numericPairs b3367 || distinguishes (singletonReturnSignature [32]) b3367) = true := by
  rw [baseline3367, Bool.true_or]

def b3368 : Bucket := ([3153, 357, 1141], [[6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3368 : b3368.2.all (fun w => decide (numericShortKey w = b3368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3368 : (mixedCheck b3368 || distinguishes numericPairs b3368) = true := by
  rw [show mixedCheck b3368 = true from (numericMixedCheck_eq b3368).symm.trans (by decide +kernel : numericMixedCheck b3368 = true), Bool.true_or]

private theorem pass3368 : (mixedCheck b3368 || distinguishes numericPairs b3368 || distinguishes (singletonReturnSignature [32]) b3368) = true := by
  rw [baseline3368, Bool.true_or]

def b3369 : Bucket := ([3153, 380, 1217], [[9, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3369 : b3369.2.all (fun w => decide (numericShortKey w = b3369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3369 : (mixedCheck b3369 || distinguishes numericPairs b3369) = true := by
  rw [show mixedCheck b3369 = true from (numericMixedCheck_eq b3369).symm.trans (by decide +kernel : numericMixedCheck b3369 = true), Bool.true_or]

private theorem pass3369 : (mixedCheck b3369 || distinguishes numericPairs b3369 || distinguishes (singletonReturnSignature [32]) b3369) = true := by
  rw [baseline3369, Bool.true_or]

def b3370 : Bucket := ([3154, 313, 942], [[7, 6, 5, 5, 5, 5, 3, 1]])

private theorem hs3370 : b3370.2.all (fun w => decide (numericShortKey w = b3370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3370 : (mixedCheck b3370 || distinguishes numericPairs b3370) = true := by
  rw [show mixedCheck b3370 = true from (numericMixedCheck_eq b3370).symm.trans (by decide +kernel : numericMixedCheck b3370 = true), Bool.true_or]

private theorem pass3370 : (mixedCheck b3370 || distinguishes numericPairs b3370 || distinguishes (singletonReturnSignature [32]) b3370) = true := by
  rw [baseline3370, Bool.true_or]

def b3371 : Bucket := ([3154, 355, 1188], [[8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3371 : b3371.2.all (fun w => decide (numericShortKey w = b3371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3371 : (mixedCheck b3371 || distinguishes numericPairs b3371) = true := by
  rw [show mixedCheck b3371 = true from (numericMixedCheck_eq b3371).symm.trans (by decide +kernel : numericMixedCheck b3371 = true), Bool.true_or]

private theorem pass3371 : (mixedCheck b3371 || distinguishes numericPairs b3371 || distinguishes (singletonReturnSignature [32]) b3371) = true := by
  rw [baseline3371, Bool.true_or]

def b3372 : Bucket := ([3154, 382, 1348], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3372 : b3372.2.all (fun w => decide (numericShortKey w = b3372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3372 : (mixedCheck b3372 || distinguishes numericPairs b3372) = true := by
  rw [show mixedCheck b3372 = true from (numericMixedCheck_eq b3372).symm.trans (by decide +kernel : numericMixedCheck b3372 = true), Bool.true_or]

private theorem pass3372 : (mixedCheck b3372 || distinguishes numericPairs b3372 || distinguishes (singletonReturnSignature [32]) b3372) = true := by
  rw [baseline3372, Bool.true_or]

def b3373 : Bucket := ([3155, 353, 1143], [[5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3373 : b3373.2.all (fun w => decide (numericShortKey w = b3373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3373 : (mixedCheck b3373 || distinguishes numericPairs b3373) = true := by
  rw [show mixedCheck b3373 = true from (numericMixedCheck_eq b3373).symm.trans (by decide +kernel : numericMixedCheck b3373 = true), Bool.true_or]

private theorem pass3373 : (mixedCheck b3373 || distinguishes numericPairs b3373 || distinguishes (singletonReturnSignature [32]) b3373) = true := by
  rw [baseline3373, Bool.true_or]

def b3374 : Bucket := ([3155, 360, 1164], [[6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3374 : b3374.2.all (fun w => decide (numericShortKey w = b3374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3374 : (mixedCheck b3374 || distinguishes numericPairs b3374) = true := by
  rw [show mixedCheck b3374 = true from (numericMixedCheck_eq b3374).symm.trans (by decide +kernel : numericMixedCheck b3374 = true), Bool.true_or]

private theorem pass3374 : (mixedCheck b3374 || distinguishes numericPairs b3374 || distinguishes (singletonReturnSignature [32]) b3374) = true := by
  rw [baseline3374, Bool.true_or]

def b3375 : Bucket := ([3155, 382, 1252], [[8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3375 : b3375.2.all (fun w => decide (numericShortKey w = b3375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3375 : (mixedCheck b3375 || distinguishes numericPairs b3375) = true := by
  rw [show mixedCheck b3375 = true from (numericMixedCheck_eq b3375).symm.trans (by decide +kernel : numericMixedCheck b3375 = true), Bool.true_or]

private theorem pass3375 : (mixedCheck b3375 || distinguishes numericPairs b3375 || distinguishes (singletonReturnSignature [32]) b3375) = true := by
  rw [baseline3375, Bool.true_or]

def b3376 : Bucket := ([3155, 384, 1329], [[10, 8, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3376 : b3376.2.all (fun w => decide (numericShortKey w = b3376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3376 : (mixedCheck b3376 || distinguishes numericPairs b3376) = true := by
  rw [show mixedCheck b3376 = true from (numericMixedCheck_eq b3376).symm.trans (by decide +kernel : numericMixedCheck b3376 = true), Bool.true_or]

private theorem pass3376 : (mixedCheck b3376 || distinguishes numericPairs b3376 || distinguishes (singletonReturnSignature [32]) b3376) = true := by
  rw [baseline3376, Bool.true_or]

def b3377 : Bucket := ([3156, 349, 1115], [[5, 5, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3377 : b3377.2.all (fun w => decide (numericShortKey w = b3377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3377 : (mixedCheck b3377 || distinguishes numericPairs b3377) = true := by
  rw [show mixedCheck b3377 = true from (numericMixedCheck_eq b3377).symm.trans (by decide +kernel : numericMixedCheck b3377 = true), Bool.true_or]

private theorem pass3377 : (mixedCheck b3377 || distinguishes numericPairs b3377 || distinguishes (singletonReturnSignature [32]) b3377) = true := by
  rw [baseline3377, Bool.true_or]

def b3378 : Bucket := ([3157, 383, 1371], [[10, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3378 : b3378.2.all (fun w => decide (numericShortKey w = b3378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3378 : (mixedCheck b3378 || distinguishes numericPairs b3378) = true := by
  rw [show mixedCheck b3378 = true from (numericMixedCheck_eq b3378).symm.trans (by decide +kernel : numericMixedCheck b3378 = true), Bool.true_or]

private theorem pass3378 : (mixedCheck b3378 || distinguishes numericPairs b3378 || distinguishes (singletonReturnSignature [32]) b3378) = true := by
  rw [baseline3378, Bool.true_or]

def b3379 : Bucket := ([3157, 386, 1329], [[11, 10, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3379 : b3379.2.all (fun w => decide (numericShortKey w = b3379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3379 : (mixedCheck b3379 || distinguishes numericPairs b3379) = true := by
  rw [show mixedCheck b3379 = true from (numericMixedCheck_eq b3379).symm.trans (by decide +kernel : numericMixedCheck b3379 = true), Bool.true_or]

private theorem pass3379 : (mixedCheck b3379 || distinguishes numericPairs b3379 || distinguishes (singletonReturnSignature [32]) b3379) = true := by
  rw [baseline3379, Bool.true_or]

def b3380 : Bucket := ([3157, 386, 1353], [[9, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3380 : b3380.2.all (fun w => decide (numericShortKey w = b3380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3380 : (mixedCheck b3380 || distinguishes numericPairs b3380) = true := by
  rw [show mixedCheck b3380 = true from (numericMixedCheck_eq b3380).symm.trans (by decide +kernel : numericMixedCheck b3380 = true), Bool.true_or]

private theorem pass3380 : (mixedCheck b3380 || distinguishes numericPairs b3380 || distinguishes (singletonReturnSignature [32]) b3380) = true := by
  rw [baseline3380, Bool.true_or]

def b3381 : Bucket := ([3157, 389, 1365], [[11, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3381 : b3381.2.all (fun w => decide (numericShortKey w = b3381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3381 : (mixedCheck b3381 || distinguishes numericPairs b3381) = true := by
  rw [show mixedCheck b3381 = true from (numericMixedCheck_eq b3381).symm.trans (by decide +kernel : numericMixedCheck b3381 = true), Bool.true_or]

private theorem pass3381 : (mixedCheck b3381 || distinguishes numericPairs b3381 || distinguishes (singletonReturnSignature [32]) b3381) = true := by
  rw [baseline3381, Bool.true_or]

def b3382 : Bucket := ([3158, 328, 1011], [[6, 6, 6, 5, 5, 4, 2, 2, 1]])

private theorem hs3382 : b3382.2.all (fun w => decide (numericShortKey w = b3382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3382 : (mixedCheck b3382 || distinguishes numericPairs b3382) = true := by
  rw [show mixedCheck b3382 = true from (numericMixedCheck_eq b3382).symm.trans (by decide +kernel : numericMixedCheck b3382 = true), Bool.true_or]

private theorem pass3382 : (mixedCheck b3382 || distinguishes numericPairs b3382 || distinguishes (singletonReturnSignature [32]) b3382) = true := by
  rw [baseline3382, Bool.true_or]

def b3383 : Bucket := ([3158, 371, 1178], [[9, 8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3383 : b3383.2.all (fun w => decide (numericShortKey w = b3383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3383 : (mixedCheck b3383 || distinguishes numericPairs b3383) = true := by
  rw [show mixedCheck b3383 = true from (numericMixedCheck_eq b3383).symm.trans (by decide +kernel : numericMixedCheck b3383 = true), Bool.true_or]

private theorem pass3383 : (mixedCheck b3383 || distinguishes numericPairs b3383 || distinguishes (singletonReturnSignature [32]) b3383) = true := by
  rw [baseline3383, Bool.true_or]

def b3384 : Bucket := ([3158, 394, 1412], [[12, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3384 : b3384.2.all (fun w => decide (numericShortKey w = b3384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3384 : (mixedCheck b3384 || distinguishes numericPairs b3384) = true := by
  rw [show mixedCheck b3384 = true from (numericMixedCheck_eq b3384).symm.trans (by decide +kernel : numericMixedCheck b3384 = true), Bool.true_or]

private theorem pass3384 : (mixedCheck b3384 || distinguishes numericPairs b3384 || distinguishes (singletonReturnSignature [32]) b3384) = true := by
  rw [baseline3384, Bool.true_or]

def b3385 : Bucket := ([3159, 358, 1154], [[5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3385 : b3385.2.all (fun w => decide (numericShortKey w = b3385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3385 : (mixedCheck b3385 || distinguishes numericPairs b3385) = true := by
  rw [show mixedCheck b3385 = true from (numericMixedCheck_eq b3385).symm.trans (by decide +kernel : numericMixedCheck b3385 = true), Bool.true_or]

private theorem pass3385 : (mixedCheck b3385 || distinguishes numericPairs b3385 || distinguishes (singletonReturnSignature [32]) b3385) = true := by
  rw [baseline3385, Bool.true_or]

def b3386 : Bucket := ([3161, 321, 989], [[7, 5, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs3386 : b3386.2.all (fun w => decide (numericShortKey w = b3386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3386 : (mixedCheck b3386 || distinguishes numericPairs b3386) = true := by
  rw [show mixedCheck b3386 = true from (numericMixedCheck_eq b3386).symm.trans (by decide +kernel : numericMixedCheck b3386 = true), Bool.true_or]

private theorem pass3386 : (mixedCheck b3386 || distinguishes numericPairs b3386 || distinguishes (singletonReturnSignature [32]) b3386) = true := by
  rw [baseline3386, Bool.true_or]

def b3387 : Bucket := ([3162, 325, 993], [[7, 7, 7, 5, 5, 4, 1, 1]])

private theorem hs3387 : b3387.2.all (fun w => decide (numericShortKey w = b3387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3387 : (mixedCheck b3387 || distinguishes numericPairs b3387) = true := by
  rw [show mixedCheck b3387 = true from (numericMixedCheck_eq b3387).symm.trans (by decide +kernel : numericMixedCheck b3387 = true), Bool.true_or]

private theorem pass3387 : (mixedCheck b3387 || distinguishes numericPairs b3387 || distinguishes (singletonReturnSignature [32]) b3387) = true := by
  rw [baseline3387, Bool.true_or]

def b3388 : Bucket := ([3162, 327, 993], [[6, 5, 5, 5, 3, 3, 3, 3, 3, 1]])

private theorem hs3388 : b3388.2.all (fun w => decide (numericShortKey w = b3388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3388 : (mixedCheck b3388 || distinguishes numericPairs b3388) = true := by
  rw [show mixedCheck b3388 = true from (numericMixedCheck_eq b3388).symm.trans (by decide +kernel : numericMixedCheck b3388 = true), Bool.true_or]

private theorem pass3388 : (mixedCheck b3388 || distinguishes numericPairs b3388 || distinguishes (singletonReturnSignature [32]) b3388) = true := by
  rw [baseline3388, Bool.true_or]

def b3389 : Bucket := ([3162, 396, 1378], [[13, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3389 : b3389.2.all (fun w => decide (numericShortKey w = b3389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3389 : (mixedCheck b3389 || distinguishes numericPairs b3389) = true := by
  rw [show mixedCheck b3389 = true from (numericMixedCheck_eq b3389).symm.trans (by decide +kernel : numericMixedCheck b3389 = true), Bool.true_or]

private theorem pass3389 : (mixedCheck b3389 || distinguishes numericPairs b3389 || distinguishes (singletonReturnSignature [32]) b3389) = true := by
  rw [baseline3389, Bool.true_or]

def b3390 : Bucket := ([3163, 395, 1365], [[12, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3390 : b3390.2.all (fun w => decide (numericShortKey w = b3390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3390 : (mixedCheck b3390 || distinguishes numericPairs b3390) = true := by
  rw [show mixedCheck b3390 = true from (numericMixedCheck_eq b3390).symm.trans (by decide +kernel : numericMixedCheck b3390 = true), Bool.true_or]

private theorem pass3390 : (mixedCheck b3390 || distinguishes numericPairs b3390 || distinguishes (singletonReturnSignature [32]) b3390) = true := by
  rw [baseline3390, Bool.true_or]

def b3391 : Bucket := ([3164, 322, 996], [[6, 6, 5, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs3391 : b3391.2.all (fun w => decide (numericShortKey w = b3391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3391 : (mixedCheck b3391 || distinguishes numericPairs b3391) = true := by
  rw [show mixedCheck b3391 = true from (numericMixedCheck_eq b3391).symm.trans (by decide +kernel : numericMixedCheck b3391 = true), Bool.true_or]

private theorem pass3391 : (mixedCheck b3391 || distinguishes numericPairs b3391 || distinguishes (singletonReturnSignature [32]) b3391) = true := by
  rw [baseline3391, Bool.true_or]

def b3392 : Bucket := ([3164, 360, 1140], [[7, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3392 : b3392.2.all (fun w => decide (numericShortKey w = b3392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3392 : (mixedCheck b3392 || distinguishes numericPairs b3392) = true := by
  rw [show mixedCheck b3392 = true from (numericMixedCheck_eq b3392).symm.trans (by decide +kernel : numericMixedCheck b3392 = true), Bool.true_or]

private theorem pass3392 : (mixedCheck b3392 || distinguishes numericPairs b3392 || distinguishes (singletonReturnSignature [32]) b3392) = true := by
  rw [baseline3392, Bool.true_or]

def b3393 : Bucket := ([3164, 379, 1247], [[9, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3393 : b3393.2.all (fun w => decide (numericShortKey w = b3393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3393 : (mixedCheck b3393 || distinguishes numericPairs b3393) = true := by
  rw [show mixedCheck b3393 = true from (numericMixedCheck_eq b3393).symm.trans (by decide +kernel : numericMixedCheck b3393 = true), Bool.true_or]

private theorem pass3393 : (mixedCheck b3393 || distinguishes numericPairs b3393 || distinguishes (singletonReturnSignature [32]) b3393) = true := by
  rw [baseline3393, Bool.true_or]

def b3394 : Bucket := ([3165, 340, 1100], [[6, 5, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs3394 : b3394.2.all (fun w => decide (numericShortKey w = b3394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3394 : (mixedCheck b3394 || distinguishes numericPairs b3394) = true := by
  rw [show mixedCheck b3394 = true from (numericMixedCheck_eq b3394).symm.trans (by decide +kernel : numericMixedCheck b3394 = true), Bool.true_or]

private theorem pass3394 : (mixedCheck b3394 || distinguishes numericPairs b3394 || distinguishes (singletonReturnSignature [32]) b3394) = true := by
  rw [baseline3394, Bool.true_or]

def b3395 : Bucket := ([3166, 348, 1118], [[5, 5, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3395 : b3395.2.all (fun w => decide (numericShortKey w = b3395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3395 : (mixedCheck b3395 || distinguishes numericPairs b3395) = true := by
  rw [show mixedCheck b3395 = true from (numericMixedCheck_eq b3395).symm.trans (by decide +kernel : numericMixedCheck b3395 = true), Bool.true_or]

private theorem pass3395 : (mixedCheck b3395 || distinguishes numericPairs b3395 || distinguishes (singletonReturnSignature [32]) b3395) = true := by
  rw [baseline3395, Bool.true_or]

def b3396 : Bucket := ([3166, 361, 1181], [[5, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3396 : b3396.2.all (fun w => decide (numericShortKey w = b3396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3396 : (mixedCheck b3396 || distinguishes numericPairs b3396) = true := by
  rw [show mixedCheck b3396 = true from (numericMixedCheck_eq b3396).symm.trans (by decide +kernel : numericMixedCheck b3396 = true), Bool.true_or]

private theorem pass3396 : (mixedCheck b3396 || distinguishes numericPairs b3396 || distinguishes (singletonReturnSignature [32]) b3396) = true := by
  rw [baseline3396, Bool.true_or]

def b3397 : Bucket := ([3166, 384, 1372], [[10, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3397 : b3397.2.all (fun w => decide (numericShortKey w = b3397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3397 : (mixedCheck b3397 || distinguishes numericPairs b3397) = true := by
  rw [show mixedCheck b3397 = true from (numericMixedCheck_eq b3397).symm.trans (by decide +kernel : numericMixedCheck b3397 = true), Bool.true_or]

private theorem pass3397 : (mixedCheck b3397 || distinguishes numericPairs b3397 || distinguishes (singletonReturnSignature [32]) b3397) = true := by
  rw [baseline3397, Bool.true_or]

def b3398 : Bucket := ([3166, 385, 1230], [[10, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3398 : b3398.2.all (fun w => decide (numericShortKey w = b3398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3398 : (mixedCheck b3398 || distinguishes numericPairs b3398) = true := by
  rw [show mixedCheck b3398 = true from (numericMixedCheck_eq b3398).symm.trans (by decide +kernel : numericMixedCheck b3398 = true), Bool.true_or]

private theorem pass3398 : (mixedCheck b3398 || distinguishes numericPairs b3398 || distinguishes (singletonReturnSignature [32]) b3398) = true := by
  rw [baseline3398, Bool.true_or]

def b3399 : Bucket := ([3167, 315, 947], [[7, 6, 5, 5, 5, 4, 4, 1]])

private theorem hs3399 : b3399.2.all (fun w => decide (numericShortKey w = b3399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3399 : (mixedCheck b3399 || distinguishes numericPairs b3399) = true := by
  rw [show mixedCheck b3399 = true from (numericMixedCheck_eq b3399).symm.trans (by decide +kernel : numericMixedCheck b3399 = true), Bool.true_or]

private theorem pass3399 : (mixedCheck b3399 || distinguishes numericPairs b3399 || distinguishes (singletonReturnSignature [32]) b3399) = true := by
  rw [baseline3399, Bool.true_or]

def b3400 : Bucket := ([3167, 341, 1084], [[5, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs3400 : b3400.2.all (fun w => decide (numericShortKey w = b3400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3400 : (mixedCheck b3400 || distinguishes numericPairs b3400) = true := by
  rw [show mixedCheck b3400 = true from (numericMixedCheck_eq b3400).symm.trans (by decide +kernel : numericMixedCheck b3400 = true), Bool.true_or]

private theorem pass3400 : (mixedCheck b3400 || distinguishes numericPairs b3400 || distinguishes (singletonReturnSignature [32]) b3400) = true := by
  rw [baseline3400, Bool.true_or]

def b3401 : Bucket := ([3167, 351, 1132], [[5, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3401 : b3401.2.all (fun w => decide (numericShortKey w = b3401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3401 : (mixedCheck b3401 || distinguishes numericPairs b3401) = true := by
  rw [show mixedCheck b3401 = true from (numericMixedCheck_eq b3401).symm.trans (by decide +kernel : numericMixedCheck b3401 = true), Bool.true_or]

private theorem pass3401 : (mixedCheck b3401 || distinguishes numericPairs b3401 || distinguishes (singletonReturnSignature [32]) b3401) = true := by
  rw [baseline3401, Bool.true_or]

def b3402 : Bucket := ([3168, 318, 976], [[7, 5, 5, 5, 5, 4, 4, 1, 1]])

private theorem hs3402 : b3402.2.all (fun w => decide (numericShortKey w = b3402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3402 : (mixedCheck b3402 || distinguishes numericPairs b3402) = true := by
  rw [show mixedCheck b3402 = true from (numericMixedCheck_eq b3402).symm.trans (by decide +kernel : numericMixedCheck b3402 = true), Bool.true_or]

private theorem pass3402 : (mixedCheck b3402 || distinguishes numericPairs b3402 || distinguishes (singletonReturnSignature [32]) b3402) = true := by
  rw [baseline3402, Bool.true_or]

def b3403 : Bucket := ([3168, 365, 1205], [[6, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3403 : b3403.2.all (fun w => decide (numericShortKey w = b3403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3403 : (mixedCheck b3403 || distinguishes numericPairs b3403) = true := by
  rw [show mixedCheck b3403 = true from (numericMixedCheck_eq b3403).symm.trans (by decide +kernel : numericMixedCheck b3403 = true), Bool.true_or]

private theorem pass3403 : (mixedCheck b3403 || distinguishes numericPairs b3403 || distinguishes (singletonReturnSignature [32]) b3403) = true := by
  rw [baseline3403, Bool.true_or]

def b3404 : Bucket := ([3169, 334, 1029], [[6, 6, 6, 5, 5, 3, 2, 2, 2]])

private theorem hs3404 : b3404.2.all (fun w => decide (numericShortKey w = b3404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3404 : (mixedCheck b3404 || distinguishes numericPairs b3404) = true := by
  rw [show mixedCheck b3404 = true from (numericMixedCheck_eq b3404).symm.trans (by decide +kernel : numericMixedCheck b3404 = true), Bool.true_or]

private theorem pass3404 : (mixedCheck b3404 || distinguishes numericPairs b3404 || distinguishes (singletonReturnSignature [32]) b3404) = true := by
  rw [baseline3404, Bool.true_or]

def b3405 : Bucket := ([3170, 348, 1109], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3405 : b3405.2.all (fun w => decide (numericShortKey w = b3405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3405 : (mixedCheck b3405 || distinguishes numericPairs b3405) = true := by
  rw [show mixedCheck b3405 = true from (numericMixedCheck_eq b3405).symm.trans (by decide +kernel : numericMixedCheck b3405 = true), Bool.true_or]

private theorem pass3405 : (mixedCheck b3405 || distinguishes numericPairs b3405 || distinguishes (singletonReturnSignature [32]) b3405) = true := by
  rw [baseline3405, Bool.true_or]

def b3406 : Bucket := ([3170, 371, 1204], [[12, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], [12, 12, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3406 : b3406.2.all (fun w => decide (numericShortKey w = b3406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3406 : (mixedCheck b3406 || distinguishes numericPairs b3406) = true := by
  rw [show mixedCheck b3406 = true from (numericMixedCheck_eq b3406).symm.trans (by decide +kernel : numericMixedCheck b3406 = true), Bool.true_or]

private theorem pass3406 : (mixedCheck b3406 || distinguishes numericPairs b3406 || distinguishes (singletonReturnSignature [32]) b3406) = true := by
  rw [baseline3406, Bool.true_or]

def b3407 : Bucket := ([3170, 380, 1220], [[11, 11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3407 : b3407.2.all (fun w => decide (numericShortKey w = b3407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3407 : (mixedCheck b3407 || distinguishes numericPairs b3407) = true := by
  rw [show mixedCheck b3407 = true from (numericMixedCheck_eq b3407).symm.trans (by decide +kernel : numericMixedCheck b3407 = true), Bool.true_or]

private theorem pass3407 : (mixedCheck b3407 || distinguishes numericPairs b3407 || distinguishes (singletonReturnSignature [32]) b3407) = true := by
  rw [baseline3407, Bool.true_or]

def b3408 : Bucket := ([3170, 382, 1234], [[10, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3408 : b3408.2.all (fun w => decide (numericShortKey w = b3408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3408 : (mixedCheck b3408 || distinguishes numericPairs b3408) = true := by
  rw [show mixedCheck b3408 = true from (numericMixedCheck_eq b3408).symm.trans (by decide +kernel : numericMixedCheck b3408 = true), Bool.true_or]

private theorem pass3408 : (mixedCheck b3408 || distinguishes numericPairs b3408 || distinguishes (singletonReturnSignature [32]) b3408) = true := by
  rw [baseline3408, Bool.true_or]

def b3409 : Bucket := ([3171, 343, 1044], [[6, 6, 6, 6, 3, 2, 2, 2, 2, 2]])

private theorem hs3409 : b3409.2.all (fun w => decide (numericShortKey w = b3409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3409 : (mixedCheck b3409 || distinguishes numericPairs b3409) = true := by
  rw [show mixedCheck b3409 = true from (numericMixedCheck_eq b3409).symm.trans (by decide +kernel : numericMixedCheck b3409 = true), Bool.true_or]

private theorem pass3409 : (mixedCheck b3409 || distinguishes numericPairs b3409 || distinguishes (singletonReturnSignature [32]) b3409) = true := by
  rw [baseline3409, Bool.true_or]

def b3410 : Bucket := ([3171, 343, 1106], [[5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3410 : b3410.2.all (fun w => decide (numericShortKey w = b3410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3410 : (mixedCheck b3410 || distinguishes numericPairs b3410) = true := by
  rw [show mixedCheck b3410 = true from (numericMixedCheck_eq b3410).symm.trans (by decide +kernel : numericMixedCheck b3410 = true), Bool.true_or]

private theorem pass3410 : (mixedCheck b3410 || distinguishes numericPairs b3410 || distinguishes (singletonReturnSignature [32]) b3410) = true := by
  rw [baseline3410, Bool.true_or]

def b3411 : Bucket := ([3171, 360, 1125], [[7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3411 : b3411.2.all (fun w => decide (numericShortKey w = b3411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3411 : (mixedCheck b3411 || distinguishes numericPairs b3411) = true := by
  rw [show mixedCheck b3411 = true from (numericMixedCheck_eq b3411).symm.trans (by decide +kernel : numericMixedCheck b3411 = true), Bool.true_or]

private theorem pass3411 : (mixedCheck b3411 || distinguishes numericPairs b3411 || distinguishes (singletonReturnSignature [32]) b3411) = true := by
  rw [baseline3411, Bool.true_or]

def b3412 : Bucket := ([3171, 367, 1211], [[8, 8, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3412 : b3412.2.all (fun w => decide (numericShortKey w = b3412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3412 : (mixedCheck b3412 || distinguishes numericPairs b3412) = true := by
  rw [show mixedCheck b3412 = true from (numericMixedCheck_eq b3412).symm.trans (by decide +kernel : numericMixedCheck b3412 = true), Bool.true_or]

private theorem pass3412 : (mixedCheck b3412 || distinguishes numericPairs b3412 || distinguishes (singletonReturnSignature [32]) b3412) = true := by
  rw [baseline3412, Bool.true_or]

def b3413 : Bucket := ([3171, 384, 1363], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3413 : b3413.2.all (fun w => decide (numericShortKey w = b3413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3413 : (mixedCheck b3413 || distinguishes numericPairs b3413) = true := by
  rw [show mixedCheck b3413 = true from (numericMixedCheck_eq b3413).symm.trans (by decide +kernel : numericMixedCheck b3413 = true), Bool.true_or]

private theorem pass3413 : (mixedCheck b3413 || distinguishes numericPairs b3413 || distinguishes (singletonReturnSignature [32]) b3413) = true := by
  rw [baseline3413, Bool.true_or]

def b3414 : Bucket := ([3171, 397, 1405], [[14, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [14, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3414 : b3414.2.all (fun w => decide (numericShortKey w = b3414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3414 : (mixedCheck b3414 || distinguishes numericPairs b3414) = true := by
  rw [show mixedCheck b3414 = true from (numericMixedCheck_eq b3414).symm.trans (by decide +kernel : numericMixedCheck b3414 = true), Bool.true_or]

private theorem pass3414 : (mixedCheck b3414 || distinguishes numericPairs b3414 || distinguishes (singletonReturnSignature [32]) b3414) = true := by
  rw [baseline3414, Bool.true_or]

def b3415 : Bucket := ([3172, 326, 996], [[7, 7, 7, 6, 4, 4, 1, 1]])

private theorem hs3415 : b3415.2.all (fun w => decide (numericShortKey w = b3415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3415 : (mixedCheck b3415 || distinguishes numericPairs b3415) = true := by
  rw [show mixedCheck b3415 = true from (numericMixedCheck_eq b3415).symm.trans (by decide +kernel : numericMixedCheck b3415 = true), Bool.true_or]

private theorem pass3415 : (mixedCheck b3415 || distinguishes numericPairs b3415 || distinguishes (singletonReturnSignature [32]) b3415) = true := by
  rw [baseline3415, Bool.true_or]

def b3416 : Bucket := ([3172, 330, 987], [[7, 6, 6, 6, 3, 3, 3, 3]])

private theorem hs3416 : b3416.2.all (fun w => decide (numericShortKey w = b3416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3416 : (mixedCheck b3416 || distinguishes numericPairs b3416) = true := by
  rw [show mixedCheck b3416 = true from (numericMixedCheck_eq b3416).symm.trans (by decide +kernel : numericMixedCheck b3416 = true), Bool.true_or]

private theorem pass3416 : (mixedCheck b3416 || distinguishes numericPairs b3416 || distinguishes (singletonReturnSignature [32]) b3416) = true := by
  rw [baseline3416, Bool.true_or]

def b3417 : Bucket := ([3172, 342, 1082], [[7, 7, 7, 7, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3417 : b3417.2.all (fun w => decide (numericShortKey w = b3417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3417 : (mixedCheck b3417 || distinguishes numericPairs b3417) = true := by
  rw [show mixedCheck b3417 = true from (numericMixedCheck_eq b3417).symm.trans (by decide +kernel : numericMixedCheck b3417 = true), Bool.true_or]

private theorem pass3417 : (mixedCheck b3417 || distinguishes numericPairs b3417 || distinguishes (singletonReturnSignature [32]) b3417) = true := by
  rw [baseline3417, Bool.true_or]

def b3418 : Bucket := ([3172, 353, 1137], [[9, 9, 9, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3418 : b3418.2.all (fun w => decide (numericShortKey w = b3418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3418 : (mixedCheck b3418 || distinguishes numericPairs b3418) = true := by
  rw [show mixedCheck b3418 = true from (numericMixedCheck_eq b3418).symm.trans (by decide +kernel : numericMixedCheck b3418 = true), Bool.true_or]

private theorem pass3418 : (mixedCheck b3418 || distinguishes numericPairs b3418 || distinguishes (singletonReturnSignature [32]) b3418) = true := by
  rw [baseline3418, Bool.true_or]

def b3419 : Bucket := ([3176, 320, 982], [[6, 5, 5, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs3419 : b3419.2.all (fun w => decide (numericShortKey w = b3419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3419 : (mixedCheck b3419 || distinguishes numericPairs b3419) = true := by
  rw [show mixedCheck b3419 = true from (numericMixedCheck_eq b3419).symm.trans (by decide +kernel : numericMixedCheck b3419 = true), Bool.true_or]

private theorem pass3419 : (mixedCheck b3419 || distinguishes numericPairs b3419 || distinguishes (singletonReturnSignature [32]) b3419) = true := by
  rw [baseline3419, Bool.true_or]

def b3420 : Bucket := ([3176, 327, 1003], [[6, 5, 5, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs3420 : b3420.2.all (fun w => decide (numericShortKey w = b3420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3420 : (mixedCheck b3420 || distinguishes numericPairs b3420) = true := by
  rw [show mixedCheck b3420 = true from (numericMixedCheck_eq b3420).symm.trans (by decide +kernel : numericMixedCheck b3420 = true), Bool.true_or]

private theorem pass3420 : (mixedCheck b3420 || distinguishes numericPairs b3420 || distinguishes (singletonReturnSignature [32]) b3420) = true := by
  rw [baseline3420, Bool.true_or]

def b3421 : Bucket := ([3176, 353, 1137], [[5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3421 : b3421.2.all (fun w => decide (numericShortKey w = b3421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3421 : (mixedCheck b3421 || distinguishes numericPairs b3421) = true := by
  rw [show mixedCheck b3421 = true from (numericMixedCheck_eq b3421).symm.trans (by decide +kernel : numericMixedCheck b3421 = true), Bool.true_or]

private theorem pass3421 : (mixedCheck b3421 || distinguishes numericPairs b3421 || distinguishes (singletonReturnSignature [32]) b3421) = true := by
  rw [baseline3421, Bool.true_or]

def b3422 : Bucket := ([3176, 358, 1142], [[7, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3422 : b3422.2.all (fun w => decide (numericShortKey w = b3422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3422 : (mixedCheck b3422 || distinguishes numericPairs b3422) = true := by
  rw [show mixedCheck b3422 = true from (numericMixedCheck_eq b3422).symm.trans (by decide +kernel : numericMixedCheck b3422 = true), Bool.true_or]

private theorem pass3422 : (mixedCheck b3422 || distinguishes numericPairs b3422 || distinguishes (singletonReturnSignature [32]) b3422) = true := by
  rw [baseline3422, Bool.true_or]

def b3423 : Bucket := ([3177, 346, 1128], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3423 : b3423.2.all (fun w => decide (numericShortKey w = b3423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3423 : (mixedCheck b3423 || distinguishes numericPairs b3423) = true := by
  rw [show mixedCheck b3423 = true from (numericMixedCheck_eq b3423).symm.trans (by decide +kernel : numericMixedCheck b3423 = true), Bool.true_or]

private theorem pass3423 : (mixedCheck b3423 || distinguishes numericPairs b3423 || distinguishes (singletonReturnSignature [32]) b3423) = true := by
  rw [baseline3423, Bool.true_or]

def b3424 : Bucket := ([3178, 367, 1229], [[6, 6, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3424 : b3424.2.all (fun w => decide (numericShortKey w = b3424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3424 : (mixedCheck b3424 || distinguishes numericPairs b3424) = true := by
  rw [show mixedCheck b3424 = true from (numericMixedCheck_eq b3424).symm.trans (by decide +kernel : numericMixedCheck b3424 = true), Bool.true_or]

private theorem pass3424 : (mixedCheck b3424 || distinguishes numericPairs b3424 || distinguishes (singletonReturnSignature [32]) b3424) = true := by
  rw [baseline3424, Bool.true_or]

def b3425 : Bucket := ([3179, 357, 1138], [[6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3425 : b3425.2.all (fun w => decide (numericShortKey w = b3425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3425 : (mixedCheck b3425 || distinguishes numericPairs b3425) = true := by
  rw [show mixedCheck b3425 = true from (numericMixedCheck_eq b3425).symm.trans (by decide +kernel : numericMixedCheck b3425 = true), Bool.true_or]

private theorem pass3425 : (mixedCheck b3425 || distinguishes numericPairs b3425 || distinguishes (singletonReturnSignature [32]) b3425) = true := by
  rw [baseline3425, Bool.true_or]

def b3426 : Bucket := ([3179, 360, 1142], [[6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3426 : b3426.2.all (fun w => decide (numericShortKey w = b3426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3426 : (mixedCheck b3426 || distinguishes numericPairs b3426) = true := by
  rw [show mixedCheck b3426 = true from (numericMixedCheck_eq b3426).symm.trans (by decide +kernel : numericMixedCheck b3426 = true), Bool.true_or]

private theorem pass3426 : (mixedCheck b3426 || distinguishes numericPairs b3426 || distinguishes (singletonReturnSignature [32]) b3426) = true := by
  rw [baseline3426, Bool.true_or]

def b3427 : Bucket := ([3180, 360, 1160], [[5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3427 : b3427.2.all (fun w => decide (numericShortKey w = b3427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3427 : (mixedCheck b3427 || distinguishes numericPairs b3427) = true := by
  rw [show mixedCheck b3427 = true from (numericMixedCheck_eq b3427).symm.trans (by decide +kernel : numericMixedCheck b3427 = true), Bool.true_or]

private theorem pass3427 : (mixedCheck b3427 || distinguishes numericPairs b3427 || distinguishes (singletonReturnSignature [32]) b3427) = true := by
  rw [baseline3427, Bool.true_or]

def b3428 : Bucket := ([3180, 397, 1425], [[13, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3428 : b3428.2.all (fun w => decide (numericShortKey w = b3428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3428 : (mixedCheck b3428 || distinguishes numericPairs b3428) = true := by
  rw [show mixedCheck b3428 = true from (numericMixedCheck_eq b3428).symm.trans (by decide +kernel : numericMixedCheck b3428 = true), Bool.true_or]

private theorem pass3428 : (mixedCheck b3428 || distinguishes numericPairs b3428 || distinguishes (singletonReturnSignature [32]) b3428) = true := by
  rw [baseline3428, Bool.true_or]

def b3429 : Bucket := ([3181, 350, 1142], [[5, 5, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3429 : b3429.2.all (fun w => decide (numericShortKey w = b3429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3429 : (mixedCheck b3429 || distinguishes numericPairs b3429) = true := by
  rw [show mixedCheck b3429 = true from (numericMixedCheck_eq b3429).symm.trans (by decide +kernel : numericMixedCheck b3429 = true), Bool.true_or]

private theorem pass3429 : (mixedCheck b3429 || distinguishes numericPairs b3429 || distinguishes (singletonReturnSignature [32]) b3429) = true := by
  rw [baseline3429, Bool.true_or]

def b3430 : Bucket := ([3181, 353, 1144], [[5, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3430 : b3430.2.all (fun w => decide (numericShortKey w = b3430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3430 : (mixedCheck b3430 || distinguishes numericPairs b3430) = true := by
  rw [show mixedCheck b3430 = true from (numericMixedCheck_eq b3430).symm.trans (by decide +kernel : numericMixedCheck b3430 = true), Bool.true_or]

private theorem pass3430 : (mixedCheck b3430 || distinguishes numericPairs b3430 || distinguishes (singletonReturnSignature [32]) b3430) = true := by
  rw [baseline3430, Bool.true_or]

def b3431 : Bucket := ([3181, 358, 1175], [[5, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3431 : b3431.2.all (fun w => decide (numericShortKey w = b3431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3431 : (mixedCheck b3431 || distinguishes numericPairs b3431) = true := by
  rw [show mixedCheck b3431 = true from (numericMixedCheck_eq b3431).symm.trans (by decide +kernel : numericMixedCheck b3431 = true), Bool.true_or]

private theorem pass3431 : (mixedCheck b3431 || distinguishes numericPairs b3431 || distinguishes (singletonReturnSignature [32]) b3431) = true := by
  rw [baseline3431, Bool.true_or]

def b3432 : Bucket := ([3181, 385, 1358], [[9, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3432 : b3432.2.all (fun w => decide (numericShortKey w = b3432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3432 : (mixedCheck b3432 || distinguishes numericPairs b3432) = true := by
  rw [show mixedCheck b3432 = true from (numericMixedCheck_eq b3432).symm.trans (by decide +kernel : numericMixedCheck b3432 = true), Bool.true_or]

private theorem pass3432 : (mixedCheck b3432 || distinguishes numericPairs b3432 || distinguishes (singletonReturnSignature [32]) b3432) = true := by
  rw [baseline3432, Bool.true_or]

def b3433 : Bucket := ([3181, 391, 1291], [[13, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3433 : b3433.2.all (fun w => decide (numericShortKey w = b3433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3433 : (mixedCheck b3433 || distinguishes numericPairs b3433) = true := by
  rw [show mixedCheck b3433 = true from (numericMixedCheck_eq b3433).symm.trans (by decide +kernel : numericMixedCheck b3433 = true), Bool.true_or]

private theorem pass3433 : (mixedCheck b3433 || distinguishes numericPairs b3433 || distinguishes (singletonReturnSignature [32]) b3433) = true := by
  rw [baseline3433, Bool.true_or]

def b3434 : Bucket := ([3181, 392, 1401], [[13, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], [13, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3434 : b3434.2.all (fun w => decide (numericShortKey w = b3434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3434 : (mixedCheck b3434 || distinguishes numericPairs b3434) = true := by
  rw [show mixedCheck b3434 = true from (numericMixedCheck_eq b3434).symm.trans (by decide +kernel : numericMixedCheck b3434 = true), Bool.true_or]

private theorem pass3434 : (mixedCheck b3434 || distinguishes numericPairs b3434 || distinguishes (singletonReturnSignature [32]) b3434) = true := by
  rw [baseline3434, Bool.true_or]

def b3435 : Bucket := ([3181, 394, 1363], [[12, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3435 : b3435.2.all (fun w => decide (numericShortKey w = b3435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3435 : (mixedCheck b3435 || distinguishes numericPairs b3435) = true := by
  rw [show mixedCheck b3435 = true from (numericMixedCheck_eq b3435).symm.trans (by decide +kernel : numericMixedCheck b3435 = true), Bool.true_or]

private theorem pass3435 : (mixedCheck b3435 || distinguishes numericPairs b3435 || distinguishes (singletonReturnSignature [32]) b3435) = true := by
  rw [baseline3435, Bool.true_or]

def b3436 : Bucket := ([3182, 339, 1090], [[6, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs3436 : b3436.2.all (fun w => decide (numericShortKey w = b3436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3436 : (mixedCheck b3436 || distinguishes numericPairs b3436) = true := by
  rw [show mixedCheck b3436 = true from (numericMixedCheck_eq b3436).symm.trans (by decide +kernel : numericMixedCheck b3436 = true), Bool.true_or]

private theorem pass3436 : (mixedCheck b3436 || distinguishes numericPairs b3436 || distinguishes (singletonReturnSignature [32]) b3436) = true := by
  rw [baseline3436, Bool.true_or]

def b3437 : Bucket := ([3182, 346, 1122], [[7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3437 : b3437.2.all (fun w => decide (numericShortKey w = b3437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3437 : (mixedCheck b3437 || distinguishes numericPairs b3437) = true := by
  rw [show mixedCheck b3437 = true from (numericMixedCheck_eq b3437).symm.trans (by decide +kernel : numericMixedCheck b3437 = true), Bool.true_or]

private theorem pass3437 : (mixedCheck b3437 || distinguishes numericPairs b3437 || distinguishes (singletonReturnSignature [32]) b3437) = true := by
  rw [baseline3437, Bool.true_or]

def b3438 : Bucket := ([3182, 362, 1225], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3438 : b3438.2.all (fun w => decide (numericShortKey w = b3438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3438 : (mixedCheck b3438 || distinguishes numericPairs b3438) = true := by
  rw [show mixedCheck b3438 = true from (numericMixedCheck_eq b3438).symm.trans (by decide +kernel : numericMixedCheck b3438 = true), Bool.true_or]

private theorem pass3438 : (mixedCheck b3438 || distinguishes numericPairs b3438 || distinguishes (singletonReturnSignature [32]) b3438) = true := by
  rw [baseline3438, Bool.true_or]

def b3439 : Bucket := ([3183, 322, 987], [[7, 7, 6, 6, 5, 4, 1, 1]])

private theorem hs3439 : b3439.2.all (fun w => decide (numericShortKey w = b3439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3439 : (mixedCheck b3439 || distinguishes numericPairs b3439) = true := by
  rw [show mixedCheck b3439 = true from (numericMixedCheck_eq b3439).symm.trans (by decide +kernel : numericMixedCheck b3439 = true), Bool.true_or]

private theorem pass3439 : (mixedCheck b3439 || distinguishes numericPairs b3439 || distinguishes (singletonReturnSignature [32]) b3439) = true := by
  rw [baseline3439, Bool.true_or]

def b3440 : Bucket := ([3183, 332, 1061], [[6, 4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs3440 : b3440.2.all (fun w => decide (numericShortKey w = b3440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3440 : (mixedCheck b3440 || distinguishes numericPairs b3440) = true := by
  rw [show mixedCheck b3440 = true from (numericMixedCheck_eq b3440).symm.trans (by decide +kernel : numericMixedCheck b3440 = true), Bool.true_or]

private theorem pass3440 : (mixedCheck b3440 || distinguishes numericPairs b3440 || distinguishes (singletonReturnSignature [32]) b3440) = true := by
  rw [baseline3440, Bool.true_or]

def b3441 : Bucket := ([3184, 330, 1036], [[8, 8, 8, 7, 2, 1, 1, 1, 1]])

private theorem hs3441 : b3441.2.all (fun w => decide (numericShortKey w = b3441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3441 : (mixedCheck b3441 || distinguishes numericPairs b3441) = true := by
  rw [show mixedCheck b3441 = true from (numericMixedCheck_eq b3441).symm.trans (by decide +kernel : numericMixedCheck b3441 = true), Bool.true_or]

private theorem pass3441 : (mixedCheck b3441 || distinguishes numericPairs b3441 || distinguishes (singletonReturnSignature [32]) b3441) = true := by
  rw [baseline3441, Bool.true_or]

def b3442 : Bucket := ([3185, 334, 1036], [[6, 6, 6, 4, 4, 4, 3, 2, 2]])

private theorem hs3442 : b3442.2.all (fun w => decide (numericShortKey w = b3442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3442 : (mixedCheck b3442 || distinguishes numericPairs b3442) = true := by
  rw [show mixedCheck b3442 = true from (numericMixedCheck_eq b3442).symm.trans (by decide +kernel : numericMixedCheck b3442 = true), Bool.true_or]

private theorem pass3442 : (mixedCheck b3442 || distinguishes numericPairs b3442 || distinguishes (singletonReturnSignature [32]) b3442) = true := by
  rw [baseline3442, Bool.true_or]

def b3443 : Bucket := ([3185, 343, 1079], [[6, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3443 : b3443.2.all (fun w => decide (numericShortKey w = b3443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3443 : (mixedCheck b3443 || distinguishes numericPairs b3443) = true := by
  rw [show mixedCheck b3443 = true from (numericMixedCheck_eq b3443).symm.trans (by decide +kernel : numericMixedCheck b3443 = true), Bool.true_or]

private theorem pass3443 : (mixedCheck b3443 || distinguishes numericPairs b3443 || distinguishes (singletonReturnSignature [32]) b3443) = true := by
  rw [baseline3443, Bool.true_or]

def b3444 : Bucket := ([3185, 367, 1226], [[6, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3444 : b3444.2.all (fun w => decide (numericShortKey w = b3444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3444 : (mixedCheck b3444 || distinguishes numericPairs b3444) = true := by
  rw [show mixedCheck b3444 = true from (numericMixedCheck_eq b3444).symm.trans (by decide +kernel : numericMixedCheck b3444 = true), Bool.true_or]

private theorem pass3444 : (mixedCheck b3444 || distinguishes numericPairs b3444 || distinguishes (singletonReturnSignature [32]) b3444) = true := by
  rw [baseline3444, Bool.true_or]

def b3445 : Bucket := ([3185, 377, 1205], [[8, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3445 : b3445.2.all (fun w => decide (numericShortKey w = b3445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3445 : (mixedCheck b3445 || distinguishes numericPairs b3445) = true := by
  rw [show mixedCheck b3445 = true from (numericMixedCheck_eq b3445).symm.trans (by decide +kernel : numericMixedCheck b3445 = true), Bool.true_or]

private theorem pass3445 : (mixedCheck b3445 || distinguishes numericPairs b3445 || distinguishes (singletonReturnSignature [32]) b3445) = true := by
  rw [baseline3445, Bool.true_or]

def b3446 : Bucket := ([3185, 381, 1291], [[10, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3446 : b3446.2.all (fun w => decide (numericShortKey w = b3446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3446 : (mixedCheck b3446 || distinguishes numericPairs b3446) = true := by
  rw [show mixedCheck b3446 = true from (numericMixedCheck_eq b3446).symm.trans (by decide +kernel : numericMixedCheck b3446 = true), Bool.true_or]

private theorem pass3446 : (mixedCheck b3446 || distinguishes numericPairs b3446 || distinguishes (singletonReturnSignature [32]) b3446) = true := by
  rw [baseline3446, Bool.true_or]

def b3447 : Bucket := ([3185, 387, 1384], [[11, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3447 : b3447.2.all (fun w => decide (numericShortKey w = b3447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3447 : (mixedCheck b3447 || distinguishes numericPairs b3447) = true := by
  rw [show mixedCheck b3447 = true from (numericMixedCheck_eq b3447).symm.trans (by decide +kernel : numericMixedCheck b3447 = true), Bool.true_or]

private theorem pass3447 : (mixedCheck b3447 || distinguishes numericPairs b3447 || distinguishes (singletonReturnSignature [32]) b3447) = true := by
  rw [baseline3447, Bool.true_or]

def b3448 : Bucket := ([3185, 393, 1394], [[13, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3448 : b3448.2.all (fun w => decide (numericShortKey w = b3448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3448 : (mixedCheck b3448 || distinguishes numericPairs b3448) = true := by
  rw [show mixedCheck b3448 = true from (numericMixedCheck_eq b3448).symm.trans (by decide +kernel : numericMixedCheck b3448 = true), Bool.true_or]

private theorem pass3448 : (mixedCheck b3448 || distinguishes numericPairs b3448 || distinguishes (singletonReturnSignature [32]) b3448) = true := by
  rw [baseline3448, Bool.true_or]

def b3449 : Bucket := ([3186, 339, 1085], [[5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs3449 : b3449.2.all (fun w => decide (numericShortKey w = b3449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3449 : (mixedCheck b3449 || distinguishes numericPairs b3449) = true := by
  rw [show mixedCheck b3449 = true from (numericMixedCheck_eq b3449).symm.trans (by decide +kernel : numericMixedCheck b3449 = true), Bool.true_or]

private theorem pass3449 : (mixedCheck b3449 || distinguishes numericPairs b3449 || distinguishes (singletonReturnSignature [32]) b3449) = true := by
  rw [baseline3449, Bool.true_or]

def b3450 : Bucket := ([3187, 391, 1358], [[10, 9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3450 : b3450.2.all (fun w => decide (numericShortKey w = b3450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3450 : (mixedCheck b3450 || distinguishes numericPairs b3450) = true := by
  rw [show mixedCheck b3450 = true from (numericMixedCheck_eq b3450).symm.trans (by decide +kernel : numericMixedCheck b3450 = true), Bool.true_or]

private theorem pass3450 : (mixedCheck b3450 || distinguishes numericPairs b3450 || distinguishes (singletonReturnSignature [32]) b3450) = true := by
  rw [baseline3450, Bool.true_or]

def b3451 : Bucket := ([3188, 337, 1098], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs3451 : b3451.2.all (fun w => decide (numericShortKey w = b3451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3451 : (mixedCheck b3451 || distinguishes numericPairs b3451) = true := by
  rw [show mixedCheck b3451 = true from (numericMixedCheck_eq b3451).symm.trans (by decide +kernel : numericMixedCheck b3451 = true), Bool.true_or]

private theorem pass3451 : (mixedCheck b3451 || distinguishes numericPairs b3451 || distinguishes (singletonReturnSignature [32]) b3451) = true := by
  rw [baseline3451, Bool.true_or]

def b3452 : Bucket := ([3190, 359, 1156], [[6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3452 : b3452.2.all (fun w => decide (numericShortKey w = b3452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3452 : (mixedCheck b3452 || distinguishes numericPairs b3452) = true := by
  rw [show mixedCheck b3452 = true from (numericMixedCheck_eq b3452).symm.trans (by decide +kernel : numericMixedCheck b3452 = true), Bool.true_or]

private theorem pass3452 : (mixedCheck b3452 || distinguishes numericPairs b3452 || distinguishes (singletonReturnSignature [32]) b3452) = true := by
  rw [baseline3452, Bool.true_or]

def b3453 : Bucket := ([3192, 342, 1112], [[7, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3453 : b3453.2.all (fun w => decide (numericShortKey w = b3453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3453 : (mixedCheck b3453 || distinguishes numericPairs b3453) = true := by
  rw [show mixedCheck b3453 = true from (numericMixedCheck_eq b3453).symm.trans (by decide +kernel : numericMixedCheck b3453 = true), Bool.true_or]

private theorem pass3453 : (mixedCheck b3453 || distinguishes numericPairs b3453 || distinguishes (singletonReturnSignature [32]) b3453) = true := by
  rw [baseline3453, Bool.true_or]

def b3454 : Bucket := ([3192, 351, 1147], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3454 : b3454.2.all (fun w => decide (numericShortKey w = b3454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3454 : (mixedCheck b3454 || distinguishes numericPairs b3454) = true := by
  rw [show mixedCheck b3454 = true from (numericMixedCheck_eq b3454).symm.trans (by decide +kernel : numericMixedCheck b3454 = true), Bool.true_or]

private theorem pass3454 : (mixedCheck b3454 || distinguishes numericPairs b3454 || distinguishes (singletonReturnSignature [32]) b3454) = true := by
  rw [baseline3454, Bool.true_or]

def b3455 : Bucket := ([3192, 385, 1301], [[11, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3455 : b3455.2.all (fun w => decide (numericShortKey w = b3455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3455 : (mixedCheck b3455 || distinguishes numericPairs b3455) = true := by
  rw [show mixedCheck b3455 = true from (numericMixedCheck_eq b3455).symm.trans (by decide +kernel : numericMixedCheck b3455 = true), Bool.true_or]

private theorem pass3455 : (mixedCheck b3455 || distinguishes numericPairs b3455 || distinguishes (singletonReturnSignature [32]) b3455) = true := by
  rw [baseline3455, Bool.true_or]

def chunk26 : List Bucket := [b3328, b3329, b3330, b3331, b3332, b3333, b3334, b3335, b3336, b3337, b3338, b3339, b3340, b3341, b3342, b3343, b3344, b3345, b3346, b3347, b3348, b3349, b3350, b3351, b3352, b3353, b3354, b3355, b3356, b3357, b3358, b3359, b3360, b3361, b3362, b3363, b3364, b3365, b3366, b3367, b3368, b3369, b3370, b3371, b3372, b3373, b3374, b3375, b3376, b3377, b3378, b3379, b3380, b3381, b3382, b3383, b3384, b3385, b3386, b3387, b3388, b3389, b3390, b3391, b3392, b3393, b3394, b3395, b3396, b3397, b3398, b3399, b3400, b3401, b3402, b3403, b3404, b3405, b3406, b3407, b3408, b3409, b3410, b3411, b3412, b3413, b3414, b3415, b3416, b3417, b3418, b3419, b3420, b3421, b3422, b3423, b3424, b3425, b3426, b3427, b3428, b3429, b3430, b3431, b3432, b3433, b3434, b3435, b3436, b3437, b3438, b3439, b3440, b3441, b3442, b3443, b3444, b3445, b3446, b3447, b3448, b3449, b3450, b3451, b3452, b3453, b3454, b3455]

theorem chunk26_checks : chunk26.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, Bool.true_and, pass3328, pass3329, pass3330, pass3331, pass3332, pass3333, pass3334, pass3335, pass3336, pass3337, pass3338, pass3339, pass3340, pass3341, pass3342, pass3343, pass3344, pass3345, pass3346, pass3347, pass3348, pass3349, pass3350, pass3351, pass3352, pass3353, pass3354, pass3355, pass3356, pass3357, pass3358, pass3359, pass3360, pass3361, pass3362, pass3363, pass3364, pass3365, pass3366, pass3367, pass3368, pass3369, pass3370, pass3371, pass3372, pass3373, pass3374, pass3375, pass3376, pass3377, pass3378, pass3379, pass3380, pass3381, pass3382, pass3383, pass3384, pass3385, pass3386, pass3387, pass3388, pass3389, pass3390, pass3391, pass3392, pass3393, pass3394, pass3395, pass3396, pass3397, pass3398, pass3399, pass3400, pass3401, pass3402, pass3403, pass3404, pass3405, pass3406, pass3407, pass3408, pass3409, pass3410, pass3411, pass3412, pass3413, pass3414, pass3415, pass3416, pass3417, pass3418, pass3419, pass3420, pass3421, pass3422, pass3423, pass3424, pass3425, pass3426, pass3427, pass3428, pass3429, pass3430, pass3431, pass3432, pass3433, pass3434, pass3435, pass3436, pass3437, pass3438, pass3439, pass3440, pass3441, pass3442, pass3443, pass3444, pass3445, pass3446, pass3447, pass3448, pass3449, pass3450, pass3451, pass3452, pass3453, pass3454, pass3455]

theorem chunk26_keys : chunk26.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, Bool.true_and, hs3328, hs3329, hs3330, hs3331, hs3332, hs3333, hs3334, hs3335, hs3336, hs3337, hs3338, hs3339, hs3340, hs3341, hs3342, hs3343, hs3344, hs3345, hs3346, hs3347, hs3348, hs3349, hs3350, hs3351, hs3352, hs3353, hs3354, hs3355, hs3356, hs3357, hs3358, hs3359, hs3360, hs3361, hs3362, hs3363, hs3364, hs3365, hs3366, hs3367, hs3368, hs3369, hs3370, hs3371, hs3372, hs3373, hs3374, hs3375, hs3376, hs3377, hs3378, hs3379, hs3380, hs3381, hs3382, hs3383, hs3384, hs3385, hs3386, hs3387, hs3388, hs3389, hs3390, hs3391, hs3392, hs3393, hs3394, hs3395, hs3396, hs3397, hs3398, hs3399, hs3400, hs3401, hs3402, hs3403, hs3404, hs3405, hs3406, hs3407, hs3408, hs3409, hs3410, hs3411, hs3412, hs3413, hs3414, hs3415, hs3416, hs3417, hs3418, hs3419, hs3420, hs3421, hs3422, hs3423, hs3424, hs3425, hs3426, hs3427, hs3428, hs3429, hs3430, hs3431, hs3432, hs3433, hs3434, hs3435, hs3436, hs3437, hs3438, hs3439, hs3440, hs3441, hs3442, hs3443, hs3444, hs3445, hs3446, hs3447, hs3448, hs3449, hs3450, hs3451, hs3452, hs3453, hs3454, hs3455]

end AllDiagrams.NumericCompact37
