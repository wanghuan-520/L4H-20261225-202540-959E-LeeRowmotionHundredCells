import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4352 : Bucket := ([3360, 353, 1231], [[10, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4352 : b4352.2.all (fun w => decide (numericShortKey w = b4352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4352 : (mixedCheck b4352 || distinguishes numericPairs b4352) = true := by
  rw [show mixedCheck b4352 = true from (numericMixedCheck_eq b4352).symm.trans (by decide +kernel : numericMixedCheck b4352 = true), Bool.true_or]

private theorem pass4352 : (mixedCheck b4352 || distinguishes numericPairs b4352 || distinguishes (singletonReturnSignature [10,15]) b4352) = true := by
  rw [baseline4352, Bool.true_or]

def b4353 : Bucket := ([3361, 335, 1131], [[7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4353 : b4353.2.all (fun w => decide (numericShortKey w = b4353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4353 : (mixedCheck b4353 || distinguishes numericPairs b4353) = true := by
  rw [show mixedCheck b4353 = true from (numericMixedCheck_eq b4353).symm.trans (by decide +kernel : numericMixedCheck b4353 = true), Bool.true_or]

private theorem pass4353 : (mixedCheck b4353 || distinguishes numericPairs b4353 || distinguishes (singletonReturnSignature [10,15]) b4353) = true := by
  rw [baseline4353, Bool.true_or]

def b4354 : Bucket := ([3361, 360, 1270], [[13, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4354 : b4354.2.all (fun w => decide (numericShortKey w = b4354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4354 : (mixedCheck b4354 || distinguishes numericPairs b4354) = true := by
  rw [show mixedCheck b4354 = true from (numericMixedCheck_eq b4354).symm.trans (by decide +kernel : numericMixedCheck b4354 = true), Bool.true_or]

private theorem pass4354 : (mixedCheck b4354 || distinguishes numericPairs b4354 || distinguishes (singletonReturnSignature [10,15]) b4354) = true := by
  rw [baseline4354, Bool.true_or]

def b4355 : Bucket := ([3362, 321, 1049], [[6, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs4355 : b4355.2.all (fun w => decide (numericShortKey w = b4355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4355 : (mixedCheck b4355 || distinguishes numericPairs b4355) = true := by
  rw [show mixedCheck b4355 = true from (numericMixedCheck_eq b4355).symm.trans (by decide +kernel : numericMixedCheck b4355 = true), Bool.true_or]

private theorem pass4355 : (mixedCheck b4355 || distinguishes numericPairs b4355 || distinguishes (singletonReturnSignature [10,15]) b4355) = true := by
  rw [baseline4355, Bool.true_or]

def b4356 : Bucket := ([3362, 334, 1112], [[8, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4356 : b4356.2.all (fun w => decide (numericShortKey w = b4356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4356 : (mixedCheck b4356 || distinguishes numericPairs b4356) = true := by
  rw [show mixedCheck b4356 = true from (numericMixedCheck_eq b4356).symm.trans (by decide +kernel : numericMixedCheck b4356 = true), Bool.true_or]

private theorem pass4356 : (mixedCheck b4356 || distinguishes numericPairs b4356 || distinguishes (singletonReturnSignature [10,15]) b4356) = true := by
  rw [baseline4356, Bool.true_or]

def b4357 : Bucket := ([3362, 337, 1154], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4357 : b4357.2.all (fun w => decide (numericShortKey w = b4357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4357 : (mixedCheck b4357 || distinguishes numericPairs b4357) = true := by
  rw [show mixedCheck b4357 = true from (numericMixedCheck_eq b4357).symm.trans (by decide +kernel : numericMixedCheck b4357 = true), Bool.true_or]

private theorem pass4357 : (mixedCheck b4357 || distinguishes numericPairs b4357 || distinguishes (singletonReturnSignature [10,15]) b4357) = true := by
  rw [baseline4357, Bool.true_or]

def b4358 : Bucket := ([3364, 335, 1125], [[7, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4358 : b4358.2.all (fun w => decide (numericShortKey w = b4358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4358 : (mixedCheck b4358 || distinguishes numericPairs b4358) = true := by
  rw [show mixedCheck b4358 = true from (numericMixedCheck_eq b4358).symm.trans (by decide +kernel : numericMixedCheck b4358 = true), Bool.true_or]

private theorem pass4358 : (mixedCheck b4358 || distinguishes numericPairs b4358 || distinguishes (singletonReturnSignature [10,15]) b4358) = true := by
  rw [baseline4358, Bool.true_or]

def b4359 : Bucket := ([3365, 322, 1044], [[7, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4359 : b4359.2.all (fun w => decide (numericShortKey w = b4359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4359 : (mixedCheck b4359 || distinguishes numericPairs b4359) = true := by
  rw [show mixedCheck b4359 = true from (numericMixedCheck_eq b4359).symm.trans (by decide +kernel : numericMixedCheck b4359 = true), Bool.true_or]

private theorem pass4359 : (mixedCheck b4359 || distinguishes numericPairs b4359 || distinguishes (singletonReturnSignature [10,15]) b4359) = true := by
  rw [baseline4359, Bool.true_or]

def b4360 : Bucket := ([3365, 333, 1128], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4360 : b4360.2.all (fun w => decide (numericShortKey w = b4360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4360 : (mixedCheck b4360 || distinguishes numericPairs b4360) = true := by
  rw [show mixedCheck b4360 = true from (numericMixedCheck_eq b4360).symm.trans (by decide +kernel : numericMixedCheck b4360 = true), Bool.true_or]

private theorem pass4360 : (mixedCheck b4360 || distinguishes numericPairs b4360 || distinguishes (singletonReturnSignature [10,15]) b4360) = true := by
  rw [baseline4360, Bool.true_or]

def b4361 : Bucket := ([3365, 347, 1185], [[10, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4361 : b4361.2.all (fun w => decide (numericShortKey w = b4361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4361 : (mixedCheck b4361 || distinguishes numericPairs b4361) = true := by
  rw [show mixedCheck b4361 = true from (numericMixedCheck_eq b4361).symm.trans (by decide +kernel : numericMixedCheck b4361 = true), Bool.true_or]

private theorem pass4361 : (mixedCheck b4361 || distinguishes numericPairs b4361 || distinguishes (singletonReturnSignature [10,15]) b4361) = true := by
  rw [baseline4361, Bool.true_or]

def b4362 : Bucket := ([3365, 359, 1273], [[12, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4362 : b4362.2.all (fun w => decide (numericShortKey w = b4362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4362 : (mixedCheck b4362 || distinguishes numericPairs b4362) = true := by
  rw [show mixedCheck b4362 = true from (numericMixedCheck_eq b4362).symm.trans (by decide +kernel : numericMixedCheck b4362 = true), Bool.true_or]

private theorem pass4362 : (mixedCheck b4362 || distinguishes numericPairs b4362 || distinguishes (singletonReturnSignature [10,15]) b4362) = true := by
  rw [baseline4362, Bool.true_or]

def b4363 : Bucket := ([3367, 315, 1010], [[6, 5, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4363 : b4363.2.all (fun w => decide (numericShortKey w = b4363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4363 : (mixedCheck b4363 || distinguishes numericPairs b4363) = true := by
  rw [show mixedCheck b4363 = true from (numericMixedCheck_eq b4363).symm.trans (by decide +kernel : numericMixedCheck b4363 = true), Bool.true_or]

private theorem pass4363 : (mixedCheck b4363 || distinguishes numericPairs b4363 || distinguishes (singletonReturnSignature [10,15]) b4363) = true := by
  rw [baseline4363, Bool.true_or]

def b4364 : Bucket := ([3367, 354, 1251], [[12, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4364 : b4364.2.all (fun w => decide (numericShortKey w = b4364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4364 : (mixedCheck b4364 || distinguishes numericPairs b4364) = true := by
  rw [show mixedCheck b4364 = true from (numericMixedCheck_eq b4364).symm.trans (by decide +kernel : numericMixedCheck b4364 = true), Bool.true_or]

private theorem pass4364 : (mixedCheck b4364 || distinguishes numericPairs b4364 || distinguishes (singletonReturnSignature [10,15]) b4364) = true := by
  rw [baseline4364, Bool.true_or]

def b4365 : Bucket := ([3368, 327, 1077], [[7, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4365 : b4365.2.all (fun w => decide (numericShortKey w = b4365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4365 : (mixedCheck b4365 || distinguishes numericPairs b4365) = true := by
  rw [show mixedCheck b4365 = true from (numericMixedCheck_eq b4365).symm.trans (by decide +kernel : numericMixedCheck b4365 = true), Bool.true_or]

private theorem pass4365 : (mixedCheck b4365 || distinguishes numericPairs b4365 || distinguishes (singletonReturnSignature [10,15]) b4365) = true := by
  rw [baseline4365, Bool.true_or]

def b4366 : Bucket := ([3369, 327, 1091], [[8, 7, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs4366 : b4366.2.all (fun w => decide (numericShortKey w = b4366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4366 : (mixedCheck b4366 || distinguishes numericPairs b4366) = true := by
  rw [show mixedCheck b4366 = true from (numericMixedCheck_eq b4366).symm.trans (by decide +kernel : numericMixedCheck b4366 = true), Bool.true_or]

private theorem pass4366 : (mixedCheck b4366 || distinguishes numericPairs b4366 || distinguishes (singletonReturnSignature [10,15]) b4366) = true := by
  rw [baseline4366, Bool.true_or]

def b4367 : Bucket := ([3369, 330, 1117], [[7, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4367 : b4367.2.all (fun w => decide (numericShortKey w = b4367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4367 : (mixedCheck b4367 || distinguishes numericPairs b4367) = true := by
  rw [show mixedCheck b4367 = true from (numericMixedCheck_eq b4367).symm.trans (by decide +kernel : numericMixedCheck b4367 = true), Bool.true_or]

private theorem pass4367 : (mixedCheck b4367 || distinguishes numericPairs b4367 || distinguishes (singletonReturnSignature [10,15]) b4367) = true := by
  rw [baseline4367, Bool.true_or]

def b4368 : Bucket := ([3369, 336, 1153], [[8, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4368 : b4368.2.all (fun w => decide (numericShortKey w = b4368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4368 : (mixedCheck b4368 || distinguishes numericPairs b4368) = true := by
  rw [show mixedCheck b4368 = true from (numericMixedCheck_eq b4368).symm.trans (by decide +kernel : numericMixedCheck b4368 = true), Bool.true_or]

private theorem pass4368 : (mixedCheck b4368 || distinguishes numericPairs b4368 || distinguishes (singletonReturnSignature [10,15]) b4368) = true := by
  rw [baseline4368, Bool.true_or]

def b4369 : Bucket := ([3370, 312, 1013], [[8, 5, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs4369 : b4369.2.all (fun w => decide (numericShortKey w = b4369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4369 : (mixedCheck b4369 || distinguishes numericPairs b4369) = true := by
  rw [show mixedCheck b4369 = true from (numericMixedCheck_eq b4369).symm.trans (by decide +kernel : numericMixedCheck b4369 = true), Bool.true_or]

private theorem pass4369 : (mixedCheck b4369 || distinguishes numericPairs b4369 || distinguishes (singletonReturnSignature [10,15]) b4369) = true := by
  rw [baseline4369, Bool.true_or]

def b4370 : Bucket := ([3370, 321, 1049], [[7, 7, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs4370 : b4370.2.all (fun w => decide (numericShortKey w = b4370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4370 : (mixedCheck b4370 || distinguishes numericPairs b4370) = true := by
  rw [show mixedCheck b4370 = true from (numericMixedCheck_eq b4370).symm.trans (by decide +kernel : numericMixedCheck b4370 = true), Bool.true_or]

private theorem pass4370 : (mixedCheck b4370 || distinguishes numericPairs b4370 || distinguishes (singletonReturnSignature [10,15]) b4370) = true := by
  rw [baseline4370, Bool.true_or]

def b4371 : Bucket := ([3370, 345, 1162], [[10, 10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4371 : b4371.2.all (fun w => decide (numericShortKey w = b4371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4371 : (mixedCheck b4371 || distinguishes numericPairs b4371) = true := by
  rw [show mixedCheck b4371 = true from (numericMixedCheck_eq b4371).symm.trans (by decide +kernel : numericMixedCheck b4371 = true), Bool.true_or]

private theorem pass4371 : (mixedCheck b4371 || distinguishes numericPairs b4371 || distinguishes (singletonReturnSignature [10,15]) b4371) = true := by
  rw [baseline4371, Bool.true_or]

def b4372 : Bucket := ([3371, 311, 1000], [[7, 6, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs4372 : b4372.2.all (fun w => decide (numericShortKey w = b4372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4372 : (mixedCheck b4372 || distinguishes numericPairs b4372) = true := by
  rw [show mixedCheck b4372 = true from (numericMixedCheck_eq b4372).symm.trans (by decide +kernel : numericMixedCheck b4372 = true), Bool.true_or]

private theorem pass4372 : (mixedCheck b4372 || distinguishes numericPairs b4372 || distinguishes (singletonReturnSignature [10,15]) b4372) = true := by
  rw [baseline4372, Bool.true_or]

def b4373 : Bucket := ([3371, 333, 1097], [[6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4373 : b4373.2.all (fun w => decide (numericShortKey w = b4373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4373 : (mixedCheck b4373 || distinguishes numericPairs b4373) = true := by
  rw [show mixedCheck b4373 = true from (numericMixedCheck_eq b4373).symm.trans (by decide +kernel : numericMixedCheck b4373 = true), Bool.true_or]

private theorem pass4373 : (mixedCheck b4373 || distinguishes numericPairs b4373 || distinguishes (singletonReturnSignature [10,15]) b4373) = true := by
  rw [baseline4373, Bool.true_or]

def b4374 : Bucket := ([3372, 324, 1102], [[9, 4, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs4374 : b4374.2.all (fun w => decide (numericShortKey w = b4374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4374 : (mixedCheck b4374 || distinguishes numericPairs b4374) = true := by
  rw [show mixedCheck b4374 = true from (numericMixedCheck_eq b4374).symm.trans (by decide +kernel : numericMixedCheck b4374 = true), Bool.true_or]

private theorem pass4374 : (mixedCheck b4374 || distinguishes numericPairs b4374 || distinguishes (singletonReturnSignature [10,15]) b4374) = true := by
  rw [baseline4374, Bool.true_or]

def b4375 : Bucket := ([3372, 325, 1066], [[6, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4375 : b4375.2.all (fun w => decide (numericShortKey w = b4375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4375 : (mixedCheck b4375 || distinguishes numericPairs b4375) = true := by
  rw [show mixedCheck b4375 = true from (numericMixedCheck_eq b4375).symm.trans (by decide +kernel : numericMixedCheck b4375 = true), Bool.true_or]

private theorem pass4375 : (mixedCheck b4375 || distinguishes numericPairs b4375 || distinguishes (singletonReturnSignature [10,15]) b4375) = true := by
  rw [baseline4375, Bool.true_or]

def b4376 : Bucket := ([3373, 346, 1174], [[11, 10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4376 : b4376.2.all (fun w => decide (numericShortKey w = b4376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4376 : (mixedCheck b4376 || distinguishes numericPairs b4376) = true := by
  rw [show mixedCheck b4376 = true from (numericMixedCheck_eq b4376).symm.trans (by decide +kernel : numericMixedCheck b4376 = true), Bool.true_or]

private theorem pass4376 : (mixedCheck b4376 || distinguishes numericPairs b4376 || distinguishes (singletonReturnSignature [10,15]) b4376) = true := by
  rw [baseline4376, Bool.true_or]

def b4377 : Bucket := ([3374, 315, 1031], [[6, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs4377 : b4377.2.all (fun w => decide (numericShortKey w = b4377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4377 : (mixedCheck b4377 || distinguishes numericPairs b4377) = true := by
  rw [show mixedCheck b4377 = true from (numericMixedCheck_eq b4377).symm.trans (by decide +kernel : numericMixedCheck b4377 = true), Bool.true_or]

private theorem pass4377 : (mixedCheck b4377 || distinguishes numericPairs b4377 || distinguishes (singletonReturnSignature [10,15]) b4377) = true := by
  rw [baseline4377, Bool.true_or]

def b4378 : Bucket := ([3374, 342, 1196], [[10, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4378 : b4378.2.all (fun w => decide (numericShortKey w = b4378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4378 : (mixedCheck b4378 || distinguishes numericPairs b4378) = true := by
  rw [show mixedCheck b4378 = true from (numericMixedCheck_eq b4378).symm.trans (by decide +kernel : numericMixedCheck b4378 = true), Bool.true_or]

private theorem pass4378 : (mixedCheck b4378 || distinguishes numericPairs b4378 || distinguishes (singletonReturnSignature [10,15]) b4378) = true := by
  rw [baseline4378, Bool.true_or]

def b4379 : Bucket := ([3375, 360, 1273], [[13, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4379 : b4379.2.all (fun w => decide (numericShortKey w = b4379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4379 : (mixedCheck b4379 || distinguishes numericPairs b4379) = true := by
  rw [show mixedCheck b4379 = true from (numericMixedCheck_eq b4379).symm.trans (by decide +kernel : numericMixedCheck b4379 = true), Bool.true_or]

private theorem pass4379 : (mixedCheck b4379 || distinguishes numericPairs b4379 || distinguishes (singletonReturnSignature [10,15]) b4379) = true := by
  rw [baseline4379, Bool.true_or]

def b4380 : Bucket := ([3376, 359, 1243], [[13, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4380 : b4380.2.all (fun w => decide (numericShortKey w = b4380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4380 : (mixedCheck b4380 || distinguishes numericPairs b4380) = true := by
  rw [show mixedCheck b4380 = true from (numericMixedCheck_eq b4380).symm.trans (by decide +kernel : numericMixedCheck b4380 = true), Bool.true_or]

private theorem pass4380 : (mixedCheck b4380 || distinguishes numericPairs b4380 || distinguishes (singletonReturnSignature [10,15]) b4380) = true := by
  rw [baseline4380, Bool.true_or]

def b4381 : Bucket := ([3377, 321, 1076], [[7, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4381 : b4381.2.all (fun w => decide (numericShortKey w = b4381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4381 : (mixedCheck b4381 || distinguishes numericPairs b4381) = true := by
  rw [show mixedCheck b4381 = true from (numericMixedCheck_eq b4381).symm.trans (by decide +kernel : numericMixedCheck b4381 = true), Bool.true_or]

private theorem pass4381 : (mixedCheck b4381 || distinguishes numericPairs b4381 || distinguishes (singletonReturnSignature [10,15]) b4381) = true := by
  rw [baseline4381, Bool.true_or]

def b4382 : Bucket := ([3377, 322, 1082], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4382 : b4382.2.all (fun w => decide (numericShortKey w = b4382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4382 : (mixedCheck b4382 || distinguishes numericPairs b4382) = true := by
  rw [show mixedCheck b4382 = true from (numericMixedCheck_eq b4382).symm.trans (by decide +kernel : numericMixedCheck b4382 = true), Bool.true_or]

private theorem pass4382 : (mixedCheck b4382 || distinguishes numericPairs b4382 || distinguishes (singletonReturnSignature [10,15]) b4382) = true := by
  rw [baseline4382, Bool.true_or]

def b4383 : Bucket := ([3377, 324, 1067], [[6, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4383 : b4383.2.all (fun w => decide (numericShortKey w = b4383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4383 : (mixedCheck b4383 || distinguishes numericPairs b4383) = true := by
  rw [show mixedCheck b4383 = true from (numericMixedCheck_eq b4383).symm.trans (by decide +kernel : numericMixedCheck b4383 = true), Bool.true_or]

private theorem pass4383 : (mixedCheck b4383 || distinguishes numericPairs b4383 || distinguishes (singletonReturnSignature [10,15]) b4383) = true := by
  rw [baseline4383, Bool.true_or]

def b4384 : Bucket := ([3377, 335, 1103], [[7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4384 : b4384.2.all (fun w => decide (numericShortKey w = b4384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4384 : (mixedCheck b4384 || distinguishes numericPairs b4384) = true := by
  rw [show mixedCheck b4384 = true from (numericMixedCheck_eq b4384).symm.trans (by decide +kernel : numericMixedCheck b4384 = true), Bool.true_or]

private theorem pass4384 : (mixedCheck b4384 || distinguishes numericPairs b4384 || distinguishes (singletonReturnSignature [10,15]) b4384) = true := by
  rw [baseline4384, Bool.true_or]

def b4385 : Bucket := ([3377, 335, 1105], [[6, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4385 : b4385.2.all (fun w => decide (numericShortKey w = b4385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4385 : (mixedCheck b4385 || distinguishes numericPairs b4385) = true := by
  rw [show mixedCheck b4385 = true from (numericMixedCheck_eq b4385).symm.trans (by decide +kernel : numericMixedCheck b4385 = true), Bool.true_or]

private theorem pass4385 : (mixedCheck b4385 || distinguishes numericPairs b4385 || distinguishes (singletonReturnSignature [10,15]) b4385) = true := by
  rw [baseline4385, Bool.true_or]

def b4386 : Bucket := ([3377, 352, 1232], [[10, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4386 : b4386.2.all (fun w => decide (numericShortKey w = b4386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4386 : (mixedCheck b4386 || distinguishes numericPairs b4386) = true := by
  rw [show mixedCheck b4386 = true from (numericMixedCheck_eq b4386).symm.trans (by decide +kernel : numericMixedCheck b4386 = true), Bool.true_or]

private theorem pass4386 : (mixedCheck b4386 || distinguishes numericPairs b4386 || distinguishes (singletonReturnSignature [10,15]) b4386) = true := by
  rw [baseline4386, Bool.true_or]

def b4387 : Bucket := ([3378, 320, 1055], [[8, 8, 6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs4387 : b4387.2.all (fun w => decide (numericShortKey w = b4387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4387 : (mixedCheck b4387 || distinguishes numericPairs b4387) = true := by
  rw [show mixedCheck b4387 = true from (numericMixedCheck_eq b4387).symm.trans (by decide +kernel : numericMixedCheck b4387 = true), Bool.true_or]

private theorem pass4387 : (mixedCheck b4387 || distinguishes numericPairs b4387 || distinguishes (singletonReturnSignature [10,15]) b4387) = true := by
  rw [baseline4387, Bool.true_or]

def b4388 : Bucket := ([3378, 325, 1071], [[6, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4388 : b4388.2.all (fun w => decide (numericShortKey w = b4388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4388 : (mixedCheck b4388 || distinguishes numericPairs b4388) = true := by
  rw [show mixedCheck b4388 = true from (numericMixedCheck_eq b4388).symm.trans (by decide +kernel : numericMixedCheck b4388 = true), Bool.true_or]

private theorem pass4388 : (mixedCheck b4388 || distinguishes numericPairs b4388 || distinguishes (singletonReturnSignature [10,15]) b4388) = true := by
  rw [baseline4388, Bool.true_or]

def b4389 : Bucket := ([3378, 335, 1139], [[7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4389 : b4389.2.all (fun w => decide (numericShortKey w = b4389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4389 : (mixedCheck b4389 || distinguishes numericPairs b4389) = true := by
  rw [show mixedCheck b4389 = true from (numericMixedCheck_eq b4389).symm.trans (by decide +kernel : numericMixedCheck b4389 = true), Bool.true_or]

private theorem pass4389 : (mixedCheck b4389 || distinguishes numericPairs b4389 || distinguishes (singletonReturnSignature [10,15]) b4389) = true := by
  rw [baseline4389, Bool.true_or]

def b4390 : Bucket := ([3379, 321, 1031], [[8, 8, 5, 3, 3, 3, 3, 2], [8, 8, 7, 3, 3, 2, 2, 2]])

private theorem hs4390 : b4390.2.all (fun w => decide (numericShortKey w = b4390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4390 : (mixedCheck b4390 || distinguishes numericPairs b4390) = true := by
  rw [show mixedCheck b4390 = true from (numericMixedCheck_eq b4390).symm.trans (by decide +kernel : numericMixedCheck b4390 = true), Bool.true_or]

private theorem pass4390 : (mixedCheck b4390 || distinguishes numericPairs b4390 || distinguishes (singletonReturnSignature [10,15]) b4390) = true := by
  rw [baseline4390, Bool.true_or]

def b4391 : Bucket := ([3380, 318, 1031], [[7, 7, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs4391 : b4391.2.all (fun w => decide (numericShortKey w = b4391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4391 : (mixedCheck b4391 || distinguishes numericPairs b4391) = true := by
  rw [show mixedCheck b4391 = true from (numericMixedCheck_eq b4391).symm.trans (by decide +kernel : numericMixedCheck b4391 = true), Bool.true_or]

private theorem pass4391 : (mixedCheck b4391 || distinguishes numericPairs b4391 || distinguishes (singletonReturnSignature [10,15]) b4391) = true := by
  rw [baseline4391, Bool.true_or]

def b4392 : Bucket := ([3380, 340, 1162], [[7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4392 : b4392.2.all (fun w => decide (numericShortKey w = b4392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4392 : (mixedCheck b4392 || distinguishes numericPairs b4392) = true := by
  rw [show mixedCheck b4392 = true from (numericMixedCheck_eq b4392).symm.trans (by decide +kernel : numericMixedCheck b4392 = true), Bool.true_or]

private theorem pass4392 : (mixedCheck b4392 || distinguishes numericPairs b4392 || distinguishes (singletonReturnSignature [10,15]) b4392) = true := by
  rw [baseline4392, Bool.true_or]

def b4393 : Bucket := ([3380, 344, 1200], [[11, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4393 : b4393.2.all (fun w => decide (numericShortKey w = b4393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4393 : (mixedCheck b4393 || distinguishes numericPairs b4393) = true := by
  rw [show mixedCheck b4393 = true from (numericMixedCheck_eq b4393).symm.trans (by decide +kernel : numericMixedCheck b4393 = true), Bool.true_or]

private theorem pass4393 : (mixedCheck b4393 || distinguishes numericPairs b4393 || distinguishes (singletonReturnSignature [10,15]) b4393) = true := by
  rw [baseline4393, Bool.true_or]

def b4394 : Bucket := ([3380, 351, 1249], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4394 : b4394.2.all (fun w => decide (numericShortKey w = b4394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4394 : (mixedCheck b4394 || distinguishes numericPairs b4394) = true := by
  rw [show mixedCheck b4394 = true from (numericMixedCheck_eq b4394).symm.trans (by decide +kernel : numericMixedCheck b4394 = true), Bool.true_or]

private theorem pass4394 : (mixedCheck b4394 || distinguishes numericPairs b4394 || distinguishes (singletonReturnSignature [10,15]) b4394) = true := by
  rw [baseline4394, Bool.true_or]

def b4395 : Bucket := ([3381, 333, 1133], [[10, 4, 4, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4395 : b4395.2.all (fun w => decide (numericShortKey w = b4395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4395 : (mixedCheck b4395 || distinguishes numericPairs b4395) = true := by
  rw [show mixedCheck b4395 = true from (numericMixedCheck_eq b4395).symm.trans (by decide +kernel : numericMixedCheck b4395 = true), Bool.true_or]

private theorem pass4395 : (mixedCheck b4395 || distinguishes numericPairs b4395 || distinguishes (singletonReturnSignature [10,15]) b4395) = true := by
  rw [baseline4395, Bool.true_or]

def b4396 : Bucket := ([3381, 342, 1153], [[8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4396 : b4396.2.all (fun w => decide (numericShortKey w = b4396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4396 : (mixedCheck b4396 || distinguishes numericPairs b4396) = true := by
  rw [show mixedCheck b4396 = true from (numericMixedCheck_eq b4396).symm.trans (by decide +kernel : numericMixedCheck b4396 = true), Bool.true_or]

private theorem pass4396 : (mixedCheck b4396 || distinguishes numericPairs b4396 || distinguishes (singletonReturnSignature [10,15]) b4396) = true := by
  rw [baseline4396, Bool.true_or]

def b4397 : Bucket := ([3382, 319, 1043], [[6, 6, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs4397 : b4397.2.all (fun w => decide (numericShortKey w = b4397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4397 : (mixedCheck b4397 || distinguishes numericPairs b4397) = true := by
  rw [show mixedCheck b4397 = true from (numericMixedCheck_eq b4397).symm.trans (by decide +kernel : numericMixedCheck b4397 = true), Bool.true_or]

private theorem pass4397 : (mixedCheck b4397 || distinguishes numericPairs b4397 || distinguishes (singletonReturnSignature [10,15]) b4397) = true := by
  rw [baseline4397, Bool.true_or]

def b4398 : Bucket := ([3382, 341, 1168], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4398 : b4398.2.all (fun w => decide (numericShortKey w = b4398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4398 : (mixedCheck b4398 || distinguishes numericPairs b4398) = true := by
  rw [show mixedCheck b4398 = true from (numericMixedCheck_eq b4398).symm.trans (by decide +kernel : numericMixedCheck b4398 = true), Bool.true_or]

private theorem pass4398 : (mixedCheck b4398 || distinguishes numericPairs b4398 || distinguishes (singletonReturnSignature [10,15]) b4398) = true := by
  rw [baseline4398, Bool.true_or]

def b4399 : Bucket := ([3383, 312, 1004], [[6, 6, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs4399 : b4399.2.all (fun w => decide (numericShortKey w = b4399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4399 : (mixedCheck b4399 || distinguishes numericPairs b4399) = true := by
  rw [show mixedCheck b4399 = true from (numericMixedCheck_eq b4399).symm.trans (by decide +kernel : numericMixedCheck b4399 = true), Bool.true_or]

private theorem pass4399 : (mixedCheck b4399 || distinguishes numericPairs b4399 || distinguishes (singletonReturnSignature [10,15]) b4399) = true := by
  rw [baseline4399, Bool.true_or]

def b4400 : Bucket := ([3383, 333, 1121], [[6, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4400 : b4400.2.all (fun w => decide (numericShortKey w = b4400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4400 : (mixedCheck b4400 || distinguishes numericPairs b4400) = true := by
  rw [show mixedCheck b4400 = true from (numericMixedCheck_eq b4400).symm.trans (by decide +kernel : numericMixedCheck b4400 = true), Bool.true_or]

private theorem pass4400 : (mixedCheck b4400 || distinguishes numericPairs b4400 || distinguishes (singletonReturnSignature [10,15]) b4400) = true := by
  rw [baseline4400, Bool.true_or]

def b4401 : Bucket := ([3383, 335, 1137], [[7, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4401 : b4401.2.all (fun w => decide (numericShortKey w = b4401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4401 : (mixedCheck b4401 || distinguishes numericPairs b4401) = true := by
  rw [show mixedCheck b4401 = true from (numericMixedCheck_eq b4401).symm.trans (by decide +kernel : numericMixedCheck b4401 = true), Bool.true_or]

private theorem pass4401 : (mixedCheck b4401 || distinguishes numericPairs b4401 || distinguishes (singletonReturnSignature [10,15]) b4401) = true := by
  rw [baseline4401, Bool.true_or]

def b4402 : Bucket := ([3383, 338, 1154], [[7, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4402 : b4402.2.all (fun w => decide (numericShortKey w = b4402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4402 : (mixedCheck b4402 || distinguishes numericPairs b4402) = true := by
  rw [show mixedCheck b4402 = true from (numericMixedCheck_eq b4402).symm.trans (by decide +kernel : numericMixedCheck b4402 = true), Bool.true_or]

private theorem pass4402 : (mixedCheck b4402 || distinguishes numericPairs b4402 || distinguishes (singletonReturnSignature [10,15]) b4402) = true := by
  rw [baseline4402, Bool.true_or]

def b4403 : Bucket := ([3384, 331, 1140], [[9, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4403 : b4403.2.all (fun w => decide (numericShortKey w = b4403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4403 : (mixedCheck b4403 || distinguishes numericPairs b4403) = true := by
  rw [show mixedCheck b4403 = true from (numericMixedCheck_eq b4403).symm.trans (by decide +kernel : numericMixedCheck b4403 = true), Bool.true_or]

private theorem pass4403 : (mixedCheck b4403 || distinguishes numericPairs b4403 || distinguishes (singletonReturnSignature [10,15]) b4403) = true := by
  rw [baseline4403, Bool.true_or]

def b4404 : Bucket := ([3385, 313, 1007], [[6, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs4404 : b4404.2.all (fun w => decide (numericShortKey w = b4404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4404 : (mixedCheck b4404 || distinguishes numericPairs b4404) = true := by
  rw [show mixedCheck b4404 = true from (numericMixedCheck_eq b4404).symm.trans (by decide +kernel : numericMixedCheck b4404 = true), Bool.true_or]

private theorem pass4404 : (mixedCheck b4404 || distinguishes numericPairs b4404 || distinguishes (singletonReturnSignature [10,15]) b4404) = true := by
  rw [baseline4404, Bool.true_or]

def b4405 : Bucket := ([3385, 318, 1036], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4405 : b4405.2.all (fun w => decide (numericShortKey w = b4405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4405 : (mixedCheck b4405 || distinguishes numericPairs b4405) = true := by
  rw [show mixedCheck b4405 = true from (numericMixedCheck_eq b4405).symm.trans (by decide +kernel : numericMixedCheck b4405 = true), Bool.true_or]

private theorem pass4405 : (mixedCheck b4405 || distinguishes numericPairs b4405 || distinguishes (singletonReturnSignature [10,15]) b4405) = true := by
  rw [baseline4405, Bool.true_or]

def b4406 : Bucket := ([3385, 318, 1046], [[8, 8, 7, 4, 4, 1, 1, 1, 1]])

private theorem hs4406 : b4406.2.all (fun w => decide (numericShortKey w = b4406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4406 : (mixedCheck b4406 || distinguishes numericPairs b4406) = true := by
  rw [show mixedCheck b4406 = true from (numericMixedCheck_eq b4406).symm.trans (by decide +kernel : numericMixedCheck b4406 = true), Bool.true_or]

private theorem pass4406 : (mixedCheck b4406 || distinguishes numericPairs b4406 || distinguishes (singletonReturnSignature [10,15]) b4406) = true := by
  rw [baseline4406, Bool.true_or]

def b4407 : Bucket := ([3385, 335, 1115], [[7, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4407 : b4407.2.all (fun w => decide (numericShortKey w = b4407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4407 : (mixedCheck b4407 || distinguishes numericPairs b4407) = true := by
  rw [show mixedCheck b4407 = true from (numericMixedCheck_eq b4407).symm.trans (by decide +kernel : numericMixedCheck b4407 = true), Bool.true_or]

private theorem pass4407 : (mixedCheck b4407 || distinguishes numericPairs b4407 || distinguishes (singletonReturnSignature [10,15]) b4407) = true := by
  rw [baseline4407, Bool.true_or]

def b4408 : Bucket := ([3385, 345, 1165], [[9, 9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4408 : b4408.2.all (fun w => decide (numericShortKey w = b4408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4408 : (mixedCheck b4408 || distinguishes numericPairs b4408) = true := by
  rw [show mixedCheck b4408 = true from (numericMixedCheck_eq b4408).symm.trans (by decide +kernel : numericMixedCheck b4408 = true), Bool.true_or]

private theorem pass4408 : (mixedCheck b4408 || distinguishes numericPairs b4408 || distinguishes (singletonReturnSignature [10,15]) b4408) = true := by
  rw [baseline4408, Bool.true_or]

def b4409 : Bucket := ([3385, 351, 1255], [[10, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4409 : b4409.2.all (fun w => decide (numericShortKey w = b4409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4409 : (mixedCheck b4409 || distinguishes numericPairs b4409) = true := by
  rw [show mixedCheck b4409 = true from (numericMixedCheck_eq b4409).symm.trans (by decide +kernel : numericMixedCheck b4409 = true), Bool.true_or]

private theorem pass4409 : (mixedCheck b4409 || distinguishes numericPairs b4409 || distinguishes (singletonReturnSignature [10,15]) b4409) = true := by
  rw [baseline4409, Bool.true_or]

def b4410 : Bucket := ([3386, 358, 1244], [[12, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4410 : b4410.2.all (fun w => decide (numericShortKey w = b4410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4410 : (mixedCheck b4410 || distinguishes numericPairs b4410) = true := by
  rw [show mixedCheck b4410 = true from (numericMixedCheck_eq b4410).symm.trans (by decide +kernel : numericMixedCheck b4410 = true), Bool.true_or]

private theorem pass4410 : (mixedCheck b4410 || distinguishes numericPairs b4410 || distinguishes (singletonReturnSignature [10,15]) b4410) = true := by
  rw [baseline4410, Bool.true_or]

def b4411 : Bucket := ([3387, 311, 1002], [[6, 6, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs4411 : b4411.2.all (fun w => decide (numericShortKey w = b4411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4411 : (mixedCheck b4411 || distinguishes numericPairs b4411) = true := by
  rw [show mixedCheck b4411 = true from (numericMixedCheck_eq b4411).symm.trans (by decide +kernel : numericMixedCheck b4411 = true), Bool.true_or]

private theorem pass4411 : (mixedCheck b4411 || distinguishes numericPairs b4411 || distinguishes (singletonReturnSignature [10,15]) b4411) = true := by
  rw [baseline4411, Bool.true_or]

def b4412 : Bucket := ([3387, 319, 1043], [[6, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs4412 : b4412.2.all (fun w => decide (numericShortKey w = b4412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4412 : (mixedCheck b4412 || distinguishes numericPairs b4412) = true := by
  rw [show mixedCheck b4412 = true from (numericMixedCheck_eq b4412).symm.trans (by decide +kernel : numericMixedCheck b4412 = true), Bool.true_or]

private theorem pass4412 : (mixedCheck b4412 || distinguishes numericPairs b4412 || distinguishes (singletonReturnSignature [10,15]) b4412) = true := by
  rw [baseline4412, Bool.true_or]

def b4413 : Bucket := ([3387, 330, 1089], [[6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4413 : b4413.2.all (fun w => decide (numericShortKey w = b4413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4413 : (mixedCheck b4413 || distinguishes numericPairs b4413) = true := by
  rw [show mixedCheck b4413 = true from (numericMixedCheck_eq b4413).symm.trans (by decide +kernel : numericMixedCheck b4413 = true), Bool.true_or]

private theorem pass4413 : (mixedCheck b4413 || distinguishes numericPairs b4413 || distinguishes (singletonReturnSignature [10,15]) b4413) = true := by
  rw [baseline4413, Bool.true_or]

def b4414 : Bucket := ([3388, 317, 1014], [[7, 5, 5, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs4414 : b4414.2.all (fun w => decide (numericShortKey w = b4414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4414 : (mixedCheck b4414 || distinguishes numericPairs b4414) = true := by
  rw [show mixedCheck b4414 = true from (numericMixedCheck_eq b4414).symm.trans (by decide +kernel : numericMixedCheck b4414 = true), Bool.true_or]

private theorem pass4414 : (mixedCheck b4414 || distinguishes numericPairs b4414 || distinguishes (singletonReturnSignature [10,15]) b4414) = true := by
  rw [baseline4414, Bool.true_or]

def b4415 : Bucket := ([3388, 318, 1037], [[8, 8, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs4415 : b4415.2.all (fun w => decide (numericShortKey w = b4415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4415 : (mixedCheck b4415 || distinguishes numericPairs b4415) = true := by
  rw [show mixedCheck b4415 = true from (numericMixedCheck_eq b4415).symm.trans (by decide +kernel : numericMixedCheck b4415 = true), Bool.true_or]

private theorem pass4415 : (mixedCheck b4415 || distinguishes numericPairs b4415 || distinguishes (singletonReturnSignature [10,15]) b4415) = true := by
  rw [baseline4415, Bool.true_or]

def b4416 : Bucket := ([3388, 335, 1123], [[7, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4416 : b4416.2.all (fun w => decide (numericShortKey w = b4416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4416 : (mixedCheck b4416 || distinguishes numericPairs b4416) = true := by
  rw [show mixedCheck b4416 = true from (numericMixedCheck_eq b4416).symm.trans (by decide +kernel : numericMixedCheck b4416 = true), Bool.true_or]

private theorem pass4416 : (mixedCheck b4416 || distinguishes numericPairs b4416 || distinguishes (singletonReturnSignature [10,15]) b4416) = true := by
  rw [baseline4416, Bool.true_or]

def b4417 : Bucket := ([3390, 325, 1106], [[9, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs4417 : b4417.2.all (fun w => decide (numericShortKey w = b4417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4417 : (mixedCheck b4417 || distinguishes numericPairs b4417) = true := by
  rw [show mixedCheck b4417 = true from (numericMixedCheck_eq b4417).symm.trans (by decide +kernel : numericMixedCheck b4417 = true), Bool.true_or]

private theorem pass4417 : (mixedCheck b4417 || distinguishes numericPairs b4417 || distinguishes (singletonReturnSignature [10,15]) b4417) = true := by
  rw [baseline4417, Bool.true_or]

def b4418 : Bucket := ([3390, 333, 1150], [[8, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4418 : b4418.2.all (fun w => decide (numericShortKey w = b4418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4418 : (mixedCheck b4418 || distinguishes numericPairs b4418) = true := by
  rw [show mixedCheck b4418 = true from (numericMixedCheck_eq b4418).symm.trans (by decide +kernel : numericMixedCheck b4418 = true), Bool.true_or]

private theorem pass4418 : (mixedCheck b4418 || distinguishes numericPairs b4418 || distinguishes (singletonReturnSignature [10,15]) b4418) = true := by
  rw [baseline4418, Bool.true_or]

def b4419 : Bucket := ([3390, 336, 1138], [[7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4419 : b4419.2.all (fun w => decide (numericShortKey w = b4419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4419 : (mixedCheck b4419 || distinguishes numericPairs b4419) = true := by
  rw [show mixedCheck b4419 = true from (numericMixedCheck_eq b4419).symm.trans (by decide +kernel : numericMixedCheck b4419 = true), Bool.true_or]

private theorem pass4419 : (mixedCheck b4419 || distinguishes numericPairs b4419 || distinguishes (singletonReturnSignature [10,15]) b4419) = true := by
  rw [baseline4419, Bool.true_or]

def b4420 : Bucket := ([3390, 338, 1116], [[9, 9, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4420 : b4420.2.all (fun w => decide (numericShortKey w = b4420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4420 : (mixedCheck b4420 || distinguishes numericPairs b4420) = true := by
  rw [show mixedCheck b4420 = true from (numericMixedCheck_eq b4420).symm.trans (by decide +kernel : numericMixedCheck b4420 = true), Bool.true_or]

private theorem pass4420 : (mixedCheck b4420 || distinguishes numericPairs b4420 || distinguishes (singletonReturnSignature [10,15]) b4420) = true := by
  rw [baseline4420, Bool.true_or]

def b4421 : Bucket := ([3390, 339, 1174], [[10, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4421 : b4421.2.all (fun w => decide (numericShortKey w = b4421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4421 : (mixedCheck b4421 || distinguishes numericPairs b4421) = true := by
  rw [show mixedCheck b4421 = true from (numericMixedCheck_eq b4421).symm.trans (by decide +kernel : numericMixedCheck b4421 = true), Bool.true_or]

private theorem pass4421 : (mixedCheck b4421 || distinguishes numericPairs b4421 || distinguishes (singletonReturnSignature [10,15]) b4421) = true := by
  rw [baseline4421, Bool.true_or]

def b4422 : Bucket := ([3391, 333, 1117], [[6, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4422 : b4422.2.all (fun w => decide (numericShortKey w = b4422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4422 : (mixedCheck b4422 || distinguishes numericPairs b4422) = true := by
  rw [show mixedCheck b4422 = true from (numericMixedCheck_eq b4422).symm.trans (by decide +kernel : numericMixedCheck b4422 = true), Bool.true_or]

private theorem pass4422 : (mixedCheck b4422 || distinguishes numericPairs b4422 || distinguishes (singletonReturnSignature [10,15]) b4422) = true := by
  rw [baseline4422, Bool.true_or]

def b4423 : Bucket := ([3391, 346, 1198], [[9, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4423 : b4423.2.all (fun w => decide (numericShortKey w = b4423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4423 : (mixedCheck b4423 || distinguishes numericPairs b4423) = true := by
  rw [show mixedCheck b4423 = true from (numericMixedCheck_eq b4423).symm.trans (by decide +kernel : numericMixedCheck b4423 = true), Bool.true_or]

private theorem pass4423 : (mixedCheck b4423 || distinguishes numericPairs b4423 || distinguishes (singletonReturnSignature [10,15]) b4423) = true := by
  rw [baseline4423, Bool.true_or]

def b4424 : Bucket := ([3391, 347, 1212], [[10, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4424 : b4424.2.all (fun w => decide (numericShortKey w = b4424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4424 : (mixedCheck b4424 || distinguishes numericPairs b4424) = true := by
  rw [show mixedCheck b4424 = true from (numericMixedCheck_eq b4424).symm.trans (by decide +kernel : numericMixedCheck b4424 = true), Bool.true_or]

private theorem pass4424 : (mixedCheck b4424 || distinguishes numericPairs b4424 || distinguishes (singletonReturnSignature [10,15]) b4424) = true := by
  rw [baseline4424, Bool.true_or]

def b4425 : Bucket := ([3391, 353, 1219], [[10, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4425 : b4425.2.all (fun w => decide (numericShortKey w = b4425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4425 : (mixedCheck b4425 || distinguishes numericPairs b4425) = true := by
  rw [show mixedCheck b4425 = true from (numericMixedCheck_eq b4425).symm.trans (by decide +kernel : numericMixedCheck b4425 = true), Bool.true_or]

private theorem pass4425 : (mixedCheck b4425 || distinguishes numericPairs b4425 || distinguishes (singletonReturnSignature [10,15]) b4425) = true := by
  rw [baseline4425, Bool.true_or]

def b4426 : Bucket := ([3392, 328, 1069], [[6, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4426 : b4426.2.all (fun w => decide (numericShortKey w = b4426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4426 : (mixedCheck b4426 || distinguishes numericPairs b4426) = true := by
  rw [show mixedCheck b4426 = true from (numericMixedCheck_eq b4426).symm.trans (by decide +kernel : numericMixedCheck b4426 = true), Bool.true_or]

private theorem pass4426 : (mixedCheck b4426 || distinguishes numericPairs b4426 || distinguishes (singletonReturnSignature [10,15]) b4426) = true := by
  rw [baseline4426, Bool.true_or]

def b4427 : Bucket := ([3393, 316, 1035], [[6, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs4427 : b4427.2.all (fun w => decide (numericShortKey w = b4427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4427 : (mixedCheck b4427 || distinguishes numericPairs b4427) = true := by
  rw [show mixedCheck b4427 = true from (numericMixedCheck_eq b4427).symm.trans (by decide +kernel : numericMixedCheck b4427 = true), Bool.true_or]

private theorem pass4427 : (mixedCheck b4427 || distinguishes numericPairs b4427 || distinguishes (singletonReturnSignature [10,15]) b4427) = true := by
  rw [baseline4427, Bool.true_or]

def b4428 : Bucket := ([3393, 318, 1044], [[6, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4428 : b4428.2.all (fun w => decide (numericShortKey w = b4428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4428 : (mixedCheck b4428 || distinguishes numericPairs b4428) = true := by
  rw [show mixedCheck b4428 = true from (numericMixedCheck_eq b4428).symm.trans (by decide +kernel : numericMixedCheck b4428 = true), Bool.true_or]

private theorem pass4428 : (mixedCheck b4428 || distinguishes numericPairs b4428 || distinguishes (singletonReturnSignature [10,15]) b4428) = true := by
  rw [baseline4428, Bool.true_or]

def b4429 : Bucket := ([3393, 327, 1083], [[6, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4429 : b4429.2.all (fun w => decide (numericShortKey w = b4429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4429 : (mixedCheck b4429 || distinguishes numericPairs b4429) = true := by
  rw [show mixedCheck b4429 = true from (numericMixedCheck_eq b4429).symm.trans (by decide +kernel : numericMixedCheck b4429 = true), Bool.true_or]

private theorem pass4429 : (mixedCheck b4429 || distinguishes numericPairs b4429 || distinguishes (singletonReturnSignature [10,15]) b4429) = true := by
  rw [baseline4429, Bool.true_or]

def b4430 : Bucket := ([3393, 331, 1097], [[6, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4430 : b4430.2.all (fun w => decide (numericShortKey w = b4430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4430 : (mixedCheck b4430 || distinguishes numericPairs b4430) = true := by
  rw [show mixedCheck b4430 = true from (numericMixedCheck_eq b4430).symm.trans (by decide +kernel : numericMixedCheck b4430 = true), Bool.true_or]

private theorem pass4430 : (mixedCheck b4430 || distinguishes numericPairs b4430 || distinguishes (singletonReturnSignature [10,15]) b4430) = true := by
  rw [baseline4430, Bool.true_or]

def b4431 : Bucket := ([3393, 336, 1128], [[6, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4431 : b4431.2.all (fun w => decide (numericShortKey w = b4431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4431 : (mixedCheck b4431 || distinguishes numericPairs b4431) = true := by
  rw [show mixedCheck b4431 = true from (numericMixedCheck_eq b4431).symm.trans (by decide +kernel : numericMixedCheck b4431 = true), Bool.true_or]

private theorem pass4431 : (mixedCheck b4431 || distinguishes numericPairs b4431 || distinguishes (singletonReturnSignature [10,15]) b4431) = true := by
  rw [baseline4431, Bool.true_or]

def b4432 : Bucket := ([3394, 311, 1017], [[8, 7, 6, 6, 4, 1, 1, 1, 1]])

private theorem hs4432 : b4432.2.all (fun w => decide (numericShortKey w = b4432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4432 : (mixedCheck b4432 || distinguishes numericPairs b4432) = true := by
  rw [show mixedCheck b4432 = true from (numericMixedCheck_eq b4432).symm.trans (by decide +kernel : numericMixedCheck b4432 = true), Bool.true_or]

private theorem pass4432 : (mixedCheck b4432 || distinguishes numericPairs b4432 || distinguishes (singletonReturnSignature [10,15]) b4432) = true := by
  rw [baseline4432, Bool.true_or]

def b4433 : Bucket := ([3394, 330, 1125], [[7, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4433 : b4433.2.all (fun w => decide (numericShortKey w = b4433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4433 : (mixedCheck b4433 || distinguishes numericPairs b4433) = true := by
  rw [show mixedCheck b4433 = true from (numericMixedCheck_eq b4433).symm.trans (by decide +kernel : numericMixedCheck b4433 = true), Bool.true_or]

private theorem pass4433 : (mixedCheck b4433 || distinguishes numericPairs b4433 || distinguishes (singletonReturnSignature [10,15]) b4433) = true := by
  rw [baseline4433, Bool.true_or]

def b4434 : Bucket := ([3394, 335, 1146], [[10, 4, 4, 4, 3, 2, 2, 2, 2, 2], [10, 10, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs4434 : b4434.2.all (fun w => decide (numericShortKey w = b4434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4434 : (mixedCheck b4434 || distinguishes numericPairs b4434) = true := by
  rw [show mixedCheck b4434 = true from (numericMixedCheck_eq b4434).symm.trans (by decide +kernel : numericMixedCheck b4434 = true), Bool.true_or]

private theorem pass4434 : (mixedCheck b4434 || distinguishes numericPairs b4434 || distinguishes (singletonReturnSignature [10,15]) b4434) = true := by
  rw [baseline4434, Bool.true_or]

def b4435 : Bucket := ([3394, 336, 1108], [[9, 8, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4435 : b4435.2.all (fun w => decide (numericShortKey w = b4435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4435 : (mixedCheck b4435 || distinguishes numericPairs b4435) = true := by
  rw [show mixedCheck b4435 = true from (numericMixedCheck_eq b4435).symm.trans (by decide +kernel : numericMixedCheck b4435 = true), Bool.true_or]

private theorem pass4435 : (mixedCheck b4435 || distinguishes numericPairs b4435 || distinguishes (singletonReturnSignature [10,15]) b4435) = true := by
  rw [baseline4435, Bool.true_or]

def b4436 : Bucket := ([3394, 354, 1240], [[11, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4436 : b4436.2.all (fun w => decide (numericShortKey w = b4436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4436 : (mixedCheck b4436 || distinguishes numericPairs b4436) = true := by
  rw [show mixedCheck b4436 = true from (numericMixedCheck_eq b4436).symm.trans (by decide +kernel : numericMixedCheck b4436 = true), Bool.true_or]

private theorem pass4436 : (mixedCheck b4436 || distinguishes numericPairs b4436 || distinguishes (singletonReturnSignature [10,15]) b4436) = true := by
  rw [baseline4436, Bool.true_or]

def b4437 : Bucket := ([3395, 325, 1098], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4437 : b4437.2.all (fun w => decide (numericShortKey w = b4437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4437 : (mixedCheck b4437 || distinguishes numericPairs b4437) = true := by
  rw [show mixedCheck b4437 = true from (numericMixedCheck_eq b4437).symm.trans (by decide +kernel : numericMixedCheck b4437 = true), Bool.true_or]

private theorem pass4437 : (mixedCheck b4437 || distinguishes numericPairs b4437 || distinguishes (singletonReturnSignature [10,15]) b4437) = true := by
  rw [baseline4437, Bool.true_or]

def b4438 : Bucket := ([3395, 344, 1185], [[8, 8, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4438 : b4438.2.all (fun w => decide (numericShortKey w = b4438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4438 : (mixedCheck b4438 || distinguishes numericPairs b4438) = true := by
  rw [show mixedCheck b4438 = true from (numericMixedCheck_eq b4438).symm.trans (by decide +kernel : numericMixedCheck b4438 = true), Bool.true_or]

private theorem pass4438 : (mixedCheck b4438 || distinguishes numericPairs b4438 || distinguishes (singletonReturnSignature [10,15]) b4438) = true := by
  rw [baseline4438, Bool.true_or]

def b4439 : Bucket := ([3396, 338, 1159], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4439 : b4439.2.all (fun w => decide (numericShortKey w = b4439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4439 : (mixedCheck b4439 || distinguishes numericPairs b4439) = true := by
  rw [show mixedCheck b4439 = true from (numericMixedCheck_eq b4439).symm.trans (by decide +kernel : numericMixedCheck b4439 = true), Bool.true_or]

private theorem pass4439 : (mixedCheck b4439 || distinguishes numericPairs b4439 || distinguishes (singletonReturnSignature [10,15]) b4439) = true := by
  rw [baseline4439, Bool.true_or]

def b4440 : Bucket := ([3396, 343, 1155], [[10, 10, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4440 : b4440.2.all (fun w => decide (numericShortKey w = b4440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4440 : (mixedCheck b4440 || distinguishes numericPairs b4440) = true := by
  rw [show mixedCheck b4440 = true from (numericMixedCheck_eq b4440).symm.trans (by decide +kernel : numericMixedCheck b4440 = true), Bool.true_or]

private theorem pass4440 : (mixedCheck b4440 || distinguishes numericPairs b4440 || distinguishes (singletonReturnSignature [10,15]) b4440) = true := by
  rw [baseline4440, Bool.true_or]

def b4441 : Bucket := ([3400, 314, 1012], [[6, 6, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs4441 : b4441.2.all (fun w => decide (numericShortKey w = b4441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4441 : (mixedCheck b4441 || distinguishes numericPairs b4441) = true := by
  rw [show mixedCheck b4441 = true from (numericMixedCheck_eq b4441).symm.trans (by decide +kernel : numericMixedCheck b4441 = true), Bool.true_or]

private theorem pass4441 : (mixedCheck b4441 || distinguishes numericPairs b4441 || distinguishes (singletonReturnSignature [10,15]) b4441) = true := by
  rw [baseline4441, Bool.true_or]

def b4442 : Bucket := ([3400, 335, 1110], [[7, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4442 : b4442.2.all (fun w => decide (numericShortKey w = b4442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4442 : (mixedCheck b4442 || distinguishes numericPairs b4442) = true := by
  rw [show mixedCheck b4442 = true from (numericMixedCheck_eq b4442).symm.trans (by decide +kernel : numericMixedCheck b4442 = true), Bool.true_or]

private theorem pass4442 : (mixedCheck b4442 || distinguishes numericPairs b4442 || distinguishes (singletonReturnSignature [10,15]) b4442) = true := by
  rw [baseline4442, Bool.true_or]

def b4443 : Bucket := ([3400, 340, 1174], [[11, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4443 : b4443.2.all (fun w => decide (numericShortKey w = b4443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4443 : (mixedCheck b4443 || distinguishes numericPairs b4443) = true := by
  rw [show mixedCheck b4443 = true from (numericMixedCheck_eq b4443).symm.trans (by decide +kernel : numericMixedCheck b4443 = true), Bool.true_or]

private theorem pass4443 : (mixedCheck b4443 || distinguishes numericPairs b4443 || distinguishes (singletonReturnSignature [10,15]) b4443) = true := by
  rw [baseline4443, Bool.true_or]

def b4444 : Bucket := ([3400, 348, 1168], [[9, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4444 : b4444.2.all (fun w => decide (numericShortKey w = b4444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4444 : (mixedCheck b4444 || distinguishes numericPairs b4444) = true := by
  rw [show mixedCheck b4444 = true from (numericMixedCheck_eq b4444).symm.trans (by decide +kernel : numericMixedCheck b4444 = true), Bool.true_or]

private theorem pass4444 : (mixedCheck b4444 || distinguishes numericPairs b4444 || distinguishes (singletonReturnSignature [10,15]) b4444) = true := by
  rw [baseline4444, Bool.true_or]

def b4445 : Bucket := ([3400, 357, 1270], [[12, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4445 : b4445.2.all (fun w => decide (numericShortKey w = b4445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4445 : (mixedCheck b4445 || distinguishes numericPairs b4445) = true := by
  rw [show mixedCheck b4445 = true from (numericMixedCheck_eq b4445).symm.trans (by decide +kernel : numericMixedCheck b4445 = true), Bool.true_or]

private theorem pass4445 : (mixedCheck b4445 || distinguishes numericPairs b4445 || distinguishes (singletonReturnSignature [10,15]) b4445) = true := by
  rw [baseline4445, Bool.true_or]

def b4446 : Bucket := ([3401, 351, 1201], [[10, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4446 : b4446.2.all (fun w => decide (numericShortKey w = b4446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4446 : (mixedCheck b4446 || distinguishes numericPairs b4446) = true := by
  rw [show mixedCheck b4446 = true from (numericMixedCheck_eq b4446).symm.trans (by decide +kernel : numericMixedCheck b4446 = true), Bool.true_or]

private theorem pass4446 : (mixedCheck b4446 || distinguishes numericPairs b4446 || distinguishes (singletonReturnSignature [10,15]) b4446) = true := by
  rw [baseline4446, Bool.true_or]

def b4447 : Bucket := ([3402, 327, 1076], [[8, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4447 : b4447.2.all (fun w => decide (numericShortKey w = b4447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4447 : (mixedCheck b4447 || distinguishes numericPairs b4447) = true := by
  rw [show mixedCheck b4447 = true from (numericMixedCheck_eq b4447).symm.trans (by decide +kernel : numericMixedCheck b4447 = true), Bool.true_or]

private theorem pass4447 : (mixedCheck b4447 || distinguishes numericPairs b4447 || distinguishes (singletonReturnSignature [10,15]) b4447) = true := by
  rw [baseline4447, Bool.true_or]

def b4448 : Bucket := ([3402, 340, 1168], [[7, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4448 : b4448.2.all (fun w => decide (numericShortKey w = b4448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4448 : (mixedCheck b4448 || distinguishes numericPairs b4448) = true := by
  rw [show mixedCheck b4448 = true from (numericMixedCheck_eq b4448).symm.trans (by decide +kernel : numericMixedCheck b4448 = true), Bool.true_or]

private theorem pass4448 : (mixedCheck b4448 || distinguishes numericPairs b4448 || distinguishes (singletonReturnSignature [10,15]) b4448) = true := by
  rw [baseline4448, Bool.true_or]

def b4449 : Bucket := ([3402, 360, 1251], [[14, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4449 : b4449.2.all (fun w => decide (numericShortKey w = b4449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4449 : (mixedCheck b4449 || distinguishes numericPairs b4449) = true := by
  rw [show mixedCheck b4449 = true from (numericMixedCheck_eq b4449).symm.trans (by decide +kernel : numericMixedCheck b4449 = true), Bool.true_or]

private theorem pass4449 : (mixedCheck b4449 || distinguishes numericPairs b4449 || distinguishes (singletonReturnSignature [10,15]) b4449) = true := by
  rw [baseline4449, Bool.true_or]

def b4450 : Bucket := ([3403, 317, 1027], [[7, 7, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs4450 : b4450.2.all (fun w => decide (numericShortKey w = b4450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4450 : (mixedCheck b4450 || distinguishes numericPairs b4450) = true := by
  rw [show mixedCheck b4450 = true from (numericMixedCheck_eq b4450).symm.trans (by decide +kernel : numericMixedCheck b4450 = true), Bool.true_or]

private theorem pass4450 : (mixedCheck b4450 || distinguishes numericPairs b4450 || distinguishes (singletonReturnSignature [10,15]) b4450) = true := by
  rw [baseline4450, Bool.true_or]

def b4451 : Bucket := ([3403, 333, 1131], [[7, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4451 : b4451.2.all (fun w => decide (numericShortKey w = b4451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4451 : (mixedCheck b4451 || distinguishes numericPairs b4451) = true := by
  rw [show mixedCheck b4451 = true from (numericMixedCheck_eq b4451).symm.trans (by decide +kernel : numericMixedCheck b4451 = true), Bool.true_or]

private theorem pass4451 : (mixedCheck b4451 || distinguishes numericPairs b4451 || distinguishes (singletonReturnSignature [10,15]) b4451) = true := by
  rw [baseline4451, Bool.true_or]

def b4452 : Bucket := ([3404, 356, 1276], [[11, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4452 : b4452.2.all (fun w => decide (numericShortKey w = b4452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4452 : (mixedCheck b4452 || distinguishes numericPairs b4452) = true := by
  rw [show mixedCheck b4452 = true from (numericMixedCheck_eq b4452).symm.trans (by decide +kernel : numericMixedCheck b4452 = true), Bool.true_or]

private theorem pass4452 : (mixedCheck b4452 || distinguishes numericPairs b4452 || distinguishes (singletonReturnSignature [10,15]) b4452) = true := by
  rw [baseline4452, Bool.true_or]

def b4453 : Bucket := ([3405, 319, 1025], [[8, 8, 8, 3, 2, 2, 2, 1, 1]])

private theorem hs4453 : b4453.2.all (fun w => decide (numericShortKey w = b4453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4453 : (mixedCheck b4453 || distinguishes numericPairs b4453) = true := by
  rw [show mixedCheck b4453 = true from (numericMixedCheck_eq b4453).symm.trans (by decide +kernel : numericMixedCheck b4453 = true), Bool.true_or]

private theorem pass4453 : (mixedCheck b4453 || distinguishes numericPairs b4453 || distinguishes (singletonReturnSignature [10,15]) b4453) = true := by
  rw [baseline4453, Bool.true_or]

def b4454 : Bucket := ([3405, 320, 1060], [[7, 5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs4454 : b4454.2.all (fun w => decide (numericShortKey w = b4454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4454 : (mixedCheck b4454 || distinguishes numericPairs b4454) = true := by
  rw [show mixedCheck b4454 = true from (numericMixedCheck_eq b4454).symm.trans (by decide +kernel : numericMixedCheck b4454 = true), Bool.true_or]

private theorem pass4454 : (mixedCheck b4454 || distinguishes numericPairs b4454 || distinguishes (singletonReturnSignature [10,15]) b4454) = true := by
  rw [baseline4454, Bool.true_or]

def b4455 : Bucket := ([3405, 339, 1158], [[7, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4455 : b4455.2.all (fun w => decide (numericShortKey w = b4455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4455 : (mixedCheck b4455 || distinguishes numericPairs b4455) = true := by
  rw [show mixedCheck b4455 = true from (numericMixedCheck_eq b4455).symm.trans (by decide +kernel : numericMixedCheck b4455 = true), Bool.true_or]

private theorem pass4455 : (mixedCheck b4455 || distinguishes numericPairs b4455 || distinguishes (singletonReturnSignature [10,15]) b4455) = true := by
  rw [baseline4455, Bool.true_or]

def b4456 : Bucket := ([3405, 342, 1186], [[8, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4456 : b4456.2.all (fun w => decide (numericShortKey w = b4456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4456 : (mixedCheck b4456 || distinguishes numericPairs b4456) = true := by
  rw [show mixedCheck b4456 = true from (numericMixedCheck_eq b4456).symm.trans (by decide +kernel : numericMixedCheck b4456 = true), Bool.true_or]

private theorem pass4456 : (mixedCheck b4456 || distinguishes numericPairs b4456 || distinguishes (singletonReturnSignature [10,15]) b4456) = true := by
  rw [baseline4456, Bool.true_or]

def b4457 : Bucket := ([3405, 350, 1212], [[10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4457 : b4457.2.all (fun w => decide (numericShortKey w = b4457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4457 : (mixedCheck b4457 || distinguishes numericPairs b4457) = true := by
  rw [show mixedCheck b4457 = true from (numericMixedCheck_eq b4457).symm.trans (by decide +kernel : numericMixedCheck b4457 = true), Bool.true_or]

private theorem pass4457 : (mixedCheck b4457 || distinguishes numericPairs b4457 || distinguishes (singletonReturnSignature [10,15]) b4457) = true := by
  rw [baseline4457, Bool.true_or]

def b4458 : Bucket := ([3406, 321, 1077], [[7, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs4458 : b4458.2.all (fun w => decide (numericShortKey w = b4458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4458 : (mixedCheck b4458 || distinguishes numericPairs b4458) = true := by
  rw [show mixedCheck b4458 = true from (numericMixedCheck_eq b4458).symm.trans (by decide +kernel : numericMixedCheck b4458 = true), Bool.true_or]

private theorem pass4458 : (mixedCheck b4458 || distinguishes numericPairs b4458 || distinguishes (singletonReturnSignature [10,15]) b4458) = true := by
  rw [baseline4458, Bool.true_or]

def b4459 : Bucket := ([3408, 332, 1144], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs4459 : b4459.2.all (fun w => decide (numericShortKey w = b4459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4459 : (mixedCheck b4459 || distinguishes numericPairs b4459) = true := by
  rw [show mixedCheck b4459 = true from (numericMixedCheck_eq b4459).symm.trans (by decide +kernel : numericMixedCheck b4459 = true), Bool.true_or]

private theorem pass4459 : (mixedCheck b4459 || distinguishes numericPairs b4459 || distinguishes (singletonReturnSignature [10,15]) b4459) = true := by
  rw [baseline4459, Bool.true_or]

def b4460 : Bucket := ([3409, 327, 1116], [[9, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs4460 : b4460.2.all (fun w => decide (numericShortKey w = b4460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4460 : (mixedCheck b4460 || distinguishes numericPairs b4460) = true := by
  rw [show mixedCheck b4460 = true from (numericMixedCheck_eq b4460).symm.trans (by decide +kernel : numericMixedCheck b4460 = true), Bool.true_or]

private theorem pass4460 : (mixedCheck b4460 || distinguishes numericPairs b4460 || distinguishes (singletonReturnSignature [10,15]) b4460) = true := by
  rw [baseline4460, Bool.true_or]

def b4461 : Bucket := ([3410, 304, 970], [[8, 6, 6, 5, 4, 4, 1, 1], [8, 6, 6, 6, 4, 3, 1, 1]])

private theorem hs4461 : b4461.2.all (fun w => decide (numericShortKey w = b4461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4461 : (mixedCheck b4461 || distinguishes numericPairs b4461) = true := by
  rw [show mixedCheck b4461 = true from (numericMixedCheck_eq b4461).symm.trans (by decide +kernel : numericMixedCheck b4461 = true), Bool.true_or]

private theorem pass4461 : (mixedCheck b4461 || distinguishes numericPairs b4461 || distinguishes (singletonReturnSignature [10,15]) b4461) = true := by
  rw [baseline4461, Bool.true_or]

def b4462 : Bucket := ([3410, 341, 1168], [[7, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4462 : b4462.2.all (fun w => decide (numericShortKey w = b4462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4462 : (mixedCheck b4462 || distinguishes numericPairs b4462) = true := by
  rw [show mixedCheck b4462 = true from (numericMixedCheck_eq b4462).symm.trans (by decide +kernel : numericMixedCheck b4462 = true), Bool.true_or]

private theorem pass4462 : (mixedCheck b4462 || distinguishes numericPairs b4462 || distinguishes (singletonReturnSignature [10,15]) b4462) = true := by
  rw [baseline4462, Bool.true_or]

def b4463 : Bucket := ([3411, 309, 1001], [[8, 5, 4, 4, 4, 3, 3, 3, 1]])

private theorem hs4463 : b4463.2.all (fun w => decide (numericShortKey w = b4463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4463 : (mixedCheck b4463 || distinguishes numericPairs b4463) = true := by
  rw [show mixedCheck b4463 = true from (numericMixedCheck_eq b4463).symm.trans (by decide +kernel : numericMixedCheck b4463 = true), Bool.true_or]

private theorem pass4463 : (mixedCheck b4463 || distinguishes numericPairs b4463 || distinguishes (singletonReturnSignature [10,15]) b4463) = true := by
  rw [baseline4463, Bool.true_or]

def b4464 : Bucket := ([3411, 323, 1059], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4464 : b4464.2.all (fun w => decide (numericShortKey w = b4464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4464 : (mixedCheck b4464 || distinguishes numericPairs b4464) = true := by
  rw [show mixedCheck b4464 = true from (numericMixedCheck_eq b4464).symm.trans (by decide +kernel : numericMixedCheck b4464 = true), Bool.true_or]

private theorem pass4464 : (mixedCheck b4464 || distinguishes numericPairs b4464 || distinguishes (singletonReturnSignature [10,15]) b4464) = true := by
  rw [baseline4464, Bool.true_or]

def b4465 : Bucket := ([3411, 338, 1117], [[9, 9, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs4465 : b4465.2.all (fun w => decide (numericShortKey w = b4465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4465 : (mixedCheck b4465 || distinguishes numericPairs b4465) = true := by
  rw [show mixedCheck b4465 = true from (numericMixedCheck_eq b4465).symm.trans (by decide +kernel : numericMixedCheck b4465 = true), Bool.true_or]

private theorem pass4465 : (mixedCheck b4465 || distinguishes numericPairs b4465 || distinguishes (singletonReturnSignature [10,15]) b4465) = true := by
  rw [baseline4465, Bool.true_or]

def b4466 : Bucket := ([3412, 348, 1189], [[9, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4466 : b4466.2.all (fun w => decide (numericShortKey w = b4466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4466 : (mixedCheck b4466 || distinguishes numericPairs b4466) = true := by
  rw [show mixedCheck b4466 = true from (numericMixedCheck_eq b4466).symm.trans (by decide +kernel : numericMixedCheck b4466 = true), Bool.true_or]

private theorem pass4466 : (mixedCheck b4466 || distinguishes numericPairs b4466 || distinguishes (singletonReturnSignature [10,15]) b4466) = true := by
  rw [baseline4466, Bool.true_or]

def b4467 : Bucket := ([3413, 315, 1014], [[6, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4467 : b4467.2.all (fun w => decide (numericShortKey w = b4467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4467 : (mixedCheck b4467 || distinguishes numericPairs b4467) = true := by
  rw [show mixedCheck b4467 = true from (numericMixedCheck_eq b4467).symm.trans (by decide +kernel : numericMixedCheck b4467 = true), Bool.true_or]

private theorem pass4467 : (mixedCheck b4467 || distinguishes numericPairs b4467 || distinguishes (singletonReturnSignature [10,15]) b4467) = true := by
  rw [baseline4467, Bool.true_or]

def b4468 : Bucket := ([3414, 303, 969], [[8, 6, 6, 5, 5, 3, 1, 1]])

private theorem hs4468 : b4468.2.all (fun w => decide (numericShortKey w = b4468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4468 : (mixedCheck b4468 || distinguishes numericPairs b4468) = true := by
  rw [show mixedCheck b4468 = true from (numericMixedCheck_eq b4468).symm.trans (by decide +kernel : numericMixedCheck b4468 = true), Bool.true_or]

private theorem pass4468 : (mixedCheck b4468 || distinguishes numericPairs b4468 || distinguishes (singletonReturnSignature [10,15]) b4468) = true := by
  rw [baseline4468, Bool.true_or]

def b4469 : Bucket := ([3414, 326, 1090], [[6, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4469 : b4469.2.all (fun w => decide (numericShortKey w = b4469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4469 : (mixedCheck b4469 || distinguishes numericPairs b4469) = true := by
  rw [show mixedCheck b4469 = true from (numericMixedCheck_eq b4469).symm.trans (by decide +kernel : numericMixedCheck b4469 = true), Bool.true_or]

private theorem pass4469 : (mixedCheck b4469 || distinguishes numericPairs b4469 || distinguishes (singletonReturnSignature [10,15]) b4469) = true := by
  rw [baseline4469, Bool.true_or]

def b4470 : Bucket := ([3414, 329, 1139], [[9, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs4470 : b4470.2.all (fun w => decide (numericShortKey w = b4470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4470 : (mixedCheck b4470 || distinguishes numericPairs b4470) = true := by
  rw [show mixedCheck b4470 = true from (numericMixedCheck_eq b4470).symm.trans (by decide +kernel : numericMixedCheck b4470 = true), Bool.true_or]

private theorem pass4470 : (mixedCheck b4470 || distinguishes numericPairs b4470 || distinguishes (singletonReturnSignature [10,15]) b4470) = true := by
  rw [baseline4470, Bool.true_or]

def b4471 : Bucket := ([3415, 333, 1114], [[9, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4471 : b4471.2.all (fun w => decide (numericShortKey w = b4471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4471 : (mixedCheck b4471 || distinguishes numericPairs b4471) = true := by
  rw [show mixedCheck b4471 = true from (numericMixedCheck_eq b4471).symm.trans (by decide +kernel : numericMixedCheck b4471 = true), Bool.true_or]

private theorem pass4471 : (mixedCheck b4471 || distinguishes numericPairs b4471 || distinguishes (singletonReturnSignature [10,15]) b4471) = true := by
  rw [baseline4471, Bool.true_or]

def b4472 : Bucket := ([3415, 345, 1172], [[10, 10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4472 : b4472.2.all (fun w => decide (numericShortKey w = b4472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4472 : (mixedCheck b4472 || distinguishes numericPairs b4472) = true := by
  rw [show mixedCheck b4472 = true from (numericMixedCheck_eq b4472).symm.trans (by decide +kernel : numericMixedCheck b4472 = true), Bool.true_or]

private theorem pass4472 : (mixedCheck b4472 || distinguishes numericPairs b4472 || distinguishes (singletonReturnSignature [10,15]) b4472) = true := by
  rw [baseline4472, Bool.true_or]

def b4473 : Bucket := ([3417, 315, 1037], [[8, 8, 6, 6, 3, 1, 1, 1, 1]])

private theorem hs4473 : b4473.2.all (fun w => decide (numericShortKey w = b4473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4473 : (mixedCheck b4473 || distinguishes numericPairs b4473) = true := by
  rw [show mixedCheck b4473 = true from (numericMixedCheck_eq b4473).symm.trans (by decide +kernel : numericMixedCheck b4473 = true), Bool.true_or]

private theorem pass4473 : (mixedCheck b4473 || distinguishes numericPairs b4473 || distinguishes (singletonReturnSignature [10,15]) b4473) = true := by
  rw [baseline4473, Bool.true_or]

def b4474 : Bucket := ([3417, 335, 1100], [[7, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4474 : b4474.2.all (fun w => decide (numericShortKey w = b4474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4474 : (mixedCheck b4474 || distinguishes numericPairs b4474) = true := by
  rw [show mixedCheck b4474 = true from (numericMixedCheck_eq b4474).symm.trans (by decide +kernel : numericMixedCheck b4474 = true), Bool.true_or]

private theorem pass4474 : (mixedCheck b4474 || distinguishes numericPairs b4474 || distinguishes (singletonReturnSignature [10,15]) b4474) = true := by
  rw [baseline4474, Bool.true_or]

def b4475 : Bucket := ([3418, 310, 1002], [[7, 6, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs4475 : b4475.2.all (fun w => decide (numericShortKey w = b4475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4475 : (mixedCheck b4475 || distinguishes numericPairs b4475) = true := by
  rw [show mixedCheck b4475 = true from (numericMixedCheck_eq b4475).symm.trans (by decide +kernel : numericMixedCheck b4475 = true), Bool.true_or]

private theorem pass4475 : (mixedCheck b4475 || distinguishes numericPairs b4475 || distinguishes (singletonReturnSignature [10,15]) b4475) = true := by
  rw [baseline4475, Bool.true_or]

def b4476 : Bucket := ([3418, 342, 1172], [[7, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4476 : b4476.2.all (fun w => decide (numericShortKey w = b4476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4476 : (mixedCheck b4476 || distinguishes numericPairs b4476) = true := by
  rw [show mixedCheck b4476 = true from (numericMixedCheck_eq b4476).symm.trans (by decide +kernel : numericMixedCheck b4476 = true), Bool.true_or]

private theorem pass4476 : (mixedCheck b4476 || distinguishes numericPairs b4476 || distinguishes (singletonReturnSignature [10,15]) b4476) = true := by
  rw [baseline4476, Bool.true_or]

def b4477 : Bucket := ([3419, 319, 1045], [[6, 6, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs4477 : b4477.2.all (fun w => decide (numericShortKey w = b4477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4477 : (mixedCheck b4477 || distinguishes numericPairs b4477) = true := by
  rw [show mixedCheck b4477 = true from (numericMixedCheck_eq b4477).symm.trans (by decide +kernel : numericMixedCheck b4477 = true), Bool.true_or]

private theorem pass4477 : (mixedCheck b4477 || distinguishes numericPairs b4477 || distinguishes (singletonReturnSignature [10,15]) b4477) = true := by
  rw [baseline4477, Bool.true_or]

def b4478 : Bucket := ([3419, 328, 1107], [[10, 5, 3, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4478 : b4478.2.all (fun w => decide (numericShortKey w = b4478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4478 : (mixedCheck b4478 || distinguishes numericPairs b4478) = true := by
  rw [show mixedCheck b4478 = true from (numericMixedCheck_eq b4478).symm.trans (by decide +kernel : numericMixedCheck b4478 = true), Bool.true_or]

private theorem pass4478 : (mixedCheck b4478 || distinguishes numericPairs b4478 || distinguishes (singletonReturnSignature [10,15]) b4478) = true := by
  rw [baseline4478, Bool.true_or]

def b4479 : Bucket := ([3419, 343, 1200], [[9, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4479 : b4479.2.all (fun w => decide (numericShortKey w = b4479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4479 : (mixedCheck b4479 || distinguishes numericPairs b4479) = true := by
  rw [show mixedCheck b4479 = true from (numericMixedCheck_eq b4479).symm.trans (by decide +kernel : numericMixedCheck b4479 = true), Bool.true_or]

private theorem pass4479 : (mixedCheck b4479 || distinguishes numericPairs b4479 || distinguishes (singletonReturnSignature [10,15]) b4479) = true := by
  rw [baseline4479, Bool.true_or]

def chunk34 : List Bucket := [b4352, b4353, b4354, b4355, b4356, b4357, b4358, b4359, b4360, b4361, b4362, b4363, b4364, b4365, b4366, b4367, b4368, b4369, b4370, b4371, b4372, b4373, b4374, b4375, b4376, b4377, b4378, b4379, b4380, b4381, b4382, b4383, b4384, b4385, b4386, b4387, b4388, b4389, b4390, b4391, b4392, b4393, b4394, b4395, b4396, b4397, b4398, b4399, b4400, b4401, b4402, b4403, b4404, b4405, b4406, b4407, b4408, b4409, b4410, b4411, b4412, b4413, b4414, b4415, b4416, b4417, b4418, b4419, b4420, b4421, b4422, b4423, b4424, b4425, b4426, b4427, b4428, b4429, b4430, b4431, b4432, b4433, b4434, b4435, b4436, b4437, b4438, b4439, b4440, b4441, b4442, b4443, b4444, b4445, b4446, b4447, b4448, b4449, b4450, b4451, b4452, b4453, b4454, b4455, b4456, b4457, b4458, b4459, b4460, b4461, b4462, b4463, b4464, b4465, b4466, b4467, b4468, b4469, b4470, b4471, b4472, b4473, b4474, b4475, b4476, b4477, b4478, b4479]

theorem chunk34_checks : chunk34.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, Bool.true_and, pass4352, pass4353, pass4354, pass4355, pass4356, pass4357, pass4358, pass4359, pass4360, pass4361, pass4362, pass4363, pass4364, pass4365, pass4366, pass4367, pass4368, pass4369, pass4370, pass4371, pass4372, pass4373, pass4374, pass4375, pass4376, pass4377, pass4378, pass4379, pass4380, pass4381, pass4382, pass4383, pass4384, pass4385, pass4386, pass4387, pass4388, pass4389, pass4390, pass4391, pass4392, pass4393, pass4394, pass4395, pass4396, pass4397, pass4398, pass4399, pass4400, pass4401, pass4402, pass4403, pass4404, pass4405, pass4406, pass4407, pass4408, pass4409, pass4410, pass4411, pass4412, pass4413, pass4414, pass4415, pass4416, pass4417, pass4418, pass4419, pass4420, pass4421, pass4422, pass4423, pass4424, pass4425, pass4426, pass4427, pass4428, pass4429, pass4430, pass4431, pass4432, pass4433, pass4434, pass4435, pass4436, pass4437, pass4438, pass4439, pass4440, pass4441, pass4442, pass4443, pass4444, pass4445, pass4446, pass4447, pass4448, pass4449, pass4450, pass4451, pass4452, pass4453, pass4454, pass4455, pass4456, pass4457, pass4458, pass4459, pass4460, pass4461, pass4462, pass4463, pass4464, pass4465, pass4466, pass4467, pass4468, pass4469, pass4470, pass4471, pass4472, pass4473, pass4474, pass4475, pass4476, pass4477, pass4478, pass4479]

theorem chunk34_keys : chunk34.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, Bool.true_and, hs4352, hs4353, hs4354, hs4355, hs4356, hs4357, hs4358, hs4359, hs4360, hs4361, hs4362, hs4363, hs4364, hs4365, hs4366, hs4367, hs4368, hs4369, hs4370, hs4371, hs4372, hs4373, hs4374, hs4375, hs4376, hs4377, hs4378, hs4379, hs4380, hs4381, hs4382, hs4383, hs4384, hs4385, hs4386, hs4387, hs4388, hs4389, hs4390, hs4391, hs4392, hs4393, hs4394, hs4395, hs4396, hs4397, hs4398, hs4399, hs4400, hs4401, hs4402, hs4403, hs4404, hs4405, hs4406, hs4407, hs4408, hs4409, hs4410, hs4411, hs4412, hs4413, hs4414, hs4415, hs4416, hs4417, hs4418, hs4419, hs4420, hs4421, hs4422, hs4423, hs4424, hs4425, hs4426, hs4427, hs4428, hs4429, hs4430, hs4431, hs4432, hs4433, hs4434, hs4435, hs4436, hs4437, hs4438, hs4439, hs4440, hs4441, hs4442, hs4443, hs4444, hs4445, hs4446, hs4447, hs4448, hs4449, hs4450, hs4451, hs4452, hs4453, hs4454, hs4455, hs4456, hs4457, hs4458, hs4459, hs4460, hs4461, hs4462, hs4463, hs4464, hs4465, hs4466, hs4467, hs4468, hs4469, hs4470, hs4471, hs4472, hs4473, hs4474, hs4475, hs4476, hs4477, hs4478, hs4479]

end AllDiagrams.NumericCompact35
