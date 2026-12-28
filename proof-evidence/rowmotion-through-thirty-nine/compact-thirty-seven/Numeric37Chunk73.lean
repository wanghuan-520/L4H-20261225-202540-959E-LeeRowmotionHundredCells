import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9344 : Bucket := ([5986, 366, 1381], [[7, 6, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9344 : b9344.2.all (fun w => decide (numericShortKey w = b9344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9344 : (mixedCheck b9344 || distinguishes numericPairs b9344) = true := by
  rw [show mixedCheck b9344 = true from (numericMixedCheck_eq b9344).symm.trans (by decide +kernel : numericMixedCheck b9344 = true), Bool.true_or]

private theorem pass9344 : (mixedCheck b9344 || distinguishes numericPairs b9344 || distinguishes (singletonReturnSignature [32]) b9344) = true := by
  rw [baseline9344, Bool.true_or]

def b9345 : Bucket := ([5987, 386, 1521], [[9, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9345 : b9345.2.all (fun w => decide (numericShortKey w = b9345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9345 : (mixedCheck b9345 || distinguishes numericPairs b9345) = true := by
  rw [show mixedCheck b9345 = true from (numericMixedCheck_eq b9345).symm.trans (by decide +kernel : numericMixedCheck b9345 = true), Bool.true_or]

private theorem pass9345 : (mixedCheck b9345 || distinguishes numericPairs b9345 || distinguishes (singletonReturnSignature [32]) b9345) = true := by
  rw [baseline9345, Bool.true_or]

def b9346 : Bucket := ([5987, 409, 1698], [[12, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9346 : b9346.2.all (fun w => decide (numericShortKey w = b9346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9346 : (mixedCheck b9346 || distinguishes numericPairs b9346) = true := by
  rw [show mixedCheck b9346 = true from (numericMixedCheck_eq b9346).symm.trans (by decide +kernel : numericMixedCheck b9346 = true), Bool.true_or]

private theorem pass9346 : (mixedCheck b9346 || distinguishes numericPairs b9346 || distinguishes (singletonReturnSignature [32]) b9346) = true := by
  rw [baseline9346, Bool.true_or]

def b9347 : Bucket := ([5988, 374, 1442], [[9, 7, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs9347 : b9347.2.all (fun w => decide (numericShortKey w = b9347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9347 : (mixedCheck b9347 || distinguishes numericPairs b9347) = true := by
  rw [show mixedCheck b9347 = true from (numericMixedCheck_eq b9347).symm.trans (by decide +kernel : numericMixedCheck b9347 = true), Bool.true_or]

private theorem pass9347 : (mixedCheck b9347 || distinguishes numericPairs b9347 || distinguishes (singletonReturnSignature [32]) b9347) = true := by
  rw [baseline9347, Bool.true_or]

def b9348 : Bucket := ([5988, 380, 1476], [[7, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9348 : b9348.2.all (fun w => decide (numericShortKey w = b9348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9348 : (mixedCheck b9348 || distinguishes numericPairs b9348) = true := by
  rw [show mixedCheck b9348 = true from (numericMixedCheck_eq b9348).symm.trans (by decide +kernel : numericMixedCheck b9348 = true), Bool.true_or]

private theorem pass9348 : (mixedCheck b9348 || distinguishes numericPairs b9348 || distinguishes (singletonReturnSignature [32]) b9348) = true := by
  rw [baseline9348, Bool.true_or]

def b9349 : Bucket := ([5988, 400, 1584], [[9, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9349 : b9349.2.all (fun w => decide (numericShortKey w = b9349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9349 : (mixedCheck b9349 || distinguishes numericPairs b9349) = true := by
  rw [show mixedCheck b9349 = true from (numericMixedCheck_eq b9349).symm.trans (by decide +kernel : numericMixedCheck b9349 = true), Bool.true_or]

private theorem pass9349 : (mixedCheck b9349 || distinguishes numericPairs b9349 || distinguishes (singletonReturnSignature [32]) b9349) = true := by
  rw [baseline9349, Bool.true_or]

def b9350 : Bucket := ([5990, 368, 1389], [[7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9350 : b9350.2.all (fun w => decide (numericShortKey w = b9350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9350 : (mixedCheck b9350 || distinguishes numericPairs b9350) = true := by
  rw [show mixedCheck b9350 = true from (numericMixedCheck_eq b9350).symm.trans (by decide +kernel : numericMixedCheck b9350 = true), Bool.true_or]

private theorem pass9350 : (mixedCheck b9350 || distinguishes numericPairs b9350 || distinguishes (singletonReturnSignature [32]) b9350) = true := by
  rw [baseline9350, Bool.true_or]

def b9351 : Bucket := ([5991, 365, 1364], [[8, 7, 5, 4, 4, 3, 3, 2, 1]])

private theorem hs9351 : b9351.2.all (fun w => decide (numericShortKey w = b9351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9351 : (mixedCheck b9351 || distinguishes numericPairs b9351) = true := by
  rw [show mixedCheck b9351 = true from (numericMixedCheck_eq b9351).symm.trans (by decide +kernel : numericMixedCheck b9351 = true), Bool.true_or]

private theorem pass9351 : (mixedCheck b9351 || distinguishes numericPairs b9351 || distinguishes (singletonReturnSignature [32]) b9351) = true := by
  rw [baseline9351, Bool.true_or]

def b9352 : Bucket := ([5992, 365, 1372], [[8, 6, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs9352 : b9352.2.all (fun w => decide (numericShortKey w = b9352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9352 : (mixedCheck b9352 || distinguishes numericPairs b9352) = true := by
  rw [show mixedCheck b9352 = true from (numericMixedCheck_eq b9352).symm.trans (by decide +kernel : numericMixedCheck b9352 = true), Bool.true_or]

private theorem pass9352 : (mixedCheck b9352 || distinguishes numericPairs b9352 || distinguishes (singletonReturnSignature [32]) b9352) = true := by
  rw [baseline9352, Bool.true_or]

def b9353 : Bucket := ([5992, 377, 1472], [[8, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9353 : b9353.2.all (fun w => decide (numericShortKey w = b9353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9353 : (mixedCheck b9353 || distinguishes numericPairs b9353) = true := by
  rw [show mixedCheck b9353 = true from (numericMixedCheck_eq b9353).symm.trans (by decide +kernel : numericMixedCheck b9353 = true), Bool.true_or]

private theorem pass9353 : (mixedCheck b9353 || distinguishes numericPairs b9353 || distinguishes (singletonReturnSignature [32]) b9353) = true := by
  rw [baseline9353, Bool.true_or]

def b9354 : Bucket := ([5993, 391, 1528], [[9, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9354 : b9354.2.all (fun w => decide (numericShortKey w = b9354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9354 : (mixedCheck b9354 || distinguishes numericPairs b9354) = true := by
  rw [show mixedCheck b9354 = true from (numericMixedCheck_eq b9354).symm.trans (by decide +kernel : numericMixedCheck b9354 = true), Bool.true_or]

private theorem pass9354 : (mixedCheck b9354 || distinguishes numericPairs b9354 || distinguishes (singletonReturnSignature [32]) b9354) = true := by
  rw [baseline9354, Bool.true_or]

def b9355 : Bucket := ([5993, 411, 1679], [[13, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9355 : b9355.2.all (fun w => decide (numericShortKey w = b9355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9355 : (mixedCheck b9355 || distinguishes numericPairs b9355) = true := by
  rw [show mixedCheck b9355 = true from (numericMixedCheck_eq b9355).symm.trans (by decide +kernel : numericMixedCheck b9355 = true), Bool.true_or]

private theorem pass9355 : (mixedCheck b9355 || distinguishes numericPairs b9355 || distinguishes (singletonReturnSignature [32]) b9355) = true := by
  rw [baseline9355, Bool.true_or]

def b9356 : Bucket := ([5994, 379, 1466], [[8, 8, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs9356 : b9356.2.all (fun w => decide (numericShortKey w = b9356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9356 : (mixedCheck b9356 || distinguishes numericPairs b9356) = true := by
  rw [show mixedCheck b9356 = true from (numericMixedCheck_eq b9356).symm.trans (by decide +kernel : numericMixedCheck b9356 = true), Bool.true_or]

private theorem pass9356 : (mixedCheck b9356 || distinguishes numericPairs b9356 || distinguishes (singletonReturnSignature [32]) b9356) = true := by
  rw [baseline9356, Bool.true_or]

def b9357 : Bucket := ([5996, 410, 1696], [[12, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9357 : b9357.2.all (fun w => decide (numericShortKey w = b9357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9357 : (mixedCheck b9357 || distinguishes numericPairs b9357) = true := by
  rw [show mixedCheck b9357 = true from (numericMixedCheck_eq b9357).symm.trans (by decide +kernel : numericMixedCheck b9357 = true), Bool.true_or]

private theorem pass9357 : (mixedCheck b9357 || distinguishes numericPairs b9357 || distinguishes (singletonReturnSignature [32]) b9357) = true := by
  rw [baseline9357, Bool.true_or]

def b9358 : Bucket := ([5997, 372, 1439], [[9, 5, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs9358 : b9358.2.all (fun w => decide (numericShortKey w = b9358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9358 : (mixedCheck b9358 || distinguishes numericPairs b9358) = true := by
  rw [show mixedCheck b9358 = true from (numericMixedCheck_eq b9358).symm.trans (by decide +kernel : numericMixedCheck b9358 = true), Bool.true_or]

private theorem pass9358 : (mixedCheck b9358 || distinguishes numericPairs b9358 || distinguishes (singletonReturnSignature [32]) b9358) = true := by
  rw [baseline9358, Bool.true_or]

def b9359 : Bucket := ([5997, 393, 1575], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9359 : b9359.2.all (fun w => decide (numericShortKey w = b9359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9359 : (mixedCheck b9359 || distinguishes numericPairs b9359) = true := by
  rw [show mixedCheck b9359 = true from (numericMixedCheck_eq b9359).symm.trans (by decide +kernel : numericMixedCheck b9359 = true), Bool.true_or]

private theorem pass9359 : (mixedCheck b9359 || distinguishes numericPairs b9359 || distinguishes (singletonReturnSignature [32]) b9359) = true := by
  rw [baseline9359, Bool.true_or]

def b9360 : Bucket := ([5997, 398, 1577], [[10, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9360 : b9360.2.all (fun w => decide (numericShortKey w = b9360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9360 : (mixedCheck b9360 || distinguishes numericPairs b9360) = true := by
  rw [show mixedCheck b9360 = true from (numericMixedCheck_eq b9360).symm.trans (by decide +kernel : numericMixedCheck b9360 = true), Bool.true_or]

private theorem pass9360 : (mixedCheck b9360 || distinguishes numericPairs b9360 || distinguishes (singletonReturnSignature [32]) b9360) = true := by
  rw [baseline9360, Bool.true_or]

def b9361 : Bucket := ([5997, 403, 1643], [[11, 8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9361 : b9361.2.all (fun w => decide (numericShortKey w = b9361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9361 : (mixedCheck b9361 || distinguishes numericPairs b9361) = true := by
  rw [show mixedCheck b9361 = true from (numericMixedCheck_eq b9361).symm.trans (by decide +kernel : numericMixedCheck b9361 = true), Bool.true_or]

private theorem pass9361 : (mixedCheck b9361 || distinguishes numericPairs b9361 || distinguishes (singletonReturnSignature [32]) b9361) = true := by
  rw [baseline9361, Bool.true_or]

def b9362 : Bucket := ([5997, 405, 1661], [[11, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9362 : b9362.2.all (fun w => decide (numericShortKey w = b9362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9362 : (mixedCheck b9362 || distinguishes numericPairs b9362) = true := by
  rw [show mixedCheck b9362 = true from (numericMixedCheck_eq b9362).symm.trans (by decide +kernel : numericMixedCheck b9362 = true), Bool.true_or]

private theorem pass9362 : (mixedCheck b9362 || distinguishes numericPairs b9362 || distinguishes (singletonReturnSignature [32]) b9362) = true := by
  rw [baseline9362, Bool.true_or]

def b9363 : Bucket := ([5997, 408, 1677], [[12, 8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9363 : b9363.2.all (fun w => decide (numericShortKey w = b9363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9363 : (mixedCheck b9363 || distinguishes numericPairs b9363) = true := by
  rw [show mixedCheck b9363 = true from (numericMixedCheck_eq b9363).symm.trans (by decide +kernel : numericMixedCheck b9363 = true), Bool.true_or]

private theorem pass9363 : (mixedCheck b9363 || distinguishes numericPairs b9363 || distinguishes (singletonReturnSignature [32]) b9363) = true := by
  rw [baseline9363, Bool.true_or]

def b9364 : Bucket := ([6000, 391, 1580], [[11, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1], [11, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9364 : b9364.2.all (fun w => decide (numericShortKey w = b9364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9364 : (mixedCheck b9364 || distinguishes numericPairs b9364) = true := by
  rw [show mixedCheck b9364 = true from (numericMixedCheck_eq b9364).symm.trans (by decide +kernel : numericMixedCheck b9364 = true), Bool.true_or]

private theorem pass9364 : (mixedCheck b9364 || distinguishes numericPairs b9364 || distinguishes (singletonReturnSignature [32]) b9364) = true := by
  rw [baseline9364, Bool.true_or]

def b9365 : Bucket := ([6001, 397, 1610], [[10, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9365 : b9365.2.all (fun w => decide (numericShortKey w = b9365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9365 : (mixedCheck b9365 || distinguishes numericPairs b9365) = true := by
  rw [show mixedCheck b9365 = true from (numericMixedCheck_eq b9365).symm.trans (by decide +kernel : numericMixedCheck b9365 = true), Bool.true_or]

private theorem pass9365 : (mixedCheck b9365 || distinguishes numericPairs b9365 || distinguishes (singletonReturnSignature [32]) b9365) = true := by
  rw [baseline9365, Bool.true_or]

def b9366 : Bucket := ([6002, 367, 1384], [[7, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9366 : b9366.2.all (fun w => decide (numericShortKey w = b9366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9366 : (mixedCheck b9366 || distinguishes numericPairs b9366) = true := by
  rw [show mixedCheck b9366 = true from (numericMixedCheck_eq b9366).symm.trans (by decide +kernel : numericMixedCheck b9366 = true), Bool.true_or]

private theorem pass9366 : (mixedCheck b9366 || distinguishes numericPairs b9366 || distinguishes (singletonReturnSignature [32]) b9366) = true := by
  rw [baseline9366, Bool.true_or]

def b9367 : Bucket := ([6003, 363, 1372], [[9, 6, 5, 5, 4, 4, 2, 1, 1], [9, 7, 6, 6, 4, 2, 1, 1, 1]])

private theorem hs9367 : b9367.2.all (fun w => decide (numericShortKey w = b9367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9367 : (mixedCheck b9367 || distinguishes numericPairs b9367) = true := by
  rw [show mixedCheck b9367 = true from (numericMixedCheck_eq b9367).symm.trans (by decide +kernel : numericMixedCheck b9367 = true), Bool.true_or]

private theorem pass9367 : (mixedCheck b9367 || distinguishes numericPairs b9367 || distinguishes (singletonReturnSignature [32]) b9367) = true := by
  rw [baseline9367, Bool.true_or]

def b9368 : Bucket := ([6003, 394, 1587], [[9, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9368 : b9368.2.all (fun w => decide (numericShortKey w = b9368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9368 : (mixedCheck b9368 || distinguishes numericPairs b9368) = true := by
  rw [show mixedCheck b9368 = true from (numericMixedCheck_eq b9368).symm.trans (by decide +kernel : numericMixedCheck b9368 = true), Bool.true_or]

private theorem pass9368 : (mixedCheck b9368 || distinguishes numericPairs b9368 || distinguishes (singletonReturnSignature [32]) b9368) = true := by
  rw [baseline9368, Bool.true_or]

def b9369 : Bucket := ([6003, 402, 1611], [[11, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9369 : b9369.2.all (fun w => decide (numericShortKey w = b9369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9369 : (mixedCheck b9369 || distinguishes numericPairs b9369) = true := by
  rw [show mixedCheck b9369 = true from (numericMixedCheck_eq b9369).symm.trans (by decide +kernel : numericMixedCheck b9369 = true), Bool.true_or]

private theorem pass9369 : (mixedCheck b9369 || distinguishes numericPairs b9369 || distinguishes (singletonReturnSignature [32]) b9369) = true := by
  rw [baseline9369, Bool.true_or]

def b9370 : Bucket := ([6003, 409, 1683], [[12, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9370 : b9370.2.all (fun w => decide (numericShortKey w = b9370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9370 : (mixedCheck b9370 || distinguishes numericPairs b9370) = true := by
  rw [show mixedCheck b9370 = true from (numericMixedCheck_eq b9370).symm.trans (by decide +kernel : numericMixedCheck b9370 = true), Bool.true_or]

private theorem pass9370 : (mixedCheck b9370 || distinguishes numericPairs b9370 || distinguishes (singletonReturnSignature [32]) b9370) = true := by
  rw [baseline9370, Bool.true_or]

def b9371 : Bucket := ([6004, 377, 1481], [[9, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9371 : b9371.2.all (fun w => decide (numericShortKey w = b9371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9371 : (mixedCheck b9371 || distinguishes numericPairs b9371) = true := by
  rw [show mixedCheck b9371 = true from (numericMixedCheck_eq b9371).symm.trans (by decide +kernel : numericMixedCheck b9371 = true), Bool.true_or]

private theorem pass9371 : (mixedCheck b9371 || distinguishes numericPairs b9371 || distinguishes (singletonReturnSignature [32]) b9371) = true := by
  rw [baseline9371, Bool.true_or]

def b9372 : Bucket := ([6005, 390, 1546], [[8, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9372 : b9372.2.all (fun w => decide (numericShortKey w = b9372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9372 : (mixedCheck b9372 || distinguishes numericPairs b9372) = true := by
  rw [show mixedCheck b9372 = true from (numericMixedCheck_eq b9372).symm.trans (by decide +kernel : numericMixedCheck b9372 = true), Bool.true_or]

private theorem pass9372 : (mixedCheck b9372 || distinguishes numericPairs b9372 || distinguishes (singletonReturnSignature [32]) b9372) = true := by
  rw [baseline9372, Bool.true_or]

def b9373 : Bucket := ([6005, 394, 1562], [[9, 9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9373 : b9373.2.all (fun w => decide (numericShortKey w = b9373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9373 : (mixedCheck b9373 || distinguishes numericPairs b9373) = true := by
  rw [show mixedCheck b9373 = true from (numericMixedCheck_eq b9373).symm.trans (by decide +kernel : numericMixedCheck b9373 = true), Bool.true_or]

private theorem pass9373 : (mixedCheck b9373 || distinguishes numericPairs b9373 || distinguishes (singletonReturnSignature [32]) b9373) = true := by
  rw [baseline9373, Bool.true_or]

def b9374 : Bucket := ([6005, 402, 1645], [[10, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9374 : b9374.2.all (fun w => decide (numericShortKey w = b9374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9374 : (mixedCheck b9374 || distinguishes numericPairs b9374) = true := by
  rw [show mixedCheck b9374 = true from (numericMixedCheck_eq b9374).symm.trans (by decide +kernel : numericMixedCheck b9374 = true), Bool.true_or]

private theorem pass9374 : (mixedCheck b9374 || distinguishes numericPairs b9374 || distinguishes (singletonReturnSignature [32]) b9374) = true := by
  rw [baseline9374, Bool.true_or]

def b9375 : Bucket := ([6006, 368, 1400], [[8, 7, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs9375 : b9375.2.all (fun w => decide (numericShortKey w = b9375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9375 : (mixedCheck b9375 || distinguishes numericPairs b9375) = true := by
  rw [show mixedCheck b9375 = true from (numericMixedCheck_eq b9375).symm.trans (by decide +kernel : numericMixedCheck b9375 = true), Bool.true_or]

private theorem pass9375 : (mixedCheck b9375 || distinguishes numericPairs b9375 || distinguishes (singletonReturnSignature [32]) b9375) = true := by
  rw [baseline9375, Bool.true_or]

def b9376 : Bucket := ([6006, 397, 1593], [[9, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9376 : b9376.2.all (fun w => decide (numericShortKey w = b9376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9376 : (mixedCheck b9376 || distinguishes numericPairs b9376) = true := by
  rw [show mixedCheck b9376 = true from (numericMixedCheck_eq b9376).symm.trans (by decide +kernel : numericMixedCheck b9376 = true), Bool.true_or]

private theorem pass9376 : (mixedCheck b9376 || distinguishes numericPairs b9376 || distinguishes (singletonReturnSignature [32]) b9376) = true := by
  rw [baseline9376, Bool.true_or]

def b9377 : Bucket := ([6007, 391, 1532], [[10, 10, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9377 : b9377.2.all (fun w => decide (numericShortKey w = b9377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9377 : (mixedCheck b9377 || distinguishes numericPairs b9377) = true := by
  rw [show mixedCheck b9377 = true from (numericMixedCheck_eq b9377).symm.trans (by decide +kernel : numericMixedCheck b9377 = true), Bool.true_or]

private theorem pass9377 : (mixedCheck b9377 || distinguishes numericPairs b9377 || distinguishes (singletonReturnSignature [32]) b9377) = true := by
  rw [baseline9377, Bool.true_or]

def b9378 : Bucket := ([6007, 409, 1700], [[12, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9378 : b9378.2.all (fun w => decide (numericShortKey w = b9378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9378 : (mixedCheck b9378 || distinguishes numericPairs b9378) = true := by
  rw [show mixedCheck b9378 = true from (numericMixedCheck_eq b9378).symm.trans (by decide +kernel : numericMixedCheck b9378 = true), Bool.true_or]

private theorem pass9378 : (mixedCheck b9378 || distinguishes numericPairs b9378 || distinguishes (singletonReturnSignature [32]) b9378) = true := by
  rw [baseline9378, Bool.true_or]

def b9379 : Bucket := ([6008, 379, 1481], [[8, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9379 : b9379.2.all (fun w => decide (numericShortKey w = b9379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9379 : (mixedCheck b9379 || distinguishes numericPairs b9379) = true := by
  rw [show mixedCheck b9379 = true from (numericMixedCheck_eq b9379).symm.trans (by decide +kernel : numericMixedCheck b9379 = true), Bool.true_or]

private theorem pass9379 : (mixedCheck b9379 || distinguishes numericPairs b9379 || distinguishes (singletonReturnSignature [32]) b9379) = true := by
  rw [baseline9379, Bool.true_or]

def b9380 : Bucket := ([6008, 386, 1505], [[10, 6, 5, 4, 2, 2, 2, 2, 2, 2], [10, 10, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs9380 : b9380.2.all (fun w => decide (numericShortKey w = b9380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9380 : (mixedCheck b9380 || distinguishes numericPairs b9380) = true := by
  rw [show mixedCheck b9380 = true from (numericMixedCheck_eq b9380).symm.trans (by decide +kernel : numericMixedCheck b9380 = true), Bool.true_or]

private theorem pass9380 : (mixedCheck b9380 || distinguishes numericPairs b9380 || distinguishes (singletonReturnSignature [32]) b9380) = true := by
  rw [baseline9380, Bool.true_or]

def b9381 : Bucket := ([6009, 400, 1617], [[11, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9381 : b9381.2.all (fun w => decide (numericShortKey w = b9381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9381 : (mixedCheck b9381 || distinguishes numericPairs b9381) = true := by
  rw [show mixedCheck b9381 = true from (numericMixedCheck_eq b9381).symm.trans (by decide +kernel : numericMixedCheck b9381 = true), Bool.true_or]

private theorem pass9381 : (mixedCheck b9381 || distinguishes numericPairs b9381 || distinguishes (singletonReturnSignature [32]) b9381) = true := by
  rw [baseline9381, Bool.true_or]

def b9382 : Bucket := ([6011, 395, 1595], [[10, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9382 : b9382.2.all (fun w => decide (numericShortKey w = b9382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9382 : (mixedCheck b9382 || distinguishes numericPairs b9382) = true := by
  rw [show mixedCheck b9382 = true from (numericMixedCheck_eq b9382).symm.trans (by decide +kernel : numericMixedCheck b9382 = true), Bool.true_or]

private theorem pass9382 : (mixedCheck b9382 || distinguishes numericPairs b9382 || distinguishes (singletonReturnSignature [32]) b9382) = true := by
  rw [baseline9382, Bool.true_or]

def b9383 : Bucket := ([6014, 379, 1473], [[8, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9383 : b9383.2.all (fun w => decide (numericShortKey w = b9383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9383 : (mixedCheck b9383 || distinguishes numericPairs b9383) = true := by
  rw [show mixedCheck b9383 = true from (numericMixedCheck_eq b9383).symm.trans (by decide +kernel : numericMixedCheck b9383 = true), Bool.true_or]

private theorem pass9383 : (mixedCheck b9383 || distinguishes numericPairs b9383 || distinguishes (singletonReturnSignature [32]) b9383) = true := by
  rw [baseline9383, Bool.true_or]

def b9384 : Bucket := ([6014, 401, 1628], [[11, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9384 : b9384.2.all (fun w => decide (numericShortKey w = b9384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9384 : (mixedCheck b9384 || distinguishes numericPairs b9384) = true := by
  rw [show mixedCheck b9384 = true from (numericMixedCheck_eq b9384).symm.trans (by decide +kernel : numericMixedCheck b9384 = true), Bool.true_or]

private theorem pass9384 : (mixedCheck b9384 || distinguishes numericPairs b9384 || distinguishes (singletonReturnSignature [32]) b9384) = true := by
  rw [baseline9384, Bool.true_or]

def b9385 : Bucket := ([6015, 384, 1488], [[8, 8, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9385 : b9385.2.all (fun w => decide (numericShortKey w = b9385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9385 : (mixedCheck b9385 || distinguishes numericPairs b9385) = true := by
  rw [show mixedCheck b9385 = true from (numericMixedCheck_eq b9385).symm.trans (by decide +kernel : numericMixedCheck b9385 = true), Bool.true_or]

private theorem pass9385 : (mixedCheck b9385 || distinguishes numericPairs b9385 || distinguishes (singletonReturnSignature [32]) b9385) = true := by
  rw [baseline9385, Bool.true_or]

def b9386 : Bucket := ([6015, 385, 1516], [[10, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9386 : b9386.2.all (fun w => decide (numericShortKey w = b9386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9386 : (mixedCheck b9386 || distinguishes numericPairs b9386) = true := by
  rw [show mixedCheck b9386 = true from (numericMixedCheck_eq b9386).symm.trans (by decide +kernel : numericMixedCheck b9386 = true), Bool.true_or]

private theorem pass9386 : (mixedCheck b9386 || distinguishes numericPairs b9386 || distinguishes (singletonReturnSignature [32]) b9386) = true := by
  rw [baseline9386, Bool.true_or]

def b9387 : Bucket := ([6015, 402, 1629], [[10, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9387 : b9387.2.all (fun w => decide (numericShortKey w = b9387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9387 : (mixedCheck b9387 || distinguishes numericPairs b9387) = true := by
  rw [show mixedCheck b9387 = true from (numericMixedCheck_eq b9387).symm.trans (by decide +kernel : numericMixedCheck b9387 = true), Bool.true_or]

private theorem pass9387 : (mixedCheck b9387 || distinguishes numericPairs b9387 || distinguishes (singletonReturnSignature [32]) b9387) = true := by
  rw [baseline9387, Bool.true_or]

def b9388 : Bucket := ([6015, 403, 1659], [[12, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9388 : b9388.2.all (fun w => decide (numericShortKey w = b9388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9388 : (mixedCheck b9388 || distinguishes numericPairs b9388) = true := by
  rw [show mixedCheck b9388 = true from (numericMixedCheck_eq b9388).symm.trans (by decide +kernel : numericMixedCheck b9388 = true), Bool.true_or]

private theorem pass9388 : (mixedCheck b9388 || distinguishes numericPairs b9388 || distinguishes (singletonReturnSignature [32]) b9388) = true := by
  rw [baseline9388, Bool.true_or]

def b9389 : Bucket := ([6015, 406, 1675], [[11, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9389 : b9389.2.all (fun w => decide (numericShortKey w = b9389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9389 : (mixedCheck b9389 || distinguishes numericPairs b9389) = true := by
  rw [show mixedCheck b9389 = true from (numericMixedCheck_eq b9389).symm.trans (by decide +kernel : numericMixedCheck b9389 = true), Bool.true_or]

private theorem pass9389 : (mixedCheck b9389 || distinguishes numericPairs b9389 || distinguishes (singletonReturnSignature [32]) b9389) = true := by
  rw [baseline9389, Bool.true_or]

def b9390 : Bucket := ([6015, 407, 1644], [[11, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9390 : b9390.2.all (fun w => decide (numericShortKey w = b9390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9390 : (mixedCheck b9390 || distinguishes numericPairs b9390) = true := by
  rw [show mixedCheck b9390 = true from (numericMixedCheck_eq b9390).symm.trans (by decide +kernel : numericMixedCheck b9390 = true), Bool.true_or]

private theorem pass9390 : (mixedCheck b9390 || distinguishes numericPairs b9390 || distinguishes (singletonReturnSignature [32]) b9390) = true := by
  rw [baseline9390, Bool.true_or]

def b9391 : Bucket := ([6017, 372, 1434], [[8, 5, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9391 : b9391.2.all (fun w => decide (numericShortKey w = b9391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9391 : (mixedCheck b9391 || distinguishes numericPairs b9391) = true := by
  rw [show mixedCheck b9391 = true from (numericMixedCheck_eq b9391).symm.trans (by decide +kernel : numericMixedCheck b9391 = true), Bool.true_or]

private theorem pass9391 : (mixedCheck b9391 || distinguishes numericPairs b9391 || distinguishes (singletonReturnSignature [32]) b9391) = true := by
  rw [baseline9391, Bool.true_or]

def b9392 : Bucket := ([6017, 382, 1474], [[8, 7, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9392 : b9392.2.all (fun w => decide (numericShortKey w = b9392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9392 : (mixedCheck b9392 || distinguishes numericPairs b9392) = true := by
  rw [show mixedCheck b9392 = true from (numericMixedCheck_eq b9392).symm.trans (by decide +kernel : numericMixedCheck b9392 = true), Bool.true_or]

private theorem pass9392 : (mixedCheck b9392 || distinguishes numericPairs b9392 || distinguishes (singletonReturnSignature [32]) b9392) = true := by
  rw [baseline9392, Bool.true_or]

def b9393 : Bucket := ([6017, 393, 1555], [[10, 9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9393 : b9393.2.all (fun w => decide (numericShortKey w = b9393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9393 : (mixedCheck b9393 || distinguishes numericPairs b9393) = true := by
  rw [show mixedCheck b9393 = true from (numericMixedCheck_eq b9393).symm.trans (by decide +kernel : numericMixedCheck b9393 = true), Bool.true_or]

private theorem pass9393 : (mixedCheck b9393 || distinguishes numericPairs b9393 || distinguishes (singletonReturnSignature [32]) b9393) = true := by
  rw [baseline9393, Bool.true_or]

def b9394 : Bucket := ([6017, 395, 1560], [[8, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9394 : b9394.2.all (fun w => decide (numericShortKey w = b9394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9394 : (mixedCheck b9394 || distinguishes numericPairs b9394) = true := by
  rw [show mixedCheck b9394 = true from (numericMixedCheck_eq b9394).symm.trans (by decide +kernel : numericMixedCheck b9394 = true), Bool.true_or]

private theorem pass9394 : (mixedCheck b9394 || distinguishes numericPairs b9394 || distinguishes (singletonReturnSignature [32]) b9394) = true := by
  rw [baseline9394, Bool.true_or]

def b9395 : Bucket := ([6017, 405, 1660], [[12, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9395 : b9395.2.all (fun w => decide (numericShortKey w = b9395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9395 : (mixedCheck b9395 || distinguishes numericPairs b9395) = true := by
  rw [show mixedCheck b9395 = true from (numericMixedCheck_eq b9395).symm.trans (by decide +kernel : numericMixedCheck b9395 = true), Bool.true_or]

private theorem pass9395 : (mixedCheck b9395 || distinguishes numericPairs b9395 || distinguishes (singletonReturnSignature [32]) b9395) = true := by
  rw [baseline9395, Bool.true_or]

def b9396 : Bucket := ([6018, 406, 1666], [[11, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9396 : b9396.2.all (fun w => decide (numericShortKey w = b9396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9396 : (mixedCheck b9396 || distinguishes numericPairs b9396) = true := by
  rw [show mixedCheck b9396 = true from (numericMixedCheck_eq b9396).symm.trans (by decide +kernel : numericMixedCheck b9396 = true), Bool.true_or]

private theorem pass9396 : (mixedCheck b9396 || distinguishes numericPairs b9396 || distinguishes (singletonReturnSignature [32]) b9396) = true := by
  rw [baseline9396, Bool.true_or]

def b9397 : Bucket := ([6019, 375, 1454], [[9, 5, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs9397 : b9397.2.all (fun w => decide (numericShortKey w = b9397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9397 : (mixedCheck b9397 || distinguishes numericPairs b9397) = true := by
  rw [show mixedCheck b9397 = true from (numericMixedCheck_eq b9397).symm.trans (by decide +kernel : numericMixedCheck b9397 = true), Bool.true_or]

private theorem pass9397 : (mixedCheck b9397 || distinguishes numericPairs b9397 || distinguishes (singletonReturnSignature [32]) b9397) = true := by
  rw [baseline9397, Bool.true_or]

def b9398 : Bucket := ([6019, 380, 1463], [[8, 7, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9398 : b9398.2.all (fun w => decide (numericShortKey w = b9398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9398 : (mixedCheck b9398 || distinguishes numericPairs b9398) = true := by
  rw [show mixedCheck b9398 = true from (numericMixedCheck_eq b9398).symm.trans (by decide +kernel : numericMixedCheck b9398 = true), Bool.true_or]

private theorem pass9398 : (mixedCheck b9398 || distinguishes numericPairs b9398 || distinguishes (singletonReturnSignature [32]) b9398) = true := by
  rw [baseline9398, Bool.true_or]

def b9399 : Bucket := ([6020, 388, 1524], [[9, 9, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9399 : b9399.2.all (fun w => decide (numericShortKey w = b9399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9399 : (mixedCheck b9399 || distinguishes numericPairs b9399) = true := by
  rw [show mixedCheck b9399 = true from (numericMixedCheck_eq b9399).symm.trans (by decide +kernel : numericMixedCheck b9399 = true), Bool.true_or]

private theorem pass9399 : (mixedCheck b9399 || distinguishes numericPairs b9399 || distinguishes (singletonReturnSignature [32]) b9399) = true := by
  rw [baseline9399, Bool.true_or]

def b9400 : Bucket := ([6021, 391, 1536], [[9, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9400 : b9400.2.all (fun w => decide (numericShortKey w = b9400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9400 : (mixedCheck b9400 || distinguishes numericPairs b9400) = true := by
  rw [show mixedCheck b9400 = true from (numericMixedCheck_eq b9400).symm.trans (by decide +kernel : numericMixedCheck b9400 = true), Bool.true_or]

private theorem pass9400 : (mixedCheck b9400 || distinguishes numericPairs b9400 || distinguishes (singletonReturnSignature [32]) b9400) = true := by
  rw [baseline9400, Bool.true_or]

def b9401 : Bucket := ([6021, 411, 1683], [[13, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9401 : b9401.2.all (fun w => decide (numericShortKey w = b9401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9401 : (mixedCheck b9401 || distinguishes numericPairs b9401) = true := by
  rw [show mixedCheck b9401 = true from (numericMixedCheck_eq b9401).symm.trans (by decide +kernel : numericMixedCheck b9401 = true), Bool.true_or]

private theorem pass9401 : (mixedCheck b9401 || distinguishes numericPairs b9401 || distinguishes (singletonReturnSignature [32]) b9401) = true := by
  rw [baseline9401, Bool.true_or]

def b9402 : Bucket := ([6022, 380, 1498], [[9, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs9402 : b9402.2.all (fun w => decide (numericShortKey w = b9402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9402 : (mixedCheck b9402 || distinguishes numericPairs b9402) = true := by
  rw [show mixedCheck b9402 = true from (numericMixedCheck_eq b9402).symm.trans (by decide +kernel : numericMixedCheck b9402 = true), Bool.true_or]

private theorem pass9402 : (mixedCheck b9402 || distinguishes numericPairs b9402 || distinguishes (singletonReturnSignature [32]) b9402) = true := by
  rw [baseline9402, Bool.true_or]

def b9403 : Bucket := ([6022, 392, 1580], [[11, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9403 : b9403.2.all (fun w => decide (numericShortKey w = b9403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9403 : (mixedCheck b9403 || distinguishes numericPairs b9403) = true := by
  rw [show mixedCheck b9403 = true from (numericMixedCheck_eq b9403).symm.trans (by decide +kernel : numericMixedCheck b9403 = true), Bool.true_or]

private theorem pass9403 : (mixedCheck b9403 || distinguishes numericPairs b9403 || distinguishes (singletonReturnSignature [32]) b9403) = true := by
  rw [baseline9403, Bool.true_or]

def b9404 : Bucket := ([6022, 411, 1702], [[13, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9404 : b9404.2.all (fun w => decide (numericShortKey w = b9404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9404 : (mixedCheck b9404 || distinguishes numericPairs b9404) = true := by
  rw [show mixedCheck b9404 = true from (numericMixedCheck_eq b9404).symm.trans (by decide +kernel : numericMixedCheck b9404 = true), Bool.true_or]

private theorem pass9404 : (mixedCheck b9404 || distinguishes numericPairs b9404 || distinguishes (singletonReturnSignature [32]) b9404) = true := by
  rw [baseline9404, Bool.true_or]

def b9405 : Bucket := ([6023, 390, 1553], [[10, 9, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9405 : b9405.2.all (fun w => decide (numericShortKey w = b9405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9405 : (mixedCheck b9405 || distinguishes numericPairs b9405) = true := by
  rw [show mixedCheck b9405 = true from (numericMixedCheck_eq b9405).symm.trans (by decide +kernel : numericMixedCheck b9405 = true), Bool.true_or]

private theorem pass9405 : (mixedCheck b9405 || distinguishes numericPairs b9405 || distinguishes (singletonReturnSignature [32]) b9405) = true := by
  rw [baseline9405, Bool.true_or]

def b9406 : Bucket := ([6023, 395, 1582], [[11, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9406 : b9406.2.all (fun w => decide (numericShortKey w = b9406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9406 : (mixedCheck b9406 || distinguishes numericPairs b9406) = true := by
  rw [show mixedCheck b9406 = true from (numericMixedCheck_eq b9406).symm.trans (by decide +kernel : numericMixedCheck b9406 = true), Bool.true_or]

private theorem pass9406 : (mixedCheck b9406 || distinguishes numericPairs b9406 || distinguishes (singletonReturnSignature [32]) b9406) = true := by
  rw [baseline9406, Bool.true_or]

def b9407 : Bucket := ([6024, 381, 1470], [[7, 7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9407 : b9407.2.all (fun w => decide (numericShortKey w = b9407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9407 : (mixedCheck b9407 || distinguishes numericPairs b9407) = true := by
  rw [show mixedCheck b9407 = true from (numericMixedCheck_eq b9407).symm.trans (by decide +kernel : numericMixedCheck b9407 = true), Bool.true_or]

private theorem pass9407 : (mixedCheck b9407 || distinguishes numericPairs b9407 || distinguishes (singletonReturnSignature [32]) b9407) = true := by
  rw [baseline9407, Bool.true_or]

def b9408 : Bucket := ([6024, 384, 1486], [[8, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9408 : b9408.2.all (fun w => decide (numericShortKey w = b9408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9408 : (mixedCheck b9408 || distinguishes numericPairs b9408) = true := by
  rw [show mixedCheck b9408 = true from (numericMixedCheck_eq b9408).symm.trans (by decide +kernel : numericMixedCheck b9408 = true), Bool.true_or]

private theorem pass9408 : (mixedCheck b9408 || distinguishes numericPairs b9408 || distinguishes (singletonReturnSignature [32]) b9408) = true := by
  rw [baseline9408, Bool.true_or]

def b9409 : Bucket := ([6025, 388, 1514], [[8, 8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9409 : b9409.2.all (fun w => decide (numericShortKey w = b9409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9409 : (mixedCheck b9409 || distinguishes numericPairs b9409) = true := by
  rw [show mixedCheck b9409 = true from (numericMixedCheck_eq b9409).symm.trans (by decide +kernel : numericMixedCheck b9409 = true), Bool.true_or]

private theorem pass9409 : (mixedCheck b9409 || distinguishes numericPairs b9409 || distinguishes (singletonReturnSignature [32]) b9409) = true := by
  rw [baseline9409, Bool.true_or]

def b9410 : Bucket := ([6025, 397, 1619], [[10, 7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9410 : b9410.2.all (fun w => decide (numericShortKey w = b9410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9410 : (mixedCheck b9410 || distinguishes numericPairs b9410) = true := by
  rw [show mixedCheck b9410 = true from (numericMixedCheck_eq b9410).symm.trans (by decide +kernel : numericMixedCheck b9410 = true), Bool.true_or]

private theorem pass9410 : (mixedCheck b9410 || distinguishes numericPairs b9410 || distinguishes (singletonReturnSignature [32]) b9410) = true := by
  rw [baseline9410, Bool.true_or]

def b9411 : Bucket := ([6026, 372, 1401], [[8, 8, 6, 4, 3, 3, 2, 2, 1]])

private theorem hs9411 : b9411.2.all (fun w => decide (numericShortKey w = b9411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9411 : (mixedCheck b9411 || distinguishes numericPairs b9411) = true := by
  rw [show mixedCheck b9411 = true from (numericMixedCheck_eq b9411).symm.trans (by decide +kernel : numericMixedCheck b9411 = true), Bool.true_or]

private theorem pass9411 : (mixedCheck b9411 || distinguishes numericPairs b9411 || distinguishes (singletonReturnSignature [32]) b9411) = true := by
  rw [baseline9411, Bool.true_or]

def b9412 : Bucket := ([6026, 381, 1468], [[9, 8, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs9412 : b9412.2.all (fun w => decide (numericShortKey w = b9412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9412 : (mixedCheck b9412 || distinguishes numericPairs b9412) = true := by
  rw [show mixedCheck b9412 = true from (numericMixedCheck_eq b9412).symm.trans (by decide +kernel : numericMixedCheck b9412 = true), Bool.true_or]

private theorem pass9412 : (mixedCheck b9412 || distinguishes numericPairs b9412 || distinguishes (singletonReturnSignature [32]) b9412) = true := by
  rw [baseline9412, Bool.true_or]

def b9413 : Bucket := ([6027, 386, 1542], [[10, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs9413 : b9413.2.all (fun w => decide (numericShortKey w = b9413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9413 : (mixedCheck b9413 || distinguishes numericPairs b9413) = true := by
  rw [show mixedCheck b9413 = true from (numericMixedCheck_eq b9413).symm.trans (by decide +kernel : numericMixedCheck b9413 = true), Bool.true_or]

private theorem pass9413 : (mixedCheck b9413 || distinguishes numericPairs b9413 || distinguishes (singletonReturnSignature [32]) b9413) = true := by
  rw [baseline9413, Bool.true_or]

def b9414 : Bucket := ([6027, 388, 1513], [[7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9414 : b9414.2.all (fun w => decide (numericShortKey w = b9414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9414 : (mixedCheck b9414 || distinguishes numericPairs b9414) = true := by
  rw [show mixedCheck b9414 = true from (numericMixedCheck_eq b9414).symm.trans (by decide +kernel : numericMixedCheck b9414 = true), Bool.true_or]

private theorem pass9414 : (mixedCheck b9414 || distinguishes numericPairs b9414 || distinguishes (singletonReturnSignature [32]) b9414) = true := by
  rw [baseline9414, Bool.true_or]

def b9415 : Bucket := ([6028, 398, 1632], [[10, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9415 : b9415.2.all (fun w => decide (numericShortKey w = b9415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9415 : (mixedCheck b9415 || distinguishes numericPairs b9415) = true := by
  rw [show mixedCheck b9415 = true from (numericMixedCheck_eq b9415).symm.trans (by decide +kernel : numericMixedCheck b9415 = true), Bool.true_or]

private theorem pass9415 : (mixedCheck b9415 || distinguishes numericPairs b9415 || distinguishes (singletonReturnSignature [32]) b9415) = true := by
  rw [baseline9415, Bool.true_or]

def b9416 : Bucket := ([6028, 402, 1652], [[11, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9416 : b9416.2.all (fun w => decide (numericShortKey w = b9416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9416 : (mixedCheck b9416 || distinguishes numericPairs b9416) = true := by
  rw [show mixedCheck b9416 = true from (numericMixedCheck_eq b9416).symm.trans (by decide +kernel : numericMixedCheck b9416 = true), Bool.true_or]

private theorem pass9416 : (mixedCheck b9416 || distinguishes numericPairs b9416 || distinguishes (singletonReturnSignature [32]) b9416) = true := by
  rw [baseline9416, Bool.true_or]

def b9417 : Bucket := ([6029, 383, 1492], [[8, 8, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9417 : b9417.2.all (fun w => decide (numericShortKey w = b9417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9417 : (mixedCheck b9417 || distinguishes numericPairs b9417) = true := by
  rw [show mixedCheck b9417 = true from (numericMixedCheck_eq b9417).symm.trans (by decide +kernel : numericMixedCheck b9417 = true), Bool.true_or]

private theorem pass9417 : (mixedCheck b9417 || distinguishes numericPairs b9417 || distinguishes (singletonReturnSignature [32]) b9417) = true := by
  rw [baseline9417, Bool.true_or]

def b9418 : Bucket := ([6030, 376, 1458], [[9, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9418 : b9418.2.all (fun w => decide (numericShortKey w = b9418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9418 : (mixedCheck b9418 || distinguishes numericPairs b9418) = true := by
  rw [show mixedCheck b9418 = true from (numericMixedCheck_eq b9418).symm.trans (by decide +kernel : numericMixedCheck b9418 = true), Bool.true_or]

private theorem pass9418 : (mixedCheck b9418 || distinguishes numericPairs b9418 || distinguishes (singletonReturnSignature [32]) b9418) = true := by
  rw [baseline9418, Bool.true_or]

def b9419 : Bucket := ([6031, 376, 1461], [[8, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9419 : b9419.2.all (fun w => decide (numericShortKey w = b9419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9419 : (mixedCheck b9419 || distinguishes numericPairs b9419) = true := by
  rw [show mixedCheck b9419 = true from (numericMixedCheck_eq b9419).symm.trans (by decide +kernel : numericMixedCheck b9419 = true), Bool.true_or]

private theorem pass9419 : (mixedCheck b9419 || distinguishes numericPairs b9419 || distinguishes (singletonReturnSignature [32]) b9419) = true := by
  rw [baseline9419, Bool.true_or]

def b9420 : Bucket := ([6031, 391, 1555], [[8, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9420 : b9420.2.all (fun w => decide (numericShortKey w = b9420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9420 : (mixedCheck b9420 || distinguishes numericPairs b9420) = true := by
  rw [show mixedCheck b9420 = true from (numericMixedCheck_eq b9420).symm.trans (by decide +kernel : numericMixedCheck b9420 = true), Bool.true_or]

private theorem pass9420 : (mixedCheck b9420 || distinguishes numericPairs b9420 || distinguishes (singletonReturnSignature [32]) b9420) = true := by
  rw [baseline9420, Bool.true_or]

def b9421 : Bucket := ([6033, 381, 1495], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9421 : b9421.2.all (fun w => decide (numericShortKey w = b9421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9421 : (mixedCheck b9421 || distinguishes numericPairs b9421) = true := by
  rw [show mixedCheck b9421 = true from (numericMixedCheck_eq b9421).symm.trans (by decide +kernel : numericMixedCheck b9421 = true), Bool.true_or]

private theorem pass9421 : (mixedCheck b9421 || distinguishes numericPairs b9421 || distinguishes (singletonReturnSignature [32]) b9421) = true := by
  rw [baseline9421, Bool.true_or]

def b9422 : Bucket := ([6033, 397, 1605], [[10, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9422 : b9422.2.all (fun w => decide (numericShortKey w = b9422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9422 : (mixedCheck b9422 || distinguishes numericPairs b9422) = true := by
  rw [show mixedCheck b9422 = true from (numericMixedCheck_eq b9422).symm.trans (by decide +kernel : numericMixedCheck b9422 = true), Bool.true_or]

private theorem pass9422 : (mixedCheck b9422 || distinguishes numericPairs b9422 || distinguishes (singletonReturnSignature [32]) b9422) = true := by
  rw [baseline9422, Bool.true_or]

def b9423 : Bucket := ([6034, 388, 1516], [[9, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9423 : b9423.2.all (fun w => decide (numericShortKey w = b9423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9423 : (mixedCheck b9423 || distinguishes numericPairs b9423) = true := by
  rw [show mixedCheck b9423 = true from (numericMixedCheck_eq b9423).symm.trans (by decide +kernel : numericMixedCheck b9423 = true), Bool.true_or]

private theorem pass9423 : (mixedCheck b9423 || distinguishes numericPairs b9423 || distinguishes (singletonReturnSignature [32]) b9423) = true := by
  rw [baseline9423, Bool.true_or]

def b9424 : Bucket := ([6036, 393, 1569], [[8, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9424 : b9424.2.all (fun w => decide (numericShortKey w = b9424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9424 : (mixedCheck b9424 || distinguishes numericPairs b9424) = true := by
  rw [show mixedCheck b9424 = true from (numericMixedCheck_eq b9424).symm.trans (by decide +kernel : numericMixedCheck b9424 = true), Bool.true_or]

private theorem pass9424 : (mixedCheck b9424 || distinguishes numericPairs b9424 || distinguishes (singletonReturnSignature [32]) b9424) = true := by
  rw [baseline9424, Bool.true_or]

def b9425 : Bucket := ([6036, 399, 1593], [[9, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9425 : b9425.2.all (fun w => decide (numericShortKey w = b9425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9425 : (mixedCheck b9425 || distinguishes numericPairs b9425) = true := by
  rw [show mixedCheck b9425 = true from (numericMixedCheck_eq b9425).symm.trans (by decide +kernel : numericMixedCheck b9425 = true), Bool.true_or]

private theorem pass9425 : (mixedCheck b9425 || distinguishes numericPairs b9425 || distinguishes (singletonReturnSignature [32]) b9425) = true := by
  rw [baseline9425, Bool.true_or]

def b9426 : Bucket := ([6037, 380, 1481], [[9, 7, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9426 : b9426.2.all (fun w => decide (numericShortKey w = b9426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9426 : (mixedCheck b9426 || distinguishes numericPairs b9426) = true := by
  rw [show mixedCheck b9426 = true from (numericMixedCheck_eq b9426).symm.trans (by decide +kernel : numericMixedCheck b9426 = true), Bool.true_or]

private theorem pass9426 : (mixedCheck b9426 || distinguishes numericPairs b9426 || distinguishes (singletonReturnSignature [32]) b9426) = true := by
  rw [baseline9426, Bool.true_or]

def b9427 : Bucket := ([6037, 384, 1503], [[8, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9427 : b9427.2.all (fun w => decide (numericShortKey w = b9427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9427 : (mixedCheck b9427 || distinguishes numericPairs b9427) = true := by
  rw [show mixedCheck b9427 = true from (numericMixedCheck_eq b9427).symm.trans (by decide +kernel : numericMixedCheck b9427 = true), Bool.true_or]

private theorem pass9427 : (mixedCheck b9427 || distinguishes numericPairs b9427 || distinguishes (singletonReturnSignature [32]) b9427) = true := by
  rw [baseline9427, Bool.true_or]

def b9428 : Bucket := ([6037, 398, 1623], [[11, 7, 3, 3, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9428 : b9428.2.all (fun w => decide (numericShortKey w = b9428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9428 : (mixedCheck b9428 || distinguishes numericPairs b9428) = true := by
  rw [show mixedCheck b9428 = true from (numericMixedCheck_eq b9428).symm.trans (by decide +kernel : numericMixedCheck b9428 = true), Bool.true_or]

private theorem pass9428 : (mixedCheck b9428 || distinguishes numericPairs b9428 || distinguishes (singletonReturnSignature [32]) b9428) = true := by
  rw [baseline9428, Bool.true_or]

def b9429 : Bucket := ([6038, 393, 1543], [[8, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9429 : b9429.2.all (fun w => decide (numericShortKey w = b9429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9429 : (mixedCheck b9429 || distinguishes numericPairs b9429) = true := by
  rw [show mixedCheck b9429 = true from (numericMixedCheck_eq b9429).symm.trans (by decide +kernel : numericMixedCheck b9429 = true), Bool.true_or]

private theorem pass9429 : (mixedCheck b9429 || distinguishes numericPairs b9429 || distinguishes (singletonReturnSignature [32]) b9429) = true := by
  rw [baseline9429, Bool.true_or]

def b9430 : Bucket := ([6039, 400, 1595], [[10, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9430 : b9430.2.all (fun w => decide (numericShortKey w = b9430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9430 : (mixedCheck b9430 || distinguishes numericPairs b9430) = true := by
  rw [show mixedCheck b9430 = true from (numericMixedCheck_eq b9430).symm.trans (by decide +kernel : numericMixedCheck b9430 = true), Bool.true_or]

private theorem pass9430 : (mixedCheck b9430 || distinguishes numericPairs b9430 || distinguishes (singletonReturnSignature [32]) b9430) = true := by
  rw [baseline9430, Bool.true_or]

def b9431 : Bucket := ([6040, 392, 1534], [[10, 10, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9431 : b9431.2.all (fun w => decide (numericShortKey w = b9431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9431 : (mixedCheck b9431 || distinguishes numericPairs b9431) = true := by
  rw [show mixedCheck b9431 = true from (numericMixedCheck_eq b9431).symm.trans (by decide +kernel : numericMixedCheck b9431 = true), Bool.true_or]

private theorem pass9431 : (mixedCheck b9431 || distinguishes numericPairs b9431 || distinguishes (singletonReturnSignature [32]) b9431) = true := by
  rw [baseline9431, Bool.true_or]

def b9432 : Bucket := ([6040, 392, 1580], [[9, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9432 : b9432.2.all (fun w => decide (numericShortKey w = b9432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9432 : (mixedCheck b9432 || distinguishes numericPairs b9432) = true := by
  rw [show mixedCheck b9432 = true from (numericMixedCheck_eq b9432).symm.trans (by decide +kernel : numericMixedCheck b9432 = true), Bool.true_or]

private theorem pass9432 : (mixedCheck b9432 || distinguishes numericPairs b9432 || distinguishes (singletonReturnSignature [32]) b9432) = true := by
  rw [baseline9432, Bool.true_or]

def b9433 : Bucket := ([6040, 396, 1585], [[10, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9433 : b9433.2.all (fun w => decide (numericShortKey w = b9433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9433 : (mixedCheck b9433 || distinguishes numericPairs b9433) = true := by
  rw [show mixedCheck b9433 = true from (numericMixedCheck_eq b9433).symm.trans (by decide +kernel : numericMixedCheck b9433 = true), Bool.true_or]

private theorem pass9433 : (mixedCheck b9433 || distinguishes numericPairs b9433 || distinguishes (singletonReturnSignature [32]) b9433) = true := by
  rw [baseline9433, Bool.true_or]

def b9434 : Bucket := ([6040, 408, 1683], [[11, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9434 : b9434.2.all (fun w => decide (numericShortKey w = b9434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9434 : (mixedCheck b9434 || distinguishes numericPairs b9434) = true := by
  rw [show mixedCheck b9434 = true from (numericMixedCheck_eq b9434).symm.trans (by decide +kernel : numericMixedCheck b9434 = true), Bool.true_or]

private theorem pass9434 : (mixedCheck b9434 || distinguishes numericPairs b9434 || distinguishes (singletonReturnSignature [32]) b9434) = true := by
  rw [baseline9434, Bool.true_or]

def b9435 : Bucket := ([6040, 410, 1693], [[13, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9435 : b9435.2.all (fun w => decide (numericShortKey w = b9435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9435 : (mixedCheck b9435 || distinguishes numericPairs b9435) = true := by
  rw [show mixedCheck b9435 = true from (numericMixedCheck_eq b9435).symm.trans (by decide +kernel : numericMixedCheck b9435 = true), Bool.true_or]

private theorem pass9435 : (mixedCheck b9435 || distinguishes numericPairs b9435 || distinguishes (singletonReturnSignature [32]) b9435) = true := by
  rw [baseline9435, Bool.true_or]

def b9436 : Bucket := ([6041, 379, 1464], [[9, 6, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs9436 : b9436.2.all (fun w => decide (numericShortKey w = b9436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9436 : (mixedCheck b9436 || distinguishes numericPairs b9436) = true := by
  rw [show mixedCheck b9436 = true from (numericMixedCheck_eq b9436).symm.trans (by decide +kernel : numericMixedCheck b9436 = true), Bool.true_or]

private theorem pass9436 : (mixedCheck b9436 || distinguishes numericPairs b9436 || distinguishes (singletonReturnSignature [32]) b9436) = true := by
  rw [baseline9436, Bool.true_or]

def b9437 : Bucket := ([6041, 384, 1526], [[9, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9437 : b9437.2.all (fun w => decide (numericShortKey w = b9437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9437 : (mixedCheck b9437 || distinguishes numericPairs b9437) = true := by
  rw [show mixedCheck b9437 = true from (numericMixedCheck_eq b9437).symm.trans (by decide +kernel : numericMixedCheck b9437 = true), Bool.true_or]

private theorem pass9437 : (mixedCheck b9437 || distinguishes numericPairs b9437 || distinguishes (singletonReturnSignature [32]) b9437) = true := by
  rw [baseline9437, Bool.true_or]

def b9438 : Bucket := ([6041, 392, 1553], [[8, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9438 : b9438.2.all (fun w => decide (numericShortKey w = b9438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9438 : (mixedCheck b9438 || distinguishes numericPairs b9438) = true := by
  rw [show mixedCheck b9438 = true from (numericMixedCheck_eq b9438).symm.trans (by decide +kernel : numericMixedCheck b9438 = true), Bool.true_or]

private theorem pass9438 : (mixedCheck b9438 || distinguishes numericPairs b9438 || distinguishes (singletonReturnSignature [32]) b9438) = true := by
  rw [baseline9438, Bool.true_or]

def b9439 : Bucket := ([6041, 395, 1555], [[8, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9439 : b9439.2.all (fun w => decide (numericShortKey w = b9439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9439 : (mixedCheck b9439 || distinguishes numericPairs b9439) = true := by
  rw [show mixedCheck b9439 = true from (numericMixedCheck_eq b9439).symm.trans (by decide +kernel : numericMixedCheck b9439 = true), Bool.true_or]

private theorem pass9439 : (mixedCheck b9439 || distinguishes numericPairs b9439 || distinguishes (singletonReturnSignature [32]) b9439) = true := by
  rw [baseline9439, Bool.true_or]

def b9440 : Bucket := ([6041, 397, 1568], [[9, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9440 : b9440.2.all (fun w => decide (numericShortKey w = b9440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9440 : (mixedCheck b9440 || distinguishes numericPairs b9440) = true := by
  rw [show mixedCheck b9440 = true from (numericMixedCheck_eq b9440).symm.trans (by decide +kernel : numericMixedCheck b9440 = true), Bool.true_or]

private theorem pass9440 : (mixedCheck b9440 || distinguishes numericPairs b9440 || distinguishes (singletonReturnSignature [32]) b9440) = true := by
  rw [baseline9440, Bool.true_or]

def b9441 : Bucket := ([6042, 395, 1569], [[8, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9441 : b9441.2.all (fun w => decide (numericShortKey w = b9441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9441 : (mixedCheck b9441 || distinguishes numericPairs b9441) = true := by
  rw [show mixedCheck b9441 = true from (numericMixedCheck_eq b9441).symm.trans (by decide +kernel : numericMixedCheck b9441 = true), Bool.true_or]

private theorem pass9441 : (mixedCheck b9441 || distinguishes numericPairs b9441 || distinguishes (singletonReturnSignature [32]) b9441) = true := by
  rw [baseline9441, Bool.true_or]

def b9442 : Bucket := ([6042, 406, 1666], [[11, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9442 : b9442.2.all (fun w => decide (numericShortKey w = b9442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9442 : (mixedCheck b9442 || distinguishes numericPairs b9442) = true := by
  rw [show mixedCheck b9442 = true from (numericMixedCheck_eq b9442).symm.trans (by decide +kernel : numericMixedCheck b9442 = true), Bool.true_or]

private theorem pass9442 : (mixedCheck b9442 || distinguishes numericPairs b9442 || distinguishes (singletonReturnSignature [32]) b9442) = true := by
  rw [baseline9442, Bool.true_or]

def b9443 : Bucket := ([6043, 384, 1491], [[8, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9443 : b9443.2.all (fun w => decide (numericShortKey w = b9443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9443 : (mixedCheck b9443 || distinguishes numericPairs b9443) = true := by
  rw [show mixedCheck b9443 = true from (numericMixedCheck_eq b9443).symm.trans (by decide +kernel : numericMixedCheck b9443 = true), Bool.true_or]

private theorem pass9443 : (mixedCheck b9443 || distinguishes numericPairs b9443 || distinguishes (singletonReturnSignature [32]) b9443) = true := by
  rw [baseline9443, Bool.true_or]

def b9444 : Bucket := ([6043, 391, 1559], [[8, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9444 : b9444.2.all (fun w => decide (numericShortKey w = b9444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9444 : (mixedCheck b9444 || distinguishes numericPairs b9444) = true := by
  rw [show mixedCheck b9444 = true from (numericMixedCheck_eq b9444).symm.trans (by decide +kernel : numericMixedCheck b9444 = true), Bool.true_or]

private theorem pass9444 : (mixedCheck b9444 || distinguishes numericPairs b9444 || distinguishes (singletonReturnSignature [32]) b9444) = true := by
  rw [baseline9444, Bool.true_or]

def b9445 : Bucket := ([6044, 365, 1383], [[8, 6, 5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs9445 : b9445.2.all (fun w => decide (numericShortKey w = b9445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9445 : (mixedCheck b9445 || distinguishes numericPairs b9445) = true := by
  rw [show mixedCheck b9445 = true from (numericMixedCheck_eq b9445).symm.trans (by decide +kernel : numericMixedCheck b9445 = true), Bool.true_or]

private theorem pass9445 : (mixedCheck b9445 || distinguishes numericPairs b9445 || distinguishes (singletonReturnSignature [32]) b9445) = true := by
  rw [baseline9445, Bool.true_or]

def b9446 : Bucket := ([6044, 371, 1408], [[8, 7, 7, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs9446 : b9446.2.all (fun w => decide (numericShortKey w = b9446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9446 : (mixedCheck b9446 || distinguishes numericPairs b9446) = true := by
  rw [show mixedCheck b9446 = true from (numericMixedCheck_eq b9446).symm.trans (by decide +kernel : numericMixedCheck b9446 = true), Bool.true_or]

private theorem pass9446 : (mixedCheck b9446 || distinguishes numericPairs b9446 || distinguishes (singletonReturnSignature [32]) b9446) = true := by
  rw [baseline9446, Bool.true_or]

def b9447 : Bucket := ([6044, 375, 1432], [[7, 7, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9447 : b9447.2.all (fun w => decide (numericShortKey w = b9447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9447 : (mixedCheck b9447 || distinguishes numericPairs b9447) = true := by
  rw [show mixedCheck b9447 = true from (numericMixedCheck_eq b9447).symm.trans (by decide +kernel : numericMixedCheck b9447 = true), Bool.true_or]

private theorem pass9447 : (mixedCheck b9447 || distinguishes numericPairs b9447 || distinguishes (singletonReturnSignature [32]) b9447) = true := by
  rw [baseline9447, Bool.true_or]

def b9448 : Bucket := ([6044, 391, 1539], [[8, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9448 : b9448.2.all (fun w => decide (numericShortKey w = b9448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9448 : (mixedCheck b9448 || distinguishes numericPairs b9448) = true := by
  rw [show mixedCheck b9448 = true from (numericMixedCheck_eq b9448).symm.trans (by decide +kernel : numericMixedCheck b9448 = true), Bool.true_or]

private theorem pass9448 : (mixedCheck b9448 || distinguishes numericPairs b9448 || distinguishes (singletonReturnSignature [32]) b9448) = true := by
  rw [baseline9448, Bool.true_or]

def b9449 : Bucket := ([6045, 390, 1555], [[8, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9449 : b9449.2.all (fun w => decide (numericShortKey w = b9449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9449 : (mixedCheck b9449 || distinguishes numericPairs b9449) = true := by
  rw [show mixedCheck b9449 = true from (numericMixedCheck_eq b9449).symm.trans (by decide +kernel : numericMixedCheck b9449 = true), Bool.true_or]

private theorem pass9449 : (mixedCheck b9449 || distinguishes numericPairs b9449 || distinguishes (singletonReturnSignature [32]) b9449) = true := by
  rw [baseline9449, Bool.true_or]

def b9450 : Bucket := ([6045, 394, 1548], [[9, 9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9450 : b9450.2.all (fun w => decide (numericShortKey w = b9450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9450 : (mixedCheck b9450 || distinguishes numericPairs b9450) = true := by
  rw [show mixedCheck b9450 = true from (numericMixedCheck_eq b9450).symm.trans (by decide +kernel : numericMixedCheck b9450 = true), Bool.true_or]

private theorem pass9450 : (mixedCheck b9450 || distinguishes numericPairs b9450 || distinguishes (singletonReturnSignature [32]) b9450) = true := by
  rw [baseline9450, Bool.true_or]

def b9451 : Bucket := ([6047, 398, 1628], [[10, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9451 : b9451.2.all (fun w => decide (numericShortKey w = b9451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9451 : (mixedCheck b9451 || distinguishes numericPairs b9451) = true := by
  rw [show mixedCheck b9451 = true from (numericMixedCheck_eq b9451).symm.trans (by decide +kernel : numericMixedCheck b9451 = true), Bool.true_or]

private theorem pass9451 : (mixedCheck b9451 || distinguishes numericPairs b9451 || distinguishes (singletonReturnSignature [32]) b9451) = true := by
  rw [baseline9451, Bool.true_or]

def b9452 : Bucket := ([6048, 404, 1662], [[10, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9452 : b9452.2.all (fun w => decide (numericShortKey w = b9452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9452 : (mixedCheck b9452 || distinguishes numericPairs b9452) = true := by
  rw [show mixedCheck b9452 = true from (numericMixedCheck_eq b9452).symm.trans (by decide +kernel : numericMixedCheck b9452 = true), Bool.true_or]

private theorem pass9452 : (mixedCheck b9452 || distinguishes numericPairs b9452 || distinguishes (singletonReturnSignature [32]) b9452) = true := by
  rw [baseline9452, Bool.true_or]

def b9453 : Bucket := ([6050, 387, 1500], [[7, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9453 : b9453.2.all (fun w => decide (numericShortKey w = b9453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9453 : (mixedCheck b9453 || distinguishes numericPairs b9453) = true := by
  rw [show mixedCheck b9453 = true from (numericMixedCheck_eq b9453).symm.trans (by decide +kernel : numericMixedCheck b9453 = true), Bool.true_or]

private theorem pass9453 : (mixedCheck b9453 || distinguishes numericPairs b9453 || distinguishes (singletonReturnSignature [32]) b9453) = true := by
  rw [baseline9453, Bool.true_or]

def b9454 : Bucket := ([6051, 376, 1472], [[9, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9454 : b9454.2.all (fun w => decide (numericShortKey w = b9454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9454 : (mixedCheck b9454 || distinguishes numericPairs b9454) = true := by
  rw [show mixedCheck b9454 = true from (numericMixedCheck_eq b9454).symm.trans (by decide +kernel : numericMixedCheck b9454 = true), Bool.true_or]

private theorem pass9454 : (mixedCheck b9454 || distinguishes numericPairs b9454 || distinguishes (singletonReturnSignature [32]) b9454) = true := by
  rw [baseline9454, Bool.true_or]

def b9455 : Bucket := ([6051, 391, 1580], [[10, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9455 : b9455.2.all (fun w => decide (numericShortKey w = b9455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9455 : (mixedCheck b9455 || distinguishes numericPairs b9455) = true := by
  rw [show mixedCheck b9455 = true from (numericMixedCheck_eq b9455).symm.trans (by decide +kernel : numericMixedCheck b9455 = true), Bool.true_or]

private theorem pass9455 : (mixedCheck b9455 || distinguishes numericPairs b9455 || distinguishes (singletonReturnSignature [32]) b9455) = true := by
  rw [baseline9455, Bool.true_or]

def b9456 : Bucket := ([6051, 399, 1584], [[9, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9456 : b9456.2.all (fun w => decide (numericShortKey w = b9456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9456 : (mixedCheck b9456 || distinguishes numericPairs b9456) = true := by
  rw [show mixedCheck b9456 = true from (numericMixedCheck_eq b9456).symm.trans (by decide +kernel : numericMixedCheck b9456 = true), Bool.true_or]

private theorem pass9456 : (mixedCheck b9456 || distinguishes numericPairs b9456 || distinguishes (singletonReturnSignature [32]) b9456) = true := by
  rw [baseline9456, Bool.true_or]

def b9457 : Bucket := ([6052, 405, 1660], [[11, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9457 : b9457.2.all (fun w => decide (numericShortKey w = b9457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9457 : (mixedCheck b9457 || distinguishes numericPairs b9457) = true := by
  rw [show mixedCheck b9457 = true from (numericMixedCheck_eq b9457).symm.trans (by decide +kernel : numericMixedCheck b9457 = true), Bool.true_or]

private theorem pass9457 : (mixedCheck b9457 || distinguishes numericPairs b9457 || distinguishes (singletonReturnSignature [32]) b9457) = true := by
  rw [baseline9457, Bool.true_or]

def b9458 : Bucket := ([6053, 401, 1625], [[10, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9458 : b9458.2.all (fun w => decide (numericShortKey w = b9458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9458 : (mixedCheck b9458 || distinguishes numericPairs b9458) = true := by
  rw [show mixedCheck b9458 = true from (numericMixedCheck_eq b9458).symm.trans (by decide +kernel : numericMixedCheck b9458 = true), Bool.true_or]

private theorem pass9458 : (mixedCheck b9458 || distinguishes numericPairs b9458 || distinguishes (singletonReturnSignature [32]) b9458) = true := by
  rw [baseline9458, Bool.true_or]

def b9459 : Bucket := ([6054, 403, 1611], [[10, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9459 : b9459.2.all (fun w => decide (numericShortKey w = b9459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9459 : (mixedCheck b9459 || distinguishes numericPairs b9459) = true := by
  rw [show mixedCheck b9459 = true from (numericMixedCheck_eq b9459).symm.trans (by decide +kernel : numericMixedCheck b9459 = true), Bool.true_or]

private theorem pass9459 : (mixedCheck b9459 || distinguishes numericPairs b9459 || distinguishes (singletonReturnSignature [32]) b9459) = true := by
  rw [baseline9459, Bool.true_or]

def b9460 : Bucket := ([6055, 380, 1478], [[8, 7, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9460 : b9460.2.all (fun w => decide (numericShortKey w = b9460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9460 : (mixedCheck b9460 || distinguishes numericPairs b9460) = true := by
  rw [show mixedCheck b9460 = true from (numericMixedCheck_eq b9460).symm.trans (by decide +kernel : numericMixedCheck b9460 = true), Bool.true_or]

private theorem pass9460 : (mixedCheck b9460 || distinguishes numericPairs b9460 || distinguishes (singletonReturnSignature [32]) b9460) = true := by
  rw [baseline9460, Bool.true_or]

def b9461 : Bucket := ([6055, 393, 1551], [[8, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9461 : b9461.2.all (fun w => decide (numericShortKey w = b9461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9461 : (mixedCheck b9461 || distinguishes numericPairs b9461) = true := by
  rw [show mixedCheck b9461 = true from (numericMixedCheck_eq b9461).symm.trans (by decide +kernel : numericMixedCheck b9461 = true), Bool.true_or]

private theorem pass9461 : (mixedCheck b9461 || distinguishes numericPairs b9461 || distinguishes (singletonReturnSignature [32]) b9461) = true := by
  rw [baseline9461, Bool.true_or]

def b9462 : Bucket := ([6057, 373, 1427], [[7, 7, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9462 : b9462.2.all (fun w => decide (numericShortKey w = b9462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9462 : (mixedCheck b9462 || distinguishes numericPairs b9462) = true := by
  rw [show mixedCheck b9462 = true from (numericMixedCheck_eq b9462).symm.trans (by decide +kernel : numericMixedCheck b9462 = true), Bool.true_or]

private theorem pass9462 : (mixedCheck b9462 || distinguishes numericPairs b9462 || distinguishes (singletonReturnSignature [32]) b9462) = true := by
  rw [baseline9462, Bool.true_or]

def b9463 : Bucket := ([6057, 396, 1587], [[10, 9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9463 : b9463.2.all (fun w => decide (numericShortKey w = b9463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9463 : (mixedCheck b9463 || distinguishes numericPairs b9463) = true := by
  rw [show mixedCheck b9463 = true from (numericMixedCheck_eq b9463).symm.trans (by decide +kernel : numericMixedCheck b9463 = true), Bool.true_or]

private theorem pass9463 : (mixedCheck b9463 || distinguishes numericPairs b9463 || distinguishes (singletonReturnSignature [32]) b9463) = true := by
  rw [baseline9463, Bool.true_or]

def b9464 : Bucket := ([6058, 368, 1400], [[9, 6, 6, 4, 4, 3, 3, 1, 1], [9, 7, 7, 5, 3, 3, 1, 1, 1]])

private theorem hs9464 : b9464.2.all (fun w => decide (numericShortKey w = b9464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9464 : (mixedCheck b9464 || distinguishes numericPairs b9464) = true := by
  rw [show mixedCheck b9464 = true from (numericMixedCheck_eq b9464).symm.trans (by decide +kernel : numericMixedCheck b9464 = true), Bool.true_or]

private theorem pass9464 : (mixedCheck b9464 || distinguishes numericPairs b9464 || distinguishes (singletonReturnSignature [32]) b9464) = true := by
  rw [baseline9464, Bool.true_or]

def b9465 : Bucket := ([6058, 379, 1465], [[9, 7, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs9465 : b9465.2.all (fun w => decide (numericShortKey w = b9465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9465 : (mixedCheck b9465 || distinguishes numericPairs b9465) = true := by
  rw [show mixedCheck b9465 = true from (numericMixedCheck_eq b9465).symm.trans (by decide +kernel : numericMixedCheck b9465 = true), Bool.true_or]

private theorem pass9465 : (mixedCheck b9465 || distinguishes numericPairs b9465 || distinguishes (singletonReturnSignature [32]) b9465) = true := by
  rw [baseline9465, Bool.true_or]

def b9466 : Bucket := ([6060, 379, 1480], [[9, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9466 : b9466.2.all (fun w => decide (numericShortKey w = b9466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9466 : (mixedCheck b9466 || distinguishes numericPairs b9466) = true := by
  rw [show mixedCheck b9466 = true from (numericMixedCheck_eq b9466).symm.trans (by decide +kernel : numericMixedCheck b9466 = true), Bool.true_or]

private theorem pass9466 : (mixedCheck b9466 || distinguishes numericPairs b9466 || distinguishes (singletonReturnSignature [32]) b9466) = true := by
  rw [baseline9466, Bool.true_or]

def b9467 : Bucket := ([6061, 379, 1496], [[10, 5, 5, 5, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs9467 : b9467.2.all (fun w => decide (numericShortKey w = b9467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9467 : (mixedCheck b9467 || distinguishes numericPairs b9467) = true := by
  rw [show mixedCheck b9467 = true from (numericMixedCheck_eq b9467).symm.trans (by decide +kernel : numericMixedCheck b9467 = true), Bool.true_or]

private theorem pass9467 : (mixedCheck b9467 || distinguishes numericPairs b9467 || distinguishes (singletonReturnSignature [32]) b9467) = true := by
  rw [baseline9467, Bool.true_or]

def b9468 : Bucket := ([6062, 372, 1439], [[9, 6, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs9468 : b9468.2.all (fun w => decide (numericShortKey w = b9468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9468 : (mixedCheck b9468 || distinguishes numericPairs b9468) = true := by
  rw [show mixedCheck b9468 = true from (numericMixedCheck_eq b9468).symm.trans (by decide +kernel : numericMixedCheck b9468 = true), Bool.true_or]

private theorem pass9468 : (mixedCheck b9468 || distinguishes numericPairs b9468 || distinguishes (singletonReturnSignature [32]) b9468) = true := by
  rw [baseline9468, Bool.true_or]

def b9469 : Bucket := ([6064, 376, 1466], [[8, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9469 : b9469.2.all (fun w => decide (numericShortKey w = b9469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9469 : (mixedCheck b9469 || distinguishes numericPairs b9469) = true := by
  rw [show mixedCheck b9469 = true from (numericMixedCheck_eq b9469).symm.trans (by decide +kernel : numericMixedCheck b9469 = true), Bool.true_or]

private theorem pass9469 : (mixedCheck b9469 || distinguishes numericPairs b9469 || distinguishes (singletonReturnSignature [32]) b9469) = true := by
  rw [baseline9469, Bool.true_or]

def b9470 : Bucket := ([6065, 385, 1505], [[8, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9470 : b9470.2.all (fun w => decide (numericShortKey w = b9470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9470 : (mixedCheck b9470 || distinguishes numericPairs b9470) = true := by
  rw [show mixedCheck b9470 = true from (numericMixedCheck_eq b9470).symm.trans (by decide +kernel : numericMixedCheck b9470 = true), Bool.true_or]

private theorem pass9470 : (mixedCheck b9470 || distinguishes numericPairs b9470 || distinguishes (singletonReturnSignature [32]) b9470) = true := by
  rw [baseline9470, Bool.true_or]

def b9471 : Bucket := ([6065, 386, 1531], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9471 : b9471.2.all (fun w => decide (numericShortKey w = b9471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9471 : (mixedCheck b9471 || distinguishes numericPairs b9471) = true := by
  rw [show mixedCheck b9471 = true from (numericMixedCheck_eq b9471).symm.trans (by decide +kernel : numericMixedCheck b9471 = true), Bool.true_or]

private theorem pass9471 : (mixedCheck b9471 || distinguishes numericPairs b9471 || distinguishes (singletonReturnSignature [32]) b9471) = true := by
  rw [baseline9471, Bool.true_or]

def chunk73 : List Bucket := [b9344, b9345, b9346, b9347, b9348, b9349, b9350, b9351, b9352, b9353, b9354, b9355, b9356, b9357, b9358, b9359, b9360, b9361, b9362, b9363, b9364, b9365, b9366, b9367, b9368, b9369, b9370, b9371, b9372, b9373, b9374, b9375, b9376, b9377, b9378, b9379, b9380, b9381, b9382, b9383, b9384, b9385, b9386, b9387, b9388, b9389, b9390, b9391, b9392, b9393, b9394, b9395, b9396, b9397, b9398, b9399, b9400, b9401, b9402, b9403, b9404, b9405, b9406, b9407, b9408, b9409, b9410, b9411, b9412, b9413, b9414, b9415, b9416, b9417, b9418, b9419, b9420, b9421, b9422, b9423, b9424, b9425, b9426, b9427, b9428, b9429, b9430, b9431, b9432, b9433, b9434, b9435, b9436, b9437, b9438, b9439, b9440, b9441, b9442, b9443, b9444, b9445, b9446, b9447, b9448, b9449, b9450, b9451, b9452, b9453, b9454, b9455, b9456, b9457, b9458, b9459, b9460, b9461, b9462, b9463, b9464, b9465, b9466, b9467, b9468, b9469, b9470, b9471]

theorem chunk73_checks : chunk73.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk73, List.all_cons, List.all_nil, Bool.true_and, pass9344, pass9345, pass9346, pass9347, pass9348, pass9349, pass9350, pass9351, pass9352, pass9353, pass9354, pass9355, pass9356, pass9357, pass9358, pass9359, pass9360, pass9361, pass9362, pass9363, pass9364, pass9365, pass9366, pass9367, pass9368, pass9369, pass9370, pass9371, pass9372, pass9373, pass9374, pass9375, pass9376, pass9377, pass9378, pass9379, pass9380, pass9381, pass9382, pass9383, pass9384, pass9385, pass9386, pass9387, pass9388, pass9389, pass9390, pass9391, pass9392, pass9393, pass9394, pass9395, pass9396, pass9397, pass9398, pass9399, pass9400, pass9401, pass9402, pass9403, pass9404, pass9405, pass9406, pass9407, pass9408, pass9409, pass9410, pass9411, pass9412, pass9413, pass9414, pass9415, pass9416, pass9417, pass9418, pass9419, pass9420, pass9421, pass9422, pass9423, pass9424, pass9425, pass9426, pass9427, pass9428, pass9429, pass9430, pass9431, pass9432, pass9433, pass9434, pass9435, pass9436, pass9437, pass9438, pass9439, pass9440, pass9441, pass9442, pass9443, pass9444, pass9445, pass9446, pass9447, pass9448, pass9449, pass9450, pass9451, pass9452, pass9453, pass9454, pass9455, pass9456, pass9457, pass9458, pass9459, pass9460, pass9461, pass9462, pass9463, pass9464, pass9465, pass9466, pass9467, pass9468, pass9469, pass9470, pass9471]

theorem chunk73_keys : chunk73.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk73, List.all_cons, List.all_nil, Bool.true_and, hs9344, hs9345, hs9346, hs9347, hs9348, hs9349, hs9350, hs9351, hs9352, hs9353, hs9354, hs9355, hs9356, hs9357, hs9358, hs9359, hs9360, hs9361, hs9362, hs9363, hs9364, hs9365, hs9366, hs9367, hs9368, hs9369, hs9370, hs9371, hs9372, hs9373, hs9374, hs9375, hs9376, hs9377, hs9378, hs9379, hs9380, hs9381, hs9382, hs9383, hs9384, hs9385, hs9386, hs9387, hs9388, hs9389, hs9390, hs9391, hs9392, hs9393, hs9394, hs9395, hs9396, hs9397, hs9398, hs9399, hs9400, hs9401, hs9402, hs9403, hs9404, hs9405, hs9406, hs9407, hs9408, hs9409, hs9410, hs9411, hs9412, hs9413, hs9414, hs9415, hs9416, hs9417, hs9418, hs9419, hs9420, hs9421, hs9422, hs9423, hs9424, hs9425, hs9426, hs9427, hs9428, hs9429, hs9430, hs9431, hs9432, hs9433, hs9434, hs9435, hs9436, hs9437, hs9438, hs9439, hs9440, hs9441, hs9442, hs9443, hs9444, hs9445, hs9446, hs9447, hs9448, hs9449, hs9450, hs9451, hs9452, hs9453, hs9454, hs9455, hs9456, hs9457, hs9458, hs9459, hs9460, hs9461, hs9462, hs9463, hs9464, hs9465, hs9466, hs9467, hs9468, hs9469, hs9470, hs9471]

end AllDiagrams.NumericCompact37
