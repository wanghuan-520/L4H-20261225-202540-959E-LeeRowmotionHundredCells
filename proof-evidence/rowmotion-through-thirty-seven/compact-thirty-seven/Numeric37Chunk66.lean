import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8448 : Bucket := ([5472, 368, 1358], [[9, 7, 5, 3, 3, 3, 3, 3, 1], [9, 8, 8, 3, 3, 2, 2, 1, 1]])

private theorem hs8448 : b8448.2.all (fun w => decide (numericShortKey w = b8448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8448 : (mixedCheck b8448 || distinguishes numericPairs b8448) = true := by
  rw [show mixedCheck b8448 = true from (numericMixedCheck_eq b8448).symm.trans (by decide +kernel : numericMixedCheck b8448 = true), Bool.true_or]

private theorem pass8448 : (mixedCheck b8448 || distinguishes numericPairs b8448 || distinguishes (singletonReturnSignature [32]) b8448) = true := by
  rw [baseline8448, Bool.true_or]

def b8449 : Bucket := ([5472, 368, 1376], [[7, 7, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs8449 : b8449.2.all (fun w => decide (numericShortKey w = b8449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8449 : (mixedCheck b8449 || distinguishes numericPairs b8449) = true := by
  rw [show mixedCheck b8449 = true from (numericMixedCheck_eq b8449).symm.trans (by decide +kernel : numericMixedCheck b8449 = true), Bool.true_or]

private theorem pass8449 : (mixedCheck b8449 || distinguishes numericPairs b8449 || distinguishes (singletonReturnSignature [32]) b8449) = true := by
  rw [baseline8449, Bool.true_or]

def b8450 : Bucket := ([5472, 388, 1526], [[10, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8450 : b8450.2.all (fun w => decide (numericShortKey w = b8450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8450 : (mixedCheck b8450 || distinguishes numericPairs b8450) = true := by
  rw [show mixedCheck b8450 = true from (numericMixedCheck_eq b8450).symm.trans (by decide +kernel : numericMixedCheck b8450 = true), Bool.true_or]

private theorem pass8450 : (mixedCheck b8450 || distinguishes numericPairs b8450 || distinguishes (singletonReturnSignature [32]) b8450) = true := by
  rw [baseline8450, Bool.true_or]

def b8451 : Bucket := ([5472, 393, 1561], [[11, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8451 : b8451.2.all (fun w => decide (numericShortKey w = b8451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8451 : (mixedCheck b8451 || distinguishes numericPairs b8451) = true := by
  rw [show mixedCheck b8451 = true from (numericMixedCheck_eq b8451).symm.trans (by decide +kernel : numericMixedCheck b8451 = true), Bool.true_or]

private theorem pass8451 : (mixedCheck b8451 || distinguishes numericPairs b8451 || distinguishes (singletonReturnSignature [32]) b8451) = true := by
  rw [baseline8451, Bool.true_or]

def b8452 : Bucket := ([5473, 359, 1308], [[7, 6, 5, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs8452 : b8452.2.all (fun w => decide (numericShortKey w = b8452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8452 : (mixedCheck b8452 || distinguishes numericPairs b8452) = true := by
  rw [show mixedCheck b8452 = true from (numericMixedCheck_eq b8452).symm.trans (by decide +kernel : numericMixedCheck b8452 = true), Bool.true_or]

private theorem pass8452 : (mixedCheck b8452 || distinguishes numericPairs b8452 || distinguishes (singletonReturnSignature [32]) b8452) = true := by
  rw [baseline8452, Bool.true_or]

def b8453 : Bucket := ([5473, 395, 1558], [[11, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8453 : b8453.2.all (fun w => decide (numericShortKey w = b8453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8453 : (mixedCheck b8453 || distinguishes numericPairs b8453) = true := by
  rw [show mixedCheck b8453 = true from (numericMixedCheck_eq b8453).symm.trans (by decide +kernel : numericMixedCheck b8453 = true), Bool.true_or]

private theorem pass8453 : (mixedCheck b8453 || distinguishes numericPairs b8453 || distinguishes (singletonReturnSignature [32]) b8453) = true := by
  rw [baseline8453, Bool.true_or]

def b8454 : Bucket := ([5473, 395, 1580], [[11, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8454 : b8454.2.all (fun w => decide (numericShortKey w = b8454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8454 : (mixedCheck b8454 || distinguishes numericPairs b8454) = true := by
  rw [show mixedCheck b8454 = true from (numericMixedCheck_eq b8454).symm.trans (by decide +kernel : numericMixedCheck b8454 = true), Bool.true_or]

private theorem pass8454 : (mixedCheck b8454 || distinguishes numericPairs b8454 || distinguishes (singletonReturnSignature [32]) b8454) = true := by
  rw [baseline8454, Bool.true_or]

def b8455 : Bucket := ([5474, 379, 1407], [[9, 9, 5, 3, 3, 2, 2, 2, 2]])

private theorem hs8455 : b8455.2.all (fun w => decide (numericShortKey w = b8455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8455 : (mixedCheck b8455 || distinguishes numericPairs b8455) = true := by
  rw [show mixedCheck b8455 = true from (numericMixedCheck_eq b8455).symm.trans (by decide +kernel : numericMixedCheck b8455 = true), Bool.true_or]

private theorem pass8455 : (mixedCheck b8455 || distinguishes numericPairs b8455 || distinguishes (singletonReturnSignature [32]) b8455) = true := by
  rw [baseline8455, Bool.true_or]

def b8456 : Bucket := ([5474, 391, 1520], [[9, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8456 : b8456.2.all (fun w => decide (numericShortKey w = b8456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8456 : (mixedCheck b8456 || distinguishes numericPairs b8456) = true := by
  rw [show mixedCheck b8456 = true from (numericMixedCheck_eq b8456).symm.trans (by decide +kernel : numericMixedCheck b8456 = true), Bool.true_or]

private theorem pass8456 : (mixedCheck b8456 || distinguishes numericPairs b8456 || distinguishes (singletonReturnSignature [32]) b8456) = true := by
  rw [baseline8456, Bool.true_or]

def b8457 : Bucket := ([5474, 402, 1597], [[11, 9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8457 : b8457.2.all (fun w => decide (numericShortKey w = b8457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8457 : (mixedCheck b8457 || distinguishes numericPairs b8457) = true := by
  rw [show mixedCheck b8457 = true from (numericMixedCheck_eq b8457).symm.trans (by decide +kernel : numericMixedCheck b8457 = true), Bool.true_or]

private theorem pass8457 : (mixedCheck b8457 || distinguishes numericPairs b8457 || distinguishes (singletonReturnSignature [32]) b8457) = true := by
  rw [baseline8457, Bool.true_or]

def b8458 : Bucket := ([5475, 375, 1425], [[7, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8458 : b8458.2.all (fun w => decide (numericShortKey w = b8458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8458 : (mixedCheck b8458 || distinguishes numericPairs b8458) = true := by
  rw [show mixedCheck b8458 = true from (numericMixedCheck_eq b8458).symm.trans (by decide +kernel : numericMixedCheck b8458 = true), Bool.true_or]

private theorem pass8458 : (mixedCheck b8458 || distinguishes numericPairs b8458 || distinguishes (singletonReturnSignature [32]) b8458) = true := by
  rw [baseline8458, Bool.true_or]

def b8459 : Bucket := ([5475, 400, 1605], [[11, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8459 : b8459.2.all (fun w => decide (numericShortKey w = b8459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8459 : (mixedCheck b8459 || distinguishes numericPairs b8459) = true := by
  rw [show mixedCheck b8459 = true from (numericMixedCheck_eq b8459).symm.trans (by decide +kernel : numericMixedCheck b8459 = true), Bool.true_or]

private theorem pass8459 : (mixedCheck b8459 || distinguishes numericPairs b8459 || distinguishes (singletonReturnSignature [32]) b8459) = true := by
  rw [baseline8459, Bool.true_or]

def b8460 : Bucket := ([5476, 379, 1424], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8460 : b8460.2.all (fun w => decide (numericShortKey w = b8460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8460 : (mixedCheck b8460 || distinguishes numericPairs b8460) = true := by
  rw [show mixedCheck b8460 = true from (numericMixedCheck_eq b8460).symm.trans (by decide +kernel : numericMixedCheck b8460 = true), Bool.true_or]

private theorem pass8460 : (mixedCheck b8460 || distinguishes numericPairs b8460 || distinguishes (singletonReturnSignature [32]) b8460) = true := by
  rw [baseline8460, Bool.true_or]

def b8461 : Bucket := ([5477, 379, 1440], [[7, 7, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8461 : b8461.2.all (fun w => decide (numericShortKey w = b8461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8461 : (mixedCheck b8461 || distinguishes numericPairs b8461) = true := by
  rw [show mixedCheck b8461 = true from (numericMixedCheck_eq b8461).symm.trans (by decide +kernel : numericMixedCheck b8461 = true), Bool.true_or]

private theorem pass8461 : (mixedCheck b8461 || distinguishes numericPairs b8461 || distinguishes (singletonReturnSignature [32]) b8461) = true := by
  rw [baseline8461, Bool.true_or]

def b8462 : Bucket := ([5478, 400, 1586], [[10, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8462 : b8462.2.all (fun w => decide (numericShortKey w = b8462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8462 : (mixedCheck b8462 || distinguishes numericPairs b8462) = true := by
  rw [show mixedCheck b8462 = true from (numericMixedCheck_eq b8462).symm.trans (by decide +kernel : numericMixedCheck b8462 = true), Bool.true_or]

private theorem pass8462 : (mixedCheck b8462 || distinguishes numericPairs b8462 || distinguishes (singletonReturnSignature [32]) b8462) = true := by
  rw [baseline8462, Bool.true_or]

def b8463 : Bucket := ([5479, 361, 1309], [[8, 7, 5, 4, 3, 3, 3, 3, 1]])

private theorem hs8463 : b8463.2.all (fun w => decide (numericShortKey w = b8463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8463 : (mixedCheck b8463 || distinguishes numericPairs b8463) = true := by
  rw [show mixedCheck b8463 = true from (numericMixedCheck_eq b8463).symm.trans (by decide +kernel : numericMixedCheck b8463 = true), Bool.true_or]

private theorem pass8463 : (mixedCheck b8463 || distinguishes numericPairs b8463 || distinguishes (singletonReturnSignature [32]) b8463) = true := by
  rw [baseline8463, Bool.true_or]

def b8464 : Bucket := ([5480, 375, 1428], [[9, 9, 6, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs8464 : b8464.2.all (fun w => decide (numericShortKey w = b8464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8464 : (mixedCheck b8464 || distinguishes numericPairs b8464) = true := by
  rw [show mixedCheck b8464 = true from (numericMixedCheck_eq b8464).symm.trans (by decide +kernel : numericMixedCheck b8464 = true), Bool.true_or]

private theorem pass8464 : (mixedCheck b8464 || distinguishes numericPairs b8464 || distinguishes (singletonReturnSignature [32]) b8464) = true := by
  rw [baseline8464, Bool.true_or]

def b8465 : Bucket := ([5480, 385, 1502], [[9, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8465 : b8465.2.all (fun w => decide (numericShortKey w = b8465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8465 : (mixedCheck b8465 || distinguishes numericPairs b8465) = true := by
  rw [show mixedCheck b8465 = true from (numericMixedCheck_eq b8465).symm.trans (by decide +kernel : numericMixedCheck b8465 = true), Bool.true_or]

private theorem pass8465 : (mixedCheck b8465 || distinguishes numericPairs b8465 || distinguishes (singletonReturnSignature [32]) b8465) = true := by
  rw [baseline8465, Bool.true_or]

def b8466 : Bucket := ([5481, 369, 1383], [[9, 6, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs8466 : b8466.2.all (fun w => decide (numericShortKey w = b8466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8466 : (mixedCheck b8466 || distinguishes numericPairs b8466) = true := by
  rw [show mixedCheck b8466 = true from (numericMixedCheck_eq b8466).symm.trans (by decide +kernel : numericMixedCheck b8466 = true), Bool.true_or]

private theorem pass8466 : (mixedCheck b8466 || distinguishes numericPairs b8466 || distinguishes (singletonReturnSignature [32]) b8466) = true := by
  rw [baseline8466, Bool.true_or]

def b8467 : Bucket := ([5481, 378, 1436], [[7, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8467 : b8467.2.all (fun w => decide (numericShortKey w = b8467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8467 : (mixedCheck b8467 || distinguishes numericPairs b8467) = true := by
  rw [show mixedCheck b8467 = true from (numericMixedCheck_eq b8467).symm.trans (by decide +kernel : numericMixedCheck b8467 = true), Bool.true_or]

private theorem pass8467 : (mixedCheck b8467 || distinguishes numericPairs b8467 || distinguishes (singletonReturnSignature [32]) b8467) = true := by
  rw [baseline8467, Bool.true_or]

def b8468 : Bucket := ([5481, 392, 1520], [[8, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8468 : b8468.2.all (fun w => decide (numericShortKey w = b8468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8468 : (mixedCheck b8468 || distinguishes numericPairs b8468) = true := by
  rw [show mixedCheck b8468 = true from (numericMixedCheck_eq b8468).symm.trans (by decide +kernel : numericMixedCheck b8468 = true), Bool.true_or]

private theorem pass8468 : (mixedCheck b8468 || distinguishes numericPairs b8468 || distinguishes (singletonReturnSignature [32]) b8468) = true := by
  rw [baseline8468, Bool.true_or]

def b8469 : Bucket := ([5482, 357, 1301], [[8, 6, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs8469 : b8469.2.all (fun w => decide (numericShortKey w = b8469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8469 : (mixedCheck b8469 || distinguishes numericPairs b8469) = true := by
  rw [show mixedCheck b8469 = true from (numericMixedCheck_eq b8469).symm.trans (by decide +kernel : numericMixedCheck b8469 = true), Bool.true_or]

private theorem pass8469 : (mixedCheck b8469 || distinguishes numericPairs b8469 || distinguishes (singletonReturnSignature [32]) b8469) = true := by
  rw [baseline8469, Bool.true_or]

def b8470 : Bucket := ([5482, 363, 1336], [[7, 7, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs8470 : b8470.2.all (fun w => decide (numericShortKey w = b8470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8470 : (mixedCheck b8470 || distinguishes numericPairs b8470) = true := by
  rw [show mixedCheck b8470 = true from (numericMixedCheck_eq b8470).symm.trans (by decide +kernel : numericMixedCheck b8470 = true), Bool.true_or]

private theorem pass8470 : (mixedCheck b8470 || distinguishes numericPairs b8470 || distinguishes (singletonReturnSignature [32]) b8470) = true := by
  rw [baseline8470, Bool.true_or]

def b8471 : Bucket := ([5483, 396, 1557], [[10, 8, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8471 : b8471.2.all (fun w => decide (numericShortKey w = b8471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8471 : (mixedCheck b8471 || distinguishes numericPairs b8471) = true := by
  rw [show mixedCheck b8471 = true from (numericMixedCheck_eq b8471).symm.trans (by decide +kernel : numericMixedCheck b8471 = true), Bool.true_or]

private theorem pass8471 : (mixedCheck b8471 || distinguishes numericPairs b8471 || distinguishes (singletonReturnSignature [32]) b8471) = true := by
  rw [baseline8471, Bool.true_or]

def b8472 : Bucket := ([5484, 361, 1319], [[8, 6, 6, 5, 3, 3, 3, 2, 1]])

private theorem hs8472 : b8472.2.all (fun w => decide (numericShortKey w = b8472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8472 : (mixedCheck b8472 || distinguishes numericPairs b8472) = true := by
  rw [show mixedCheck b8472 = true from (numericMixedCheck_eq b8472).symm.trans (by decide +kernel : numericMixedCheck b8472 = true), Bool.true_or]

private theorem pass8472 : (mixedCheck b8472 || distinguishes numericPairs b8472 || distinguishes (singletonReturnSignature [32]) b8472) = true := by
  rw [baseline8472, Bool.true_or]

def b8473 : Bucket := ([5484, 374, 1397], [[9, 7, 6, 5, 2, 2, 2, 2, 2], [9, 9, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs8473 : b8473.2.all (fun w => decide (numericShortKey w = b8473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8473 : (mixedCheck b8473 || distinguishes numericPairs b8473) = true := by
  rw [show mixedCheck b8473 = true from (numericMixedCheck_eq b8473).symm.trans (by decide +kernel : numericMixedCheck b8473 = true), Bool.true_or]

private theorem pass8473 : (mixedCheck b8473 || distinguishes numericPairs b8473 || distinguishes (singletonReturnSignature [32]) b8473) = true := by
  rw [baseline8473, Bool.true_or]

def b8474 : Bucket := ([5485, 366, 1350], [[7, 7, 6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs8474 : b8474.2.all (fun w => decide (numericShortKey w = b8474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8474 : (mixedCheck b8474 || distinguishes numericPairs b8474) = true := by
  rw [show mixedCheck b8474 = true from (numericMixedCheck_eq b8474).symm.trans (by decide +kernel : numericMixedCheck b8474 = true), Bool.true_or]

private theorem pass8474 : (mixedCheck b8474 || distinguishes numericPairs b8474 || distinguishes (singletonReturnSignature [32]) b8474) = true := by
  rw [baseline8474, Bool.true_or]

def b8475 : Bucket := ([5485, 375, 1410], [[7, 6, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8475 : b8475.2.all (fun w => decide (numericShortKey w = b8475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8475 : (mixedCheck b8475 || distinguishes numericPairs b8475) = true := by
  rw [show mixedCheck b8475 = true from (numericMixedCheck_eq b8475).symm.trans (by decide +kernel : numericMixedCheck b8475 = true), Bool.true_or]

private theorem pass8475 : (mixedCheck b8475 || distinguishes numericPairs b8475 || distinguishes (singletonReturnSignature [32]) b8475) = true := by
  rw [baseline8475, Bool.true_or]

def b8476 : Bucket := ([5485, 383, 1465], [[8, 8, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8476 : b8476.2.all (fun w => decide (numericShortKey w = b8476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8476 : (mixedCheck b8476 || distinguishes numericPairs b8476) = true := by
  rw [show mixedCheck b8476 = true from (numericMixedCheck_eq b8476).symm.trans (by decide +kernel : numericMixedCheck b8476 = true), Bool.true_or]

private theorem pass8476 : (mixedCheck b8476 || distinguishes numericPairs b8476 || distinguishes (singletonReturnSignature [32]) b8476) = true := by
  rw [baseline8476, Bool.true_or]

def b8477 : Bucket := ([5485, 393, 1555], [[10, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8477 : b8477.2.all (fun w => decide (numericShortKey w = b8477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8477 : (mixedCheck b8477 || distinguishes numericPairs b8477) = true := by
  rw [show mixedCheck b8477 = true from (numericMixedCheck_eq b8477).symm.trans (by decide +kernel : numericMixedCheck b8477 = true), Bool.true_or]

private theorem pass8477 : (mixedCheck b8477 || distinguishes numericPairs b8477 || distinguishes (singletonReturnSignature [32]) b8477) = true := by
  rw [baseline8477, Bool.true_or]

def b8478 : Bucket := ([5485, 395, 1564], [[9, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8478 : b8478.2.all (fun w => decide (numericShortKey w = b8478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8478 : (mixedCheck b8478 || distinguishes numericPairs b8478) = true := by
  rw [show mixedCheck b8478 = true from (numericMixedCheck_eq b8478).symm.trans (by decide +kernel : numericMixedCheck b8478 = true), Bool.true_or]

private theorem pass8478 : (mixedCheck b8478 || distinguishes numericPairs b8478 || distinguishes (singletonReturnSignature [32]) b8478) = true := by
  rw [baseline8478, Bool.true_or]

def b8479 : Bucket := ([5485, 397, 1525], [[9, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8479 : b8479.2.all (fun w => decide (numericShortKey w = b8479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8479 : (mixedCheck b8479 || distinguishes numericPairs b8479) = true := by
  rw [show mixedCheck b8479 = true from (numericMixedCheck_eq b8479).symm.trans (by decide +kernel : numericMixedCheck b8479 = true), Bool.true_or]

private theorem pass8479 : (mixedCheck b8479 || distinguishes numericPairs b8479 || distinguishes (singletonReturnSignature [32]) b8479) = true := by
  rw [baseline8479, Bool.true_or]

def b8480 : Bucket := ([5487, 385, 1500], [[9, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8480 : b8480.2.all (fun w => decide (numericShortKey w = b8480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8480 : (mixedCheck b8480 || distinguishes numericPairs b8480) = true := by
  rw [show mixedCheck b8480 = true from (numericMixedCheck_eq b8480).symm.trans (by decide +kernel : numericMixedCheck b8480 = true), Bool.true_or]

private theorem pass8480 : (mixedCheck b8480 || distinguishes numericPairs b8480 || distinguishes (singletonReturnSignature [32]) b8480) = true := by
  rw [baseline8480, Bool.true_or]

def b8481 : Bucket := ([5487, 393, 1538], [[10, 8, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8481 : b8481.2.all (fun w => decide (numericShortKey w = b8481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8481 : (mixedCheck b8481 || distinguishes numericPairs b8481) = true := by
  rw [show mixedCheck b8481 = true from (numericMixedCheck_eq b8481).symm.trans (by decide +kernel : numericMixedCheck b8481 = true), Bool.true_or]

private theorem pass8481 : (mixedCheck b8481 || distinguishes numericPairs b8481 || distinguishes (singletonReturnSignature [32]) b8481) = true := by
  rw [baseline8481, Bool.true_or]

def b8482 : Bucket := ([5488, 356, 1299], [[8, 6, 5, 5, 4, 4, 2, 2, 1]])

private theorem hs8482 : b8482.2.all (fun w => decide (numericShortKey w = b8482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8482 : (mixedCheck b8482 || distinguishes numericPairs b8482) = true := by
  rw [show mixedCheck b8482 = true from (numericMixedCheck_eq b8482).symm.trans (by decide +kernel : numericMixedCheck b8482 = true), Bool.true_or]

private theorem pass8482 : (mixedCheck b8482 || distinguishes numericPairs b8482 || distinguishes (singletonReturnSignature [32]) b8482) = true := by
  rw [baseline8482, Bool.true_or]

def b8483 : Bucket := ([5488, 380, 1468], [[9, 8, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8483 : b8483.2.all (fun w => decide (numericShortKey w = b8483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8483 : (mixedCheck b8483 || distinguishes numericPairs b8483) = true := by
  rw [show mixedCheck b8483 = true from (numericMixedCheck_eq b8483).symm.trans (by decide +kernel : numericMixedCheck b8483 = true), Bool.true_or]

private theorem pass8483 : (mixedCheck b8483 || distinguishes numericPairs b8483 || distinguishes (singletonReturnSignature [32]) b8483) = true := by
  rw [baseline8483, Bool.true_or]

def b8484 : Bucket := ([5488, 388, 1498], [[8, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8484 : b8484.2.all (fun w => decide (numericShortKey w = b8484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8484 : (mixedCheck b8484 || distinguishes numericPairs b8484) = true := by
  rw [show mixedCheck b8484 = true from (numericMixedCheck_eq b8484).symm.trans (by decide +kernel : numericMixedCheck b8484 = true), Bool.true_or]

private theorem pass8484 : (mixedCheck b8484 || distinguishes numericPairs b8484 || distinguishes (singletonReturnSignature [32]) b8484) = true := by
  rw [baseline8484, Bool.true_or]

def b8485 : Bucket := ([5489, 374, 1430], [[8, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8485 : b8485.2.all (fun w => decide (numericShortKey w = b8485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8485 : (mixedCheck b8485 || distinguishes numericPairs b8485) = true := by
  rw [show mixedCheck b8485 = true from (numericMixedCheck_eq b8485).symm.trans (by decide +kernel : numericMixedCheck b8485 = true), Bool.true_or]

private theorem pass8485 : (mixedCheck b8485 || distinguishes numericPairs b8485 || distinguishes (singletonReturnSignature [32]) b8485) = true := by
  rw [baseline8485, Bool.true_or]

def b8486 : Bucket := ([5489, 390, 1506], [[9, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8486 : b8486.2.all (fun w => decide (numericShortKey w = b8486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8486 : (mixedCheck b8486 || distinguishes numericPairs b8486) = true := by
  rw [show mixedCheck b8486 = true from (numericMixedCheck_eq b8486).symm.trans (by decide +kernel : numericMixedCheck b8486 = true), Bool.true_or]

private theorem pass8486 : (mixedCheck b8486 || distinguishes numericPairs b8486 || distinguishes (singletonReturnSignature [32]) b8486) = true := by
  rw [baseline8486, Bool.true_or]

def b8487 : Bucket := ([5490, 367, 1360], [[7, 6, 6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8487 : b8487.2.all (fun w => decide (numericShortKey w = b8487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8487 : (mixedCheck b8487 || distinguishes numericPairs b8487) = true := by
  rw [show mixedCheck b8487 = true from (numericMixedCheck_eq b8487).symm.trans (by decide +kernel : numericMixedCheck b8487 = true), Bool.true_or]

private theorem pass8487 : (mixedCheck b8487 || distinguishes numericPairs b8487 || distinguishes (singletonReturnSignature [32]) b8487) = true := by
  rw [baseline8487, Bool.true_or]

def b8488 : Bucket := ([5490, 373, 1384], [[7, 7, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8488 : b8488.2.all (fun w => decide (numericShortKey w = b8488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8488 : (mixedCheck b8488 || distinguishes numericPairs b8488) = true := by
  rw [show mixedCheck b8488 = true from (numericMixedCheck_eq b8488).symm.trans (by decide +kernel : numericMixedCheck b8488 = true), Bool.true_or]

private theorem pass8488 : (mixedCheck b8488 || distinguishes numericPairs b8488 || distinguishes (singletonReturnSignature [32]) b8488) = true := by
  rw [baseline8488, Bool.true_or]

def b8489 : Bucket := ([5491, 366, 1349], [[7, 7, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs8489 : b8489.2.all (fun w => decide (numericShortKey w = b8489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8489 : (mixedCheck b8489 || distinguishes numericPairs b8489) = true := by
  rw [show mixedCheck b8489 = true from (numericMixedCheck_eq b8489).symm.trans (by decide +kernel : numericMixedCheck b8489 = true), Bool.true_or]

private theorem pass8489 : (mixedCheck b8489 || distinguishes numericPairs b8489 || distinguishes (singletonReturnSignature [32]) b8489) = true := by
  rw [baseline8489, Bool.true_or]

def b8490 : Bucket := ([5491, 371, 1385], [[7, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8490 : b8490.2.all (fun w => decide (numericShortKey w = b8490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8490 : (mixedCheck b8490 || distinguishes numericPairs b8490) = true := by
  rw [show mixedCheck b8490 = true from (numericMixedCheck_eq b8490).symm.trans (by decide +kernel : numericMixedCheck b8490 = true), Bool.true_or]

private theorem pass8490 : (mixedCheck b8490 || distinguishes numericPairs b8490 || distinguishes (singletonReturnSignature [32]) b8490) = true := by
  rw [baseline8490, Bool.true_or]

def b8491 : Bucket := ([5491, 392, 1536], [[10, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8491 : b8491.2.all (fun w => decide (numericShortKey w = b8491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8491 : (mixedCheck b8491 || distinguishes numericPairs b8491) = true := by
  rw [show mixedCheck b8491 = true from (numericMixedCheck_eq b8491).symm.trans (by decide +kernel : numericMixedCheck b8491 = true), Bool.true_or]

private theorem pass8491 : (mixedCheck b8491 || distinguishes numericPairs b8491 || distinguishes (singletonReturnSignature [32]) b8491) = true := by
  rw [baseline8491, Bool.true_or]

def b8492 : Bucket := ([5491, 403, 1616], [[10, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8492 : b8492.2.all (fun w => decide (numericShortKey w = b8492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8492 : (mixedCheck b8492 || distinguishes numericPairs b8492) = true := by
  rw [show mixedCheck b8492 = true from (numericMixedCheck_eq b8492).symm.trans (by decide +kernel : numericMixedCheck b8492 = true), Bool.true_or]

private theorem pass8492 : (mixedCheck b8492 || distinguishes numericPairs b8492 || distinguishes (singletonReturnSignature [32]) b8492) = true := by
  rw [baseline8492, Bool.true_or]

def b8493 : Bucket := ([5492, 389, 1493], [[7, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8493 : b8493.2.all (fun w => decide (numericShortKey w = b8493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8493 : (mixedCheck b8493 || distinguishes numericPairs b8493) = true := by
  rw [show mixedCheck b8493 = true from (numericMixedCheck_eq b8493).symm.trans (by decide +kernel : numericMixedCheck b8493 = true), Bool.true_or]

private theorem pass8493 : (mixedCheck b8493 || distinguishes numericPairs b8493 || distinguishes (singletonReturnSignature [32]) b8493) = true := by
  rw [baseline8493, Bool.true_or]

def b8494 : Bucket := ([5493, 376, 1445], [[8, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8494 : b8494.2.all (fun w => decide (numericShortKey w = b8494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8494 : (mixedCheck b8494 || distinguishes numericPairs b8494) = true := by
  rw [show mixedCheck b8494 = true from (numericMixedCheck_eq b8494).symm.trans (by decide +kernel : numericMixedCheck b8494 = true), Bool.true_or]

private theorem pass8494 : (mixedCheck b8494 || distinguishes numericPairs b8494 || distinguishes (singletonReturnSignature [32]) b8494) = true := by
  rw [baseline8494, Bool.true_or]

def b8495 : Bucket := ([5495, 364, 1336], [[8, 6, 6, 4, 4, 3, 2, 2, 2]])

private theorem hs8495 : b8495.2.all (fun w => decide (numericShortKey w = b8495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8495 : (mixedCheck b8495 || distinguishes numericPairs b8495) = true := by
  rw [show mixedCheck b8495 = true from (numericMixedCheck_eq b8495).symm.trans (by decide +kernel : numericMixedCheck b8495 = true), Bool.true_or]

private theorem pass8495 : (mixedCheck b8495 || distinguishes numericPairs b8495 || distinguishes (singletonReturnSignature [32]) b8495) = true := by
  rw [baseline8495, Bool.true_or]

def b8496 : Bucket := ([5495, 367, 1358], [[7, 6, 5, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs8496 : b8496.2.all (fun w => decide (numericShortKey w = b8496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8496 : (mixedCheck b8496 || distinguishes numericPairs b8496) = true := by
  rw [show mixedCheck b8496 = true from (numericMixedCheck_eq b8496).symm.trans (by decide +kernel : numericMixedCheck b8496 = true), Bool.true_or]

private theorem pass8496 : (mixedCheck b8496 || distinguishes numericPairs b8496 || distinguishes (singletonReturnSignature [32]) b8496) = true := by
  rw [baseline8496, Bool.true_or]

def b8497 : Bucket := ([5496, 387, 1517], [[10, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8497 : b8497.2.all (fun w => decide (numericShortKey w = b8497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8497 : (mixedCheck b8497 || distinguishes numericPairs b8497) = true := by
  rw [show mixedCheck b8497 = true from (numericMixedCheck_eq b8497).symm.trans (by decide +kernel : numericMixedCheck b8497 = true), Bool.true_or]

private theorem pass8497 : (mixedCheck b8497 || distinguishes numericPairs b8497 || distinguishes (singletonReturnSignature [32]) b8497) = true := by
  rw [baseline8497, Bool.true_or]

def b8498 : Bucket := ([5496, 403, 1625], [[11, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8498 : b8498.2.all (fun w => decide (numericShortKey w = b8498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8498 : (mixedCheck b8498 || distinguishes numericPairs b8498) = true := by
  rw [show mixedCheck b8498 = true from (numericMixedCheck_eq b8498).symm.trans (by decide +kernel : numericMixedCheck b8498 = true), Bool.true_or]

private theorem pass8498 : (mixedCheck b8498 || distinguishes numericPairs b8498 || distinguishes (singletonReturnSignature [32]) b8498) = true := by
  rw [baseline8498, Bool.true_or]

def b8499 : Bucket := ([5497, 373, 1388], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8499 : b8499.2.all (fun w => decide (numericShortKey w = b8499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8499 : (mixedCheck b8499 || distinguishes numericPairs b8499) = true := by
  rw [show mixedCheck b8499 = true from (numericMixedCheck_eq b8499).symm.trans (by decide +kernel : numericMixedCheck b8499 = true), Bool.true_or]

private theorem pass8499 : (mixedCheck b8499 || distinguishes numericPairs b8499 || distinguishes (singletonReturnSignature [32]) b8499) = true := by
  rw [baseline8499, Bool.true_or]

def b8500 : Bucket := ([5497, 392, 1513], [[9, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8500 : b8500.2.all (fun w => decide (numericShortKey w = b8500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8500 : (mixedCheck b8500 || distinguishes numericPairs b8500) = true := by
  rw [show mixedCheck b8500 = true from (numericMixedCheck_eq b8500).symm.trans (by decide +kernel : numericMixedCheck b8500 = true), Bool.true_or]

private theorem pass8500 : (mixedCheck b8500 || distinguishes numericPairs b8500 || distinguishes (singletonReturnSignature [32]) b8500) = true := by
  rw [baseline8500, Bool.true_or]

def b8501 : Bucket := ([5498, 388, 1496], [[7, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8501 : b8501.2.all (fun w => decide (numericShortKey w = b8501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8501 : (mixedCheck b8501 || distinguishes numericPairs b8501) = true := by
  rw [show mixedCheck b8501 = true from (numericMixedCheck_eq b8501).symm.trans (by decide +kernel : numericMixedCheck b8501 = true), Bool.true_or]

private theorem pass8501 : (mixedCheck b8501 || distinguishes numericPairs b8501 || distinguishes (singletonReturnSignature [32]) b8501) = true := by
  rw [baseline8501, Bool.true_or]

def b8502 : Bucket := ([5499, 367, 1377], [[8, 6, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs8502 : b8502.2.all (fun w => decide (numericShortKey w = b8502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8502 : (mixedCheck b8502 || distinguishes numericPairs b8502) = true := by
  rw [show mixedCheck b8502 = true from (numericMixedCheck_eq b8502).symm.trans (by decide +kernel : numericMixedCheck b8502 = true), Bool.true_or]

private theorem pass8502 : (mixedCheck b8502 || distinguishes numericPairs b8502 || distinguishes (singletonReturnSignature [32]) b8502) = true := by
  rw [baseline8502, Bool.true_or]

def b8503 : Bucket := ([5500, 361, 1336], [[8, 7, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs8503 : b8503.2.all (fun w => decide (numericShortKey w = b8503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8503 : (mixedCheck b8503 || distinguishes numericPairs b8503) = true := by
  rw [show mixedCheck b8503 = true from (numericMixedCheck_eq b8503).symm.trans (by decide +kernel : numericMixedCheck b8503 = true), Bool.true_or]

private theorem pass8503 : (mixedCheck b8503 || distinguishes numericPairs b8503 || distinguishes (singletonReturnSignature [32]) b8503) = true := by
  rw [baseline8503, Bool.true_or]

def b8504 : Bucket := ([5501, 367, 1379], [[8, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs8504 : b8504.2.all (fun w => decide (numericShortKey w = b8504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8504 : (mixedCheck b8504 || distinguishes numericPairs b8504) = true := by
  rw [show mixedCheck b8504 = true from (numericMixedCheck_eq b8504).symm.trans (by decide +kernel : numericMixedCheck b8504 = true), Bool.true_or]

private theorem pass8504 : (mixedCheck b8504 || distinguishes numericPairs b8504 || distinguishes (singletonReturnSignature [32]) b8504) = true := by
  rw [baseline8504, Bool.true_or]

def b8505 : Bucket := ([5501, 382, 1460], [[8, 8, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8505 : b8505.2.all (fun w => decide (numericShortKey w = b8505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8505 : (mixedCheck b8505 || distinguishes numericPairs b8505) = true := by
  rw [show mixedCheck b8505 = true from (numericMixedCheck_eq b8505).symm.trans (by decide +kernel : numericMixedCheck b8505 = true), Bool.true_or]

private theorem pass8505 : (mixedCheck b8505 || distinguishes numericPairs b8505 || distinguishes (singletonReturnSignature [32]) b8505) = true := by
  rw [baseline8505, Bool.true_or]

def b8506 : Bucket := ([5502, 372, 1388], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8506 : b8506.2.all (fun w => decide (numericShortKey w = b8506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8506 : (mixedCheck b8506 || distinguishes numericPairs b8506) = true := by
  rw [show mixedCheck b8506 = true from (numericMixedCheck_eq b8506).symm.trans (by decide +kernel : numericMixedCheck b8506 = true), Bool.true_or]

private theorem pass8506 : (mixedCheck b8506 || distinguishes numericPairs b8506 || distinguishes (singletonReturnSignature [32]) b8506) = true := by
  rw [baseline8506, Bool.true_or]

def b8507 : Bucket := ([5502, 398, 1582], [[9, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8507 : b8507.2.all (fun w => decide (numericShortKey w = b8507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8507 : (mixedCheck b8507 || distinguishes numericPairs b8507) = true := by
  rw [show mixedCheck b8507 = true from (numericMixedCheck_eq b8507).symm.trans (by decide +kernel : numericMixedCheck b8507 = true), Bool.true_or]

private theorem pass8507 : (mixedCheck b8507 || distinguishes numericPairs b8507 || distinguishes (singletonReturnSignature [32]) b8507) = true := by
  rw [baseline8507, Bool.true_or]

def b8508 : Bucket := ([5503, 374, 1423], [[8, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8508 : b8508.2.all (fun w => decide (numericShortKey w = b8508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8508 : (mixedCheck b8508 || distinguishes numericPairs b8508) = true := by
  rw [show mixedCheck b8508 = true from (numericMixedCheck_eq b8508).symm.trans (by decide +kernel : numericMixedCheck b8508 = true), Bool.true_or]

private theorem pass8508 : (mixedCheck b8508 || distinguishes numericPairs b8508 || distinguishes (singletonReturnSignature [32]) b8508) = true := by
  rw [baseline8508, Bool.true_or]

def b8509 : Bucket := ([5503, 400, 1583], [[10, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8509 : b8509.2.all (fun w => decide (numericShortKey w = b8509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8509 : (mixedCheck b8509 || distinguishes numericPairs b8509) = true := by
  rw [show mixedCheck b8509 = true from (numericMixedCheck_eq b8509).symm.trans (by decide +kernel : numericMixedCheck b8509 = true), Bool.true_or]

private theorem pass8509 : (mixedCheck b8509 || distinguishes numericPairs b8509 || distinguishes (singletonReturnSignature [32]) b8509) = true := by
  rw [baseline8509, Bool.true_or]

def b8510 : Bucket := ([5504, 364, 1352], [[8, 7, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs8510 : b8510.2.all (fun w => decide (numericShortKey w = b8510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8510 : (mixedCheck b8510 || distinguishes numericPairs b8510) = true := by
  rw [show mixedCheck b8510 = true from (numericMixedCheck_eq b8510).symm.trans (by decide +kernel : numericMixedCheck b8510 = true), Bool.true_or]

private theorem pass8510 : (mixedCheck b8510 || distinguishes numericPairs b8510 || distinguishes (singletonReturnSignature [32]) b8510) = true := by
  rw [baseline8510, Bool.true_or]

def b8511 : Bucket := ([5505, 387, 1475], [[7, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8511 : b8511.2.all (fun w => decide (numericShortKey w = b8511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8511 : (mixedCheck b8511 || distinguishes numericPairs b8511) = true := by
  rw [show mixedCheck b8511 = true from (numericMixedCheck_eq b8511).symm.trans (by decide +kernel : numericMixedCheck b8511 = true), Bool.true_or]

private theorem pass8511 : (mixedCheck b8511 || distinguishes numericPairs b8511 || distinguishes (singletonReturnSignature [32]) b8511) = true := by
  rw [baseline8511, Bool.true_or]

def b8512 : Bucket := ([5506, 360, 1313], [[7, 6, 6, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs8512 : b8512.2.all (fun w => decide (numericShortKey w = b8512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8512 : (mixedCheck b8512 || distinguishes numericPairs b8512) = true := by
  rw [show mixedCheck b8512 = true from (numericMixedCheck_eq b8512).symm.trans (by decide +kernel : numericMixedCheck b8512 = true), Bool.true_or]

private theorem pass8512 : (mixedCheck b8512 || distinguishes numericPairs b8512 || distinguishes (singletonReturnSignature [32]) b8512) = true := by
  rw [baseline8512, Bool.true_or]

def b8513 : Bucket := ([5506, 396, 1580], [[9, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8513 : b8513.2.all (fun w => decide (numericShortKey w = b8513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8513 : (mixedCheck b8513 || distinguishes numericPairs b8513) = true := by
  rw [show mixedCheck b8513 = true from (numericMixedCheck_eq b8513).symm.trans (by decide +kernel : numericMixedCheck b8513 = true), Bool.true_or]

private theorem pass8513 : (mixedCheck b8513 || distinguishes numericPairs b8513 || distinguishes (singletonReturnSignature [32]) b8513) = true := by
  rw [baseline8513, Bool.true_or]

def b8514 : Bucket := ([5507, 373, 1398], [[8, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8514 : b8514.2.all (fun w => decide (numericShortKey w = b8514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8514 : (mixedCheck b8514 || distinguishes numericPairs b8514) = true := by
  rw [show mixedCheck b8514 = true from (numericMixedCheck_eq b8514).symm.trans (by decide +kernel : numericMixedCheck b8514 = true), Bool.true_or]

private theorem pass8514 : (mixedCheck b8514 || distinguishes numericPairs b8514 || distinguishes (singletonReturnSignature [32]) b8514) = true := by
  rw [baseline8514, Bool.true_or]

def b8515 : Bucket := ([5507, 390, 1489], [[8, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8515 : b8515.2.all (fun w => decide (numericShortKey w = b8515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8515 : (mixedCheck b8515 || distinguishes numericPairs b8515) = true := by
  rw [show mixedCheck b8515 = true from (numericMixedCheck_eq b8515).symm.trans (by decide +kernel : numericMixedCheck b8515 = true), Bool.true_or]

private theorem pass8515 : (mixedCheck b8515 || distinguishes numericPairs b8515 || distinguishes (singletonReturnSignature [32]) b8515) = true := by
  rw [baseline8515, Bool.true_or]

def b8516 : Bucket := ([5508, 365, 1337], [[8, 7, 7, 4, 4, 2, 2, 2, 1]])

private theorem hs8516 : b8516.2.all (fun w => decide (numericShortKey w = b8516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8516 : (mixedCheck b8516 || distinguishes numericPairs b8516) = true := by
  rw [show mixedCheck b8516 = true from (numericMixedCheck_eq b8516).symm.trans (by decide +kernel : numericMixedCheck b8516 = true), Bool.true_or]

private theorem pass8516 : (mixedCheck b8516 || distinguishes numericPairs b8516 || distinguishes (singletonReturnSignature [32]) b8516) = true := by
  rw [baseline8516, Bool.true_or]

def b8517 : Bucket := ([5509, 403, 1628], [[12, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8517 : b8517.2.all (fun w => decide (numericShortKey w = b8517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8517 : (mixedCheck b8517 || distinguishes numericPairs b8517) = true := by
  rw [show mixedCheck b8517 = true from (numericMixedCheck_eq b8517).symm.trans (by decide +kernel : numericMixedCheck b8517 = true), Bool.true_or]

private theorem pass8517 : (mixedCheck b8517 || distinguishes numericPairs b8517 || distinguishes (singletonReturnSignature [32]) b8517) = true := by
  rw [baseline8517, Bool.true_or]

def b8518 : Bucket := ([5510, 361, 1324], [[8, 6, 5, 4, 4, 3, 3, 2, 2]])

private theorem hs8518 : b8518.2.all (fun w => decide (numericShortKey w = b8518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8518 : (mixedCheck b8518 || distinguishes numericPairs b8518) = true := by
  rw [show mixedCheck b8518 = true from (numericMixedCheck_eq b8518).symm.trans (by decide +kernel : numericMixedCheck b8518 = true), Bool.true_or]

private theorem pass8518 : (mixedCheck b8518 || distinguishes numericPairs b8518 || distinguishes (singletonReturnSignature [32]) b8518) = true := by
  rw [baseline8518, Bool.true_or]

def b8519 : Bucket := ([5510, 362, 1335], [[7, 6, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8519 : b8519.2.all (fun w => decide (numericShortKey w = b8519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8519 : (mixedCheck b8519 || distinguishes numericPairs b8519) = true := by
  rw [show mixedCheck b8519 = true from (numericMixedCheck_eq b8519).symm.trans (by decide +kernel : numericMixedCheck b8519 = true), Bool.true_or]

private theorem pass8519 : (mixedCheck b8519 || distinguishes numericPairs b8519 || distinguishes (singletonReturnSignature [32]) b8519) = true := by
  rw [baseline8519, Bool.true_or]

def b8520 : Bucket := ([5510, 374, 1421], [[7, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8520 : b8520.2.all (fun w => decide (numericShortKey w = b8520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8520 : (mixedCheck b8520 || distinguishes numericPairs b8520) = true := by
  rw [show mixedCheck b8520 = true from (numericMixedCheck_eq b8520).symm.trans (by decide +kernel : numericMixedCheck b8520 = true), Bool.true_or]

private theorem pass8520 : (mixedCheck b8520 || distinguishes numericPairs b8520 || distinguishes (singletonReturnSignature [32]) b8520) = true := by
  rw [baseline8520, Bool.true_or]

def b8521 : Bucket := ([5510, 386, 1481], [[7, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8521 : b8521.2.all (fun w => decide (numericShortKey w = b8521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8521 : (mixedCheck b8521 || distinguishes numericPairs b8521) = true := by
  rw [show mixedCheck b8521 = true from (numericMixedCheck_eq b8521).symm.trans (by decide +kernel : numericMixedCheck b8521 = true), Bool.true_or]

private theorem pass8521 : (mixedCheck b8521 || distinguishes numericPairs b8521 || distinguishes (singletonReturnSignature [32]) b8521) = true := by
  rw [baseline8521, Bool.true_or]

def b8522 : Bucket := ([5510, 406, 1634], [[11, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8522 : b8522.2.all (fun w => decide (numericShortKey w = b8522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8522 : (mixedCheck b8522 || distinguishes numericPairs b8522) = true := by
  rw [show mixedCheck b8522 = true from (numericMixedCheck_eq b8522).symm.trans (by decide +kernel : numericMixedCheck b8522 = true), Bool.true_or]

private theorem pass8522 : (mixedCheck b8522 || distinguishes numericPairs b8522 || distinguishes (singletonReturnSignature [32]) b8522) = true := by
  rw [baseline8522, Bool.true_or]

def b8523 : Bucket := ([5511, 373, 1407], [[9, 6, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs8523 : b8523.2.all (fun w => decide (numericShortKey w = b8523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8523 : (mixedCheck b8523 || distinguishes numericPairs b8523) = true := by
  rw [show mixedCheck b8523 = true from (numericMixedCheck_eq b8523).symm.trans (by decide +kernel : numericMixedCheck b8523 = true), Bool.true_or]

private theorem pass8523 : (mixedCheck b8523 || distinguishes numericPairs b8523 || distinguishes (singletonReturnSignature [32]) b8523) = true := by
  rw [baseline8523, Bool.true_or]

def b8524 : Bucket := ([5511, 382, 1498], [[10, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8524 : b8524.2.all (fun w => decide (numericShortKey w = b8524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8524 : (mixedCheck b8524 || distinguishes numericPairs b8524) = true := by
  rw [show mixedCheck b8524 = true from (numericMixedCheck_eq b8524).symm.trans (by decide +kernel : numericMixedCheck b8524 = true), Bool.true_or]

private theorem pass8524 : (mixedCheck b8524 || distinguishes numericPairs b8524 || distinguishes (singletonReturnSignature [32]) b8524) = true := by
  rw [baseline8524, Bool.true_or]

def b8525 : Bucket := ([5513, 366, 1371], [[7, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8525 : b8525.2.all (fun w => decide (numericShortKey w = b8525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8525 : (mixedCheck b8525 || distinguishes numericPairs b8525) = true := by
  rw [show mixedCheck b8525 = true from (numericMixedCheck_eq b8525).symm.trans (by decide +kernel : numericMixedCheck b8525 = true), Bool.true_or]

private theorem pass8525 : (mixedCheck b8525 || distinguishes numericPairs b8525 || distinguishes (singletonReturnSignature [32]) b8525) = true := by
  rw [baseline8525, Bool.true_or]

def b8526 : Bucket := ([5513, 387, 1511], [[8, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8526 : b8526.2.all (fun w => decide (numericShortKey w = b8526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8526 : (mixedCheck b8526 || distinguishes numericPairs b8526) = true := by
  rw [show mixedCheck b8526 = true from (numericMixedCheck_eq b8526).symm.trans (by decide +kernel : numericMixedCheck b8526 = true), Bool.true_or]

private theorem pass8526 : (mixedCheck b8526 || distinguishes numericPairs b8526 || distinguishes (singletonReturnSignature [32]) b8526) = true := by
  rw [baseline8526, Bool.true_or]

def b8527 : Bucket := ([5513, 399, 1547], [[10, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8527 : b8527.2.all (fun w => decide (numericShortKey w = b8527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8527 : (mixedCheck b8527 || distinguishes numericPairs b8527) = true := by
  rw [show mixedCheck b8527 = true from (numericMixedCheck_eq b8527).symm.trans (by decide +kernel : numericMixedCheck b8527 = true), Bool.true_or]

private theorem pass8527 : (mixedCheck b8527 || distinguishes numericPairs b8527 || distinguishes (singletonReturnSignature [32]) b8527) = true := by
  rw [baseline8527, Bool.true_or]

def b8528 : Bucket := ([5514, 386, 1486], [[7, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8528 : b8528.2.all (fun w => decide (numericShortKey w = b8528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8528 : (mixedCheck b8528 || distinguishes numericPairs b8528) = true := by
  rw [show mixedCheck b8528 = true from (numericMixedCheck_eq b8528).symm.trans (by decide +kernel : numericMixedCheck b8528 = true), Bool.true_or]

private theorem pass8528 : (mixedCheck b8528 || distinguishes numericPairs b8528 || distinguishes (singletonReturnSignature [32]) b8528) = true := by
  rw [baseline8528, Bool.true_or]

def b8529 : Bucket := ([5515, 370, 1387], [[7, 6, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8529 : b8529.2.all (fun w => decide (numericShortKey w = b8529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8529 : (mixedCheck b8529 || distinguishes numericPairs b8529) = true := by
  rw [show mixedCheck b8529 = true from (numericMixedCheck_eq b8529).symm.trans (by decide +kernel : numericMixedCheck b8529 = true), Bool.true_or]

private theorem pass8529 : (mixedCheck b8529 || distinguishes numericPairs b8529 || distinguishes (singletonReturnSignature [32]) b8529) = true := by
  rw [baseline8529, Bool.true_or]

def b8530 : Bucket := ([5515, 378, 1449], [[7, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8530 : b8530.2.all (fun w => decide (numericShortKey w = b8530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8530 : (mixedCheck b8530 || distinguishes numericPairs b8530) = true := by
  rw [show mixedCheck b8530 = true from (numericMixedCheck_eq b8530).symm.trans (by decide +kernel : numericMixedCheck b8530 = true), Bool.true_or]

private theorem pass8530 : (mixedCheck b8530 || distinguishes numericPairs b8530 || distinguishes (singletonReturnSignature [32]) b8530) = true := by
  rw [baseline8530, Bool.true_or]

def b8531 : Bucket := ([5515, 384, 1454], [[8, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8531 : b8531.2.all (fun w => decide (numericShortKey w = b8531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8531 : (mixedCheck b8531 || distinguishes numericPairs b8531) = true := by
  rw [show mixedCheck b8531 = true from (numericMixedCheck_eq b8531).symm.trans (by decide +kernel : numericMixedCheck b8531 = true), Bool.true_or]

private theorem pass8531 : (mixedCheck b8531 || distinguishes numericPairs b8531 || distinguishes (singletonReturnSignature [32]) b8531) = true := by
  rw [baseline8531, Bool.true_or]

def b8532 : Bucket := ([5515, 387, 1489], [[9, 9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8532 : b8532.2.all (fun w => decide (numericShortKey w = b8532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8532 : (mixedCheck b8532 || distinguishes numericPairs b8532) = true := by
  rw [show mixedCheck b8532 = true from (numericMixedCheck_eq b8532).symm.trans (by decide +kernel : numericMixedCheck b8532 = true), Bool.true_or]

private theorem pass8532 : (mixedCheck b8532 || distinguishes numericPairs b8532 || distinguishes (singletonReturnSignature [32]) b8532) = true := by
  rw [baseline8532, Bool.true_or]

def b8533 : Bucket := ([5516, 384, 1460], [[10, 6, 6, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8533 : b8533.2.all (fun w => decide (numericShortKey w = b8533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8533 : (mixedCheck b8533 || distinguishes numericPairs b8533) = true := by
  rw [show mixedCheck b8533 = true from (numericMixedCheck_eq b8533).symm.trans (by decide +kernel : numericMixedCheck b8533 = true), Bool.true_or]

private theorem pass8533 : (mixedCheck b8533 || distinguishes numericPairs b8533 || distinguishes (singletonReturnSignature [32]) b8533) = true := by
  rw [baseline8533, Bool.true_or]

def b8534 : Bucket := ([5517, 371, 1389], [[8, 8, 7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs8534 : b8534.2.all (fun w => decide (numericShortKey w = b8534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8534 : (mixedCheck b8534 || distinguishes numericPairs b8534) = true := by
  rw [show mixedCheck b8534 = true from (numericMixedCheck_eq b8534).symm.trans (by decide +kernel : numericMixedCheck b8534 = true), Bool.true_or]

private theorem pass8534 : (mixedCheck b8534 || distinguishes numericPairs b8534 || distinguishes (singletonReturnSignature [32]) b8534) = true := by
  rw [baseline8534, Bool.true_or]

def b8535 : Bucket := ([5517, 385, 1485], [[8, 8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8535 : b8535.2.all (fun w => decide (numericShortKey w = b8535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8535 : (mixedCheck b8535 || distinguishes numericPairs b8535) = true := by
  rw [show mixedCheck b8535 = true from (numericMixedCheck_eq b8535).symm.trans (by decide +kernel : numericMixedCheck b8535 = true), Bool.true_or]

private theorem pass8535 : (mixedCheck b8535 || distinguishes numericPairs b8535 || distinguishes (singletonReturnSignature [32]) b8535) = true := by
  rw [baseline8535, Bool.true_or]

def b8536 : Bucket := ([5517, 394, 1514], [[9, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8536 : b8536.2.all (fun w => decide (numericShortKey w = b8536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8536 : (mixedCheck b8536 || distinguishes numericPairs b8536) = true := by
  rw [show mixedCheck b8536 = true from (numericMixedCheck_eq b8536).symm.trans (by decide +kernel : numericMixedCheck b8536 = true), Bool.true_or]

private theorem pass8536 : (mixedCheck b8536 || distinguishes numericPairs b8536 || distinguishes (singletonReturnSignature [32]) b8536) = true := by
  rw [baseline8536, Bool.true_or]

def b8537 : Bucket := ([5518, 407, 1636], [[12, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8537 : b8537.2.all (fun w => decide (numericShortKey w = b8537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8537 : (mixedCheck b8537 || distinguishes numericPairs b8537) = true := by
  rw [show mixedCheck b8537 = true from (numericMixedCheck_eq b8537).symm.trans (by decide +kernel : numericMixedCheck b8537 = true), Bool.true_or]

private theorem pass8537 : (mixedCheck b8537 || distinguishes numericPairs b8537 || distinguishes (singletonReturnSignature [32]) b8537) = true := by
  rw [baseline8537, Bool.true_or]

def b8538 : Bucket := ([5520, 385, 1491], [[8, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8538 : b8538.2.all (fun w => decide (numericShortKey w = b8538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8538 : (mixedCheck b8538 || distinguishes numericPairs b8538) = true := by
  rw [show mixedCheck b8538 = true from (numericMixedCheck_eq b8538).symm.trans (by decide +kernel : numericMixedCheck b8538 = true), Bool.true_or]

private theorem pass8538 : (mixedCheck b8538 || distinguishes numericPairs b8538 || distinguishes (singletonReturnSignature [32]) b8538) = true := by
  rw [baseline8538, Bool.true_or]

def b8539 : Bucket := ([5521, 386, 1473], [[7, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8539 : b8539.2.all (fun w => decide (numericShortKey w = b8539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8539 : (mixedCheck b8539 || distinguishes numericPairs b8539) = true := by
  rw [show mixedCheck b8539 = true from (numericMixedCheck_eq b8539).symm.trans (by decide +kernel : numericMixedCheck b8539 = true), Bool.true_or]

private theorem pass8539 : (mixedCheck b8539 || distinguishes numericPairs b8539 || distinguishes (singletonReturnSignature [32]) b8539) = true := by
  rw [baseline8539, Bool.true_or]

def b8540 : Bucket := ([5521, 388, 1493], [[8, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8540 : b8540.2.all (fun w => decide (numericShortKey w = b8540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8540 : (mixedCheck b8540 || distinguishes numericPairs b8540) = true := by
  rw [show mixedCheck b8540 = true from (numericMixedCheck_eq b8540).symm.trans (by decide +kernel : numericMixedCheck b8540 = true), Bool.true_or]

private theorem pass8540 : (mixedCheck b8540 || distinguishes numericPairs b8540 || distinguishes (singletonReturnSignature [32]) b8540) = true := by
  rw [baseline8540, Bool.true_or]

def b8541 : Bucket := ([5523, 369, 1396], [[9, 5, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs8541 : b8541.2.all (fun w => decide (numericShortKey w = b8541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8541 : (mixedCheck b8541 || distinguishes numericPairs b8541) = true := by
  rw [show mixedCheck b8541 = true from (numericMixedCheck_eq b8541).symm.trans (by decide +kernel : numericMixedCheck b8541 = true), Bool.true_or]

private theorem pass8541 : (mixedCheck b8541 || distinguishes numericPairs b8541 || distinguishes (singletonReturnSignature [32]) b8541) = true := by
  rw [baseline8541, Bool.true_or]

def b8542 : Bucket := ([5523, 375, 1432], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8542 : b8542.2.all (fun w => decide (numericShortKey w = b8542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8542 : (mixedCheck b8542 || distinguishes numericPairs b8542) = true := by
  rw [show mixedCheck b8542 = true from (numericMixedCheck_eq b8542).symm.trans (by decide +kernel : numericMixedCheck b8542 = true), Bool.true_or]

private theorem pass8542 : (mixedCheck b8542 || distinguishes numericPairs b8542 || distinguishes (singletonReturnSignature [32]) b8542) = true := by
  rw [baseline8542, Bool.true_or]

def b8543 : Bucket := ([5523, 400, 1615], [[11, 6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8543 : b8543.2.all (fun w => decide (numericShortKey w = b8543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8543 : (mixedCheck b8543 || distinguishes numericPairs b8543) = true := by
  rw [show mixedCheck b8543 = true from (numericMixedCheck_eq b8543).symm.trans (by decide +kernel : numericMixedCheck b8543 = true), Bool.true_or]

private theorem pass8543 : (mixedCheck b8543 || distinguishes numericPairs b8543 || distinguishes (singletonReturnSignature [32]) b8543) = true := by
  rw [baseline8543, Bool.true_or]

def b8544 : Bucket := ([5524, 374, 1413], [[7, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8544 : b8544.2.all (fun w => decide (numericShortKey w = b8544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8544 : (mixedCheck b8544 || distinguishes numericPairs b8544) = true := by
  rw [show mixedCheck b8544 = true from (numericMixedCheck_eq b8544).symm.trans (by decide +kernel : numericMixedCheck b8544 = true), Bool.true_or]

private theorem pass8544 : (mixedCheck b8544 || distinguishes numericPairs b8544 || distinguishes (singletonReturnSignature [32]) b8544) = true := by
  rw [baseline8544, Bool.true_or]

def b8545 : Bucket := ([5524, 378, 1446], [[7, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8545 : b8545.2.all (fun w => decide (numericShortKey w = b8545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8545 : (mixedCheck b8545 || distinguishes numericPairs b8545) = true := by
  rw [show mixedCheck b8545 = true from (numericMixedCheck_eq b8545).symm.trans (by decide +kernel : numericMixedCheck b8545 = true), Bool.true_or]

private theorem pass8545 : (mixedCheck b8545 || distinguishes numericPairs b8545 || distinguishes (singletonReturnSignature [32]) b8545) = true := by
  rw [baseline8545, Bool.true_or]

def b8546 : Bucket := ([5525, 372, 1370], [[8, 8, 6, 4, 3, 2, 2, 2, 2]])

private theorem hs8546 : b8546.2.all (fun w => decide (numericShortKey w = b8546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8546 : (mixedCheck b8546 || distinguishes numericPairs b8546) = true := by
  rw [show mixedCheck b8546 = true from (numericMixedCheck_eq b8546).symm.trans (by decide +kernel : numericMixedCheck b8546 = true), Bool.true_or]

private theorem pass8546 : (mixedCheck b8546 || distinguishes numericPairs b8546 || distinguishes (singletonReturnSignature [32]) b8546) = true := by
  rw [baseline8546, Bool.true_or]

def b8547 : Bucket := ([5525, 372, 1395], [[7, 6, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8547 : b8547.2.all (fun w => decide (numericShortKey w = b8547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8547 : (mixedCheck b8547 || distinguishes numericPairs b8547) = true := by
  rw [show mixedCheck b8547 = true from (numericMixedCheck_eq b8547).symm.trans (by decide +kernel : numericMixedCheck b8547 = true), Bool.true_or]

private theorem pass8547 : (mixedCheck b8547 || distinguishes numericPairs b8547 || distinguishes (singletonReturnSignature [32]) b8547) = true := by
  rw [baseline8547, Bool.true_or]

def b8548 : Bucket := ([5525, 383, 1469], [[7, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8548 : b8548.2.all (fun w => decide (numericShortKey w = b8548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8548 : (mixedCheck b8548 || distinguishes numericPairs b8548) = true := by
  rw [show mixedCheck b8548 = true from (numericMixedCheck_eq b8548).symm.trans (by decide +kernel : numericMixedCheck b8548 = true), Bool.true_or]

private theorem pass8548 : (mixedCheck b8548 || distinguishes numericPairs b8548 || distinguishes (singletonReturnSignature [32]) b8548) = true := by
  rw [baseline8548, Bool.true_or]

def b8549 : Bucket := ([5525, 388, 1517], [[8, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8549 : b8549.2.all (fun w => decide (numericShortKey w = b8549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8549 : (mixedCheck b8549 || distinguishes numericPairs b8549) = true := by
  rw [show mixedCheck b8549 = true from (numericMixedCheck_eq b8549).symm.trans (by decide +kernel : numericMixedCheck b8549 = true), Bool.true_or]

private theorem pass8549 : (mixedCheck b8549 || distinguishes numericPairs b8549 || distinguishes (singletonReturnSignature [32]) b8549) = true := by
  rw [baseline8549, Bool.true_or]

def b8550 : Bucket := ([5525, 389, 1511], [[8, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8550 : b8550.2.all (fun w => decide (numericShortKey w = b8550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8550 : (mixedCheck b8550 || distinguishes numericPairs b8550) = true := by
  rw [show mixedCheck b8550 = true from (numericMixedCheck_eq b8550).symm.trans (by decide +kernel : numericMixedCheck b8550 = true), Bool.true_or]

private theorem pass8550 : (mixedCheck b8550 || distinguishes numericPairs b8550 || distinguishes (singletonReturnSignature [32]) b8550) = true := by
  rw [baseline8550, Bool.true_or]

def b8551 : Bucket := ([5526, 367, 1367], [[8, 7, 7, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs8551 : b8551.2.all (fun w => decide (numericShortKey w = b8551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8551 : (mixedCheck b8551 || distinguishes numericPairs b8551) = true := by
  rw [show mixedCheck b8551 = true from (numericMixedCheck_eq b8551).symm.trans (by decide +kernel : numericMixedCheck b8551 = true), Bool.true_or]

private theorem pass8551 : (mixedCheck b8551 || distinguishes numericPairs b8551 || distinguishes (singletonReturnSignature [32]) b8551) = true := by
  rw [baseline8551, Bool.true_or]

def b8552 : Bucket := ([5526, 375, 1423], [[7, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8552 : b8552.2.all (fun w => decide (numericShortKey w = b8552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8552 : (mixedCheck b8552 || distinguishes numericPairs b8552) = true := by
  rw [show mixedCheck b8552 = true from (numericMixedCheck_eq b8552).symm.trans (by decide +kernel : numericMixedCheck b8552 = true), Bool.true_or]

private theorem pass8552 : (mixedCheck b8552 || distinguishes numericPairs b8552 || distinguishes (singletonReturnSignature [32]) b8552) = true := by
  rw [baseline8552, Bool.true_or]

def b8553 : Bucket := ([5529, 379, 1444], [[7, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8553 : b8553.2.all (fun w => decide (numericShortKey w = b8553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8553 : (mixedCheck b8553 || distinguishes numericPairs b8553) = true := by
  rw [show mixedCheck b8553 = true from (numericMixedCheck_eq b8553).symm.trans (by decide +kernel : numericMixedCheck b8553 = true), Bool.true_or]

private theorem pass8553 : (mixedCheck b8553 || distinguishes numericPairs b8553 || distinguishes (singletonReturnSignature [32]) b8553) = true := by
  rw [baseline8553, Bool.true_or]

def b8554 : Bucket := ([5529, 384, 1469], [[7, 7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8554 : b8554.2.all (fun w => decide (numericShortKey w = b8554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8554 : (mixedCheck b8554 || distinguishes numericPairs b8554) = true := by
  rw [show mixedCheck b8554 = true from (numericMixedCheck_eq b8554).symm.trans (by decide +kernel : numericMixedCheck b8554 = true), Bool.true_or]

private theorem pass8554 : (mixedCheck b8554 || distinguishes numericPairs b8554 || distinguishes (singletonReturnSignature [32]) b8554) = true := by
  rw [baseline8554, Bool.true_or]

def b8555 : Bucket := ([5530, 387, 1492], [[8, 8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8555 : b8555.2.all (fun w => decide (numericShortKey w = b8555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8555 : (mixedCheck b8555 || distinguishes numericPairs b8555) = true := by
  rw [show mixedCheck b8555 = true from (numericMixedCheck_eq b8555).symm.trans (by decide +kernel : numericMixedCheck b8555 = true), Bool.true_or]

private theorem pass8555 : (mixedCheck b8555 || distinguishes numericPairs b8555 || distinguishes (singletonReturnSignature [32]) b8555) = true := by
  rw [baseline8555, Bool.true_or]

def b8556 : Bucket := ([5530, 387, 1516], [[8, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8556 : b8556.2.all (fun w => decide (numericShortKey w = b8556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8556 : (mixedCheck b8556 || distinguishes numericPairs b8556) = true := by
  rw [show mixedCheck b8556 = true from (numericMixedCheck_eq b8556).symm.trans (by decide +kernel : numericMixedCheck b8556 = true), Bool.true_or]

private theorem pass8556 : (mixedCheck b8556 || distinguishes numericPairs b8556 || distinguishes (singletonReturnSignature [32]) b8556) = true := by
  rw [baseline8556, Bool.true_or]

def b8557 : Bucket := ([5530, 397, 1556], [[10, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8557 : b8557.2.all (fun w => decide (numericShortKey w = b8557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8557 : (mixedCheck b8557 || distinguishes numericPairs b8557) = true := by
  rw [show mixedCheck b8557 = true from (numericMixedCheck_eq b8557).symm.trans (by decide +kernel : numericMixedCheck b8557 = true), Bool.true_or]

private theorem pass8557 : (mixedCheck b8557 || distinguishes numericPairs b8557 || distinguishes (singletonReturnSignature [32]) b8557) = true := by
  rw [baseline8557, Bool.true_or]

def b8558 : Bucket := ([5532, 371, 1389], [[9, 7, 7, 5, 2, 2, 2, 2, 1], [9, 8, 4, 4, 4, 3, 3, 1, 1]])

private theorem hs8558 : b8558.2.all (fun w => decide (numericShortKey w = b8558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8558 : (mixedCheck b8558 || distinguishes numericPairs b8558) = true := by
  rw [show mixedCheck b8558 = true from (numericMixedCheck_eq b8558).symm.trans (by decide +kernel : numericMixedCheck b8558 = true), Bool.true_or]

private theorem pass8558 : (mixedCheck b8558 || distinguishes numericPairs b8558 || distinguishes (singletonReturnSignature [32]) b8558) = true := by
  rw [baseline8558, Bool.true_or]

def b8559 : Bucket := ([5532, 378, 1450], [[7, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8559 : b8559.2.all (fun w => decide (numericShortKey w = b8559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8559 : (mixedCheck b8559 || distinguishes numericPairs b8559) = true := by
  rw [show mixedCheck b8559 = true from (numericMixedCheck_eq b8559).symm.trans (by decide +kernel : numericMixedCheck b8559 = true), Bool.true_or]

private theorem pass8559 : (mixedCheck b8559 || distinguishes numericPairs b8559 || distinguishes (singletonReturnSignature [32]) b8559) = true := by
  rw [baseline8559, Bool.true_or]

def b8560 : Bucket := ([5532, 380, 1440], [[7, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8560 : b8560.2.all (fun w => decide (numericShortKey w = b8560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8560 : (mixedCheck b8560 || distinguishes numericPairs b8560) = true := by
  rw [show mixedCheck b8560 = true from (numericMixedCheck_eq b8560).symm.trans (by decide +kernel : numericMixedCheck b8560 = true), Bool.true_or]

private theorem pass8560 : (mixedCheck b8560 || distinguishes numericPairs b8560 || distinguishes (singletonReturnSignature [32]) b8560) = true := by
  rw [baseline8560, Bool.true_or]

def b8561 : Bucket := ([5532, 391, 1550], [[11, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8561 : b8561.2.all (fun w => decide (numericShortKey w = b8561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8561 : (mixedCheck b8561 || distinguishes numericPairs b8561) = true := by
  rw [show mixedCheck b8561 = true from (numericMixedCheck_eq b8561).symm.trans (by decide +kernel : numericMixedCheck b8561 = true), Bool.true_or]

private theorem pass8561 : (mixedCheck b8561 || distinguishes numericPairs b8561 || distinguishes (singletonReturnSignature [32]) b8561) = true := by
  rw [baseline8561, Bool.true_or]

def b8562 : Bucket := ([5533, 374, 1413], [[7, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8562 : b8562.2.all (fun w => decide (numericShortKey w = b8562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8562 : (mixedCheck b8562 || distinguishes numericPairs b8562) = true := by
  rw [show mixedCheck b8562 = true from (numericMixedCheck_eq b8562).symm.trans (by decide +kernel : numericMixedCheck b8562 = true), Bool.true_or]

private theorem pass8562 : (mixedCheck b8562 || distinguishes numericPairs b8562 || distinguishes (singletonReturnSignature [32]) b8562) = true := by
  rw [baseline8562, Bool.true_or]

def b8563 : Bucket := ([5533, 392, 1495], [[8, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8563 : b8563.2.all (fun w => decide (numericShortKey w = b8563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8563 : (mixedCheck b8563 || distinguishes numericPairs b8563) = true := by
  rw [show mixedCheck b8563 = true from (numericMixedCheck_eq b8563).symm.trans (by decide +kernel : numericMixedCheck b8563 = true), Bool.true_or]

private theorem pass8563 : (mixedCheck b8563 || distinguishes numericPairs b8563 || distinguishes (singletonReturnSignature [32]) b8563) = true := by
  rw [baseline8563, Bool.true_or]

def b8564 : Bucket := ([5533, 394, 1571], [[11, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8564 : b8564.2.all (fun w => decide (numericShortKey w = b8564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8564 : (mixedCheck b8564 || distinguishes numericPairs b8564) = true := by
  rw [show mixedCheck b8564 = true from (numericMixedCheck_eq b8564).symm.trans (by decide +kernel : numericMixedCheck b8564 = true), Bool.true_or]

private theorem pass8564 : (mixedCheck b8564 || distinguishes numericPairs b8564 || distinguishes (singletonReturnSignature [32]) b8564) = true := by
  rw [baseline8564, Bool.true_or]

def b8565 : Bucket := ([5534, 388, 1532], [[9, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8565 : b8565.2.all (fun w => decide (numericShortKey w = b8565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8565 : (mixedCheck b8565 || distinguishes numericPairs b8565) = true := by
  rw [show mixedCheck b8565 = true from (numericMixedCheck_eq b8565).symm.trans (by decide +kernel : numericMixedCheck b8565 = true), Bool.true_or]

private theorem pass8565 : (mixedCheck b8565 || distinguishes numericPairs b8565 || distinguishes (singletonReturnSignature [32]) b8565) = true := by
  rw [baseline8565, Bool.true_or]

def b8566 : Bucket := ([5536, 357, 1307], [[8, 7, 6, 5, 5, 2, 2, 1, 1]])

private theorem hs8566 : b8566.2.all (fun w => decide (numericShortKey w = b8566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8566 : (mixedCheck b8566 || distinguishes numericPairs b8566) = true := by
  rw [show mixedCheck b8566 = true from (numericMixedCheck_eq b8566).symm.trans (by decide +kernel : numericMixedCheck b8566 = true), Bool.true_or]

private theorem pass8566 : (mixedCheck b8566 || distinguishes numericPairs b8566 || distinguishes (singletonReturnSignature [32]) b8566) = true := by
  rw [baseline8566, Bool.true_or]

def b8567 : Bucket := ([5536, 375, 1426], [[7, 7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8567 : b8567.2.all (fun w => decide (numericShortKey w = b8567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8567 : (mixedCheck b8567 || distinguishes numericPairs b8567) = true := by
  rw [show mixedCheck b8567 = true from (numericMixedCheck_eq b8567).symm.trans (by decide +kernel : numericMixedCheck b8567 = true), Bool.true_or]

private theorem pass8567 : (mixedCheck b8567 || distinguishes numericPairs b8567 || distinguishes (singletonReturnSignature [32]) b8567) = true := by
  rw [baseline8567, Bool.true_or]

def b8568 : Bucket := ([5537, 365, 1342], [[8, 8, 5, 4, 4, 3, 3, 1, 1]])

private theorem hs8568 : b8568.2.all (fun w => decide (numericShortKey w = b8568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8568 : (mixedCheck b8568 || distinguishes numericPairs b8568) = true := by
  rw [show mixedCheck b8568 = true from (numericMixedCheck_eq b8568).symm.trans (by decide +kernel : numericMixedCheck b8568 = true), Bool.true_or]

private theorem pass8568 : (mixedCheck b8568 || distinguishes numericPairs b8568 || distinguishes (singletonReturnSignature [32]) b8568) = true := by
  rw [baseline8568, Bool.true_or]

def b8569 : Bucket := ([5538, 373, 1418], [[10, 5, 4, 4, 3, 3, 3, 3, 1, 1], [10, 8, 8, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8569 : b8569.2.all (fun w => decide (numericShortKey w = b8569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8569 : (mixedCheck b8569 || distinguishes numericPairs b8569) = true := by
  rw [show mixedCheck b8569 = true from (numericMixedCheck_eq b8569).symm.trans (by decide +kernel : numericMixedCheck b8569 = true), Bool.true_or]

private theorem pass8569 : (mixedCheck b8569 || distinguishes numericPairs b8569 || distinguishes (singletonReturnSignature [32]) b8569) = true := by
  rw [baseline8569, Bool.true_or]

def b8570 : Bucket := ([5539, 366, 1379], [[8, 5, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8570 : b8570.2.all (fun w => decide (numericShortKey w = b8570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8570 : (mixedCheck b8570 || distinguishes numericPairs b8570) = true := by
  rw [show mixedCheck b8570 = true from (numericMixedCheck_eq b8570).symm.trans (by decide +kernel : numericMixedCheck b8570 = true), Bool.true_or]

private theorem pass8570 : (mixedCheck b8570 || distinguishes numericPairs b8570 || distinguishes (singletonReturnSignature [32]) b8570) = true := by
  rw [baseline8570, Bool.true_or]

def b8571 : Bucket := ([5539, 368, 1366], [[8, 8, 5, 5, 4, 2, 2, 2, 1]])

private theorem hs8571 : b8571.2.all (fun w => decide (numericShortKey w = b8571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8571 : (mixedCheck b8571 || distinguishes numericPairs b8571) = true := by
  rw [show mixedCheck b8571 = true from (numericMixedCheck_eq b8571).symm.trans (by decide +kernel : numericMixedCheck b8571 = true), Bool.true_or]

private theorem pass8571 : (mixedCheck b8571 || distinguishes numericPairs b8571 || distinguishes (singletonReturnSignature [32]) b8571) = true := by
  rw [baseline8571, Bool.true_or]

def b8572 : Bucket := ([5539, 400, 1601], [[11, 9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8572 : b8572.2.all (fun w => decide (numericShortKey w = b8572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8572 : (mixedCheck b8572 || distinguishes numericPairs b8572) = true := by
  rw [show mixedCheck b8572 = true from (numericMixedCheck_eq b8572).symm.trans (by decide +kernel : numericMixedCheck b8572 = true), Bool.true_or]

private theorem pass8572 : (mixedCheck b8572 || distinguishes numericPairs b8572 || distinguishes (singletonReturnSignature [32]) b8572) = true := by
  rw [baseline8572, Bool.true_or]

def b8573 : Bucket := ([5541, 385, 1481], [[10, 10, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8573 : b8573.2.all (fun w => decide (numericShortKey w = b8573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8573 : (mixedCheck b8573 || distinguishes numericPairs b8573) = true := by
  rw [show mixedCheck b8573 = true from (numericMixedCheck_eq b8573).symm.trans (by decide +kernel : numericMixedCheck b8573 = true), Bool.true_or]

private theorem pass8573 : (mixedCheck b8573 || distinguishes numericPairs b8573 || distinguishes (singletonReturnSignature [32]) b8573) = true := by
  rw [baseline8573, Bool.true_or]

def b8574 : Bucket := ([5541, 396, 1557], [[9, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8574 : b8574.2.all (fun w => decide (numericShortKey w = b8574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8574 : (mixedCheck b8574 || distinguishes numericPairs b8574) = true := by
  rw [show mixedCheck b8574 = true from (numericMixedCheck_eq b8574).symm.trans (by decide +kernel : numericMixedCheck b8574 = true), Bool.true_or]

private theorem pass8574 : (mixedCheck b8574 || distinguishes numericPairs b8574 || distinguishes (singletonReturnSignature [32]) b8574) = true := by
  rw [baseline8574, Bool.true_or]

def b8575 : Bucket := ([5542, 368, 1382], [[8, 7, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs8575 : b8575.2.all (fun w => decide (numericShortKey w = b8575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8575 : (mixedCheck b8575 || distinguishes numericPairs b8575) = true := by
  rw [show mixedCheck b8575 = true from (numericMixedCheck_eq b8575).symm.trans (by decide +kernel : numericMixedCheck b8575 = true), Bool.true_or]

private theorem pass8575 : (mixedCheck b8575 || distinguishes numericPairs b8575 || distinguishes (singletonReturnSignature [32]) b8575) = true := by
  rw [baseline8575, Bool.true_or]

def chunk66 : List Bucket := [b8448, b8449, b8450, b8451, b8452, b8453, b8454, b8455, b8456, b8457, b8458, b8459, b8460, b8461, b8462, b8463, b8464, b8465, b8466, b8467, b8468, b8469, b8470, b8471, b8472, b8473, b8474, b8475, b8476, b8477, b8478, b8479, b8480, b8481, b8482, b8483, b8484, b8485, b8486, b8487, b8488, b8489, b8490, b8491, b8492, b8493, b8494, b8495, b8496, b8497, b8498, b8499, b8500, b8501, b8502, b8503, b8504, b8505, b8506, b8507, b8508, b8509, b8510, b8511, b8512, b8513, b8514, b8515, b8516, b8517, b8518, b8519, b8520, b8521, b8522, b8523, b8524, b8525, b8526, b8527, b8528, b8529, b8530, b8531, b8532, b8533, b8534, b8535, b8536, b8537, b8538, b8539, b8540, b8541, b8542, b8543, b8544, b8545, b8546, b8547, b8548, b8549, b8550, b8551, b8552, b8553, b8554, b8555, b8556, b8557, b8558, b8559, b8560, b8561, b8562, b8563, b8564, b8565, b8566, b8567, b8568, b8569, b8570, b8571, b8572, b8573, b8574, b8575]

theorem chunk66_checks : chunk66.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk66, List.all_cons, List.all_nil, Bool.true_and, pass8448, pass8449, pass8450, pass8451, pass8452, pass8453, pass8454, pass8455, pass8456, pass8457, pass8458, pass8459, pass8460, pass8461, pass8462, pass8463, pass8464, pass8465, pass8466, pass8467, pass8468, pass8469, pass8470, pass8471, pass8472, pass8473, pass8474, pass8475, pass8476, pass8477, pass8478, pass8479, pass8480, pass8481, pass8482, pass8483, pass8484, pass8485, pass8486, pass8487, pass8488, pass8489, pass8490, pass8491, pass8492, pass8493, pass8494, pass8495, pass8496, pass8497, pass8498, pass8499, pass8500, pass8501, pass8502, pass8503, pass8504, pass8505, pass8506, pass8507, pass8508, pass8509, pass8510, pass8511, pass8512, pass8513, pass8514, pass8515, pass8516, pass8517, pass8518, pass8519, pass8520, pass8521, pass8522, pass8523, pass8524, pass8525, pass8526, pass8527, pass8528, pass8529, pass8530, pass8531, pass8532, pass8533, pass8534, pass8535, pass8536, pass8537, pass8538, pass8539, pass8540, pass8541, pass8542, pass8543, pass8544, pass8545, pass8546, pass8547, pass8548, pass8549, pass8550, pass8551, pass8552, pass8553, pass8554, pass8555, pass8556, pass8557, pass8558, pass8559, pass8560, pass8561, pass8562, pass8563, pass8564, pass8565, pass8566, pass8567, pass8568, pass8569, pass8570, pass8571, pass8572, pass8573, pass8574, pass8575]

theorem chunk66_keys : chunk66.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk66, List.all_cons, List.all_nil, Bool.true_and, hs8448, hs8449, hs8450, hs8451, hs8452, hs8453, hs8454, hs8455, hs8456, hs8457, hs8458, hs8459, hs8460, hs8461, hs8462, hs8463, hs8464, hs8465, hs8466, hs8467, hs8468, hs8469, hs8470, hs8471, hs8472, hs8473, hs8474, hs8475, hs8476, hs8477, hs8478, hs8479, hs8480, hs8481, hs8482, hs8483, hs8484, hs8485, hs8486, hs8487, hs8488, hs8489, hs8490, hs8491, hs8492, hs8493, hs8494, hs8495, hs8496, hs8497, hs8498, hs8499, hs8500, hs8501, hs8502, hs8503, hs8504, hs8505, hs8506, hs8507, hs8508, hs8509, hs8510, hs8511, hs8512, hs8513, hs8514, hs8515, hs8516, hs8517, hs8518, hs8519, hs8520, hs8521, hs8522, hs8523, hs8524, hs8525, hs8526, hs8527, hs8528, hs8529, hs8530, hs8531, hs8532, hs8533, hs8534, hs8535, hs8536, hs8537, hs8538, hs8539, hs8540, hs8541, hs8542, hs8543, hs8544, hs8545, hs8546, hs8547, hs8548, hs8549, hs8550, hs8551, hs8552, hs8553, hs8554, hs8555, hs8556, hs8557, hs8558, hs8559, hs8560, hs8561, hs8562, hs8563, hs8564, hs8565, hs8566, hs8567, hs8568, hs8569, hs8570, hs8571, hs8572, hs8573, hs8574, hs8575]

end AllDiagrams.NumericCompact37
