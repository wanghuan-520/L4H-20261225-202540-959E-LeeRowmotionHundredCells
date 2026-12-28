import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9472 : Bucket := ([6065, 402, 1641], [[10, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9472 : b9472.2.all (fun w => decide (numericShortKey w = b9472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9472 : (mixedCheck b9472 || distinguishes numericPairs b9472) = true := by
  rw [show mixedCheck b9472 = true from (numericMixedCheck_eq b9472).symm.trans (by decide +kernel : numericMixedCheck b9472 = true), Bool.true_or]

private theorem pass9472 : (mixedCheck b9472 || distinguishes numericPairs b9472 || distinguishes (singletonReturnSignature [32]) b9472) = true := by
  rw [baseline9472, Bool.true_or]

def b9473 : Bucket := ([6065, 406, 1657], [[11, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9473 : b9473.2.all (fun w => decide (numericShortKey w = b9473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9473 : (mixedCheck b9473 || distinguishes numericPairs b9473) = true := by
  rw [show mixedCheck b9473 = true from (numericMixedCheck_eq b9473).symm.trans (by decide +kernel : numericMixedCheck b9473 = true), Bool.true_or]

private theorem pass9473 : (mixedCheck b9473 || distinguishes numericPairs b9473 || distinguishes (singletonReturnSignature [32]) b9473) = true := by
  rw [baseline9473, Bool.true_or]

def b9474 : Bucket := ([6066, 396, 1604], [[11, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9474 : b9474.2.all (fun w => decide (numericShortKey w = b9474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9474 : (mixedCheck b9474 || distinguishes numericPairs b9474) = true := by
  rw [show mixedCheck b9474 = true from (numericMixedCheck_eq b9474).symm.trans (by decide +kernel : numericMixedCheck b9474 = true), Bool.true_or]

private theorem pass9474 : (mixedCheck b9474 || distinguishes numericPairs b9474 || distinguishes (singletonReturnSignature [32]) b9474) = true := by
  rw [baseline9474, Bool.true_or]

def b9475 : Bucket := ([6067, 375, 1453], [[8, 7, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9475 : b9475.2.all (fun w => decide (numericShortKey w = b9475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9475 : (mixedCheck b9475 || distinguishes numericPairs b9475) = true := by
  rw [show mixedCheck b9475 = true from (numericMixedCheck_eq b9475).symm.trans (by decide +kernel : numericMixedCheck b9475 = true), Bool.true_or]

private theorem pass9475 : (mixedCheck b9475 || distinguishes numericPairs b9475 || distinguishes (singletonReturnSignature [32]) b9475) = true := by
  rw [baseline9475, Bool.true_or]

def b9476 : Bucket := ([6068, 374, 1450], [[9, 7, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs9476 : b9476.2.all (fun w => decide (numericShortKey w = b9476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9476 : (mixedCheck b9476 || distinguishes numericPairs b9476) = true := by
  rw [show mixedCheck b9476 = true from (numericMixedCheck_eq b9476).symm.trans (by decide +kernel : numericMixedCheck b9476 = true), Bool.true_or]

private theorem pass9476 : (mixedCheck b9476 || distinguishes numericPairs b9476 || distinguishes (singletonReturnSignature [32]) b9476) = true := by
  rw [baseline9476, Bool.true_or]

def b9477 : Bucket := ([6068, 402, 1658], [[11, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9477 : b9477.2.all (fun w => decide (numericShortKey w = b9477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9477 : (mixedCheck b9477 || distinguishes numericPairs b9477) = true := by
  rw [show mixedCheck b9477 = true from (numericMixedCheck_eq b9477).symm.trans (by decide +kernel : numericMixedCheck b9477 = true), Bool.true_or]

private theorem pass9477 : (mixedCheck b9477 || distinguishes numericPairs b9477 || distinguishes (singletonReturnSignature [32]) b9477) = true := by
  rw [baseline9477, Bool.true_or]

def b9478 : Bucket := ([6069, 384, 1511], [[8, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9478 : b9478.2.all (fun w => decide (numericShortKey w = b9478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9478 : (mixedCheck b9478 || distinguishes numericPairs b9478) = true := by
  rw [show mixedCheck b9478 = true from (numericMixedCheck_eq b9478).symm.trans (by decide +kernel : numericMixedCheck b9478 = true), Bool.true_or]

private theorem pass9478 : (mixedCheck b9478 || distinguishes numericPairs b9478 || distinguishes (singletonReturnSignature [32]) b9478) = true := by
  rw [baseline9478, Bool.true_or]

def b9479 : Bucket := ([6070, 380, 1465], [[7, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9479 : b9479.2.all (fun w => decide (numericShortKey w = b9479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9479 : (mixedCheck b9479 || distinguishes numericPairs b9479) = true := by
  rw [show mixedCheck b9479 = true from (numericMixedCheck_eq b9479).symm.trans (by decide +kernel : numericMixedCheck b9479 = true), Bool.true_or]

private theorem pass9479 : (mixedCheck b9479 || distinguishes numericPairs b9479 || distinguishes (singletonReturnSignature [32]) b9479) = true := by
  rw [baseline9479, Bool.true_or]

def b9480 : Bucket := ([6070, 382, 1502], [[9, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9480 : b9480.2.all (fun w => decide (numericShortKey w = b9480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9480 : (mixedCheck b9480 || distinguishes numericPairs b9480) = true := by
  rw [show mixedCheck b9480 = true from (numericMixedCheck_eq b9480).symm.trans (by decide +kernel : numericMixedCheck b9480 = true), Bool.true_or]

private theorem pass9480 : (mixedCheck b9480 || distinguishes numericPairs b9480 || distinguishes (singletonReturnSignature [32]) b9480) = true := by
  rw [baseline9480, Bool.true_or]

def b9481 : Bucket := ([6070, 395, 1600], [[10, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9481 : b9481.2.all (fun w => decide (numericShortKey w = b9481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9481 : (mixedCheck b9481 || distinguishes numericPairs b9481) = true := by
  rw [show mixedCheck b9481 = true from (numericMixedCheck_eq b9481).symm.trans (by decide +kernel : numericMixedCheck b9481 = true), Bool.true_or]

private theorem pass9481 : (mixedCheck b9481 || distinguishes numericPairs b9481 || distinguishes (singletonReturnSignature [32]) b9481) = true := by
  rw [baseline9481, Bool.true_or]

def b9482 : Bucket := ([6070, 408, 1686], [[11, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9482 : b9482.2.all (fun w => decide (numericShortKey w = b9482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9482 : (mixedCheck b9482 || distinguishes numericPairs b9482) = true := by
  rw [show mixedCheck b9482 = true from (numericMixedCheck_eq b9482).symm.trans (by decide +kernel : numericMixedCheck b9482 = true), Bool.true_or]

private theorem pass9482 : (mixedCheck b9482 || distinguishes numericPairs b9482 || distinguishes (singletonReturnSignature [32]) b9482) = true := by
  rw [baseline9482, Bool.true_or]

def b9483 : Bucket := ([6072, 374, 1457], [[10, 6, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs9483 : b9483.2.all (fun w => decide (numericShortKey w = b9483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9483 : (mixedCheck b9483 || distinguishes numericPairs b9483) = true := by
  rw [show mixedCheck b9483 = true from (numericMixedCheck_eq b9483).symm.trans (by decide +kernel : numericMixedCheck b9483 = true), Bool.true_or]

private theorem pass9483 : (mixedCheck b9483 || distinguishes numericPairs b9483 || distinguishes (singletonReturnSignature [32]) b9483) = true := by
  rw [baseline9483, Bool.true_or]

def b9484 : Bucket := ([6072, 400, 1630], [[11, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9484 : b9484.2.all (fun w => decide (numericShortKey w = b9484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9484 : (mixedCheck b9484 || distinguishes numericPairs b9484) = true := by
  rw [show mixedCheck b9484 = true from (numericMixedCheck_eq b9484).symm.trans (by decide +kernel : numericMixedCheck b9484 = true), Bool.true_or]

private theorem pass9484 : (mixedCheck b9484 || distinguishes numericPairs b9484 || distinguishes (singletonReturnSignature [32]) b9484) = true := by
  rw [baseline9484, Bool.true_or]

def b9485 : Bucket := ([6073, 400, 1637], [[11, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9485 : b9485.2.all (fun w => decide (numericShortKey w = b9485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9485 : (mixedCheck b9485 || distinguishes numericPairs b9485) = true := by
  rw [show mixedCheck b9485 = true from (numericMixedCheck_eq b9485).symm.trans (by decide +kernel : numericMixedCheck b9485 = true), Bool.true_or]

private theorem pass9485 : (mixedCheck b9485 || distinguishes numericPairs b9485 || distinguishes (singletonReturnSignature [32]) b9485) = true := by
  rw [baseline9485, Bool.true_or]

def b9486 : Bucket := ([6075, 374, 1437], [[8, 8, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs9486 : b9486.2.all (fun w => decide (numericShortKey w = b9486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9486 : (mixedCheck b9486 || distinguishes numericPairs b9486) = true := by
  rw [show mixedCheck b9486 = true from (numericMixedCheck_eq b9486).symm.trans (by decide +kernel : numericMixedCheck b9486 = true), Bool.true_or]

private theorem pass9486 : (mixedCheck b9486 || distinguishes numericPairs b9486 || distinguishes (singletonReturnSignature [32]) b9486) = true := by
  rw [baseline9486, Bool.true_or]

def b9487 : Bucket := ([6076, 384, 1500], [[10, 6, 4, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9487 : b9487.2.all (fun w => decide (numericShortKey w = b9487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9487 : (mixedCheck b9487 || distinguishes numericPairs b9487) = true := by
  rw [show mixedCheck b9487 = true from (numericMixedCheck_eq b9487).symm.trans (by decide +kernel : numericMixedCheck b9487 = true), Bool.true_or]

private theorem pass9487 : (mixedCheck b9487 || distinguishes numericPairs b9487 || distinguishes (singletonReturnSignature [32]) b9487) = true := by
  rw [baseline9487, Bool.true_or]

def b9488 : Bucket := ([6078, 376, 1423], [[8, 7, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs9488 : b9488.2.all (fun w => decide (numericShortKey w = b9488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9488 : (mixedCheck b9488 || distinguishes numericPairs b9488) = true := by
  rw [show mixedCheck b9488 = true from (numericMixedCheck_eq b9488).symm.trans (by decide +kernel : numericMixedCheck b9488 = true), Bool.true_or]

private theorem pass9488 : (mixedCheck b9488 || distinguishes numericPairs b9488 || distinguishes (singletonReturnSignature [32]) b9488) = true := by
  rw [baseline9488, Bool.true_or]

def b9489 : Bucket := ([6078, 395, 1575], [[9, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9489 : b9489.2.all (fun w => decide (numericShortKey w = b9489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9489 : (mixedCheck b9489 || distinguishes numericPairs b9489) = true := by
  rw [show mixedCheck b9489 = true from (numericMixedCheck_eq b9489).symm.trans (by decide +kernel : numericMixedCheck b9489 = true), Bool.true_or]

private theorem pass9489 : (mixedCheck b9489 || distinguishes numericPairs b9489 || distinguishes (singletonReturnSignature [32]) b9489) = true := by
  rw [baseline9489, Bool.true_or]

def b9490 : Bucket := ([6078, 396, 1563], [[9, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9490 : b9490.2.all (fun w => decide (numericShortKey w = b9490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9490 : (mixedCheck b9490 || distinguishes numericPairs b9490) = true := by
  rw [show mixedCheck b9490 = true from (numericMixedCheck_eq b9490).symm.trans (by decide +kernel : numericMixedCheck b9490 = true), Bool.true_or]

private theorem pass9490 : (mixedCheck b9490 || distinguishes numericPairs b9490 || distinguishes (singletonReturnSignature [32]) b9490) = true := by
  rw [baseline9490, Bool.true_or]

def b9491 : Bucket := ([6079, 394, 1565], [[9, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9491 : b9491.2.all (fun w => decide (numericShortKey w = b9491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9491 : (mixedCheck b9491 || distinguishes numericPairs b9491) = true := by
  rw [show mixedCheck b9491 = true from (numericMixedCheck_eq b9491).symm.trans (by decide +kernel : numericMixedCheck b9491 = true), Bool.true_or]

private theorem pass9491 : (mixedCheck b9491 || distinguishes numericPairs b9491 || distinguishes (singletonReturnSignature [32]) b9491) = true := by
  rw [baseline9491, Bool.true_or]

def b9492 : Bucket := ([6080, 376, 1470], [[9, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs9492 : b9492.2.all (fun w => decide (numericShortKey w = b9492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9492 : (mixedCheck b9492 || distinguishes numericPairs b9492) = true := by
  rw [show mixedCheck b9492 = true from (numericMixedCheck_eq b9492).symm.trans (by decide +kernel : numericMixedCheck b9492 = true), Bool.true_or]

private theorem pass9492 : (mixedCheck b9492 || distinguishes numericPairs b9492 || distinguishes (singletonReturnSignature [32]) b9492) = true := by
  rw [baseline9492, Bool.true_or]

def b9493 : Bucket := ([6080, 385, 1505], [[8, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9493 : b9493.2.all (fun w => decide (numericShortKey w = b9493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9493 : (mixedCheck b9493 || distinguishes numericPairs b9493) = true := by
  rw [show mixedCheck b9493 = true from (numericMixedCheck_eq b9493).symm.trans (by decide +kernel : numericMixedCheck b9493 = true), Bool.true_or]

private theorem pass9493 : (mixedCheck b9493 || distinguishes numericPairs b9493 || distinguishes (singletonReturnSignature [32]) b9493) = true := by
  rw [baseline9493, Bool.true_or]

def b9494 : Bucket := ([6083, 370, 1425], [[9, 7, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs9494 : b9494.2.all (fun w => decide (numericShortKey w = b9494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9494 : (mixedCheck b9494 || distinguishes numericPairs b9494) = true := by
  rw [show mixedCheck b9494 = true from (numericMixedCheck_eq b9494).symm.trans (by decide +kernel : numericMixedCheck b9494 = true), Bool.true_or]

private theorem pass9494 : (mixedCheck b9494 || distinguishes numericPairs b9494 || distinguishes (singletonReturnSignature [32]) b9494) = true := by
  rw [baseline9494, Bool.true_or]

def b9495 : Bucket := ([6083, 407, 1683], [[12, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9495 : b9495.2.all (fun w => decide (numericShortKey w = b9495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9495 : (mixedCheck b9495 || distinguishes numericPairs b9495) = true := by
  rw [show mixedCheck b9495 = true from (numericMixedCheck_eq b9495).symm.trans (by decide +kernel : numericMixedCheck b9495 = true), Bool.true_or]

private theorem pass9495 : (mixedCheck b9495 || distinguishes numericPairs b9495 || distinguishes (singletonReturnSignature [32]) b9495) = true := by
  rw [baseline9495, Bool.true_or]

def b9496 : Bucket := ([6084, 373, 1425], [[9, 6, 5, 5, 3, 3, 2, 2, 2], [9, 9, 6, 4, 4, 2, 1, 1, 1]])

private theorem hs9496 : b9496.2.all (fun w => decide (numericShortKey w = b9496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9496 : (mixedCheck b9496 || distinguishes numericPairs b9496) = true := by
  rw [show mixedCheck b9496 = true from (numericMixedCheck_eq b9496).symm.trans (by decide +kernel : numericMixedCheck b9496 = true), Bool.true_or]

private theorem pass9496 : (mixedCheck b9496 || distinguishes numericPairs b9496 || distinguishes (singletonReturnSignature [32]) b9496) = true := by
  rw [baseline9496, Bool.true_or]

def b9497 : Bucket := ([6084, 373, 1442], [[8, 5, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9497 : b9497.2.all (fun w => decide (numericShortKey w = b9497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9497 : (mixedCheck b9497 || distinguishes numericPairs b9497) = true := by
  rw [show mixedCheck b9497 = true from (numericMixedCheck_eq b9497).symm.trans (by decide +kernel : numericMixedCheck b9497 = true), Bool.true_or]

private theorem pass9497 : (mixedCheck b9497 || distinguishes numericPairs b9497 || distinguishes (singletonReturnSignature [32]) b9497) = true := by
  rw [baseline9497, Bool.true_or]

def b9498 : Bucket := ([6086, 408, 1689], [[12, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9498 : b9498.2.all (fun w => decide (numericShortKey w = b9498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9498 : (mixedCheck b9498 || distinguishes numericPairs b9498) = true := by
  rw [show mixedCheck b9498 = true from (numericMixedCheck_eq b9498).symm.trans (by decide +kernel : numericMixedCheck b9498 = true), Bool.true_or]

private theorem pass9498 : (mixedCheck b9498 || distinguishes numericPairs b9498 || distinguishes (singletonReturnSignature [32]) b9498) = true := by
  rw [baseline9498, Bool.true_or]

def b9499 : Bucket := ([6087, 382, 1485], [[9, 7, 5, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs9499 : b9499.2.all (fun w => decide (numericShortKey w = b9499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9499 : (mixedCheck b9499 || distinguishes numericPairs b9499) = true := by
  rw [show mixedCheck b9499 = true from (numericMixedCheck_eq b9499).symm.trans (by decide +kernel : numericMixedCheck b9499 = true), Bool.true_or]

private theorem pass9499 : (mixedCheck b9499 || distinguishes numericPairs b9499 || distinguishes (singletonReturnSignature [32]) b9499) = true := by
  rw [baseline9499, Bool.true_or]

def b9500 : Bucket := ([6087, 387, 1526], [[8, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9500 : b9500.2.all (fun w => decide (numericShortKey w = b9500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9500 : (mixedCheck b9500 || distinguishes numericPairs b9500) = true := by
  rw [show mixedCheck b9500 = true from (numericMixedCheck_eq b9500).symm.trans (by decide +kernel : numericMixedCheck b9500 = true), Bool.true_or]

private theorem pass9500 : (mixedCheck b9500 || distinguishes numericPairs b9500 || distinguishes (singletonReturnSignature [32]) b9500) = true := by
  rw [baseline9500, Bool.true_or]

def b9501 : Bucket := ([6087, 388, 1544], [[8, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9501 : b9501.2.all (fun w => decide (numericShortKey w = b9501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9501 : (mixedCheck b9501 || distinguishes numericPairs b9501) = true := by
  rw [show mixedCheck b9501 = true from (numericMixedCheck_eq b9501).symm.trans (by decide +kernel : numericMixedCheck b9501 = true), Bool.true_or]

private theorem pass9501 : (mixedCheck b9501 || distinguishes numericPairs b9501 || distinguishes (singletonReturnSignature [32]) b9501) = true := by
  rw [baseline9501, Bool.true_or]

def b9502 : Bucket := ([6088, 369, 1398], [[7, 6, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9502 : b9502.2.all (fun w => decide (numericShortKey w = b9502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9502 : (mixedCheck b9502 || distinguishes numericPairs b9502) = true := by
  rw [show mixedCheck b9502 = true from (numericMixedCheck_eq b9502).symm.trans (by decide +kernel : numericMixedCheck b9502 = true), Bool.true_or]

private theorem pass9502 : (mixedCheck b9502 || distinguishes numericPairs b9502 || distinguishes (singletonReturnSignature [32]) b9502) = true := by
  rw [baseline9502, Bool.true_or]

def b9503 : Bucket := ([6089, 368, 1393], [[8, 7, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs9503 : b9503.2.all (fun w => decide (numericShortKey w = b9503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9503 : (mixedCheck b9503 || distinguishes numericPairs b9503) = true := by
  rw [show mixedCheck b9503 = true from (numericMixedCheck_eq b9503).symm.trans (by decide +kernel : numericMixedCheck b9503 = true), Bool.true_or]

private theorem pass9503 : (mixedCheck b9503 || distinguishes numericPairs b9503 || distinguishes (singletonReturnSignature [32]) b9503) = true := by
  rw [baseline9503, Bool.true_or]

def b9504 : Bucket := ([6089, 381, 1483], [[8, 8, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9504 : b9504.2.all (fun w => decide (numericShortKey w = b9504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9504 : (mixedCheck b9504 || distinguishes numericPairs b9504) = true := by
  rw [show mixedCheck b9504 = true from (numericMixedCheck_eq b9504).symm.trans (by decide +kernel : numericMixedCheck b9504 = true), Bool.true_or]

private theorem pass9504 : (mixedCheck b9504 || distinguishes numericPairs b9504 || distinguishes (singletonReturnSignature [32]) b9504) = true := by
  rw [baseline9504, Bool.true_or]

def b9505 : Bucket := ([6090, 372, 1419], [[9, 6, 5, 4, 3, 3, 3, 2, 2], [9, 9, 7, 4, 3, 2, 1, 1, 1]])

private theorem hs9505 : b9505.2.all (fun w => decide (numericShortKey w = b9505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9505 : (mixedCheck b9505 || distinguishes numericPairs b9505) = true := by
  rw [show mixedCheck b9505 = true from (numericMixedCheck_eq b9505).symm.trans (by decide +kernel : numericMixedCheck b9505 = true), Bool.true_or]

private theorem pass9505 : (mixedCheck b9505 || distinguishes numericPairs b9505 || distinguishes (singletonReturnSignature [32]) b9505) = true := by
  rw [baseline9505, Bool.true_or]

def b9506 : Bucket := ([6090, 406, 1676], [[11, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9506 : b9506.2.all (fun w => decide (numericShortKey w = b9506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9506 : (mixedCheck b9506 || distinguishes numericPairs b9506) = true := by
  rw [show mixedCheck b9506 = true from (numericMixedCheck_eq b9506).symm.trans (by decide +kernel : numericMixedCheck b9506 = true), Bool.true_or]

private theorem pass9506 : (mixedCheck b9506 || distinguishes numericPairs b9506 || distinguishes (singletonReturnSignature [32]) b9506) = true := by
  rw [baseline9506, Bool.true_or]

def b9507 : Bucket := ([6091, 375, 1463], [[8, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9507 : b9507.2.all (fun w => decide (numericShortKey w = b9507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9507 : (mixedCheck b9507 || distinguishes numericPairs b9507) = true := by
  rw [show mixedCheck b9507 = true from (numericMixedCheck_eq b9507).symm.trans (by decide +kernel : numericMixedCheck b9507 = true), Bool.true_or]

private theorem pass9507 : (mixedCheck b9507 || distinguishes numericPairs b9507 || distinguishes (singletonReturnSignature [32]) b9507) = true := by
  rw [baseline9507, Bool.true_or]

def b9508 : Bucket := ([6091, 384, 1519], [[10, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9508 : b9508.2.all (fun w => decide (numericShortKey w = b9508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9508 : (mixedCheck b9508 || distinguishes numericPairs b9508) = true := by
  rw [show mixedCheck b9508 = true from (numericMixedCheck_eq b9508).symm.trans (by decide +kernel : numericMixedCheck b9508 = true), Bool.true_or]

private theorem pass9508 : (mixedCheck b9508 || distinguishes numericPairs b9508 || distinguishes (singletonReturnSignature [32]) b9508) = true := by
  rw [baseline9508, Bool.true_or]

def b9509 : Bucket := ([6091, 393, 1588], [[10, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9509 : b9509.2.all (fun w => decide (numericShortKey w = b9509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9509 : (mixedCheck b9509 || distinguishes numericPairs b9509) = true := by
  rw [show mixedCheck b9509 = true from (numericMixedCheck_eq b9509).symm.trans (by decide +kernel : numericMixedCheck b9509 = true), Bool.true_or]

private theorem pass9509 : (mixedCheck b9509 || distinguishes numericPairs b9509 || distinguishes (singletonReturnSignature [32]) b9509) = true := by
  rw [baseline9509, Bool.true_or]

def b9510 : Bucket := ([6091, 406, 1667], [[11, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9510 : b9510.2.all (fun w => decide (numericShortKey w = b9510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9510 : (mixedCheck b9510 || distinguishes numericPairs b9510) = true := by
  rw [show mixedCheck b9510 = true from (numericMixedCheck_eq b9510).symm.trans (by decide +kernel : numericMixedCheck b9510 = true), Bool.true_or]

private theorem pass9510 : (mixedCheck b9510 || distinguishes numericPairs b9510 || distinguishes (singletonReturnSignature [32]) b9510) = true := by
  rw [baseline9510, Bool.true_or]

def b9511 : Bucket := ([6092, 392, 1557], [[11, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9511 : b9511.2.all (fun w => decide (numericShortKey w = b9511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9511 : (mixedCheck b9511 || distinguishes numericPairs b9511) = true := by
  rw [show mixedCheck b9511 = true from (numericMixedCheck_eq b9511).symm.trans (by decide +kernel : numericMixedCheck b9511 = true), Bool.true_or]

private theorem pass9511 : (mixedCheck b9511 || distinguishes numericPairs b9511 || distinguishes (singletonReturnSignature [32]) b9511) = true := by
  rw [baseline9511, Bool.true_or]

def b9512 : Bucket := ([6093, 400, 1645], [[11, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9512 : b9512.2.all (fun w => decide (numericShortKey w = b9512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9512 : (mixedCheck b9512 || distinguishes numericPairs b9512) = true := by
  rw [show mixedCheck b9512 = true from (numericMixedCheck_eq b9512).symm.trans (by decide +kernel : numericMixedCheck b9512 = true), Bool.true_or]

private theorem pass9512 : (mixedCheck b9512 || distinguishes numericPairs b9512 || distinguishes (singletonReturnSignature [32]) b9512) = true := by
  rw [baseline9512, Bool.true_or]

def b9513 : Bucket := ([6094, 378, 1490], [[9, 5, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs9513 : b9513.2.all (fun w => decide (numericShortKey w = b9513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9513 : (mixedCheck b9513 || distinguishes numericPairs b9513) = true := by
  rw [show mixedCheck b9513 = true from (numericMixedCheck_eq b9513).symm.trans (by decide +kernel : numericMixedCheck b9513 = true), Bool.true_or]

private theorem pass9513 : (mixedCheck b9513 || distinguishes numericPairs b9513 || distinguishes (singletonReturnSignature [32]) b9513) = true := by
  rw [baseline9513, Bool.true_or]

def b9514 : Bucket := ([6094, 384, 1502], [[8, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9514 : b9514.2.all (fun w => decide (numericShortKey w = b9514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9514 : (mixedCheck b9514 || distinguishes numericPairs b9514) = true := by
  rw [show mixedCheck b9514 = true from (numericMixedCheck_eq b9514).symm.trans (by decide +kernel : numericMixedCheck b9514 = true), Bool.true_or]

private theorem pass9514 : (mixedCheck b9514 || distinguishes numericPairs b9514 || distinguishes (singletonReturnSignature [32]) b9514) = true := by
  rw [baseline9514, Bool.true_or]

def b9515 : Bucket := ([6095, 388, 1526], [[8, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9515 : b9515.2.all (fun w => decide (numericShortKey w = b9515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9515 : (mixedCheck b9515 || distinguishes numericPairs b9515) = true := by
  rw [show mixedCheck b9515 = true from (numericMixedCheck_eq b9515).symm.trans (by decide +kernel : numericMixedCheck b9515 = true), Bool.true_or]

private theorem pass9515 : (mixedCheck b9515 || distinguishes numericPairs b9515 || distinguishes (singletonReturnSignature [32]) b9515) = true := by
  rw [baseline9515, Bool.true_or]

def b9516 : Bucket := ([6095, 397, 1587], [[9, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9516 : b9516.2.all (fun w => decide (numericShortKey w = b9516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9516 : (mixedCheck b9516 || distinguishes numericPairs b9516) = true := by
  rw [show mixedCheck b9516 = true from (numericMixedCheck_eq b9516).symm.trans (by decide +kernel : numericMixedCheck b9516 = true), Bool.true_or]

private theorem pass9516 : (mixedCheck b9516 || distinguishes numericPairs b9516 || distinguishes (singletonReturnSignature [32]) b9516) = true := by
  rw [baseline9516, Bool.true_or]

def b9517 : Bucket := ([6097, 388, 1547], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [8, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9517 : b9517.2.all (fun w => decide (numericShortKey w = b9517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9517 : (mixedCheck b9517 || distinguishes numericPairs b9517) = true := by
  have pass : numericMixedCheck b9517 = true :=
    numericMixedCheck_of_doubleton (a := [8, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]) (b := [8, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_list_corner_return [8, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1] [8, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] 65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b9517, pass, Bool.true_or]

private theorem pass9517 : (mixedCheck b9517 || distinguishes numericPairs b9517 || distinguishes (singletonReturnSignature [32]) b9517) = true := by
  rw [baseline9517, Bool.true_or]

def b9518 : Bucket := ([6098, 393, 1572], [[10, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9518 : b9518.2.all (fun w => decide (numericShortKey w = b9518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9518 : (mixedCheck b9518 || distinguishes numericPairs b9518) = true := by
  rw [show mixedCheck b9518 = true from (numericMixedCheck_eq b9518).symm.trans (by decide +kernel : numericMixedCheck b9518 = true), Bool.true_or]

private theorem pass9518 : (mixedCheck b9518 || distinguishes numericPairs b9518 || distinguishes (singletonReturnSignature [32]) b9518) = true := by
  rw [baseline9518, Bool.true_or]

def b9519 : Bucket := ([6098, 396, 1585], [[9, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9519 : b9519.2.all (fun w => decide (numericShortKey w = b9519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9519 : (mixedCheck b9519 || distinguishes numericPairs b9519) = true := by
  rw [show mixedCheck b9519 = true from (numericMixedCheck_eq b9519).symm.trans (by decide +kernel : numericMixedCheck b9519 = true), Bool.true_or]

private theorem pass9519 : (mixedCheck b9519 || distinguishes numericPairs b9519 || distinguishes (singletonReturnSignature [32]) b9519) = true := by
  rw [baseline9519, Bool.true_or]

def b9520 : Bucket := ([6099, 386, 1516], [[8, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9520 : b9520.2.all (fun w => decide (numericShortKey w = b9520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9520 : (mixedCheck b9520 || distinguishes numericPairs b9520) = true := by
  rw [show mixedCheck b9520 = true from (numericMixedCheck_eq b9520).symm.trans (by decide +kernel : numericMixedCheck b9520 = true), Bool.true_or]

private theorem pass9520 : (mixedCheck b9520 || distinguishes numericPairs b9520 || distinguishes (singletonReturnSignature [32]) b9520) = true := by
  rw [baseline9520, Bool.true_or]

def b9521 : Bucket := ([6100, 382, 1497], [[9, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9521 : b9521.2.all (fun w => decide (numericShortKey w = b9521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9521 : (mixedCheck b9521 || distinguishes numericPairs b9521) = true := by
  rw [show mixedCheck b9521 = true from (numericMixedCheck_eq b9521).symm.trans (by decide +kernel : numericMixedCheck b9521 = true), Bool.true_or]

private theorem pass9521 : (mixedCheck b9521 || distinguishes numericPairs b9521 || distinguishes (singletonReturnSignature [32]) b9521) = true := by
  rw [baseline9521, Bool.true_or]

def b9522 : Bucket := ([6101, 377, 1455], [[8, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9522 : b9522.2.all (fun w => decide (numericShortKey w = b9522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9522 : (mixedCheck b9522 || distinguishes numericPairs b9522) = true := by
  rw [show mixedCheck b9522 = true from (numericMixedCheck_eq b9522).symm.trans (by decide +kernel : numericMixedCheck b9522 = true), Bool.true_or]

private theorem pass9522 : (mixedCheck b9522 || distinguishes numericPairs b9522 || distinguishes (singletonReturnSignature [32]) b9522) = true := by
  rw [baseline9522, Bool.true_or]

def b9523 : Bucket := ([6101, 378, 1463], [[9, 6, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs9523 : b9523.2.all (fun w => decide (numericShortKey w = b9523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9523 : (mixedCheck b9523 || distinguishes numericPairs b9523) = true := by
  rw [show mixedCheck b9523 = true from (numericMixedCheck_eq b9523).symm.trans (by decide +kernel : numericMixedCheck b9523 = true), Bool.true_or]

private theorem pass9523 : (mixedCheck b9523 || distinguishes numericPairs b9523 || distinguishes (singletonReturnSignature [32]) b9523) = true := by
  rw [baseline9523, Bool.true_or]

def b9524 : Bucket := ([6101, 378, 1469], [[9, 6, 6, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs9524 : b9524.2.all (fun w => decide (numericShortKey w = b9524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9524 : (mixedCheck b9524 || distinguishes numericPairs b9524) = true := by
  rw [show mixedCheck b9524 = true from (numericMixedCheck_eq b9524).symm.trans (by decide +kernel : numericMixedCheck b9524 = true), Bool.true_or]

private theorem pass9524 : (mixedCheck b9524 || distinguishes numericPairs b9524 || distinguishes (singletonReturnSignature [32]) b9524) = true := by
  rw [baseline9524, Bool.true_or]

def b9525 : Bucket := ([6101, 394, 1576], [[8, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9525 : b9525.2.all (fun w => decide (numericShortKey w = b9525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9525 : (mixedCheck b9525 || distinguishes numericPairs b9525) = true := by
  rw [show mixedCheck b9525 = true from (numericMixedCheck_eq b9525).symm.trans (by decide +kernel : numericMixedCheck b9525 = true), Bool.true_or]

private theorem pass9525 : (mixedCheck b9525 || distinguishes numericPairs b9525 || distinguishes (singletonReturnSignature [32]) b9525) = true := by
  rw [baseline9525, Bool.true_or]

def b9526 : Bucket := ([6101, 403, 1648], [[10, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9526 : b9526.2.all (fun w => decide (numericShortKey w = b9526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9526 : (mixedCheck b9526 || distinguishes numericPairs b9526) = true := by
  rw [show mixedCheck b9526 = true from (numericMixedCheck_eq b9526).symm.trans (by decide +kernel : numericMixedCheck b9526 = true), Bool.true_or]

private theorem pass9526 : (mixedCheck b9526 || distinguishes numericPairs b9526 || distinguishes (singletonReturnSignature [32]) b9526) = true := by
  rw [baseline9526, Bool.true_or]

def b9527 : Bucket := ([6102, 382, 1476], [[7, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9527 : b9527.2.all (fun w => decide (numericShortKey w = b9527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9527 : (mixedCheck b9527 || distinguishes numericPairs b9527) = true := by
  rw [show mixedCheck b9527 = true from (numericMixedCheck_eq b9527).symm.trans (by decide +kernel : numericMixedCheck b9527 = true), Bool.true_or]

private theorem pass9527 : (mixedCheck b9527 || distinguishes numericPairs b9527 || distinguishes (singletonReturnSignature [32]) b9527) = true := by
  rw [baseline9527, Bool.true_or]

def b9528 : Bucket := ([6103, 375, 1433], [[8, 8, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs9528 : b9528.2.all (fun w => decide (numericShortKey w = b9528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9528 : (mixedCheck b9528 || distinguishes numericPairs b9528) = true := by
  rw [show mixedCheck b9528 = true from (numericMixedCheck_eq b9528).symm.trans (by decide +kernel : numericMixedCheck b9528 = true), Bool.true_or]

private theorem pass9528 : (mixedCheck b9528 || distinguishes numericPairs b9528 || distinguishes (singletonReturnSignature [32]) b9528) = true := by
  rw [baseline9528, Bool.true_or]

def b9529 : Bucket := ([6103, 390, 1565], [[9, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9529 : b9529.2.all (fun w => decide (numericShortKey w = b9529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9529 : (mixedCheck b9529 || distinguishes numericPairs b9529) = true := by
  rw [show mixedCheck b9529 = true from (numericMixedCheck_eq b9529).symm.trans (by decide +kernel : numericMixedCheck b9529 = true), Bool.true_or]

private theorem pass9529 : (mixedCheck b9529 || distinguishes numericPairs b9529 || distinguishes (singletonReturnSignature [32]) b9529) = true := by
  rw [baseline9529, Bool.true_or]

def b9530 : Bucket := ([6103, 397, 1619], [[11, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9530 : b9530.2.all (fun w => decide (numericShortKey w = b9530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9530 : (mixedCheck b9530 || distinguishes numericPairs b9530) = true := by
  rw [show mixedCheck b9530 = true from (numericMixedCheck_eq b9530).symm.trans (by decide +kernel : numericMixedCheck b9530 = true), Bool.true_or]

private theorem pass9530 : (mixedCheck b9530 || distinguishes numericPairs b9530 || distinguishes (singletonReturnSignature [32]) b9530) = true := by
  rw [baseline9530, Bool.true_or]

def b9531 : Bucket := ([6104, 366, 1394], [[9, 7, 5, 5, 5, 2, 2, 1, 1]])

private theorem hs9531 : b9531.2.all (fun w => decide (numericShortKey w = b9531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9531 : (mixedCheck b9531 || distinguishes numericPairs b9531) = true := by
  rw [show mixedCheck b9531 = true from (numericMixedCheck_eq b9531).symm.trans (by decide +kernel : numericMixedCheck b9531 = true), Bool.true_or]

private theorem pass9531 : (mixedCheck b9531 || distinguishes numericPairs b9531 || distinguishes (singletonReturnSignature [32]) b9531) = true := by
  rw [baseline9531, Bool.true_or]

def b9532 : Bucket := ([6104, 378, 1459], [[7, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9532 : b9532.2.all (fun w => decide (numericShortKey w = b9532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9532 : (mixedCheck b9532 || distinguishes numericPairs b9532) = true := by
  rw [show mixedCheck b9532 = true from (numericMixedCheck_eq b9532).symm.trans (by decide +kernel : numericMixedCheck b9532 = true), Bool.true_or]

private theorem pass9532 : (mixedCheck b9532 || distinguishes numericPairs b9532 || distinguishes (singletonReturnSignature [32]) b9532) = true := by
  rw [baseline9532, Bool.true_or]

def b9533 : Bucket := ([6105, 381, 1467], [[8, 7, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9533 : b9533.2.all (fun w => decide (numericShortKey w = b9533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9533 : (mixedCheck b9533 || distinguishes numericPairs b9533) = true := by
  rw [show mixedCheck b9533 = true from (numericMixedCheck_eq b9533).symm.trans (by decide +kernel : numericMixedCheck b9533 = true), Bool.true_or]

private theorem pass9533 : (mixedCheck b9533 || distinguishes numericPairs b9533 || distinguishes (singletonReturnSignature [32]) b9533) = true := by
  rw [baseline9533, Bool.true_or]

def b9534 : Bucket := ([6105, 387, 1549], [[9, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9534 : b9534.2.all (fun w => decide (numericShortKey w = b9534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9534 : (mixedCheck b9534 || distinguishes numericPairs b9534) = true := by
  rw [show mixedCheck b9534 = true from (numericMixedCheck_eq b9534).symm.trans (by decide +kernel : numericMixedCheck b9534 = true), Bool.true_or]

private theorem pass9534 : (mixedCheck b9534 || distinguishes numericPairs b9534 || distinguishes (singletonReturnSignature [32]) b9534) = true := by
  rw [baseline9534, Bool.true_or]

def b9535 : Bucket := ([6105, 390, 1539], [[9, 8, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9535 : b9535.2.all (fun w => decide (numericShortKey w = b9535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9535 : (mixedCheck b9535 || distinguishes numericPairs b9535) = true := by
  rw [show mixedCheck b9535 = true from (numericMixedCheck_eq b9535).symm.trans (by decide +kernel : numericMixedCheck b9535 = true), Bool.true_or]

private theorem pass9535 : (mixedCheck b9535 || distinguishes numericPairs b9535 || distinguishes (singletonReturnSignature [32]) b9535) = true := by
  rw [baseline9535, Bool.true_or]

def b9536 : Bucket := ([6106, 383, 1500], [[7, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9536 : b9536.2.all (fun w => decide (numericShortKey w = b9536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9536 : (mixedCheck b9536 || distinguishes numericPairs b9536) = true := by
  rw [show mixedCheck b9536 = true from (numericMixedCheck_eq b9536).symm.trans (by decide +kernel : numericMixedCheck b9536 = true), Bool.true_or]

private theorem pass9536 : (mixedCheck b9536 || distinguishes numericPairs b9536 || distinguishes (singletonReturnSignature [32]) b9536) = true := by
  rw [baseline9536, Bool.true_or]

def b9537 : Bucket := ([6106, 406, 1661], [[11, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9537 : b9537.2.all (fun w => decide (numericShortKey w = b9537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9537 : (mixedCheck b9537 || distinguishes numericPairs b9537) = true := by
  rw [show mixedCheck b9537 = true from (numericMixedCheck_eq b9537).symm.trans (by decide +kernel : numericMixedCheck b9537 = true), Bool.true_or]

private theorem pass9537 : (mixedCheck b9537 || distinguishes numericPairs b9537 || distinguishes (singletonReturnSignature [32]) b9537) = true := by
  rw [baseline9537, Bool.true_or]

def b9538 : Bucket := ([6107, 381, 1475], [[7, 7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9538 : b9538.2.all (fun w => decide (numericShortKey w = b9538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9538 : (mixedCheck b9538 || distinguishes numericPairs b9538) = true := by
  rw [show mixedCheck b9538 = true from (numericMixedCheck_eq b9538).symm.trans (by decide +kernel : numericMixedCheck b9538 = true), Bool.true_or]

private theorem pass9538 : (mixedCheck b9538 || distinguishes numericPairs b9538 || distinguishes (singletonReturnSignature [32]) b9538) = true := by
  rw [baseline9538, Bool.true_or]

def b9539 : Bucket := ([6107, 388, 1541], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9539 : b9539.2.all (fun w => decide (numericShortKey w = b9539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9539 : (mixedCheck b9539 || distinguishes numericPairs b9539) = true := by
  rw [show mixedCheck b9539 = true from (numericMixedCheck_eq b9539).symm.trans (by decide +kernel : numericMixedCheck b9539 = true), Bool.true_or]

private theorem pass9539 : (mixedCheck b9539 || distinguishes numericPairs b9539 || distinguishes (singletonReturnSignature [32]) b9539) = true := by
  rw [baseline9539, Bool.true_or]

def b9540 : Bucket := ([6107, 390, 1549], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9540 : b9540.2.all (fun w => decide (numericShortKey w = b9540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9540 : (mixedCheck b9540 || distinguishes numericPairs b9540) = true := by
  rw [show mixedCheck b9540 = true from (numericMixedCheck_eq b9540).symm.trans (by decide +kernel : numericMixedCheck b9540 = true), Bool.true_or]

private theorem pass9540 : (mixedCheck b9540 || distinguishes numericPairs b9540 || distinguishes (singletonReturnSignature [32]) b9540) = true := by
  rw [baseline9540, Bool.true_or]

def b9541 : Bucket := ([6107, 400, 1604], [[9, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9541 : b9541.2.all (fun w => decide (numericShortKey w = b9541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9541 : (mixedCheck b9541 || distinguishes numericPairs b9541) = true := by
  rw [show mixedCheck b9541 = true from (numericMixedCheck_eq b9541).symm.trans (by decide +kernel : numericMixedCheck b9541 = true), Bool.true_or]

private theorem pass9541 : (mixedCheck b9541 || distinguishes numericPairs b9541 || distinguishes (singletonReturnSignature [32]) b9541) = true := by
  rw [baseline9541, Bool.true_or]

def b9542 : Bucket := ([6108, 366, 1391], [[9, 6, 5, 5, 4, 3, 3, 1, 1], [9, 7, 7, 5, 4, 2, 1, 1, 1]])

private theorem hs9542 : b9542.2.all (fun w => decide (numericShortKey w = b9542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9542 : (mixedCheck b9542 || distinguishes numericPairs b9542) = true := by
  rw [show mixedCheck b9542 = true from (numericMixedCheck_eq b9542).symm.trans (by decide +kernel : numericMixedCheck b9542 = true), Bool.true_or]

private theorem pass9542 : (mixedCheck b9542 || distinguishes numericPairs b9542 || distinguishes (singletonReturnSignature [32]) b9542) = true := by
  rw [baseline9542, Bool.true_or]

def b9543 : Bucket := ([6109, 379, 1468], [[8, 6, 6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9543 : b9543.2.all (fun w => decide (numericShortKey w = b9543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9543 : (mixedCheck b9543 || distinguishes numericPairs b9543) = true := by
  rw [show mixedCheck b9543 = true from (numericMixedCheck_eq b9543).symm.trans (by decide +kernel : numericMixedCheck b9543 = true), Bool.true_or]

private theorem pass9543 : (mixedCheck b9543 || distinguishes numericPairs b9543 || distinguishes (singletonReturnSignature [32]) b9543) = true := by
  rw [baseline9543, Bool.true_or]

def b9544 : Bucket := ([6112, 392, 1573], [[9, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9544 : b9544.2.all (fun w => decide (numericShortKey w = b9544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9544 : (mixedCheck b9544 || distinguishes numericPairs b9544) = true := by
  rw [show mixedCheck b9544 = true from (numericMixedCheck_eq b9544).symm.trans (by decide +kernel : numericMixedCheck b9544 = true), Bool.true_or]

private theorem pass9544 : (mixedCheck b9544 || distinguishes numericPairs b9544 || distinguishes (singletonReturnSignature [32]) b9544) = true := by
  rw [baseline9544, Bool.true_or]

def b9545 : Bucket := ([6112, 407, 1685], [[12, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9545 : b9545.2.all (fun w => decide (numericShortKey w = b9545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9545 : (mixedCheck b9545 || distinguishes numericPairs b9545) = true := by
  rw [show mixedCheck b9545 = true from (numericMixedCheck_eq b9545).symm.trans (by decide +kernel : numericMixedCheck b9545 = true), Bool.true_or]

private theorem pass9545 : (mixedCheck b9545 || distinguishes numericPairs b9545 || distinguishes (singletonReturnSignature [32]) b9545) = true := by
  rw [baseline9545, Bool.true_or]

def b9546 : Bucket := ([6113, 382, 1478], [[9, 7, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs9546 : b9546.2.all (fun w => decide (numericShortKey w = b9546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9546 : (mixedCheck b9546 || distinguishes numericPairs b9546) = true := by
  rw [show mixedCheck b9546 = true from (numericMixedCheck_eq b9546).symm.trans (by decide +kernel : numericMixedCheck b9546 = true), Bool.true_or]

private theorem pass9546 : (mixedCheck b9546 || distinguishes numericPairs b9546 || distinguishes (singletonReturnSignature [32]) b9546) = true := by
  rw [baseline9546, Bool.true_or]

def b9547 : Bucket := ([6115, 384, 1499], [[7, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9547 : b9547.2.all (fun w => decide (numericShortKey w = b9547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9547 : (mixedCheck b9547 || distinguishes numericPairs b9547) = true := by
  rw [show mixedCheck b9547 = true from (numericMixedCheck_eq b9547).symm.trans (by decide +kernel : numericMixedCheck b9547 = true), Bool.true_or]

private theorem pass9547 : (mixedCheck b9547 || distinguishes numericPairs b9547 || distinguishes (singletonReturnSignature [32]) b9547) = true := by
  rw [baseline9547, Bool.true_or]

def b9548 : Bucket := ([6116, 375, 1433], [[8, 8, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9548 : b9548.2.all (fun w => decide (numericShortKey w = b9548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9548 : (mixedCheck b9548 || distinguishes numericPairs b9548) = true := by
  rw [show mixedCheck b9548 = true from (numericMixedCheck_eq b9548).symm.trans (by decide +kernel : numericMixedCheck b9548 = true), Bool.true_or]

private theorem pass9548 : (mixedCheck b9548 || distinguishes numericPairs b9548 || distinguishes (singletonReturnSignature [32]) b9548) = true := by
  rw [baseline9548, Bool.true_or]

def b9549 : Bucket := ([6116, 384, 1497], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9549 : b9549.2.all (fun w => decide (numericShortKey w = b9549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9549 : (mixedCheck b9549 || distinguishes numericPairs b9549) = true := by
  rw [show mixedCheck b9549 = true from (numericMixedCheck_eq b9549).symm.trans (by decide +kernel : numericMixedCheck b9549 = true), Bool.true_or]

private theorem pass9549 : (mixedCheck b9549 || distinguishes numericPairs b9549 || distinguishes (singletonReturnSignature [32]) b9549) = true := by
  rw [baseline9549, Bool.true_or]

def b9550 : Bucket := ([6118, 393, 1578], [[9, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9550 : b9550.2.all (fun w => decide (numericShortKey w = b9550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9550 : (mixedCheck b9550 || distinguishes numericPairs b9550) = true := by
  rw [show mixedCheck b9550 = true from (numericMixedCheck_eq b9550).symm.trans (by decide +kernel : numericMixedCheck b9550 = true), Bool.true_or]

private theorem pass9550 : (mixedCheck b9550 || distinguishes numericPairs b9550 || distinguishes (singletonReturnSignature [32]) b9550) = true := by
  rw [baseline9550, Bool.true_or]

def b9551 : Bucket := ([6119, 382, 1505], [[8, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9551 : b9551.2.all (fun w => decide (numericShortKey w = b9551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9551 : (mixedCheck b9551 || distinguishes numericPairs b9551) = true := by
  rw [show mixedCheck b9551 = true from (numericMixedCheck_eq b9551).symm.trans (by decide +kernel : numericMixedCheck b9551 = true), Bool.true_or]

private theorem pass9551 : (mixedCheck b9551 || distinguishes numericPairs b9551 || distinguishes (singletonReturnSignature [32]) b9551) = true := by
  rw [baseline9551, Bool.true_or]

def b9552 : Bucket := ([6122, 372, 1411], [[8, 6, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs9552 : b9552.2.all (fun w => decide (numericShortKey w = b9552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9552 : (mixedCheck b9552 || distinguishes numericPairs b9552) = true := by
  rw [show mixedCheck b9552 = true from (numericMixedCheck_eq b9552).symm.trans (by decide +kernel : numericMixedCheck b9552 = true), Bool.true_or]

private theorem pass9552 : (mixedCheck b9552 || distinguishes numericPairs b9552 || distinguishes (singletonReturnSignature [32]) b9552) = true := by
  rw [baseline9552, Bool.true_or]

def b9553 : Bucket := ([6122, 377, 1465], [[9, 7, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs9553 : b9553.2.all (fun w => decide (numericShortKey w = b9553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9553 : (mixedCheck b9553 || distinguishes numericPairs b9553) = true := by
  rw [show mixedCheck b9553 = true from (numericMixedCheck_eq b9553).symm.trans (by decide +kernel : numericMixedCheck b9553 = true), Bool.true_or]

private theorem pass9553 : (mixedCheck b9553 || distinguishes numericPairs b9553 || distinguishes (singletonReturnSignature [32]) b9553) = true := by
  rw [baseline9553, Bool.true_or]

def b9554 : Bucket := ([6123, 370, 1412], [[8, 6, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs9554 : b9554.2.all (fun w => decide (numericShortKey w = b9554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9554 : (mixedCheck b9554 || distinguishes numericPairs b9554) = true := by
  rw [show mixedCheck b9554 = true from (numericMixedCheck_eq b9554).symm.trans (by decide +kernel : numericMixedCheck b9554 = true), Bool.true_or]

private theorem pass9554 : (mixedCheck b9554 || distinguishes numericPairs b9554 || distinguishes (singletonReturnSignature [32]) b9554) = true := by
  rw [baseline9554, Bool.true_or]

def b9555 : Bucket := ([6125, 393, 1559], [[9, 9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9555 : b9555.2.all (fun w => decide (numericShortKey w = b9555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9555 : (mixedCheck b9555 || distinguishes numericPairs b9555) = true := by
  rw [show mixedCheck b9555 = true from (numericMixedCheck_eq b9555).symm.trans (by decide +kernel : numericMixedCheck b9555 = true), Bool.true_or]

private theorem pass9555 : (mixedCheck b9555 || distinguishes numericPairs b9555 || distinguishes (singletonReturnSignature [32]) b9555) = true := by
  rw [baseline9555, Bool.true_or]

def b9556 : Bucket := ([6125, 407, 1691], [[11, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9556 : b9556.2.all (fun w => decide (numericShortKey w = b9556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9556 : (mixedCheck b9556 || distinguishes numericPairs b9556) = true := by
  rw [show mixedCheck b9556 = true from (numericMixedCheck_eq b9556).symm.trans (by decide +kernel : numericMixedCheck b9556 = true), Bool.true_or]

private theorem pass9556 : (mixedCheck b9556 || distinguishes numericPairs b9556 || distinguishes (singletonReturnSignature [32]) b9556) = true := by
  rw [baseline9556, Bool.true_or]

def b9557 : Bucket := ([6126, 397, 1599], [[9, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9557 : b9557.2.all (fun w => decide (numericShortKey w = b9557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9557 : (mixedCheck b9557 || distinguishes numericPairs b9557) = true := by
  rw [show mixedCheck b9557 = true from (numericMixedCheck_eq b9557).symm.trans (by decide +kernel : numericMixedCheck b9557 = true), Bool.true_or]

private theorem pass9557 : (mixedCheck b9557 || distinguishes numericPairs b9557 || distinguishes (singletonReturnSignature [32]) b9557) = true := by
  rw [baseline9557, Bool.true_or]

def b9558 : Bucket := ([6127, 402, 1660], [[10, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9558 : b9558.2.all (fun w => decide (numericShortKey w = b9558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9558 : (mixedCheck b9558 || distinguishes numericPairs b9558) = true := by
  rw [show mixedCheck b9558 = true from (numericMixedCheck_eq b9558).symm.trans (by decide +kernel : numericMixedCheck b9558 = true), Bool.true_or]

private theorem pass9558 : (mixedCheck b9558 || distinguishes numericPairs b9558 || distinguishes (singletonReturnSignature [32]) b9558) = true := by
  rw [baseline9558, Bool.true_or]

def b9559 : Bucket := ([6128, 399, 1598], [[9, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9559 : b9559.2.all (fun w => decide (numericShortKey w = b9559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9559 : (mixedCheck b9559 || distinguishes numericPairs b9559) = true := by
  rw [show mixedCheck b9559 = true from (numericMixedCheck_eq b9559).symm.trans (by decide +kernel : numericMixedCheck b9559 = true), Bool.true_or]

private theorem pass9559 : (mixedCheck b9559 || distinguishes numericPairs b9559 || distinguishes (singletonReturnSignature [32]) b9559) = true := by
  rw [baseline9559, Bool.true_or]

def b9560 : Bucket := ([6129, 388, 1516], [[8, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9560 : b9560.2.all (fun w => decide (numericShortKey w = b9560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9560 : (mixedCheck b9560 || distinguishes numericPairs b9560) = true := by
  rw [show mixedCheck b9560 = true from (numericMixedCheck_eq b9560).symm.trans (by decide +kernel : numericMixedCheck b9560 = true), Bool.true_or]

private theorem pass9560 : (mixedCheck b9560 || distinguishes numericPairs b9560 || distinguishes (singletonReturnSignature [32]) b9560) = true := by
  rw [baseline9560, Bool.true_or]

def b9561 : Bucket := ([6129, 388, 1526], [[8, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9561 : b9561.2.all (fun w => decide (numericShortKey w = b9561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9561 : (mixedCheck b9561 || distinguishes numericPairs b9561) = true := by
  rw [show mixedCheck b9561 = true from (numericMixedCheck_eq b9561).symm.trans (by decide +kernel : numericMixedCheck b9561 = true), Bool.true_or]

private theorem pass9561 : (mixedCheck b9561 || distinguishes numericPairs b9561 || distinguishes (singletonReturnSignature [32]) b9561) = true := by
  rw [baseline9561, Bool.true_or]

def b9562 : Bucket := ([6129, 389, 1536], [[8, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9562 : b9562.2.all (fun w => decide (numericShortKey w = b9562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9562 : (mixedCheck b9562 || distinguishes numericPairs b9562) = true := by
  rw [show mixedCheck b9562 = true from (numericMixedCheck_eq b9562).symm.trans (by decide +kernel : numericMixedCheck b9562 = true), Bool.true_or]

private theorem pass9562 : (mixedCheck b9562 || distinguishes numericPairs b9562 || distinguishes (singletonReturnSignature [32]) b9562) = true := by
  rw [baseline9562, Bool.true_or]

def b9563 : Bucket := ([6129, 407, 1672], [[11, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9563 : b9563.2.all (fun w => decide (numericShortKey w = b9563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9563 : (mixedCheck b9563 || distinguishes numericPairs b9563) = true := by
  rw [show mixedCheck b9563 = true from (numericMixedCheck_eq b9563).symm.trans (by decide +kernel : numericMixedCheck b9563 = true), Bool.true_or]

private theorem pass9563 : (mixedCheck b9563 || distinguishes numericPairs b9563 || distinguishes (singletonReturnSignature [32]) b9563) = true := by
  rw [baseline9563, Bool.true_or]

def b9564 : Bucket := ([6130, 389, 1525], [[9, 9, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9564 : b9564.2.all (fun w => decide (numericShortKey w = b9564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9564 : (mixedCheck b9564 || distinguishes numericPairs b9564) = true := by
  rw [show mixedCheck b9564 = true from (numericMixedCheck_eq b9564).symm.trans (by decide +kernel : numericMixedCheck b9564 = true), Bool.true_or]

private theorem pass9564 : (mixedCheck b9564 || distinguishes numericPairs b9564 || distinguishes (singletonReturnSignature [32]) b9564) = true := by
  rw [baseline9564, Bool.true_or]

def b9565 : Bucket := ([6131, 386, 1523], [[10, 6, 5, 5, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9565 : b9565.2.all (fun w => decide (numericShortKey w = b9565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9565 : (mixedCheck b9565 || distinguishes numericPairs b9565) = true := by
  rw [show mixedCheck b9565 = true from (numericMixedCheck_eq b9565).symm.trans (by decide +kernel : numericMixedCheck b9565 = true), Bool.true_or]

private theorem pass9565 : (mixedCheck b9565 || distinguishes numericPairs b9565 || distinguishes (singletonReturnSignature [32]) b9565) = true := by
  rw [baseline9565, Bool.true_or]

def b9566 : Bucket := ([6131, 391, 1551], [[8, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9566 : b9566.2.all (fun w => decide (numericShortKey w = b9566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9566 : (mixedCheck b9566 || distinguishes numericPairs b9566) = true := by
  rw [show mixedCheck b9566 = true from (numericMixedCheck_eq b9566).symm.trans (by decide +kernel : numericMixedCheck b9566 = true), Bool.true_or]

private theorem pass9566 : (mixedCheck b9566 || distinguishes numericPairs b9566 || distinguishes (singletonReturnSignature [32]) b9566) = true := by
  rw [baseline9566, Bool.true_or]

def b9567 : Bucket := ([6132, 379, 1478], [[7, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9567 : b9567.2.all (fun w => decide (numericShortKey w = b9567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9567 : (mixedCheck b9567 || distinguishes numericPairs b9567) = true := by
  rw [show mixedCheck b9567 = true from (numericMixedCheck_eq b9567).symm.trans (by decide +kernel : numericMixedCheck b9567 = true), Bool.true_or]

private theorem pass9567 : (mixedCheck b9567 || distinguishes numericPairs b9567 || distinguishes (singletonReturnSignature [32]) b9567) = true := by
  rw [baseline9567, Bool.true_or]

def b9568 : Bucket := ([6132, 382, 1476], [[8, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9568 : b9568.2.all (fun w => decide (numericShortKey w = b9568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9568 : (mixedCheck b9568 || distinguishes numericPairs b9568) = true := by
  rw [show mixedCheck b9568 = true from (numericMixedCheck_eq b9568).symm.trans (by decide +kernel : numericMixedCheck b9568 = true), Bool.true_or]

private theorem pass9568 : (mixedCheck b9568 || distinguishes numericPairs b9568 || distinguishes (singletonReturnSignature [32]) b9568) = true := by
  rw [baseline9568, Bool.true_or]

def b9569 : Bucket := ([6133, 388, 1550], [[8, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9569 : b9569.2.all (fun w => decide (numericShortKey w = b9569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9569 : (mixedCheck b9569 || distinguishes numericPairs b9569) = true := by
  rw [show mixedCheck b9569 = true from (numericMixedCheck_eq b9569).symm.trans (by decide +kernel : numericMixedCheck b9569 = true), Bool.true_or]

private theorem pass9569 : (mixedCheck b9569 || distinguishes numericPairs b9569 || distinguishes (singletonReturnSignature [32]) b9569) = true := by
  rw [baseline9569, Bool.true_or]

def b9570 : Bucket := ([6134, 401, 1646], [[11, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9570 : b9570.2.all (fun w => decide (numericShortKey w = b9570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9570 : (mixedCheck b9570 || distinguishes numericPairs b9570) = true := by
  rw [show mixedCheck b9570 = true from (numericMixedCheck_eq b9570).symm.trans (by decide +kernel : numericMixedCheck b9570 = true), Bool.true_or]

private theorem pass9570 : (mixedCheck b9570 || distinguishes numericPairs b9570 || distinguishes (singletonReturnSignature [32]) b9570) = true := by
  rw [baseline9570, Bool.true_or]

def b9571 : Bucket := ([6135, 379, 1470], [[8, 8, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9571 : b9571.2.all (fun w => decide (numericShortKey w = b9571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9571 : (mixedCheck b9571 || distinguishes numericPairs b9571) = true := by
  rw [show mixedCheck b9571 = true from (numericMixedCheck_eq b9571).symm.trans (by decide +kernel : numericMixedCheck b9571 = true), Bool.true_or]

private theorem pass9571 : (mixedCheck b9571 || distinguishes numericPairs b9571 || distinguishes (singletonReturnSignature [32]) b9571) = true := by
  rw [baseline9571, Bool.true_or]

def b9572 : Bucket := ([6135, 396, 1610], [[9, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9572 : b9572.2.all (fun w => decide (numericShortKey w = b9572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9572 : (mixedCheck b9572 || distinguishes numericPairs b9572) = true := by
  rw [show mixedCheck b9572 = true from (numericMixedCheck_eq b9572).symm.trans (by decide +kernel : numericMixedCheck b9572 = true), Bool.true_or]

private theorem pass9572 : (mixedCheck b9572 || distinguishes numericPairs b9572 || distinguishes (singletonReturnSignature [32]) b9572) = true := by
  rw [baseline9572, Bool.true_or]

def b9573 : Bucket := ([6135, 406, 1645], [[11, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9573 : b9573.2.all (fun w => decide (numericShortKey w = b9573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9573 : (mixedCheck b9573 || distinguishes numericPairs b9573) = true := by
  rw [show mixedCheck b9573 = true from (numericMixedCheck_eq b9573).symm.trans (by decide +kernel : numericMixedCheck b9573 = true), Bool.true_or]

private theorem pass9573 : (mixedCheck b9573 || distinguishes numericPairs b9573 || distinguishes (singletonReturnSignature [32]) b9573) = true := by
  rw [baseline9573, Bool.true_or]

def b9574 : Bucket := ([6136, 393, 1566], [[9, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9574 : b9574.2.all (fun w => decide (numericShortKey w = b9574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9574 : (mixedCheck b9574 || distinguishes numericPairs b9574) = true := by
  rw [show mixedCheck b9574 = true from (numericMixedCheck_eq b9574).symm.trans (by decide +kernel : numericMixedCheck b9574 = true), Bool.true_or]

private theorem pass9574 : (mixedCheck b9574 || distinguishes numericPairs b9574 || distinguishes (singletonReturnSignature [32]) b9574) = true := by
  rw [baseline9574, Bool.true_or]

def b9575 : Bucket := ([6137, 384, 1526], [[8, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9575 : b9575.2.all (fun w => decide (numericShortKey w = b9575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9575 : (mixedCheck b9575 || distinguishes numericPairs b9575) = true := by
  rw [show mixedCheck b9575 = true from (numericMixedCheck_eq b9575).symm.trans (by decide +kernel : numericMixedCheck b9575 = true), Bool.true_or]

private theorem pass9575 : (mixedCheck b9575 || distinguishes numericPairs b9575 || distinguishes (singletonReturnSignature [32]) b9575) = true := by
  rw [baseline9575, Bool.true_or]

def b9576 : Bucket := ([6137, 391, 1562], [[10, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9576 : b9576.2.all (fun w => decide (numericShortKey w = b9576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9576 : (mixedCheck b9576 || distinguishes numericPairs b9576) = true := by
  rw [show mixedCheck b9576 = true from (numericMixedCheck_eq b9576).symm.trans (by decide +kernel : numericMixedCheck b9576 = true), Bool.true_or]

private theorem pass9576 : (mixedCheck b9576 || distinguishes numericPairs b9576 || distinguishes (singletonReturnSignature [32]) b9576) = true := by
  rw [baseline9576, Bool.true_or]

def b9577 : Bucket := ([6140, 366, 1379], [[8, 7, 5, 5, 4, 3, 2, 2, 1]])

private theorem hs9577 : b9577.2.all (fun w => decide (numericShortKey w = b9577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9577 : (mixedCheck b9577 || distinguishes numericPairs b9577) = true := by
  rw [show mixedCheck b9577 = true from (numericMixedCheck_eq b9577).symm.trans (by decide +kernel : numericMixedCheck b9577 = true), Bool.true_or]

private theorem pass9577 : (mixedCheck b9577 || distinguishes numericPairs b9577 || distinguishes (singletonReturnSignature [32]) b9577) = true := by
  rw [baseline9577, Bool.true_or]

def b9578 : Bucket := ([6140, 380, 1475], [[7, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9578 : b9578.2.all (fun w => decide (numericShortKey w = b9578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9578 : (mixedCheck b9578 || distinguishes numericPairs b9578) = true := by
  rw [show mixedCheck b9578 = true from (numericMixedCheck_eq b9578).symm.trans (by decide +kernel : numericMixedCheck b9578 = true), Bool.true_or]

private theorem pass9578 : (mixedCheck b9578 || distinguishes numericPairs b9578 || distinguishes (singletonReturnSignature [32]) b9578) = true := by
  rw [baseline9578, Bool.true_or]

def b9579 : Bucket := ([6140, 386, 1516], [[9, 8, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9579 : b9579.2.all (fun w => decide (numericShortKey w = b9579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9579 : (mixedCheck b9579 || distinguishes numericPairs b9579) = true := by
  rw [show mixedCheck b9579 = true from (numericMixedCheck_eq b9579).symm.trans (by decide +kernel : numericMixedCheck b9579 = true), Bool.true_or]

private theorem pass9579 : (mixedCheck b9579 || distinguishes numericPairs b9579 || distinguishes (singletonReturnSignature [32]) b9579) = true := by
  rw [baseline9579, Bool.true_or]

def b9580 : Bucket := ([6141, 387, 1533], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9580 : b9580.2.all (fun w => decide (numericShortKey w = b9580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9580 : (mixedCheck b9580 || distinguishes numericPairs b9580) = true := by
  rw [show mixedCheck b9580 = true from (numericMixedCheck_eq b9580).symm.trans (by decide +kernel : numericMixedCheck b9580 = true), Bool.true_or]

private theorem pass9580 : (mixedCheck b9580 || distinguishes numericPairs b9580 || distinguishes (singletonReturnSignature [32]) b9580) = true := by
  rw [baseline9580, Bool.true_or]

def b9581 : Bucket := ([6143, 384, 1489], [[9, 8, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs9581 : b9581.2.all (fun w => decide (numericShortKey w = b9581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9581 : (mixedCheck b9581 || distinguishes numericPairs b9581) = true := by
  rw [show mixedCheck b9581 = true from (numericMixedCheck_eq b9581).symm.trans (by decide +kernel : numericMixedCheck b9581 = true), Bool.true_or]

private theorem pass9581 : (mixedCheck b9581 || distinguishes numericPairs b9581 || distinguishes (singletonReturnSignature [32]) b9581) = true := by
  rw [baseline9581, Bool.true_or]

def b9582 : Bucket := ([6144, 379, 1486], [[8, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9582 : b9582.2.all (fun w => decide (numericShortKey w = b9582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9582 : (mixedCheck b9582 || distinguishes numericPairs b9582) = true := by
  rw [show mixedCheck b9582 = true from (numericMixedCheck_eq b9582).symm.trans (by decide +kernel : numericMixedCheck b9582 = true), Bool.true_or]

private theorem pass9582 : (mixedCheck b9582 || distinguishes numericPairs b9582 || distinguishes (singletonReturnSignature [32]) b9582) = true := by
  rw [baseline9582, Bool.true_or]

def b9583 : Bucket := ([6144, 388, 1511], [[10, 7, 5, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9583 : b9583.2.all (fun w => decide (numericShortKey w = b9583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9583 : (mixedCheck b9583 || distinguishes numericPairs b9583) = true := by
  rw [show mixedCheck b9583 = true from (numericMixedCheck_eq b9583).symm.trans (by decide +kernel : numericMixedCheck b9583 = true), Bool.true_or]

private theorem pass9583 : (mixedCheck b9583 || distinguishes numericPairs b9583 || distinguishes (singletonReturnSignature [32]) b9583) = true := by
  rw [baseline9583, Bool.true_or]

def b9584 : Bucket := ([6145, 385, 1496], [[8, 8, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9584 : b9584.2.all (fun w => decide (numericShortKey w = b9584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9584 : (mixedCheck b9584 || distinguishes numericPairs b9584) = true := by
  rw [show mixedCheck b9584 = true from (numericMixedCheck_eq b9584).symm.trans (by decide +kernel : numericMixedCheck b9584 = true), Bool.true_or]

private theorem pass9584 : (mixedCheck b9584 || distinguishes numericPairs b9584 || distinguishes (singletonReturnSignature [32]) b9584) = true := by
  rw [baseline9584, Bool.true_or]

def b9585 : Bucket := ([6147, 380, 1499], [[8, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9585 : b9585.2.all (fun w => decide (numericShortKey w = b9585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9585 : (mixedCheck b9585 || distinguishes numericPairs b9585) = true := by
  rw [show mixedCheck b9585 = true from (numericMixedCheck_eq b9585).symm.trans (by decide +kernel : numericMixedCheck b9585 = true), Bool.true_or]

private theorem pass9585 : (mixedCheck b9585 || distinguishes numericPairs b9585 || distinguishes (singletonReturnSignature [32]) b9585) = true := by
  rw [baseline9585, Bool.true_or]

def b9586 : Bucket := ([6147, 388, 1522], [[8, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9586 : b9586.2.all (fun w => decide (numericShortKey w = b9586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9586 : (mixedCheck b9586 || distinguishes numericPairs b9586) = true := by
  rw [show mixedCheck b9586 = true from (numericMixedCheck_eq b9586).symm.trans (by decide +kernel : numericMixedCheck b9586 = true), Bool.true_or]

private theorem pass9586 : (mixedCheck b9586 || distinguishes numericPairs b9586 || distinguishes (singletonReturnSignature [32]) b9586) = true := by
  rw [baseline9586, Bool.true_or]

def b9587 : Bucket := ([6148, 384, 1511], [[8, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9587 : b9587.2.all (fun w => decide (numericShortKey w = b9587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9587 : (mixedCheck b9587 || distinguishes numericPairs b9587) = true := by
  rw [show mixedCheck b9587 = true from (numericMixedCheck_eq b9587).symm.trans (by decide +kernel : numericMixedCheck b9587 = true), Bool.true_or]

private theorem pass9587 : (mixedCheck b9587 || distinguishes numericPairs b9587 || distinguishes (singletonReturnSignature [32]) b9587) = true := by
  rw [baseline9587, Bool.true_or]

def b9588 : Bucket := ([6150, 371, 1424], [[9, 6, 6, 5, 4, 2, 2, 2, 1], [9, 8, 5, 5, 4, 3, 1, 1, 1]])

private theorem hs9588 : b9588.2.all (fun w => decide (numericShortKey w = b9588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9588 : (mixedCheck b9588 || distinguishes numericPairs b9588) = true := by
  rw [show mixedCheck b9588 = true from (numericMixedCheck_eq b9588).symm.trans (by decide +kernel : numericMixedCheck b9588 = true), Bool.true_or]

private theorem pass9588 : (mixedCheck b9588 || distinguishes numericPairs b9588 || distinguishes (singletonReturnSignature [32]) b9588) = true := by
  rw [baseline9588, Bool.true_or]

def b9589 : Bucket := ([6150, 375, 1437], [[9, 6, 6, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 3, 1, 1, 1]])

private theorem hs9589 : b9589.2.all (fun w => decide (numericShortKey w = b9589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9589 : (mixedCheck b9589 || distinguishes numericPairs b9589) = true := by
  rw [show mixedCheck b9589 = true from (numericMixedCheck_eq b9589).symm.trans (by decide +kernel : numericMixedCheck b9589 = true), Bool.true_or]

private theorem pass9589 : (mixedCheck b9589 || distinguishes numericPairs b9589 || distinguishes (singletonReturnSignature [32]) b9589) = true := by
  rw [baseline9589, Bool.true_or]

def b9590 : Bucket := ([6150, 387, 1544], [[10, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9590 : b9590.2.all (fun w => decide (numericShortKey w = b9590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9590 : (mixedCheck b9590 || distinguishes numericPairs b9590) = true := by
  rw [show mixedCheck b9590 = true from (numericMixedCheck_eq b9590).symm.trans (by decide +kernel : numericMixedCheck b9590 = true), Bool.true_or]

private theorem pass9590 : (mixedCheck b9590 || distinguishes numericPairs b9590 || distinguishes (singletonReturnSignature [32]) b9590) = true := by
  rw [baseline9590, Bool.true_or]

def b9591 : Bucket := ([6151, 407, 1685], [[12, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9591 : b9591.2.all (fun w => decide (numericShortKey w = b9591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9591 : (mixedCheck b9591 || distinguishes numericPairs b9591) = true := by
  rw [show mixedCheck b9591 = true from (numericMixedCheck_eq b9591).symm.trans (by decide +kernel : numericMixedCheck b9591 = true), Bool.true_or]

private theorem pass9591 : (mixedCheck b9591 || distinguishes numericPairs b9591 || distinguishes (singletonReturnSignature [32]) b9591) = true := by
  rw [baseline9591, Bool.true_or]

def b9592 : Bucket := ([6152, 367, 1398], [[9, 6, 5, 4, 4, 4, 2, 2, 1], [9, 8, 6, 6, 3, 2, 1, 1, 1]])

private theorem hs9592 : b9592.2.all (fun w => decide (numericShortKey w = b9592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9592 : (mixedCheck b9592 || distinguishes numericPairs b9592) = true := by
  rw [show mixedCheck b9592 = true from (numericMixedCheck_eq b9592).symm.trans (by decide +kernel : numericMixedCheck b9592 = true), Bool.true_or]

private theorem pass9592 : (mixedCheck b9592 || distinguishes numericPairs b9592 || distinguishes (singletonReturnSignature [32]) b9592) = true := by
  rw [baseline9592, Bool.true_or]

def b9593 : Bucket := ([6152, 397, 1622], [[11, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9593 : b9593.2.all (fun w => decide (numericShortKey w = b9593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9593 : (mixedCheck b9593 || distinguishes numericPairs b9593) = true := by
  rw [show mixedCheck b9593 = true from (numericMixedCheck_eq b9593).symm.trans (by decide +kernel : numericMixedCheck b9593 = true), Bool.true_or]

private theorem pass9593 : (mixedCheck b9593 || distinguishes numericPairs b9593 || distinguishes (singletonReturnSignature [32]) b9593) = true := by
  rw [baseline9593, Bool.true_or]

def b9594 : Bucket := ([6153, 404, 1651], [[11, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9594 : b9594.2.all (fun w => decide (numericShortKey w = b9594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9594 : (mixedCheck b9594 || distinguishes numericPairs b9594) = true := by
  rw [show mixedCheck b9594 = true from (numericMixedCheck_eq b9594).symm.trans (by decide +kernel : numericMixedCheck b9594 = true), Bool.true_or]

private theorem pass9594 : (mixedCheck b9594 || distinguishes numericPairs b9594 || distinguishes (singletonReturnSignature [32]) b9594) = true := by
  rw [baseline9594, Bool.true_or]

def b9595 : Bucket := ([6154, 390, 1550], [[9, 8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9595 : b9595.2.all (fun w => decide (numericShortKey w = b9595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9595 : (mixedCheck b9595 || distinguishes numericPairs b9595) = true := by
  rw [show mixedCheck b9595 = true from (numericMixedCheck_eq b9595).symm.trans (by decide +kernel : numericMixedCheck b9595 = true), Bool.true_or]

private theorem pass9595 : (mixedCheck b9595 || distinguishes numericPairs b9595 || distinguishes (singletonReturnSignature [32]) b9595) = true := by
  rw [baseline9595, Bool.true_or]

def b9596 : Bucket := ([6155, 383, 1517], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9596 : b9596.2.all (fun w => decide (numericShortKey w = b9596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9596 : (mixedCheck b9596 || distinguishes numericPairs b9596) = true := by
  rw [show mixedCheck b9596 = true from (numericMixedCheck_eq b9596).symm.trans (by decide +kernel : numericMixedCheck b9596 = true), Bool.true_or]

private theorem pass9596 : (mixedCheck b9596 || distinguishes numericPairs b9596 || distinguishes (singletonReturnSignature [32]) b9596) = true := by
  rw [baseline9596, Bool.true_or]

def b9597 : Bucket := ([6155, 385, 1524], [[8, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9597 : b9597.2.all (fun w => decide (numericShortKey w = b9597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9597 : (mixedCheck b9597 || distinguishes numericPairs b9597) = true := by
  rw [show mixedCheck b9597 = true from (numericMixedCheck_eq b9597).symm.trans (by decide +kernel : numericMixedCheck b9597 = true), Bool.true_or]

private theorem pass9597 : (mixedCheck b9597 || distinguishes numericPairs b9597 || distinguishes (singletonReturnSignature [32]) b9597) = true := by
  rw [baseline9597, Bool.true_or]

def b9598 : Bucket := ([6155, 385, 1541], [[9, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9598 : b9598.2.all (fun w => decide (numericShortKey w = b9598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9598 : (mixedCheck b9598 || distinguishes numericPairs b9598) = true := by
  rw [show mixedCheck b9598 = true from (numericMixedCheck_eq b9598).symm.trans (by decide +kernel : numericMixedCheck b9598 = true), Bool.true_or]

private theorem pass9598 : (mixedCheck b9598 || distinguishes numericPairs b9598 || distinguishes (singletonReturnSignature [32]) b9598) = true := by
  rw [baseline9598, Bool.true_or]

def b9599 : Bucket := ([6155, 396, 1570], [[8, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9599 : b9599.2.all (fun w => decide (numericShortKey w = b9599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9599 : (mixedCheck b9599 || distinguishes numericPairs b9599) = true := by
  rw [show mixedCheck b9599 = true from (numericMixedCheck_eq b9599).symm.trans (by decide +kernel : numericMixedCheck b9599 = true), Bool.true_or]

private theorem pass9599 : (mixedCheck b9599 || distinguishes numericPairs b9599 || distinguishes (singletonReturnSignature [32]) b9599) = true := by
  rw [baseline9599, Bool.true_or]

def chunk74 : List Bucket := [b9472, b9473, b9474, b9475, b9476, b9477, b9478, b9479, b9480, b9481, b9482, b9483, b9484, b9485, b9486, b9487, b9488, b9489, b9490, b9491, b9492, b9493, b9494, b9495, b9496, b9497, b9498, b9499, b9500, b9501, b9502, b9503, b9504, b9505, b9506, b9507, b9508, b9509, b9510, b9511, b9512, b9513, b9514, b9515, b9516, b9517, b9518, b9519, b9520, b9521, b9522, b9523, b9524, b9525, b9526, b9527, b9528, b9529, b9530, b9531, b9532, b9533, b9534, b9535, b9536, b9537, b9538, b9539, b9540, b9541, b9542, b9543, b9544, b9545, b9546, b9547, b9548, b9549, b9550, b9551, b9552, b9553, b9554, b9555, b9556, b9557, b9558, b9559, b9560, b9561, b9562, b9563, b9564, b9565, b9566, b9567, b9568, b9569, b9570, b9571, b9572, b9573, b9574, b9575, b9576, b9577, b9578, b9579, b9580, b9581, b9582, b9583, b9584, b9585, b9586, b9587, b9588, b9589, b9590, b9591, b9592, b9593, b9594, b9595, b9596, b9597, b9598, b9599]

theorem chunk74_checks : chunk74.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk74, List.all_cons, List.all_nil, Bool.true_and, pass9472, pass9473, pass9474, pass9475, pass9476, pass9477, pass9478, pass9479, pass9480, pass9481, pass9482, pass9483, pass9484, pass9485, pass9486, pass9487, pass9488, pass9489, pass9490, pass9491, pass9492, pass9493, pass9494, pass9495, pass9496, pass9497, pass9498, pass9499, pass9500, pass9501, pass9502, pass9503, pass9504, pass9505, pass9506, pass9507, pass9508, pass9509, pass9510, pass9511, pass9512, pass9513, pass9514, pass9515, pass9516, pass9517, pass9518, pass9519, pass9520, pass9521, pass9522, pass9523, pass9524, pass9525, pass9526, pass9527, pass9528, pass9529, pass9530, pass9531, pass9532, pass9533, pass9534, pass9535, pass9536, pass9537, pass9538, pass9539, pass9540, pass9541, pass9542, pass9543, pass9544, pass9545, pass9546, pass9547, pass9548, pass9549, pass9550, pass9551, pass9552, pass9553, pass9554, pass9555, pass9556, pass9557, pass9558, pass9559, pass9560, pass9561, pass9562, pass9563, pass9564, pass9565, pass9566, pass9567, pass9568, pass9569, pass9570, pass9571, pass9572, pass9573, pass9574, pass9575, pass9576, pass9577, pass9578, pass9579, pass9580, pass9581, pass9582, pass9583, pass9584, pass9585, pass9586, pass9587, pass9588, pass9589, pass9590, pass9591, pass9592, pass9593, pass9594, pass9595, pass9596, pass9597, pass9598, pass9599]

theorem chunk74_keys : chunk74.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk74, List.all_cons, List.all_nil, Bool.true_and, hs9472, hs9473, hs9474, hs9475, hs9476, hs9477, hs9478, hs9479, hs9480, hs9481, hs9482, hs9483, hs9484, hs9485, hs9486, hs9487, hs9488, hs9489, hs9490, hs9491, hs9492, hs9493, hs9494, hs9495, hs9496, hs9497, hs9498, hs9499, hs9500, hs9501, hs9502, hs9503, hs9504, hs9505, hs9506, hs9507, hs9508, hs9509, hs9510, hs9511, hs9512, hs9513, hs9514, hs9515, hs9516, hs9517, hs9518, hs9519, hs9520, hs9521, hs9522, hs9523, hs9524, hs9525, hs9526, hs9527, hs9528, hs9529, hs9530, hs9531, hs9532, hs9533, hs9534, hs9535, hs9536, hs9537, hs9538, hs9539, hs9540, hs9541, hs9542, hs9543, hs9544, hs9545, hs9546, hs9547, hs9548, hs9549, hs9550, hs9551, hs9552, hs9553, hs9554, hs9555, hs9556, hs9557, hs9558, hs9559, hs9560, hs9561, hs9562, hs9563, hs9564, hs9565, hs9566, hs9567, hs9568, hs9569, hs9570, hs9571, hs9572, hs9573, hs9574, hs9575, hs9576, hs9577, hs9578, hs9579, hs9580, hs9581, hs9582, hs9583, hs9584, hs9585, hs9586, hs9587, hs9588, hs9589, hs9590, hs9591, hs9592, hs9593, hs9594, hs9595, hs9596, hs9597, hs9598, hs9599]

end AllDiagrams.NumericCompact37
