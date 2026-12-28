import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9600 : Bucket := ([6156, 397, 1620], [[11, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9600 : b9600.2.all (fun w => decide (numericShortKey w = b9600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9600 : (mixedCheck b9600 || distinguishes numericPairs b9600) = true := by
  rw [show mixedCheck b9600 = true from (numericMixedCheck_eq b9600).symm.trans (by decide +kernel : numericMixedCheck b9600 = true), Bool.true_or]

private theorem pass9600 : (mixedCheck b9600 || distinguishes numericPairs b9600 || distinguishes (singletonReturnSignature [32]) b9600) = true := by
  rw [baseline9600, Bool.true_or]

def b9601 : Bucket := ([6157, 395, 1600], [[11, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9601 : b9601.2.all (fun w => decide (numericShortKey w = b9601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9601 : (mixedCheck b9601 || distinguishes numericPairs b9601) = true := by
  rw [show mixedCheck b9601 = true from (numericMixedCheck_eq b9601).symm.trans (by decide +kernel : numericMixedCheck b9601 = true), Bool.true_or]

private theorem pass9601 : (mixedCheck b9601 || distinguishes numericPairs b9601 || distinguishes (singletonReturnSignature [32]) b9601) = true := by
  rw [baseline9601, Bool.true_or]

def b9602 : Bucket := ([6157, 402, 1651], [[12, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9602 : b9602.2.all (fun w => decide (numericShortKey w = b9602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9602 : (mixedCheck b9602 || distinguishes numericPairs b9602) = true := by
  rw [show mixedCheck b9602 = true from (numericMixedCheck_eq b9602).symm.trans (by decide +kernel : numericMixedCheck b9602 = true), Bool.true_or]

private theorem pass9602 : (mixedCheck b9602 || distinguishes numericPairs b9602 || distinguishes (singletonReturnSignature [32]) b9602) = true := by
  rw [baseline9602, Bool.true_or]

def b9603 : Bucket := ([6164, 382, 1516], [[9, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9603 : b9603.2.all (fun w => decide (numericShortKey w = b9603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9603 : (mixedCheck b9603 || distinguishes numericPairs b9603) = true := by
  rw [show mixedCheck b9603 = true from (numericMixedCheck_eq b9603).symm.trans (by decide +kernel : numericMixedCheck b9603 = true), Bool.true_or]

private theorem pass9603 : (mixedCheck b9603 || distinguishes numericPairs b9603 || distinguishes (singletonReturnSignature [32]) b9603) = true := by
  rw [baseline9603, Bool.true_or]

def b9604 : Bucket := ([6164, 394, 1580], [[9, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9604 : b9604.2.all (fun w => decide (numericShortKey w = b9604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9604 : (mixedCheck b9604 || distinguishes numericPairs b9604) = true := by
  rw [show mixedCheck b9604 = true from (numericMixedCheck_eq b9604).symm.trans (by decide +kernel : numericMixedCheck b9604 = true), Bool.true_or]

private theorem pass9604 : (mixedCheck b9604 || distinguishes numericPairs b9604 || distinguishes (singletonReturnSignature [32]) b9604) = true := by
  rw [baseline9604, Bool.true_or]

def b9605 : Bucket := ([6164, 395, 1595], [[9, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9605 : b9605.2.all (fun w => decide (numericShortKey w = b9605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9605 : (mixedCheck b9605 || distinguishes numericPairs b9605) = true := by
  rw [show mixedCheck b9605 = true from (numericMixedCheck_eq b9605).symm.trans (by decide +kernel : numericMixedCheck b9605 = true), Bool.true_or]

private theorem pass9605 : (mixedCheck b9605 || distinguishes numericPairs b9605 || distinguishes (singletonReturnSignature [32]) b9605) = true := by
  rw [baseline9605, Bool.true_or]

def b9606 : Bucket := ([6164, 406, 1680], [[11, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9606 : b9606.2.all (fun w => decide (numericShortKey w = b9606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9606 : (mixedCheck b9606 || distinguishes numericPairs b9606) = true := by
  rw [show mixedCheck b9606 = true from (numericMixedCheck_eq b9606).symm.trans (by decide +kernel : numericMixedCheck b9606 = true), Bool.true_or]

private theorem pass9606 : (mixedCheck b9606 || distinguishes numericPairs b9606 || distinguishes (singletonReturnSignature [32]) b9606) = true := by
  rw [baseline9606, Bool.true_or]

def b9607 : Bucket := ([6165, 405, 1653], [[11, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9607 : b9607.2.all (fun w => decide (numericShortKey w = b9607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9607 : (mixedCheck b9607 || distinguishes numericPairs b9607) = true := by
  rw [show mixedCheck b9607 = true from (numericMixedCheck_eq b9607).symm.trans (by decide +kernel : numericMixedCheck b9607 = true), Bool.true_or]

private theorem pass9607 : (mixedCheck b9607 || distinguishes numericPairs b9607 || distinguishes (singletonReturnSignature [32]) b9607) = true := by
  rw [baseline9607, Bool.true_or]

def b9608 : Bucket := ([6165, 409, 1701], [[12, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9608 : b9608.2.all (fun w => decide (numericShortKey w = b9608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9608 : (mixedCheck b9608 || distinguishes numericPairs b9608) = true := by
  rw [show mixedCheck b9608 = true from (numericMixedCheck_eq b9608).symm.trans (by decide +kernel : numericMixedCheck b9608 = true), Bool.true_or]

private theorem pass9608 : (mixedCheck b9608 || distinguishes numericPairs b9608 || distinguishes (singletonReturnSignature [32]) b9608) = true := by
  rw [baseline9608, Bool.true_or]

def b9609 : Bucket := ([6166, 370, 1413], [[9, 6, 5, 5, 3, 3, 3, 2, 1], [9, 8, 7, 4, 4, 2, 1, 1, 1]])

private theorem hs9609 : b9609.2.all (fun w => decide (numericShortKey w = b9609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9609 : (mixedCheck b9609 || distinguishes numericPairs b9609) = true := by
  rw [show mixedCheck b9609 = true from (numericMixedCheck_eq b9609).symm.trans (by decide +kernel : numericMixedCheck b9609 = true), Bool.true_or]

private theorem pass9609 : (mixedCheck b9609 || distinguishes numericPairs b9609 || distinguishes (singletonReturnSignature [32]) b9609) = true := by
  rw [baseline9609, Bool.true_or]

def b9610 : Bucket := ([6169, 386, 1522], [[8, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9610 : b9610.2.all (fun w => decide (numericShortKey w = b9610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9610 : (mixedCheck b9610 || distinguishes numericPairs b9610) = true := by
  rw [show mixedCheck b9610 = true from (numericMixedCheck_eq b9610).symm.trans (by decide +kernel : numericMixedCheck b9610 = true), Bool.true_or]

private theorem pass9610 : (mixedCheck b9610 || distinguishes numericPairs b9610 || distinguishes (singletonReturnSignature [32]) b9610) = true := by
  rw [baseline9610, Bool.true_or]

def b9611 : Bucket := ([6170, 401, 1631], [[10, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9611 : b9611.2.all (fun w => decide (numericShortKey w = b9611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9611 : (mixedCheck b9611 || distinguishes numericPairs b9611) = true := by
  rw [show mixedCheck b9611 = true from (numericMixedCheck_eq b9611).symm.trans (by decide +kernel : numericMixedCheck b9611 = true), Bool.true_or]

private theorem pass9611 : (mixedCheck b9611 || distinguishes numericPairs b9611 || distinguishes (singletonReturnSignature [32]) b9611) = true := by
  rw [baseline9611, Bool.true_or]

def b9612 : Bucket := ([6171, 386, 1551], [[10, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs9612 : b9612.2.all (fun w => decide (numericShortKey w = b9612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9612 : (mixedCheck b9612 || distinguishes numericPairs b9612) = true := by
  rw [show mixedCheck b9612 = true from (numericMixedCheck_eq b9612).symm.trans (by decide +kernel : numericMixedCheck b9612 = true), Bool.true_or]

private theorem pass9612 : (mixedCheck b9612 || distinguishes numericPairs b9612 || distinguishes (singletonReturnSignature [32]) b9612) = true := by
  rw [baseline9612, Bool.true_or]

def b9613 : Bucket := ([6174, 371, 1420], [[8, 7, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs9613 : b9613.2.all (fun w => decide (numericShortKey w = b9613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9613 : (mixedCheck b9613 || distinguishes numericPairs b9613) = true := by
  rw [show mixedCheck b9613 = true from (numericMixedCheck_eq b9613).symm.trans (by decide +kernel : numericMixedCheck b9613 = true), Bool.true_or]

private theorem pass9613 : (mixedCheck b9613 || distinguishes numericPairs b9613 || distinguishes (singletonReturnSignature [32]) b9613) = true := by
  rw [baseline9613, Bool.true_or]

def b9614 : Bucket := ([6174, 386, 1529], [[10, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9614 : b9614.2.all (fun w => decide (numericShortKey w = b9614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9614 : (mixedCheck b9614 || distinguishes numericPairs b9614) = true := by
  rw [show mixedCheck b9614 = true from (numericMixedCheck_eq b9614).symm.trans (by decide +kernel : numericMixedCheck b9614 = true), Bool.true_or]

private theorem pass9614 : (mixedCheck b9614 || distinguishes numericPairs b9614 || distinguishes (singletonReturnSignature [32]) b9614) = true := by
  rw [baseline9614, Bool.true_or]

def b9615 : Bucket := ([6174, 391, 1543], [[8, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9615 : b9615.2.all (fun w => decide (numericShortKey w = b9615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9615 : (mixedCheck b9615 || distinguishes numericPairs b9615) = true := by
  rw [show mixedCheck b9615 = true from (numericMixedCheck_eq b9615).symm.trans (by decide +kernel : numericMixedCheck b9615 = true), Bool.true_or]

private theorem pass9615 : (mixedCheck b9615 || distinguishes numericPairs b9615 || distinguishes (singletonReturnSignature [32]) b9615) = true := by
  rw [baseline9615, Bool.true_or]

def b9616 : Bucket := ([6174, 394, 1567], [[8, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9616 : b9616.2.all (fun w => decide (numericShortKey w = b9616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9616 : (mixedCheck b9616 || distinguishes numericPairs b9616) = true := by
  rw [show mixedCheck b9616 = true from (numericMixedCheck_eq b9616).symm.trans (by decide +kernel : numericMixedCheck b9616 = true), Bool.true_or]

private theorem pass9616 : (mixedCheck b9616 || distinguishes numericPairs b9616 || distinguishes (singletonReturnSignature [32]) b9616) = true := by
  rw [baseline9616, Bool.true_or]

def b9617 : Bucket := ([6177, 381, 1504], [[8, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9617 : b9617.2.all (fun w => decide (numericShortKey w = b9617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9617 : (mixedCheck b9617 || distinguishes numericPairs b9617) = true := by
  rw [show mixedCheck b9617 = true from (numericMixedCheck_eq b9617).symm.trans (by decide +kernel : numericMixedCheck b9617 = true), Bool.true_or]

private theorem pass9617 : (mixedCheck b9617 || distinguishes numericPairs b9617 || distinguishes (singletonReturnSignature [32]) b9617) = true := by
  rw [baseline9617, Bool.true_or]

def b9618 : Bucket := ([6177, 399, 1619], [[10, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9618 : b9618.2.all (fun w => decide (numericShortKey w = b9618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9618 : (mixedCheck b9618 || distinguishes numericPairs b9618) = true := by
  rw [show mixedCheck b9618 = true from (numericMixedCheck_eq b9618).symm.trans (by decide +kernel : numericMixedCheck b9618 = true), Bool.true_or]

private theorem pass9618 : (mixedCheck b9618 || distinguishes numericPairs b9618 || distinguishes (singletonReturnSignature [32]) b9618) = true := by
  rw [baseline9618, Bool.true_or]

def b9619 : Bucket := ([6177, 402, 1612], [[10, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9619 : b9619.2.all (fun w => decide (numericShortKey w = b9619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9619 : (mixedCheck b9619 || distinguishes numericPairs b9619) = true := by
  rw [show mixedCheck b9619 = true from (numericMixedCheck_eq b9619).symm.trans (by decide +kernel : numericMixedCheck b9619 = true), Bool.true_or]

private theorem pass9619 : (mixedCheck b9619 || distinguishes numericPairs b9619 || distinguishes (singletonReturnSignature [32]) b9619) = true := by
  rw [baseline9619, Bool.true_or]

def b9620 : Bucket := ([6178, 375, 1442], [[7, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9620 : b9620.2.all (fun w => decide (numericShortKey w = b9620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9620 : (mixedCheck b9620 || distinguishes numericPairs b9620) = true := by
  rw [show mixedCheck b9620 = true from (numericMixedCheck_eq b9620).symm.trans (by decide +kernel : numericMixedCheck b9620 = true), Bool.true_or]

private theorem pass9620 : (mixedCheck b9620 || distinguishes numericPairs b9620 || distinguishes (singletonReturnSignature [32]) b9620) = true := by
  rw [baseline9620, Bool.true_or]

def b9621 : Bucket := ([6179, 381, 1488], [[8, 7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9621 : b9621.2.all (fun w => decide (numericShortKey w = b9621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9621 : (mixedCheck b9621 || distinguishes numericPairs b9621) = true := by
  rw [show mixedCheck b9621 = true from (numericMixedCheck_eq b9621).symm.trans (by decide +kernel : numericMixedCheck b9621 = true), Bool.true_or]

private theorem pass9621 : (mixedCheck b9621 || distinguishes numericPairs b9621 || distinguishes (singletonReturnSignature [32]) b9621) = true := by
  rw [baseline9621, Bool.true_or]

def b9622 : Bucket := ([6179, 384, 1522], [[8, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9622 : b9622.2.all (fun w => decide (numericShortKey w = b9622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9622 : (mixedCheck b9622 || distinguishes numericPairs b9622) = true := by
  rw [show mixedCheck b9622 = true from (numericMixedCheck_eq b9622).symm.trans (by decide +kernel : numericMixedCheck b9622 = true), Bool.true_or]

private theorem pass9622 : (mixedCheck b9622 || distinguishes numericPairs b9622 || distinguishes (singletonReturnSignature [32]) b9622) = true := by
  rw [baseline9622, Bool.true_or]

def b9623 : Bucket := ([6180, 382, 1512], [[9, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9623 : b9623.2.all (fun w => decide (numericShortKey w = b9623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9623 : (mixedCheck b9623 || distinguishes numericPairs b9623) = true := by
  rw [show mixedCheck b9623 = true from (numericMixedCheck_eq b9623).symm.trans (by decide +kernel : numericMixedCheck b9623 = true), Bool.true_or]

private theorem pass9623 : (mixedCheck b9623 || distinguishes numericPairs b9623 || distinguishes (singletonReturnSignature [32]) b9623) = true := by
  rw [baseline9623, Bool.true_or]

def b9624 : Bucket := ([6180, 385, 1535], [[9, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9624 : b9624.2.all (fun w => decide (numericShortKey w = b9624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9624 : (mixedCheck b9624 || distinguishes numericPairs b9624) = true := by
  rw [show mixedCheck b9624 = true from (numericMixedCheck_eq b9624).symm.trans (by decide +kernel : numericMixedCheck b9624 = true), Bool.true_or]

private theorem pass9624 : (mixedCheck b9624 || distinguishes numericPairs b9624 || distinguishes (singletonReturnSignature [32]) b9624) = true := by
  rw [baseline9624, Bool.true_or]

def b9625 : Bucket := ([6181, 377, 1466], [[8, 7, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9625 : b9625.2.all (fun w => decide (numericShortKey w = b9625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9625 : (mixedCheck b9625 || distinguishes numericPairs b9625) = true := by
  rw [show mixedCheck b9625 = true from (numericMixedCheck_eq b9625).symm.trans (by decide +kernel : numericMixedCheck b9625 = true), Bool.true_or]

private theorem pass9625 : (mixedCheck b9625 || distinguishes numericPairs b9625 || distinguishes (singletonReturnSignature [32]) b9625) = true := by
  rw [baseline9625, Bool.true_or]

def b9626 : Bucket := ([6181, 387, 1553], [[10, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9626 : b9626.2.all (fun w => decide (numericShortKey w = b9626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9626 : (mixedCheck b9626 || distinguishes numericPairs b9626) = true := by
  rw [show mixedCheck b9626 = true from (numericMixedCheck_eq b9626).symm.trans (by decide +kernel : numericMixedCheck b9626 = true), Bool.true_or]

private theorem pass9626 : (mixedCheck b9626 || distinguishes numericPairs b9626 || distinguishes (singletonReturnSignature [32]) b9626) = true := by
  rw [baseline9626, Bool.true_or]

def b9627 : Bucket := ([6181, 404, 1669], [[11, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9627 : b9627.2.all (fun w => decide (numericShortKey w = b9627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9627 : (mixedCheck b9627 || distinguishes numericPairs b9627) = true := by
  rw [show mixedCheck b9627 = true from (numericMixedCheck_eq b9627).symm.trans (by decide +kernel : numericMixedCheck b9627 = true), Bool.true_or]

private theorem pass9627 : (mixedCheck b9627 || distinguishes numericPairs b9627 || distinguishes (singletonReturnSignature [32]) b9627) = true := by
  rw [baseline9627, Bool.true_or]

def b9628 : Bucket := ([6181, 409, 1679], [[12, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9628 : b9628.2.all (fun w => decide (numericShortKey w = b9628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9628 : (mixedCheck b9628 || distinguishes numericPairs b9628) = true := by
  rw [show mixedCheck b9628 = true from (numericMixedCheck_eq b9628).symm.trans (by decide +kernel : numericMixedCheck b9628 = true), Bool.true_or]

private theorem pass9628 : (mixedCheck b9628 || distinguishes numericPairs b9628 || distinguishes (singletonReturnSignature [32]) b9628) = true := by
  rw [baseline9628, Bool.true_or]

def b9629 : Bucket := ([6182, 395, 1608], [[10, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9629 : b9629.2.all (fun w => decide (numericShortKey w = b9629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9629 : (mixedCheck b9629 || distinguishes numericPairs b9629) = true := by
  rw [show mixedCheck b9629 = true from (numericMixedCheck_eq b9629).symm.trans (by decide +kernel : numericMixedCheck b9629 = true), Bool.true_or]

private theorem pass9629 : (mixedCheck b9629 || distinguishes numericPairs b9629 || distinguishes (singletonReturnSignature [32]) b9629) = true := by
  rw [baseline9629, Bool.true_or]

def b9630 : Bucket := ([6183, 379, 1492], [[9, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9630 : b9630.2.all (fun w => decide (numericShortKey w = b9630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9630 : (mixedCheck b9630 || distinguishes numericPairs b9630) = true := by
  rw [show mixedCheck b9630 = true from (numericMixedCheck_eq b9630).symm.trans (by decide +kernel : numericMixedCheck b9630 = true), Bool.true_or]

private theorem pass9630 : (mixedCheck b9630 || distinguishes numericPairs b9630 || distinguishes (singletonReturnSignature [32]) b9630) = true := by
  rw [baseline9630, Bool.true_or]

def b9631 : Bucket := ([6184, 368, 1387], [[8, 7, 6, 5, 3, 3, 2, 2, 1]])

private theorem hs9631 : b9631.2.all (fun w => decide (numericShortKey w = b9631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9631 : (mixedCheck b9631 || distinguishes numericPairs b9631) = true := by
  rw [show mixedCheck b9631 = true from (numericMixedCheck_eq b9631).symm.trans (by decide +kernel : numericMixedCheck b9631 = true), Bool.true_or]

private theorem pass9631 : (mixedCheck b9631 || distinguishes numericPairs b9631 || distinguishes (singletonReturnSignature [32]) b9631) = true := by
  rw [baseline9631, Bool.true_or]

def b9632 : Bucket := ([6185, 384, 1496], [[9, 9, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9632 : b9632.2.all (fun w => decide (numericShortKey w = b9632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9632 : (mixedCheck b9632 || distinguishes numericPairs b9632) = true := by
  rw [show mixedCheck b9632 = true from (numericMixedCheck_eq b9632).symm.trans (by decide +kernel : numericMixedCheck b9632 = true), Bool.true_or]

private theorem pass9632 : (mixedCheck b9632 || distinguishes numericPairs b9632 || distinguishes (singletonReturnSignature [32]) b9632) = true := by
  rw [baseline9632, Bool.true_or]

def b9633 : Bucket := ([6185, 393, 1561], [[8, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9633 : b9633.2.all (fun w => decide (numericShortKey w = b9633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9633 : (mixedCheck b9633 || distinguishes numericPairs b9633) = true := by
  rw [show mixedCheck b9633 = true from (numericMixedCheck_eq b9633).symm.trans (by decide +kernel : numericMixedCheck b9633 = true), Bool.true_or]

private theorem pass9633 : (mixedCheck b9633 || distinguishes numericPairs b9633 || distinguishes (singletonReturnSignature [32]) b9633) = true := by
  rw [baseline9633, Bool.true_or]

def b9634 : Bucket := ([6186, 371, 1412], [[8, 7, 7, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs9634 : b9634.2.all (fun w => decide (numericShortKey w = b9634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9634 : (mixedCheck b9634 || distinguishes numericPairs b9634) = true := by
  rw [show mixedCheck b9634 = true from (numericMixedCheck_eq b9634).symm.trans (by decide +kernel : numericMixedCheck b9634 = true), Bool.true_or]

private theorem pass9634 : (mixedCheck b9634 || distinguishes numericPairs b9634 || distinguishes (singletonReturnSignature [32]) b9634) = true := by
  rw [baseline9634, Bool.true_or]

def b9635 : Bucket := ([6187, 387, 1526], [[8, 8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9635 : b9635.2.all (fun w => decide (numericShortKey w = b9635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9635 : (mixedCheck b9635 || distinguishes numericPairs b9635) = true := by
  rw [show mixedCheck b9635 = true from (numericMixedCheck_eq b9635).symm.trans (by decide +kernel : numericMixedCheck b9635 = true), Bool.true_or]

private theorem pass9635 : (mixedCheck b9635 || distinguishes numericPairs b9635 || distinguishes (singletonReturnSignature [32]) b9635) = true := by
  rw [baseline9635, Bool.true_or]

def b9636 : Bucket := ([6189, 377, 1451], [[7, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9636 : b9636.2.all (fun w => decide (numericShortKey w = b9636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9636 : (mixedCheck b9636 || distinguishes numericPairs b9636) = true := by
  rw [show mixedCheck b9636 = true from (numericMixedCheck_eq b9636).symm.trans (by decide +kernel : numericMixedCheck b9636 = true), Bool.true_or]

private theorem pass9636 : (mixedCheck b9636 || distinguishes numericPairs b9636 || distinguishes (singletonReturnSignature [32]) b9636) = true := by
  rw [baseline9636, Bool.true_or]

def b9637 : Bucket := ([6190, 378, 1486], [[9, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9637 : b9637.2.all (fun w => decide (numericShortKey w = b9637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9637 : (mixedCheck b9637 || distinguishes numericPairs b9637) = true := by
  rw [show mixedCheck b9637 = true from (numericMixedCheck_eq b9637).symm.trans (by decide +kernel : numericMixedCheck b9637 = true), Bool.true_or]

private theorem pass9637 : (mixedCheck b9637 || distinguishes numericPairs b9637 || distinguishes (singletonReturnSignature [32]) b9637) = true := by
  rw [baseline9637, Bool.true_or]

def b9638 : Bucket := ([6190, 397, 1622], [[10, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9638 : b9638.2.all (fun w => decide (numericShortKey w = b9638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9638 : (mixedCheck b9638 || distinguishes numericPairs b9638) = true := by
  rw [show mixedCheck b9638 = true from (numericMixedCheck_eq b9638).symm.trans (by decide +kernel : numericMixedCheck b9638 = true), Bool.true_or]

private theorem pass9638 : (mixedCheck b9638 || distinguishes numericPairs b9638 || distinguishes (singletonReturnSignature [32]) b9638) = true := by
  rw [baseline9638, Bool.true_or]

def b9639 : Bucket := ([6190, 399, 1630], [[11, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9639 : b9639.2.all (fun w => decide (numericShortKey w = b9639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9639 : (mixedCheck b9639 || distinguishes numericPairs b9639) = true := by
  rw [show mixedCheck b9639 = true from (numericMixedCheck_eq b9639).symm.trans (by decide +kernel : numericMixedCheck b9639 = true), Bool.true_or]

private theorem pass9639 : (mixedCheck b9639 || distinguishes numericPairs b9639 || distinguishes (singletonReturnSignature [32]) b9639) = true := by
  rw [baseline9639, Bool.true_or]

def b9640 : Bucket := ([6191, 373, 1454], [[9, 6, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs9640 : b9640.2.all (fun w => decide (numericShortKey w = b9640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9640 : (mixedCheck b9640 || distinguishes numericPairs b9640) = true := by
  rw [show mixedCheck b9640 = true from (numericMixedCheck_eq b9640).symm.trans (by decide +kernel : numericMixedCheck b9640 = true), Bool.true_or]

private theorem pass9640 : (mixedCheck b9640 || distinguishes numericPairs b9640 || distinguishes (singletonReturnSignature [32]) b9640) = true := by
  rw [baseline9640, Bool.true_or]

def b9641 : Bucket := ([6193, 385, 1505], [[8, 8, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9641 : b9641.2.all (fun w => decide (numericShortKey w = b9641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9641 : (mixedCheck b9641 || distinguishes numericPairs b9641) = true := by
  rw [show mixedCheck b9641 = true from (numericMixedCheck_eq b9641).symm.trans (by decide +kernel : numericMixedCheck b9641 = true), Bool.true_or]

private theorem pass9641 : (mixedCheck b9641 || distinguishes numericPairs b9641 || distinguishes (singletonReturnSignature [32]) b9641) = true := by
  rw [baseline9641, Bool.true_or]

def b9642 : Bucket := ([6194, 370, 1430], [[9, 6, 5, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs9642 : b9642.2.all (fun w => decide (numericShortKey w = b9642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9642 : (mixedCheck b9642 || distinguishes numericPairs b9642) = true := by
  rw [show mixedCheck b9642 = true from (numericMixedCheck_eq b9642).symm.trans (by decide +kernel : numericMixedCheck b9642 = true), Bool.true_or]

private theorem pass9642 : (mixedCheck b9642 || distinguishes numericPairs b9642 || distinguishes (singletonReturnSignature [32]) b9642) = true := by
  rw [baseline9642, Bool.true_or]

def b9643 : Bucket := ([6194, 383, 1511], [[8, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9643 : b9643.2.all (fun w => decide (numericShortKey w = b9643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9643 : (mixedCheck b9643 || distinguishes numericPairs b9643) = true := by
  rw [show mixedCheck b9643 = true from (numericMixedCheck_eq b9643).symm.trans (by decide +kernel : numericMixedCheck b9643 = true), Bool.true_or]

private theorem pass9643 : (mixedCheck b9643 || distinguishes numericPairs b9643 || distinguishes (singletonReturnSignature [32]) b9643) = true := by
  rw [baseline9643, Bool.true_or]

def b9644 : Bucket := ([6194, 385, 1511], [[9, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9644 : b9644.2.all (fun w => decide (numericShortKey w = b9644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9644 : (mixedCheck b9644 || distinguishes numericPairs b9644) = true := by
  rw [show mixedCheck b9644 = true from (numericMixedCheck_eq b9644).symm.trans (by decide +kernel : numericMixedCheck b9644 = true), Bool.true_or]

private theorem pass9644 : (mixedCheck b9644 || distinguishes numericPairs b9644 || distinguishes (singletonReturnSignature [32]) b9644) = true := by
  rw [baseline9644, Bool.true_or]

def b9645 : Bucket := ([6195, 391, 1562], [[9, 8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9645 : b9645.2.all (fun w => decide (numericShortKey w = b9645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9645 : (mixedCheck b9645 || distinguishes numericPairs b9645) = true := by
  rw [show mixedCheck b9645 = true from (numericMixedCheck_eq b9645).symm.trans (by decide +kernel : numericMixedCheck b9645 = true), Bool.true_or]

private theorem pass9645 : (mixedCheck b9645 || distinguishes numericPairs b9645 || distinguishes (singletonReturnSignature [32]) b9645) = true := by
  rw [baseline9645, Bool.true_or]

def b9646 : Bucket := ([6196, 373, 1447], [[9, 7, 5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs9646 : b9646.2.all (fun w => decide (numericShortKey w = b9646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9646 : (mixedCheck b9646 || distinguishes numericPairs b9646) = true := by
  rw [show mixedCheck b9646 = true from (numericMixedCheck_eq b9646).symm.trans (by decide +kernel : numericMixedCheck b9646 = true), Bool.true_or]

private theorem pass9646 : (mixedCheck b9646 || distinguishes numericPairs b9646 || distinguishes (singletonReturnSignature [32]) b9646) = true := by
  rw [baseline9646, Bool.true_or]

def b9647 : Bucket := ([6199, 376, 1461], [[8, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9647 : b9647.2.all (fun w => decide (numericShortKey w = b9647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9647 : (mixedCheck b9647 || distinguishes numericPairs b9647) = true := by
  rw [show mixedCheck b9647 = true from (numericMixedCheck_eq b9647).symm.trans (by decide +kernel : numericMixedCheck b9647 = true), Bool.true_or]

private theorem pass9647 : (mixedCheck b9647 || distinguishes numericPairs b9647 || distinguishes (singletonReturnSignature [32]) b9647) = true := by
  rw [baseline9647, Bool.true_or]

def b9648 : Bucket := ([6199, 383, 1507], [[8, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9648 : b9648.2.all (fun w => decide (numericShortKey w = b9648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9648 : (mixedCheck b9648 || distinguishes numericPairs b9648) = true := by
  rw [show mixedCheck b9648 = true from (numericMixedCheck_eq b9648).symm.trans (by decide +kernel : numericMixedCheck b9648 = true), Bool.true_or]

private theorem pass9648 : (mixedCheck b9648 || distinguishes numericPairs b9648 || distinguishes (singletonReturnSignature [32]) b9648) = true := by
  rw [baseline9648, Bool.true_or]

def b9649 : Bucket := ([6199, 385, 1520], [[9, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9649 : b9649.2.all (fun w => decide (numericShortKey w = b9649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9649 : (mixedCheck b9649 || distinguishes numericPairs b9649) = true := by
  rw [show mixedCheck b9649 = true from (numericMixedCheck_eq b9649).symm.trans (by decide +kernel : numericMixedCheck b9649 = true), Bool.true_or]

private theorem pass9649 : (mixedCheck b9649 || distinguishes numericPairs b9649 || distinguishes (singletonReturnSignature [32]) b9649) = true := by
  rw [baseline9649, Bool.true_or]

def b9650 : Bucket := ([6200, 383, 1515], [[9, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9650 : b9650.2.all (fun w => decide (numericShortKey w = b9650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9650 : (mixedCheck b9650 || distinguishes numericPairs b9650) = true := by
  rw [show mixedCheck b9650 = true from (numericMixedCheck_eq b9650).symm.trans (by decide +kernel : numericMixedCheck b9650 = true), Bool.true_or]

private theorem pass9650 : (mixedCheck b9650 || distinguishes numericPairs b9650 || distinguishes (singletonReturnSignature [32]) b9650) = true := by
  rw [baseline9650, Bool.true_or]

def b9651 : Bucket := ([6200, 389, 1541], [[8, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9651 : b9651.2.all (fun w => decide (numericShortKey w = b9651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9651 : (mixedCheck b9651 || distinguishes numericPairs b9651) = true := by
  rw [show mixedCheck b9651 = true from (numericMixedCheck_eq b9651).symm.trans (by decide +kernel : numericMixedCheck b9651 = true), Bool.true_or]

private theorem pass9651 : (mixedCheck b9651 || distinguishes numericPairs b9651 || distinguishes (singletonReturnSignature [32]) b9651) = true := by
  rw [baseline9651, Bool.true_or]

def b9652 : Bucket := ([6200, 395, 1580], [[10, 9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9652 : b9652.2.all (fun w => decide (numericShortKey w = b9652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9652 : (mixedCheck b9652 || distinguishes numericPairs b9652) = true := by
  rw [show mixedCheck b9652 = true from (numericMixedCheck_eq b9652).symm.trans (by decide +kernel : numericMixedCheck b9652 = true), Bool.true_or]

private theorem pass9652 : (mixedCheck b9652 || distinguishes numericPairs b9652 || distinguishes (singletonReturnSignature [32]) b9652) = true := by
  rw [baseline9652, Bool.true_or]

def b9653 : Bucket := ([6201, 385, 1535], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9653 : b9653.2.all (fun w => decide (numericShortKey w = b9653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9653 : (mixedCheck b9653 || distinguishes numericPairs b9653) = true := by
  rw [show mixedCheck b9653 = true from (numericMixedCheck_eq b9653).symm.trans (by decide +kernel : numericMixedCheck b9653 = true), Bool.true_or]

private theorem pass9653 : (mixedCheck b9653 || distinguishes numericPairs b9653 || distinguishes (singletonReturnSignature [32]) b9653) = true := by
  rw [baseline9653, Bool.true_or]

def b9654 : Bucket := ([6201, 407, 1687], [[12, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9654 : b9654.2.all (fun w => decide (numericShortKey w = b9654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9654 : (mixedCheck b9654 || distinguishes numericPairs b9654) = true := by
  rw [show mixedCheck b9654 = true from (numericMixedCheck_eq b9654).symm.trans (by decide +kernel : numericMixedCheck b9654 = true), Bool.true_or]

private theorem pass9654 : (mixedCheck b9654 || distinguishes numericPairs b9654 || distinguishes (singletonReturnSignature [32]) b9654) = true := by
  rw [baseline9654, Bool.true_or]

def b9655 : Bucket := ([6202, 386, 1510], [[9, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9655 : b9655.2.all (fun w => decide (numericShortKey w = b9655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9655 : (mixedCheck b9655 || distinguishes numericPairs b9655) = true := by
  rw [show mixedCheck b9655 = true from (numericMixedCheck_eq b9655).symm.trans (by decide +kernel : numericMixedCheck b9655 = true), Bool.true_or]

private theorem pass9655 : (mixedCheck b9655 || distinguishes numericPairs b9655 || distinguishes (singletonReturnSignature [32]) b9655) = true := by
  rw [baseline9655, Bool.true_or]

def b9656 : Bucket := ([6203, 376, 1456], [[8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9656 : b9656.2.all (fun w => decide (numericShortKey w = b9656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9656 : (mixedCheck b9656 || distinguishes numericPairs b9656) = true := by
  rw [show mixedCheck b9656 = true from (numericMixedCheck_eq b9656).symm.trans (by decide +kernel : numericMixedCheck b9656 = true), Bool.true_or]

private theorem pass9656 : (mixedCheck b9656 || distinguishes numericPairs b9656 || distinguishes (singletonReturnSignature [32]) b9656) = true := by
  rw [baseline9656, Bool.true_or]

def b9657 : Bucket := ([6203, 384, 1497], [[7, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9657 : b9657.2.all (fun w => decide (numericShortKey w = b9657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9657 : (mixedCheck b9657 || distinguishes numericPairs b9657) = true := by
  rw [show mixedCheck b9657 = true from (numericMixedCheck_eq b9657).symm.trans (by decide +kernel : numericMixedCheck b9657 = true), Bool.true_or]

private theorem pass9657 : (mixedCheck b9657 || distinguishes numericPairs b9657 || distinguishes (singletonReturnSignature [32]) b9657) = true := by
  rw [baseline9657, Bool.true_or]

def b9658 : Bucket := ([6204, 384, 1514], [[8, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9658 : b9658.2.all (fun w => decide (numericShortKey w = b9658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9658 : (mixedCheck b9658 || distinguishes numericPairs b9658) = true := by
  rw [show mixedCheck b9658 = true from (numericMixedCheck_eq b9658).symm.trans (by decide +kernel : numericMixedCheck b9658 = true), Bool.true_or]

private theorem pass9658 : (mixedCheck b9658 || distinguishes numericPairs b9658 || distinguishes (singletonReturnSignature [32]) b9658) = true := by
  rw [baseline9658, Bool.true_or]

def b9659 : Bucket := ([6204, 405, 1663], [[11, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9659 : b9659.2.all (fun w => decide (numericShortKey w = b9659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9659 : (mixedCheck b9659 || distinguishes numericPairs b9659) = true := by
  rw [show mixedCheck b9659 = true from (numericMixedCheck_eq b9659).symm.trans (by decide +kernel : numericMixedCheck b9659 = true), Bool.true_or]

private theorem pass9659 : (mixedCheck b9659 || distinguishes numericPairs b9659 || distinguishes (singletonReturnSignature [32]) b9659) = true := by
  rw [baseline9659, Bool.true_or]

def b9660 : Bucket := ([6205, 377, 1483], [[9, 6, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9660 : b9660.2.all (fun w => decide (numericShortKey w = b9660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9660 : (mixedCheck b9660 || distinguishes numericPairs b9660) = true := by
  rw [show mixedCheck b9660 = true from (numericMixedCheck_eq b9660).symm.trans (by decide +kernel : numericMixedCheck b9660 = true), Bool.true_or]

private theorem pass9660 : (mixedCheck b9660 || distinguishes numericPairs b9660 || distinguishes (singletonReturnSignature [32]) b9660) = true := by
  rw [baseline9660, Bool.true_or]

def b9661 : Bucket := ([6206, 390, 1531], [[8, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9661 : b9661.2.all (fun w => decide (numericShortKey w = b9661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9661 : (mixedCheck b9661 || distinguishes numericPairs b9661) = true := by
  rw [show mixedCheck b9661 = true from (numericMixedCheck_eq b9661).symm.trans (by decide +kernel : numericMixedCheck b9661 = true), Bool.true_or]

private theorem pass9661 : (mixedCheck b9661 || distinguishes numericPairs b9661 || distinguishes (singletonReturnSignature [32]) b9661) = true := by
  rw [baseline9661, Bool.true_or]

def b9662 : Bucket := ([6207, 379, 1462], [[9, 8, 6, 3, 3, 3, 2, 2, 1]])

private theorem hs9662 : b9662.2.all (fun w => decide (numericShortKey w = b9662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9662 : (mixedCheck b9662 || distinguishes numericPairs b9662) = true := by
  rw [show mixedCheck b9662 = true from (numericMixedCheck_eq b9662).symm.trans (by decide +kernel : numericMixedCheck b9662 = true), Bool.true_or]

private theorem pass9662 : (mixedCheck b9662 || distinguishes numericPairs b9662 || distinguishes (singletonReturnSignature [32]) b9662) = true := by
  rw [baseline9662, Bool.true_or]

def b9663 : Bucket := ([6207, 398, 1594], [[10, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9663 : b9663.2.all (fun w => decide (numericShortKey w = b9663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9663 : (mixedCheck b9663 || distinguishes numericPairs b9663) = true := by
  rw [show mixedCheck b9663 = true from (numericMixedCheck_eq b9663).symm.trans (by decide +kernel : numericMixedCheck b9663 = true), Bool.true_or]

private theorem pass9663 : (mixedCheck b9663 || distinguishes numericPairs b9663 || distinguishes (singletonReturnSignature [32]) b9663) = true := by
  rw [baseline9663, Bool.true_or]

def b9664 : Bucket := ([6208, 404, 1672], [[11, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9664 : b9664.2.all (fun w => decide (numericShortKey w = b9664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9664 : (mixedCheck b9664 || distinguishes numericPairs b9664) = true := by
  rw [show mixedCheck b9664 = true from (numericMixedCheck_eq b9664).symm.trans (by decide +kernel : numericMixedCheck b9664 = true), Bool.true_or]

private theorem pass9664 : (mixedCheck b9664 || distinguishes numericPairs b9664 || distinguishes (singletonReturnSignature [32]) b9664) = true := by
  rw [baseline9664, Bool.true_or]

def b9665 : Bucket := ([6209, 377, 1465], [[8, 7, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9665 : b9665.2.all (fun w => decide (numericShortKey w = b9665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9665 : (mixedCheck b9665 || distinguishes numericPairs b9665) = true := by
  rw [show mixedCheck b9665 = true from (numericMixedCheck_eq b9665).symm.trans (by decide +kernel : numericMixedCheck b9665 = true), Bool.true_or]

private theorem pass9665 : (mixedCheck b9665 || distinguishes numericPairs b9665 || distinguishes (singletonReturnSignature [32]) b9665) = true := by
  rw [baseline9665, Bool.true_or]

def b9666 : Bucket := ([6209, 397, 1625], [[11, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9666 : b9666.2.all (fun w => decide (numericShortKey w = b9666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9666 : (mixedCheck b9666 || distinguishes numericPairs b9666) = true := by
  rw [show mixedCheck b9666 = true from (numericMixedCheck_eq b9666).symm.trans (by decide +kernel : numericMixedCheck b9666 = true), Bool.true_or]

private theorem pass9666 : (mixedCheck b9666 || distinguishes numericPairs b9666 || distinguishes (singletonReturnSignature [32]) b9666) = true := by
  rw [baseline9666, Bool.true_or]

def b9667 : Bucket := ([6211, 381, 1488], [[9, 6, 6, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs9667 : b9667.2.all (fun w => decide (numericShortKey w = b9667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9667 : (mixedCheck b9667 || distinguishes numericPairs b9667) = true := by
  rw [show mixedCheck b9667 = true from (numericMixedCheck_eq b9667).symm.trans (by decide +kernel : numericMixedCheck b9667 = true), Bool.true_or]

private theorem pass9667 : (mixedCheck b9667 || distinguishes numericPairs b9667 || distinguishes (singletonReturnSignature [32]) b9667) = true := by
  rw [baseline9667, Bool.true_or]

def b9668 : Bucket := ([6211, 393, 1568], [[10, 9, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9668 : b9668.2.all (fun w => decide (numericShortKey w = b9668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9668 : (mixedCheck b9668 || distinguishes numericPairs b9668) = true := by
  rw [show mixedCheck b9668 = true from (numericMixedCheck_eq b9668).symm.trans (by decide +kernel : numericMixedCheck b9668 = true), Bool.true_or]

private theorem pass9668 : (mixedCheck b9668 || distinguishes numericPairs b9668 || distinguishes (singletonReturnSignature [32]) b9668) = true := by
  rw [baseline9668, Bool.true_or]

def b9669 : Bucket := ([6211, 398, 1627], [[10, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9669 : b9669.2.all (fun w => decide (numericShortKey w = b9669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9669 : (mixedCheck b9669 || distinguishes numericPairs b9669) = true := by
  rw [show mixedCheck b9669 = true from (numericMixedCheck_eq b9669).symm.trans (by decide +kernel : numericMixedCheck b9669 = true), Bool.true_or]

private theorem pass9669 : (mixedCheck b9669 || distinguishes numericPairs b9669 || distinguishes (singletonReturnSignature [32]) b9669) = true := by
  rw [baseline9669, Bool.true_or]

def b9670 : Bucket := ([6211, 406, 1679], [[11, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9670 : b9670.2.all (fun w => decide (numericShortKey w = b9670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9670 : (mixedCheck b9670 || distinguishes numericPairs b9670) = true := by
  rw [show mixedCheck b9670 = true from (numericMixedCheck_eq b9670).symm.trans (by decide +kernel : numericMixedCheck b9670 = true), Bool.true_or]

private theorem pass9670 : (mixedCheck b9670 || distinguishes numericPairs b9670 || distinguishes (singletonReturnSignature [32]) b9670) = true := by
  rw [baseline9670, Bool.true_or]

def b9671 : Bucket := ([6214, 410, 1710], [[12, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9671 : b9671.2.all (fun w => decide (numericShortKey w = b9671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9671 : (mixedCheck b9671 || distinguishes numericPairs b9671) = true := by
  rw [show mixedCheck b9671 = true from (numericMixedCheck_eq b9671).symm.trans (by decide +kernel : numericMixedCheck b9671 = true), Bool.true_or]

private theorem pass9671 : (mixedCheck b9671 || distinguishes numericPairs b9671 || distinguishes (singletonReturnSignature [32]) b9671) = true := by
  rw [baseline9671, Bool.true_or]

def b9672 : Bucket := ([6215, 375, 1450], [[8, 7, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs9672 : b9672.2.all (fun w => decide (numericShortKey w = b9672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9672 : (mixedCheck b9672 || distinguishes numericPairs b9672) = true := by
  rw [show mixedCheck b9672 = true from (numericMixedCheck_eq b9672).symm.trans (by decide +kernel : numericMixedCheck b9672 = true), Bool.true_or]

private theorem pass9672 : (mixedCheck b9672 || distinguishes numericPairs b9672 || distinguishes (singletonReturnSignature [32]) b9672) = true := by
  rw [baseline9672, Bool.true_or]

def b9673 : Bucket := ([6215, 386, 1508], [[9, 9, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9673 : b9673.2.all (fun w => decide (numericShortKey w = b9673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9673 : (mixedCheck b9673 || distinguishes numericPairs b9673) = true := by
  rw [show mixedCheck b9673 = true from (numericMixedCheck_eq b9673).symm.trans (by decide +kernel : numericMixedCheck b9673 = true), Bool.true_or]

private theorem pass9673 : (mixedCheck b9673 || distinguishes numericPairs b9673 || distinguishes (singletonReturnSignature [32]) b9673) = true := by
  rw [baseline9673, Bool.true_or]

def b9674 : Bucket := ([6216, 381, 1486], [[9, 8, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs9674 : b9674.2.all (fun w => decide (numericShortKey w = b9674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9674 : (mixedCheck b9674 || distinguishes numericPairs b9674) = true := by
  rw [show mixedCheck b9674 = true from (numericMixedCheck_eq b9674).symm.trans (by decide +kernel : numericMixedCheck b9674 = true), Bool.true_or]

private theorem pass9674 : (mixedCheck b9674 || distinguishes numericPairs b9674 || distinguishes (singletonReturnSignature [32]) b9674) = true := by
  rw [baseline9674, Bool.true_or]

def b9675 : Bucket := ([6217, 387, 1547], [[10, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9675 : b9675.2.all (fun w => decide (numericShortKey w = b9675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9675 : (mixedCheck b9675 || distinguishes numericPairs b9675) = true := by
  rw [show mixedCheck b9675 = true from (numericMixedCheck_eq b9675).symm.trans (by decide +kernel : numericMixedCheck b9675 = true), Bool.true_or]

private theorem pass9675 : (mixedCheck b9675 || distinguishes numericPairs b9675 || distinguishes (singletonReturnSignature [32]) b9675) = true := by
  rw [baseline9675, Bool.true_or]

def b9676 : Bucket := ([6217, 396, 1584], [[9, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9676 : b9676.2.all (fun w => decide (numericShortKey w = b9676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9676 : (mixedCheck b9676 || distinguishes numericPairs b9676) = true := by
  rw [show mixedCheck b9676 = true from (numericMixedCheck_eq b9676).symm.trans (by decide +kernel : numericMixedCheck b9676 = true), Bool.true_or]

private theorem pass9676 : (mixedCheck b9676 || distinguishes numericPairs b9676 || distinguishes (singletonReturnSignature [32]) b9676) = true := by
  rw [baseline9676, Bool.true_or]

def b9677 : Bucket := ([6218, 402, 1660], [[10, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9677 : b9677.2.all (fun w => decide (numericShortKey w = b9677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9677 : (mixedCheck b9677 || distinguishes numericPairs b9677) = true := by
  rw [show mixedCheck b9677 = true from (numericMixedCheck_eq b9677).symm.trans (by decide +kernel : numericMixedCheck b9677 = true), Bool.true_or]

private theorem pass9677 : (mixedCheck b9677 || distinguishes numericPairs b9677 || distinguishes (singletonReturnSignature [32]) b9677) = true := by
  rw [baseline9677, Bool.true_or]

def b9678 : Bucket := ([6219, 368, 1405], [[8, 7, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs9678 : b9678.2.all (fun w => decide (numericShortKey w = b9678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9678 : (mixedCheck b9678 || distinguishes numericPairs b9678) = true := by
  rw [show mixedCheck b9678 = true from (numericMixedCheck_eq b9678).symm.trans (by decide +kernel : numericMixedCheck b9678 = true), Bool.true_or]

private theorem pass9678 : (mixedCheck b9678 || distinguishes numericPairs b9678 || distinguishes (singletonReturnSignature [32]) b9678) = true := by
  rw [baseline9678, Bool.true_or]

def b9679 : Bucket := ([6219, 397, 1626], [[10, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9679 : b9679.2.all (fun w => decide (numericShortKey w = b9679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9679 : (mixedCheck b9679 || distinguishes numericPairs b9679) = true := by
  rw [show mixedCheck b9679 = true from (numericMixedCheck_eq b9679).symm.trans (by decide +kernel : numericMixedCheck b9679 = true), Bool.true_or]

private theorem pass9679 : (mixedCheck b9679 || distinguishes numericPairs b9679 || distinguishes (singletonReturnSignature [32]) b9679) = true := by
  rw [baseline9679, Bool.true_or]

def b9680 : Bucket := ([6220, 390, 1545], [[8, 8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9680 : b9680.2.all (fun w => decide (numericShortKey w = b9680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9680 : (mixedCheck b9680 || distinguishes numericPairs b9680) = true := by
  rw [show mixedCheck b9680 = true from (numericMixedCheck_eq b9680).symm.trans (by decide +kernel : numericMixedCheck b9680 = true), Bool.true_or]

private theorem pass9680 : (mixedCheck b9680 || distinguishes numericPairs b9680 || distinguishes (singletonReturnSignature [32]) b9680) = true := by
  rw [baseline9680, Bool.true_or]

def b9681 : Bucket := ([6220, 391, 1550], [[10, 8, 4, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9681 : b9681.2.all (fun w => decide (numericShortKey w = b9681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9681 : (mixedCheck b9681 || distinguishes numericPairs b9681) = true := by
  rw [show mixedCheck b9681 = true from (numericMixedCheck_eq b9681).symm.trans (by decide +kernel : numericMixedCheck b9681 = true), Bool.true_or]

private theorem pass9681 : (mixedCheck b9681 || distinguishes numericPairs b9681 || distinguishes (singletonReturnSignature [32]) b9681) = true := by
  rw [baseline9681, Bool.true_or]

def b9682 : Bucket := ([6220, 404, 1636], [[10, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9682 : b9682.2.all (fun w => decide (numericShortKey w = b9682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9682 : (mixedCheck b9682 || distinguishes numericPairs b9682) = true := by
  rw [show mixedCheck b9682 = true from (numericMixedCheck_eq b9682).symm.trans (by decide +kernel : numericMixedCheck b9682 = true), Bool.true_or]

private theorem pass9682 : (mixedCheck b9682 || distinguishes numericPairs b9682 || distinguishes (singletonReturnSignature [32]) b9682) = true := by
  rw [baseline9682, Bool.true_or]

def b9683 : Bucket := ([6221, 377, 1482], [[10, 6, 5, 4, 4, 4, 1, 1, 1, 1], [10, 6, 6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs9683 : b9683.2.all (fun w => decide (numericShortKey w = b9683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9683 : (mixedCheck b9683 || distinguishes numericPairs b9683) = true := by
  rw [show mixedCheck b9683 = true from (numericMixedCheck_eq b9683).symm.trans (by decide +kernel : numericMixedCheck b9683 = true), Bool.true_or]

private theorem pass9683 : (mixedCheck b9683 || distinguishes numericPairs b9683 || distinguishes (singletonReturnSignature [32]) b9683) = true := by
  rw [baseline9683, Bool.true_or]

def b9684 : Bucket := ([6221, 400, 1637], [[11, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9684 : b9684.2.all (fun w => decide (numericShortKey w = b9684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9684 : (mixedCheck b9684 || distinguishes numericPairs b9684) = true := by
  rw [show mixedCheck b9684 = true from (numericMixedCheck_eq b9684).symm.trans (by decide +kernel : numericMixedCheck b9684 = true), Bool.true_or]

private theorem pass9684 : (mixedCheck b9684 || distinguishes numericPairs b9684 || distinguishes (singletonReturnSignature [32]) b9684) = true := by
  rw [baseline9684, Bool.true_or]

def b9685 : Bucket := ([6222, 377, 1475], [[9, 7, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs9685 : b9685.2.all (fun w => decide (numericShortKey w = b9685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9685 : (mixedCheck b9685 || distinguishes numericPairs b9685) = true := by
  rw [show mixedCheck b9685 = true from (numericMixedCheck_eq b9685).symm.trans (by decide +kernel : numericMixedCheck b9685 = true), Bool.true_or]

private theorem pass9685 : (mixedCheck b9685 || distinguishes numericPairs b9685 || distinguishes (singletonReturnSignature [32]) b9685) = true := by
  rw [baseline9685, Bool.true_or]

def b9686 : Bucket := ([6223, 403, 1643], [[10, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9686 : b9686.2.all (fun w => decide (numericShortKey w = b9686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9686 : (mixedCheck b9686 || distinguishes numericPairs b9686) = true := by
  rw [show mixedCheck b9686 = true from (numericMixedCheck_eq b9686).symm.trans (by decide +kernel : numericMixedCheck b9686 = true), Bool.true_or]

private theorem pass9686 : (mixedCheck b9686 || distinguishes numericPairs b9686 || distinguishes (singletonReturnSignature [32]) b9686) = true := by
  rw [baseline9686, Bool.true_or]

def b9687 : Bucket := ([6224, 383, 1507], [[8, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9687 : b9687.2.all (fun w => decide (numericShortKey w = b9687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9687 : (mixedCheck b9687 || distinguishes numericPairs b9687) = true := by
  rw [show mixedCheck b9687 = true from (numericMixedCheck_eq b9687).symm.trans (by decide +kernel : numericMixedCheck b9687 = true), Bool.true_or]

private theorem pass9687 : (mixedCheck b9687 || distinguishes numericPairs b9687 || distinguishes (singletonReturnSignature [32]) b9687) = true := by
  rw [baseline9687, Bool.true_or]

def b9688 : Bucket := ([6224, 409, 1709], [[12, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9688 : b9688.2.all (fun w => decide (numericShortKey w = b9688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9688 : (mixedCheck b9688 || distinguishes numericPairs b9688) = true := by
  rw [show mixedCheck b9688 = true from (numericMixedCheck_eq b9688).symm.trans (by decide +kernel : numericMixedCheck b9688 = true), Bool.true_or]

private theorem pass9688 : (mixedCheck b9688 || distinguishes numericPairs b9688 || distinguishes (singletonReturnSignature [32]) b9688) = true := by
  rw [baseline9688, Bool.true_or]

def b9689 : Bucket := ([6224, 410, 1711], [[12, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9689 : b9689.2.all (fun w => decide (numericShortKey w = b9689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9689 : (mixedCheck b9689 || distinguishes numericPairs b9689) = true := by
  rw [show mixedCheck b9689 = true from (numericMixedCheck_eq b9689).symm.trans (by decide +kernel : numericMixedCheck b9689 = true), Bool.true_or]

private theorem pass9689 : (mixedCheck b9689 || distinguishes numericPairs b9689 || distinguishes (singletonReturnSignature [32]) b9689) = true := by
  rw [baseline9689, Bool.true_or]

def b9690 : Bucket := ([6225, 393, 1561], [[8, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9690 : b9690.2.all (fun w => decide (numericShortKey w = b9690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9690 : (mixedCheck b9690 || distinguishes numericPairs b9690) = true := by
  rw [show mixedCheck b9690 = true from (numericMixedCheck_eq b9690).symm.trans (by decide +kernel : numericMixedCheck b9690 = true), Bool.true_or]

private theorem pass9690 : (mixedCheck b9690 || distinguishes numericPairs b9690 || distinguishes (singletonReturnSignature [32]) b9690) = true := by
  rw [baseline9690, Bool.true_or]

def b9691 : Bucket := ([6226, 368, 1390], [[8, 7, 6, 4, 4, 3, 2, 2, 1]])

private theorem hs9691 : b9691.2.all (fun w => decide (numericShortKey w = b9691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9691 : (mixedCheck b9691 || distinguishes numericPairs b9691) = true := by
  rw [show mixedCheck b9691 = true from (numericMixedCheck_eq b9691).symm.trans (by decide +kernel : numericMixedCheck b9691 = true), Bool.true_or]

private theorem pass9691 : (mixedCheck b9691 || distinguishes numericPairs b9691 || distinguishes (singletonReturnSignature [32]) b9691) = true := by
  rw [baseline9691, Bool.true_or]

def b9692 : Bucket := ([6226, 372, 1424], [[9, 6, 6, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 3, 3, 1, 1, 1]])

private theorem hs9692 : b9692.2.all (fun w => decide (numericShortKey w = b9692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9692 : (mixedCheck b9692 || distinguishes numericPairs b9692) = true := by
  rw [show mixedCheck b9692 = true from (numericMixedCheck_eq b9692).symm.trans (by decide +kernel : numericMixedCheck b9692 = true), Bool.true_or]

private theorem pass9692 : (mixedCheck b9692 || distinguishes numericPairs b9692 || distinguishes (singletonReturnSignature [32]) b9692) = true := by
  rw [baseline9692, Bool.true_or]

def b9693 : Bucket := ([6226, 392, 1565], [[8, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9693 : b9693.2.all (fun w => decide (numericShortKey w = b9693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9693 : (mixedCheck b9693 || distinguishes numericPairs b9693) = true := by
  rw [show mixedCheck b9693 = true from (numericMixedCheck_eq b9693).symm.trans (by decide +kernel : numericMixedCheck b9693 = true), Bool.true_or]

private theorem pass9693 : (mixedCheck b9693 || distinguishes numericPairs b9693 || distinguishes (singletonReturnSignature [32]) b9693) = true := by
  rw [baseline9693, Bool.true_or]

def b9694 : Bucket := ([6227, 387, 1512], [[9, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9694 : b9694.2.all (fun w => decide (numericShortKey w = b9694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9694 : (mixedCheck b9694 || distinguishes numericPairs b9694) = true := by
  rw [show mixedCheck b9694 = true from (numericMixedCheck_eq b9694).symm.trans (by decide +kernel : numericMixedCheck b9694 = true), Bool.true_or]

private theorem pass9694 : (mixedCheck b9694 || distinguishes numericPairs b9694 || distinguishes (singletonReturnSignature [32]) b9694) = true := by
  rw [baseline9694, Bool.true_or]

def b9695 : Bucket := ([6227, 394, 1574], [[8, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9695 : b9695.2.all (fun w => decide (numericShortKey w = b9695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9695 : (mixedCheck b9695 || distinguishes numericPairs b9695) = true := by
  rw [show mixedCheck b9695 = true from (numericMixedCheck_eq b9695).symm.trans (by decide +kernel : numericMixedCheck b9695 = true), Bool.true_or]

private theorem pass9695 : (mixedCheck b9695 || distinguishes numericPairs b9695 || distinguishes (singletonReturnSignature [32]) b9695) = true := by
  rw [baseline9695, Bool.true_or]

def b9696 : Bucket := ([6228, 373, 1451], [[8, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9696 : b9696.2.all (fun w => decide (numericShortKey w = b9696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9696 : (mixedCheck b9696 || distinguishes numericPairs b9696) = true := by
  rw [show mixedCheck b9696 = true from (numericMixedCheck_eq b9696).symm.trans (by decide +kernel : numericMixedCheck b9696 = true), Bool.true_or]

private theorem pass9696 : (mixedCheck b9696 || distinguishes numericPairs b9696 || distinguishes (singletonReturnSignature [32]) b9696) = true := by
  rw [baseline9696, Bool.true_or]

def b9697 : Bucket := ([6229, 388, 1536], [[8, 8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9697 : b9697.2.all (fun w => decide (numericShortKey w = b9697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9697 : (mixedCheck b9697 || distinguishes numericPairs b9697) = true := by
  rw [show mixedCheck b9697 = true from (numericMixedCheck_eq b9697).symm.trans (by decide +kernel : numericMixedCheck b9697 = true), Bool.true_or]

private theorem pass9697 : (mixedCheck b9697 || distinguishes numericPairs b9697 || distinguishes (singletonReturnSignature [32]) b9697) = true := by
  rw [baseline9697, Bool.true_or]

def b9698 : Bucket := ([6230, 366, 1395], [[8, 6, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs9698 : b9698.2.all (fun w => decide (numericShortKey w = b9698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9698 : (mixedCheck b9698 || distinguishes numericPairs b9698) = true := by
  rw [show mixedCheck b9698 = true from (numericMixedCheck_eq b9698).symm.trans (by decide +kernel : numericMixedCheck b9698 = true), Bool.true_or]

private theorem pass9698 : (mixedCheck b9698 || distinguishes numericPairs b9698 || distinguishes (singletonReturnSignature [32]) b9698) = true := by
  rw [baseline9698, Bool.true_or]

def b9699 : Bucket := ([6230, 386, 1506], [[9, 9, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9699 : b9699.2.all (fun w => decide (numericShortKey w = b9699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9699 : (mixedCheck b9699 || distinguishes numericPairs b9699) = true := by
  rw [show mixedCheck b9699 = true from (numericMixedCheck_eq b9699).symm.trans (by decide +kernel : numericMixedCheck b9699 = true), Bool.true_or]

private theorem pass9699 : (mixedCheck b9699 || distinguishes numericPairs b9699 || distinguishes (singletonReturnSignature [32]) b9699) = true := by
  rw [baseline9699, Bool.true_or]

def b9700 : Bucket := ([6230, 390, 1542], [[9, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9700 : b9700.2.all (fun w => decide (numericShortKey w = b9700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9700 : (mixedCheck b9700 || distinguishes numericPairs b9700) = true := by
  rw [show mixedCheck b9700 = true from (numericMixedCheck_eq b9700).symm.trans (by decide +kernel : numericMixedCheck b9700 = true), Bool.true_or]

private theorem pass9700 : (mixedCheck b9700 || distinguishes numericPairs b9700 || distinguishes (singletonReturnSignature [32]) b9700) = true := by
  rw [baseline9700, Bool.true_or]

def b9701 : Bucket := ([6231, 390, 1559], [[8, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9701 : b9701.2.all (fun w => decide (numericShortKey w = b9701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9701 : (mixedCheck b9701 || distinguishes numericPairs b9701) = true := by
  rw [show mixedCheck b9701 = true from (numericMixedCheck_eq b9701).symm.trans (by decide +kernel : numericMixedCheck b9701 = true), Bool.true_or]

private theorem pass9701 : (mixedCheck b9701 || distinguishes numericPairs b9701 || distinguishes (singletonReturnSignature [32]) b9701) = true := by
  rw [baseline9701, Bool.true_or]

def b9702 : Bucket := ([6231, 391, 1559], [[8, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9702 : b9702.2.all (fun w => decide (numericShortKey w = b9702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9702 : (mixedCheck b9702 || distinguishes numericPairs b9702) = true := by
  rw [show mixedCheck b9702 = true from (numericMixedCheck_eq b9702).symm.trans (by decide +kernel : numericMixedCheck b9702 = true), Bool.true_or]

private theorem pass9702 : (mixedCheck b9702 || distinguishes numericPairs b9702 || distinguishes (singletonReturnSignature [32]) b9702) = true := by
  rw [baseline9702, Bool.true_or]

def b9703 : Bucket := ([6232, 378, 1488], [[10, 6, 4, 4, 4, 4, 2, 1, 1, 1], [10, 7, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs9703 : b9703.2.all (fun w => decide (numericShortKey w = b9703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9703 : (mixedCheck b9703 || distinguishes numericPairs b9703) = true := by
  rw [show mixedCheck b9703 = true from (numericMixedCheck_eq b9703).symm.trans (by decide +kernel : numericMixedCheck b9703 = true), Bool.true_or]

private theorem pass9703 : (mixedCheck b9703 || distinguishes numericPairs b9703 || distinguishes (singletonReturnSignature [32]) b9703) = true := by
  rw [baseline9703, Bool.true_or]

def b9704 : Bucket := ([6232, 380, 1490], [[8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9704 : b9704.2.all (fun w => decide (numericShortKey w = b9704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9704 : (mixedCheck b9704 || distinguishes numericPairs b9704) = true := by
  rw [show mixedCheck b9704 = true from (numericMixedCheck_eq b9704).symm.trans (by decide +kernel : numericMixedCheck b9704 = true), Bool.true_or]

private theorem pass9704 : (mixedCheck b9704 || distinguishes numericPairs b9704 || distinguishes (singletonReturnSignature [32]) b9704) = true := by
  rw [baseline9704, Bool.true_or]

def b9705 : Bucket := ([6233, 394, 1568], [[8, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9705 : b9705.2.all (fun w => decide (numericShortKey w = b9705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9705 : (mixedCheck b9705 || distinguishes numericPairs b9705) = true := by
  rw [show mixedCheck b9705 = true from (numericMixedCheck_eq b9705).symm.trans (by decide +kernel : numericMixedCheck b9705 = true), Bool.true_or]

private theorem pass9705 : (mixedCheck b9705 || distinguishes numericPairs b9705 || distinguishes (singletonReturnSignature [32]) b9705) = true := by
  rw [baseline9705, Bool.true_or]

def b9706 : Bucket := ([6234, 389, 1535], [[9, 9, 6, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9706 : b9706.2.all (fun w => decide (numericShortKey w = b9706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9706 : (mixedCheck b9706 || distinguishes numericPairs b9706) = true := by
  rw [show mixedCheck b9706 = true from (numericMixedCheck_eq b9706).symm.trans (by decide +kernel : numericMixedCheck b9706 = true), Bool.true_or]

private theorem pass9706 : (mixedCheck b9706 || distinguishes numericPairs b9706 || distinguishes (singletonReturnSignature [32]) b9706) = true := by
  rw [baseline9706, Bool.true_or]

def b9707 : Bucket := ([6240, 384, 1524], [[8, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9707 : b9707.2.all (fun w => decide (numericShortKey w = b9707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9707 : (mixedCheck b9707 || distinguishes numericPairs b9707) = true := by
  rw [show mixedCheck b9707 = true from (numericMixedCheck_eq b9707).symm.trans (by decide +kernel : numericMixedCheck b9707 = true), Bool.true_or]

private theorem pass9707 : (mixedCheck b9707 || distinguishes numericPairs b9707 || distinguishes (singletonReturnSignature [32]) b9707) = true := by
  rw [baseline9707, Bool.true_or]

def b9708 : Bucket := ([6241, 378, 1474], [[9, 6, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs9708 : b9708.2.all (fun w => decide (numericShortKey w = b9708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9708 : (mixedCheck b9708 || distinguishes numericPairs b9708) = true := by
  rw [show mixedCheck b9708 = true from (numericMixedCheck_eq b9708).symm.trans (by decide +kernel : numericMixedCheck b9708 = true), Bool.true_or]

private theorem pass9708 : (mixedCheck b9708 || distinguishes numericPairs b9708 || distinguishes (singletonReturnSignature [32]) b9708) = true := by
  rw [baseline9708, Bool.true_or]

def b9709 : Bucket := ([6242, 389, 1547], [[8, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9709 : b9709.2.all (fun w => decide (numericShortKey w = b9709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9709 : (mixedCheck b9709 || distinguishes numericPairs b9709) = true := by
  rw [show mixedCheck b9709 = true from (numericMixedCheck_eq b9709).symm.trans (by decide +kernel : numericMixedCheck b9709 = true), Bool.true_or]

private theorem pass9709 : (mixedCheck b9709 || distinguishes numericPairs b9709 || distinguishes (singletonReturnSignature [32]) b9709) = true := by
  rw [baseline9709, Bool.true_or]

def b9710 : Bucket := ([6242, 398, 1610], [[9, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9710 : b9710.2.all (fun w => decide (numericShortKey w = b9710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9710 : (mixedCheck b9710 || distinguishes numericPairs b9710) = true := by
  rw [show mixedCheck b9710 = true from (numericMixedCheck_eq b9710).symm.trans (by decide +kernel : numericMixedCheck b9710 = true), Bool.true_or]

private theorem pass9710 : (mixedCheck b9710 || distinguishes numericPairs b9710 || distinguishes (singletonReturnSignature [32]) b9710) = true := by
  rw [baseline9710, Bool.true_or]

def b9711 : Bucket := ([6245, 374, 1443], [[7, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9711 : b9711.2.all (fun w => decide (numericShortKey w = b9711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9711 : (mixedCheck b9711 || distinguishes numericPairs b9711) = true := by
  rw [show mixedCheck b9711 = true from (numericMixedCheck_eq b9711).symm.trans (by decide +kernel : numericMixedCheck b9711 = true), Bool.true_or]

private theorem pass9711 : (mixedCheck b9711 || distinguishes numericPairs b9711 || distinguishes (singletonReturnSignature [32]) b9711) = true := by
  rw [baseline9711, Bool.true_or]

def b9712 : Bucket := ([6246, 387, 1543], [[10, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9712 : b9712.2.all (fun w => decide (numericShortKey w = b9712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9712 : (mixedCheck b9712 || distinguishes numericPairs b9712) = true := by
  rw [show mixedCheck b9712 = true from (numericMixedCheck_eq b9712).symm.trans (by decide +kernel : numericMixedCheck b9712 = true), Bool.true_or]

private theorem pass9712 : (mixedCheck b9712 || distinguishes numericPairs b9712 || distinguishes (singletonReturnSignature [32]) b9712) = true := by
  rw [baseline9712, Bool.true_or]

def b9713 : Bucket := ([6246, 391, 1546], [[10, 10, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9713 : b9713.2.all (fun w => decide (numericShortKey w = b9713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9713 : (mixedCheck b9713 || distinguishes numericPairs b9713) = true := by
  rw [show mixedCheck b9713 = true from (numericMixedCheck_eq b9713).symm.trans (by decide +kernel : numericMixedCheck b9713 = true), Bool.true_or]

private theorem pass9713 : (mixedCheck b9713 || distinguishes numericPairs b9713 || distinguishes (singletonReturnSignature [32]) b9713) = true := by
  rw [baseline9713, Bool.true_or]

def b9714 : Bucket := ([6247, 379, 1490], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9714 : b9714.2.all (fun w => decide (numericShortKey w = b9714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9714 : (mixedCheck b9714 || distinguishes numericPairs b9714) = true := by
  rw [show mixedCheck b9714 = true from (numericMixedCheck_eq b9714).symm.trans (by decide +kernel : numericMixedCheck b9714 = true), Bool.true_or]

private theorem pass9714 : (mixedCheck b9714 || distinguishes numericPairs b9714 || distinguishes (singletonReturnSignature [32]) b9714) = true := by
  rw [baseline9714, Bool.true_or]

def b9715 : Bucket := ([6247, 381, 1483], [[9, 7, 7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs9715 : b9715.2.all (fun w => decide (numericShortKey w = b9715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9715 : (mixedCheck b9715 || distinguishes numericPairs b9715) = true := by
  rw [show mixedCheck b9715 = true from (numericMixedCheck_eq b9715).symm.trans (by decide +kernel : numericMixedCheck b9715 = true), Bool.true_or]

private theorem pass9715 : (mixedCheck b9715 || distinguishes numericPairs b9715 || distinguishes (singletonReturnSignature [32]) b9715) = true := by
  rw [baseline9715, Bool.true_or]

def b9716 : Bucket := ([6248, 398, 1618], [[9, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9716 : b9716.2.all (fun w => decide (numericShortKey w = b9716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9716 : (mixedCheck b9716 || distinguishes numericPairs b9716) = true := by
  rw [show mixedCheck b9716 = true from (numericMixedCheck_eq b9716).symm.trans (by decide +kernel : numericMixedCheck b9716 = true), Bool.true_or]

private theorem pass9716 : (mixedCheck b9716 || distinguishes numericPairs b9716 || distinguishes (singletonReturnSignature [32]) b9716) = true := by
  rw [baseline9716, Bool.true_or]

def b9717 : Bucket := ([6250, 385, 1529], [[9, 6, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9717 : b9717.2.all (fun w => decide (numericShortKey w = b9717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9717 : (mixedCheck b9717 || distinguishes numericPairs b9717) = true := by
  rw [show mixedCheck b9717 = true from (numericMixedCheck_eq b9717).symm.trans (by decide +kernel : numericMixedCheck b9717 = true), Bool.true_or]

private theorem pass9717 : (mixedCheck b9717 || distinguishes numericPairs b9717 || distinguishes (singletonReturnSignature [32]) b9717) = true := by
  rw [baseline9717, Bool.true_or]

def b9718 : Bucket := ([6250, 386, 1516], [[9, 8, 7, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9718 : b9718.2.all (fun w => decide (numericShortKey w = b9718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9718 : (mixedCheck b9718 || distinguishes numericPairs b9718) = true := by
  rw [show mixedCheck b9718 = true from (numericMixedCheck_eq b9718).symm.trans (by decide +kernel : numericMixedCheck b9718 = true), Bool.true_or]

private theorem pass9718 : (mixedCheck b9718 || distinguishes numericPairs b9718 || distinguishes (singletonReturnSignature [32]) b9718) = true := by
  rw [baseline9718, Bool.true_or]

def b9719 : Bucket := ([6250, 388, 1539], [[8, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9719 : b9719.2.all (fun w => decide (numericShortKey w = b9719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9719 : (mixedCheck b9719 || distinguishes numericPairs b9719) = true := by
  rw [show mixedCheck b9719 = true from (numericMixedCheck_eq b9719).symm.trans (by decide +kernel : numericMixedCheck b9719 = true), Bool.true_or]

private theorem pass9719 : (mixedCheck b9719 || distinguishes numericPairs b9719 || distinguishes (singletonReturnSignature [32]) b9719) = true := by
  rw [baseline9719, Bool.true_or]

def b9720 : Bucket := ([6251, 383, 1484], [[9, 7, 5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs9720 : b9720.2.all (fun w => decide (numericShortKey w = b9720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9720 : (mixedCheck b9720 || distinguishes numericPairs b9720) = true := by
  rw [show mixedCheck b9720 = true from (numericMixedCheck_eq b9720).symm.trans (by decide +kernel : numericMixedCheck b9720 = true), Bool.true_or]

private theorem pass9720 : (mixedCheck b9720 || distinguishes numericPairs b9720 || distinguishes (singletonReturnSignature [32]) b9720) = true := by
  rw [baseline9720, Bool.true_or]

def b9721 : Bucket := ([6251, 387, 1555], [[9, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9721 : b9721.2.all (fun w => decide (numericShortKey w = b9721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9721 : (mixedCheck b9721 || distinguishes numericPairs b9721) = true := by
  rw [show mixedCheck b9721 = true from (numericMixedCheck_eq b9721).symm.trans (by decide +kernel : numericMixedCheck b9721 = true), Bool.true_or]

private theorem pass9721 : (mixedCheck b9721 || distinguishes numericPairs b9721 || distinguishes (singletonReturnSignature [32]) b9721) = true := by
  rw [baseline9721, Bool.true_or]

def b9722 : Bucket := ([6253, 395, 1607], [[9, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9722 : b9722.2.all (fun w => decide (numericShortKey w = b9722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9722 : (mixedCheck b9722 || distinguishes numericPairs b9722) = true := by
  rw [show mixedCheck b9722 = true from (numericMixedCheck_eq b9722).symm.trans (by decide +kernel : numericMixedCheck b9722 = true), Bool.true_or]

private theorem pass9722 : (mixedCheck b9722 || distinguishes numericPairs b9722 || distinguishes (singletonReturnSignature [32]) b9722) = true := by
  rw [baseline9722, Bool.true_or]

def b9723 : Bucket := ([6254, 388, 1559], [[9, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9723 : b9723.2.all (fun w => decide (numericShortKey w = b9723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9723 : (mixedCheck b9723 || distinguishes numericPairs b9723) = true := by
  rw [show mixedCheck b9723 = true from (numericMixedCheck_eq b9723).symm.trans (by decide +kernel : numericMixedCheck b9723 = true), Bool.true_or]

private theorem pass9723 : (mixedCheck b9723 || distinguishes numericPairs b9723 || distinguishes (singletonReturnSignature [32]) b9723) = true := by
  rw [baseline9723, Bool.true_or]

def b9724 : Bucket := ([6255, 385, 1531], [[9, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9724 : b9724.2.all (fun w => decide (numericShortKey w = b9724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9724 : (mixedCheck b9724 || distinguishes numericPairs b9724) = true := by
  rw [show mixedCheck b9724 = true from (numericMixedCheck_eq b9724).symm.trans (by decide +kernel : numericMixedCheck b9724 = true), Bool.true_or]

private theorem pass9724 : (mixedCheck b9724 || distinguishes numericPairs b9724 || distinguishes (singletonReturnSignature [32]) b9724) = true := by
  rw [baseline9724, Bool.true_or]

def b9725 : Bucket := ([6256, 383, 1524], [[10, 5, 5, 5, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs9725 : b9725.2.all (fun w => decide (numericShortKey w = b9725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9725 : (mixedCheck b9725 || distinguishes numericPairs b9725) = true := by
  rw [show mixedCheck b9725 = true from (numericMixedCheck_eq b9725).symm.trans (by decide +kernel : numericMixedCheck b9725 = true), Bool.true_or]

private theorem pass9725 : (mixedCheck b9725 || distinguishes numericPairs b9725 || distinguishes (singletonReturnSignature [32]) b9725) = true := by
  rw [baseline9725, Bool.true_or]

def b9726 : Bucket := ([6257, 389, 1538], [[8, 8, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9726 : b9726.2.all (fun w => decide (numericShortKey w = b9726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9726 : (mixedCheck b9726 || distinguishes numericPairs b9726) = true := by
  rw [show mixedCheck b9726 = true from (numericMixedCheck_eq b9726).symm.trans (by decide +kernel : numericMixedCheck b9726 = true), Bool.true_or]

private theorem pass9726 : (mixedCheck b9726 || distinguishes numericPairs b9726 || distinguishes (singletonReturnSignature [32]) b9726) = true := by
  rw [baseline9726, Bool.true_or]

def b9727 : Bucket := ([6257, 391, 1577], [[11, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9727 : b9727.2.all (fun w => decide (numericShortKey w = b9727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9727 : (mixedCheck b9727 || distinguishes numericPairs b9727) = true := by
  rw [show mixedCheck b9727 = true from (numericMixedCheck_eq b9727).symm.trans (by decide +kernel : numericMixedCheck b9727 = true), Bool.true_or]

private theorem pass9727 : (mixedCheck b9727 || distinguishes numericPairs b9727 || distinguishes (singletonReturnSignature [32]) b9727) = true := by
  rw [baseline9727, Bool.true_or]

def chunk75 : List Bucket := [b9600, b9601, b9602, b9603, b9604, b9605, b9606, b9607, b9608, b9609, b9610, b9611, b9612, b9613, b9614, b9615, b9616, b9617, b9618, b9619, b9620, b9621, b9622, b9623, b9624, b9625, b9626, b9627, b9628, b9629, b9630, b9631, b9632, b9633, b9634, b9635, b9636, b9637, b9638, b9639, b9640, b9641, b9642, b9643, b9644, b9645, b9646, b9647, b9648, b9649, b9650, b9651, b9652, b9653, b9654, b9655, b9656, b9657, b9658, b9659, b9660, b9661, b9662, b9663, b9664, b9665, b9666, b9667, b9668, b9669, b9670, b9671, b9672, b9673, b9674, b9675, b9676, b9677, b9678, b9679, b9680, b9681, b9682, b9683, b9684, b9685, b9686, b9687, b9688, b9689, b9690, b9691, b9692, b9693, b9694, b9695, b9696, b9697, b9698, b9699, b9700, b9701, b9702, b9703, b9704, b9705, b9706, b9707, b9708, b9709, b9710, b9711, b9712, b9713, b9714, b9715, b9716, b9717, b9718, b9719, b9720, b9721, b9722, b9723, b9724, b9725, b9726, b9727]

theorem chunk75_checks : chunk75.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk75, List.all_cons, List.all_nil, Bool.true_and, pass9600, pass9601, pass9602, pass9603, pass9604, pass9605, pass9606, pass9607, pass9608, pass9609, pass9610, pass9611, pass9612, pass9613, pass9614, pass9615, pass9616, pass9617, pass9618, pass9619, pass9620, pass9621, pass9622, pass9623, pass9624, pass9625, pass9626, pass9627, pass9628, pass9629, pass9630, pass9631, pass9632, pass9633, pass9634, pass9635, pass9636, pass9637, pass9638, pass9639, pass9640, pass9641, pass9642, pass9643, pass9644, pass9645, pass9646, pass9647, pass9648, pass9649, pass9650, pass9651, pass9652, pass9653, pass9654, pass9655, pass9656, pass9657, pass9658, pass9659, pass9660, pass9661, pass9662, pass9663, pass9664, pass9665, pass9666, pass9667, pass9668, pass9669, pass9670, pass9671, pass9672, pass9673, pass9674, pass9675, pass9676, pass9677, pass9678, pass9679, pass9680, pass9681, pass9682, pass9683, pass9684, pass9685, pass9686, pass9687, pass9688, pass9689, pass9690, pass9691, pass9692, pass9693, pass9694, pass9695, pass9696, pass9697, pass9698, pass9699, pass9700, pass9701, pass9702, pass9703, pass9704, pass9705, pass9706, pass9707, pass9708, pass9709, pass9710, pass9711, pass9712, pass9713, pass9714, pass9715, pass9716, pass9717, pass9718, pass9719, pass9720, pass9721, pass9722, pass9723, pass9724, pass9725, pass9726, pass9727]

theorem chunk75_keys : chunk75.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk75, List.all_cons, List.all_nil, Bool.true_and, hs9600, hs9601, hs9602, hs9603, hs9604, hs9605, hs9606, hs9607, hs9608, hs9609, hs9610, hs9611, hs9612, hs9613, hs9614, hs9615, hs9616, hs9617, hs9618, hs9619, hs9620, hs9621, hs9622, hs9623, hs9624, hs9625, hs9626, hs9627, hs9628, hs9629, hs9630, hs9631, hs9632, hs9633, hs9634, hs9635, hs9636, hs9637, hs9638, hs9639, hs9640, hs9641, hs9642, hs9643, hs9644, hs9645, hs9646, hs9647, hs9648, hs9649, hs9650, hs9651, hs9652, hs9653, hs9654, hs9655, hs9656, hs9657, hs9658, hs9659, hs9660, hs9661, hs9662, hs9663, hs9664, hs9665, hs9666, hs9667, hs9668, hs9669, hs9670, hs9671, hs9672, hs9673, hs9674, hs9675, hs9676, hs9677, hs9678, hs9679, hs9680, hs9681, hs9682, hs9683, hs9684, hs9685, hs9686, hs9687, hs9688, hs9689, hs9690, hs9691, hs9692, hs9693, hs9694, hs9695, hs9696, hs9697, hs9698, hs9699, hs9700, hs9701, hs9702, hs9703, hs9704, hs9705, hs9706, hs9707, hs9708, hs9709, hs9710, hs9711, hs9712, hs9713, hs9714, hs9715, hs9716, hs9717, hs9718, hs9719, hs9720, hs9721, hs9722, hs9723, hs9724, hs9725, hs9726, hs9727]

end AllDiagrams.NumericCompact37
