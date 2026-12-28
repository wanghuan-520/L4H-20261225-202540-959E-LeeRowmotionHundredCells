import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8576 : Bucket := ([5542, 385, 1483], [[7, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8576 : b8576.2.all (fun w => decide (numericShortKey w = b8576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8576 : (mixedCheck b8576 || distinguishes numericPairs b8576) = true := by
  rw [show mixedCheck b8576 = true from (numericMixedCheck_eq b8576).symm.trans (by decide +kernel : numericMixedCheck b8576 = true), Bool.true_or]

private theorem pass8576 : (mixedCheck b8576 || distinguishes numericPairs b8576 || distinguishes (singletonReturnSignature [32]) b8576) = true := by
  rw [baseline8576, Bool.true_or]

def b8577 : Bucket := ([5542, 402, 1612], [[10, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8577 : b8577.2.all (fun w => decide (numericShortKey w = b8577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8577 : (mixedCheck b8577 || distinguishes numericPairs b8577) = true := by
  rw [show mixedCheck b8577 = true from (numericMixedCheck_eq b8577).symm.trans (by decide +kernel : numericMixedCheck b8577 = true), Bool.true_or]

private theorem pass8577 : (mixedCheck b8577 || distinguishes numericPairs b8577 || distinguishes (singletonReturnSignature [32]) b8577) = true := by
  rw [baseline8577, Bool.true_or]

def b8578 : Bucket := ([5543, 389, 1506], [[8, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8578 : b8578.2.all (fun w => decide (numericShortKey w = b8578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8578 : (mixedCheck b8578 || distinguishes numericPairs b8578) = true := by
  rw [show mixedCheck b8578 = true from (numericMixedCheck_eq b8578).symm.trans (by decide +kernel : numericMixedCheck b8578 = true), Bool.true_or]

private theorem pass8578 : (mixedCheck b8578 || distinguishes numericPairs b8578 || distinguishes (singletonReturnSignature [32]) b8578) = true := by
  rw [baseline8578, Bool.true_or]

def b8579 : Bucket := ([5544, 362, 1322], [[8, 7, 6, 6, 3, 2, 2, 2, 1]])

private theorem hs8579 : b8579.2.all (fun w => decide (numericShortKey w = b8579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8579 : (mixedCheck b8579 || distinguishes numericPairs b8579) = true := by
  rw [show mixedCheck b8579 = true from (numericMixedCheck_eq b8579).symm.trans (by decide +kernel : numericMixedCheck b8579 = true), Bool.true_or]

private theorem pass8579 : (mixedCheck b8579 || distinguishes numericPairs b8579 || distinguishes (singletonReturnSignature [32]) b8579) = true := by
  rw [baseline8579, Bool.true_or]

def b8580 : Bucket := ([5544, 369, 1404], [[8, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8580 : b8580.2.all (fun w => decide (numericShortKey w = b8580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8580 : (mixedCheck b8580 || distinguishes numericPairs b8580) = true := by
  rw [show mixedCheck b8580 = true from (numericMixedCheck_eq b8580).symm.trans (by decide +kernel : numericMixedCheck b8580 = true), Bool.true_or]

private theorem pass8580 : (mixedCheck b8580 || distinguishes numericPairs b8580 || distinguishes (singletonReturnSignature [32]) b8580) = true := by
  rw [baseline8580, Bool.true_or]

def b8581 : Bucket := ([5544, 379, 1470], [[9, 6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8581 : b8581.2.all (fun w => decide (numericShortKey w = b8581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8581 : (mixedCheck b8581 || distinguishes numericPairs b8581) = true := by
  rw [show mixedCheck b8581 = true from (numericMixedCheck_eq b8581).symm.trans (by decide +kernel : numericMixedCheck b8581 = true), Bool.true_or]

private theorem pass8581 : (mixedCheck b8581 || distinguishes numericPairs b8581 || distinguishes (singletonReturnSignature [32]) b8581) = true := by
  rw [baseline8581, Bool.true_or]

def b8582 : Bucket := ([5544, 380, 1421], [[9, 7, 6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8582 : b8582.2.all (fun w => decide (numericShortKey w = b8582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8582 : (mixedCheck b8582 || distinguishes numericPairs b8582) = true := by
  rw [show mixedCheck b8582 = true from (numericMixedCheck_eq b8582).symm.trans (by decide +kernel : numericMixedCheck b8582 = true), Bool.true_or]

private theorem pass8582 : (mixedCheck b8582 || distinguishes numericPairs b8582 || distinguishes (singletonReturnSignature [32]) b8582) = true := by
  rw [baseline8582, Bool.true_or]

def b8583 : Bucket := ([5544, 403, 1639], [[11, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8583 : b8583.2.all (fun w => decide (numericShortKey w = b8583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8583 : (mixedCheck b8583 || distinguishes numericPairs b8583) = true := by
  rw [show mixedCheck b8583 = true from (numericMixedCheck_eq b8583).symm.trans (by decide +kernel : numericMixedCheck b8583 = true), Bool.true_or]

private theorem pass8583 : (mixedCheck b8583 || distinguishes numericPairs b8583 || distinguishes (singletonReturnSignature [32]) b8583) = true := by
  rw [baseline8583, Bool.true_or]

def b8584 : Bucket := ([5545, 368, 1356], [[8, 7, 6, 4, 4, 2, 2, 2, 2]])

private theorem hs8584 : b8584.2.all (fun w => decide (numericShortKey w = b8584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8584 : (mixedCheck b8584 || distinguishes numericPairs b8584) = true := by
  rw [show mixedCheck b8584 = true from (numericMixedCheck_eq b8584).symm.trans (by decide +kernel : numericMixedCheck b8584 = true), Bool.true_or]

private theorem pass8584 : (mixedCheck b8584 || distinguishes numericPairs b8584 || distinguishes (singletonReturnSignature [32]) b8584) = true := by
  rw [baseline8584, Bool.true_or]

def b8585 : Bucket := ([5545, 385, 1484], [[7, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8585 : b8585.2.all (fun w => decide (numericShortKey w = b8585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8585 : (mixedCheck b8585 || distinguishes numericPairs b8585) = true := by
  rw [show mixedCheck b8585 = true from (numericMixedCheck_eq b8585).symm.trans (by decide +kernel : numericMixedCheck b8585 = true), Bool.true_or]

private theorem pass8585 : (mixedCheck b8585 || distinguishes numericPairs b8585 || distinguishes (singletonReturnSignature [32]) b8585) = true := by
  rw [baseline8585, Bool.true_or]

def b8586 : Bucket := ([5545, 395, 1527], [[8, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8586 : b8586.2.all (fun w => decide (numericShortKey w = b8586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8586 : (mixedCheck b8586 || distinguishes numericPairs b8586) = true := by
  rw [show mixedCheck b8586 = true from (numericMixedCheck_eq b8586).symm.trans (by decide +kernel : numericMixedCheck b8586 = true), Bool.true_or]

private theorem pass8586 : (mixedCheck b8586 || distinguishes numericPairs b8586 || distinguishes (singletonReturnSignature [32]) b8586) = true := by
  rw [baseline8586, Bool.true_or]

def b8587 : Bucket := ([5545, 396, 1561], [[10, 8, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8587 : b8587.2.all (fun w => decide (numericShortKey w = b8587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8587 : (mixedCheck b8587 || distinguishes numericPairs b8587) = true := by
  rw [show mixedCheck b8587 = true from (numericMixedCheck_eq b8587).symm.trans (by decide +kernel : numericMixedCheck b8587 = true), Bool.true_or]

private theorem pass8587 : (mixedCheck b8587 || distinguishes numericPairs b8587 || distinguishes (singletonReturnSignature [32]) b8587) = true := by
  rw [baseline8587, Bool.true_or]

def b8588 : Bucket := ([5546, 362, 1342], [[8, 7, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs8588 : b8588.2.all (fun w => decide (numericShortKey w = b8588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8588 : (mixedCheck b8588 || distinguishes numericPairs b8588) = true := by
  rw [show mixedCheck b8588 = true from (numericMixedCheck_eq b8588).symm.trans (by decide +kernel : numericMixedCheck b8588 = true), Bool.true_or]

private theorem pass8588 : (mixedCheck b8588 || distinguishes numericPairs b8588 || distinguishes (singletonReturnSignature [32]) b8588) = true := by
  rw [baseline8588, Bool.true_or]

def b8589 : Bucket := ([5546, 373, 1395], [[7, 7, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8589 : b8589.2.all (fun w => decide (numericShortKey w = b8589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8589 : (mixedCheck b8589 || distinguishes numericPairs b8589) = true := by
  rw [show mixedCheck b8589 = true from (numericMixedCheck_eq b8589).symm.trans (by decide +kernel : numericMixedCheck b8589 = true), Bool.true_or]

private theorem pass8589 : (mixedCheck b8589 || distinguishes numericPairs b8589 || distinguishes (singletonReturnSignature [32]) b8589) = true := by
  rw [baseline8589, Bool.true_or]

def b8590 : Bucket := ([5546, 407, 1641], [[13, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8590 : b8590.2.all (fun w => decide (numericShortKey w = b8590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8590 : (mixedCheck b8590 || distinguishes numericPairs b8590) = true := by
  rw [show mixedCheck b8590 = true from (numericMixedCheck_eq b8590).symm.trans (by decide +kernel : numericMixedCheck b8590 = true), Bool.true_or]

private theorem pass8590 : (mixedCheck b8590 || distinguishes numericPairs b8590 || distinguishes (singletonReturnSignature [32]) b8590) = true := by
  rw [baseline8590, Bool.true_or]

def b8591 : Bucket := ([5549, 409, 1652], [[12, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8591 : b8591.2.all (fun w => decide (numericShortKey w = b8591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8591 : (mixedCheck b8591 || distinguishes numericPairs b8591) = true := by
  rw [show mixedCheck b8591 = true from (numericMixedCheck_eq b8591).symm.trans (by decide +kernel : numericMixedCheck b8591 = true), Bool.true_or]

private theorem pass8591 : (mixedCheck b8591 || distinguishes numericPairs b8591 || distinguishes (singletonReturnSignature [32]) b8591) = true := by
  rw [baseline8591, Bool.true_or]

def b8592 : Bucket := ([5550, 361, 1340], [[8, 6, 6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs8592 : b8592.2.all (fun w => decide (numericShortKey w = b8592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8592 : (mixedCheck b8592 || distinguishes numericPairs b8592) = true := by
  rw [show mixedCheck b8592 = true from (numericMixedCheck_eq b8592).symm.trans (by decide +kernel : numericMixedCheck b8592 = true), Bool.true_or]

private theorem pass8592 : (mixedCheck b8592 || distinguishes numericPairs b8592 || distinguishes (singletonReturnSignature [32]) b8592) = true := by
  rw [baseline8592, Bool.true_or]

def b8593 : Bucket := ([5550, 375, 1417], [[8, 7, 7, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8593 : b8593.2.all (fun w => decide (numericShortKey w = b8593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8593 : (mixedCheck b8593 || distinguishes numericPairs b8593) = true := by
  rw [show mixedCheck b8593 = true from (numericMixedCheck_eq b8593).symm.trans (by decide +kernel : numericMixedCheck b8593 = true), Bool.true_or]

private theorem pass8593 : (mixedCheck b8593 || distinguishes numericPairs b8593 || distinguishes (singletonReturnSignature [32]) b8593) = true := by
  rw [baseline8593, Bool.true_or]

def b8594 : Bucket := ([5550, 397, 1572], [[10, 9, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8594 : b8594.2.all (fun w => decide (numericShortKey w = b8594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8594 : (mixedCheck b8594 || distinguishes numericPairs b8594) = true := by
  rw [show mixedCheck b8594 = true from (numericMixedCheck_eq b8594).symm.trans (by decide +kernel : numericMixedCheck b8594 = true), Bool.true_or]

private theorem pass8594 : (mixedCheck b8594 || distinguishes numericPairs b8594 || distinguishes (singletonReturnSignature [32]) b8594) = true := by
  rw [baseline8594, Bool.true_or]

def b8595 : Bucket := ([5551, 364, 1346], [[7, 7, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs8595 : b8595.2.all (fun w => decide (numericShortKey w = b8595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8595 : (mixedCheck b8595 || distinguishes numericPairs b8595) = true := by
  rw [show mixedCheck b8595 = true from (numericMixedCheck_eq b8595).symm.trans (by decide +kernel : numericMixedCheck b8595 = true), Bool.true_or]

private theorem pass8595 : (mixedCheck b8595 || distinguishes numericPairs b8595 || distinguishes (singletonReturnSignature [32]) b8595) = true := by
  rw [baseline8595, Bool.true_or]

def b8596 : Bucket := ([5551, 372, 1396], [[9, 8, 8, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8596 : b8596.2.all (fun w => decide (numericShortKey w = b8596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8596 : (mixedCheck b8596 || distinguishes numericPairs b8596) = true := by
  rw [show mixedCheck b8596 = true from (numericMixedCheck_eq b8596).symm.trans (by decide +kernel : numericMixedCheck b8596 = true), Bool.true_or]

private theorem pass8596 : (mixedCheck b8596 || distinguishes numericPairs b8596 || distinguishes (singletonReturnSignature [32]) b8596) = true := by
  rw [baseline8596, Bool.true_or]

def b8597 : Bucket := ([5551, 388, 1505], [[10, 10, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8597 : b8597.2.all (fun w => decide (numericShortKey w = b8597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8597 : (mixedCheck b8597 || distinguishes numericPairs b8597) = true := by
  rw [show mixedCheck b8597 = true from (numericMixedCheck_eq b8597).symm.trans (by decide +kernel : numericMixedCheck b8597 = true), Bool.true_or]

private theorem pass8597 : (mixedCheck b8597 || distinguishes numericPairs b8597 || distinguishes (singletonReturnSignature [32]) b8597) = true := by
  rw [baseline8597, Bool.true_or]

def b8598 : Bucket := ([5551, 401, 1591], [[10, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8598 : b8598.2.all (fun w => decide (numericShortKey w = b8598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8598 : (mixedCheck b8598 || distinguishes numericPairs b8598) = true := by
  rw [show mixedCheck b8598 = true from (numericMixedCheck_eq b8598).symm.trans (by decide +kernel : numericMixedCheck b8598 = true), Bool.true_or]

private theorem pass8598 : (mixedCheck b8598 || distinguishes numericPairs b8598 || distinguishes (singletonReturnSignature [32]) b8598) = true := by
  rw [baseline8598, Bool.true_or]

def b8599 : Bucket := ([5555, 368, 1390], [[9, 5, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs8599 : b8599.2.all (fun w => decide (numericShortKey w = b8599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8599 : (mixedCheck b8599 || distinguishes numericPairs b8599) = true := by
  rw [show mixedCheck b8599 = true from (numericMixedCheck_eq b8599).symm.trans (by decide +kernel : numericMixedCheck b8599 = true), Bool.true_or]

private theorem pass8599 : (mixedCheck b8599 || distinguishes numericPairs b8599 || distinguishes (singletonReturnSignature [32]) b8599) = true := by
  rw [baseline8599, Bool.true_or]

def b8600 : Bucket := ([5555, 384, 1471], [[9, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8600 : b8600.2.all (fun w => decide (numericShortKey w = b8600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8600 : (mixedCheck b8600 || distinguishes numericPairs b8600) = true := by
  rw [show mixedCheck b8600 = true from (numericMixedCheck_eq b8600).symm.trans (by decide +kernel : numericMixedCheck b8600 = true), Bool.true_or]

private theorem pass8600 : (mixedCheck b8600 || distinguishes numericPairs b8600 || distinguishes (singletonReturnSignature [32]) b8600) = true := by
  rw [baseline8600, Bool.true_or]

def b8601 : Bucket := ([5555, 385, 1464], [[8, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8601 : b8601.2.all (fun w => decide (numericShortKey w = b8601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8601 : (mixedCheck b8601 || distinguishes numericPairs b8601) = true := by
  rw [show mixedCheck b8601 = true from (numericMixedCheck_eq b8601).symm.trans (by decide +kernel : numericMixedCheck b8601 = true), Bool.true_or]

private theorem pass8601 : (mixedCheck b8601 || distinguishes numericPairs b8601 || distinguishes (singletonReturnSignature [32]) b8601) = true := by
  rw [baseline8601, Bool.true_or]

def b8602 : Bucket := ([5555, 392, 1546], [[9, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8602 : b8602.2.all (fun w => decide (numericShortKey w = b8602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8602 : (mixedCheck b8602 || distinguishes numericPairs b8602) = true := by
  rw [show mixedCheck b8602 = true from (numericMixedCheck_eq b8602).symm.trans (by decide +kernel : numericMixedCheck b8602 = true), Bool.true_or]

private theorem pass8602 : (mixedCheck b8602 || distinguishes numericPairs b8602 || distinguishes (singletonReturnSignature [32]) b8602) = true := by
  rw [baseline8602, Bool.true_or]

def b8603 : Bucket := ([5556, 362, 1342], [[8, 6, 6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs8603 : b8603.2.all (fun w => decide (numericShortKey w = b8603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8603 : (mixedCheck b8603 || distinguishes numericPairs b8603) = true := by
  rw [show mixedCheck b8603 = true from (numericMixedCheck_eq b8603).symm.trans (by decide +kernel : numericMixedCheck b8603 = true), Bool.true_or]

private theorem pass8603 : (mixedCheck b8603 || distinguishes numericPairs b8603 || distinguishes (singletonReturnSignature [32]) b8603) = true := by
  rw [baseline8603, Bool.true_or]

def b8604 : Bucket := ([5556, 371, 1395], [[7, 7, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8604 : b8604.2.all (fun w => decide (numericShortKey w = b8604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8604 : (mixedCheck b8604 || distinguishes numericPairs b8604) = true := by
  rw [show mixedCheck b8604 = true from (numericMixedCheck_eq b8604).symm.trans (by decide +kernel : numericMixedCheck b8604 = true), Bool.true_or]

private theorem pass8604 : (mixedCheck b8604 || distinguishes numericPairs b8604 || distinguishes (singletonReturnSignature [32]) b8604) = true := by
  rw [baseline8604, Bool.true_or]

def b8605 : Bucket := ([5556, 387, 1511], [[10, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8605 : b8605.2.all (fun w => decide (numericShortKey w = b8605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8605 : (mixedCheck b8605 || distinguishes numericPairs b8605) = true := by
  rw [show mixedCheck b8605 = true from (numericMixedCheck_eq b8605).symm.trans (by decide +kernel : numericMixedCheck b8605 = true), Bool.true_or]

private theorem pass8605 : (mixedCheck b8605 || distinguishes numericPairs b8605 || distinguishes (singletonReturnSignature [32]) b8605) = true := by
  rw [baseline8605, Bool.true_or]

def b8606 : Bucket := ([5557, 362, 1329], [[8, 6, 5, 5, 4, 3, 2, 2, 2]])

private theorem hs8606 : b8606.2.all (fun w => decide (numericShortKey w = b8606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8606 : (mixedCheck b8606 || distinguishes numericPairs b8606) = true := by
  rw [show mixedCheck b8606 = true from (numericMixedCheck_eq b8606).symm.trans (by decide +kernel : numericMixedCheck b8606 = true), Bool.true_or]

private theorem pass8606 : (mixedCheck b8606 || distinguishes numericPairs b8606 || distinguishes (singletonReturnSignature [32]) b8606) = true := by
  rw [baseline8606, Bool.true_or]

def b8607 : Bucket := ([5557, 377, 1444], [[9, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs8607 : b8607.2.all (fun w => decide (numericShortKey w = b8607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8607 : (mixedCheck b8607 || distinguishes numericPairs b8607) = true := by
  rw [show mixedCheck b8607 = true from (numericMixedCheck_eq b8607).symm.trans (by decide +kernel : numericMixedCheck b8607 = true), Bool.true_or]

private theorem pass8607 : (mixedCheck b8607 || distinguishes numericPairs b8607 || distinguishes (singletonReturnSignature [32]) b8607) = true := by
  rw [baseline8607, Bool.true_or]

def b8608 : Bucket := ([5558, 393, 1560], [[10, 8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8608 : b8608.2.all (fun w => decide (numericShortKey w = b8608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8608 : (mixedCheck b8608 || distinguishes numericPairs b8608) = true := by
  rw [show mixedCheck b8608 = true from (numericMixedCheck_eq b8608).symm.trans (by decide +kernel : numericMixedCheck b8608 = true), Bool.true_or]

private theorem pass8608 : (mixedCheck b8608 || distinguishes numericPairs b8608 || distinguishes (singletonReturnSignature [32]) b8608) = true := by
  rw [baseline8608, Bool.true_or]

def b8609 : Bucket := ([5559, 399, 1604], [[11, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8609 : b8609.2.all (fun w => decide (numericShortKey w = b8609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8609 : (mixedCheck b8609 || distinguishes numericPairs b8609) = true := by
  rw [show mixedCheck b8609 = true from (numericMixedCheck_eq b8609).symm.trans (by decide +kernel : numericMixedCheck b8609 = true), Bool.true_or]

private theorem pass8609 : (mixedCheck b8609 || distinguishes numericPairs b8609 || distinguishes (singletonReturnSignature [32]) b8609) = true := by
  rw [baseline8609, Bool.true_or]

def b8610 : Bucket := ([5560, 366, 1355], [[7, 7, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs8610 : b8610.2.all (fun w => decide (numericShortKey w = b8610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8610 : (mixedCheck b8610 || distinguishes numericPairs b8610) = true := by
  rw [show mixedCheck b8610 = true from (numericMixedCheck_eq b8610).symm.trans (by decide +kernel : numericMixedCheck b8610 = true), Bool.true_or]

private theorem pass8610 : (mixedCheck b8610 || distinguishes numericPairs b8610 || distinguishes (singletonReturnSignature [32]) b8610) = true := by
  rw [baseline8610, Bool.true_or]

def b8611 : Bucket := ([5560, 404, 1636], [[11, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8611 : b8611.2.all (fun w => decide (numericShortKey w = b8611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8611 : (mixedCheck b8611 || distinguishes numericPairs b8611) = true := by
  rw [show mixedCheck b8611 = true from (numericMixedCheck_eq b8611).symm.trans (by decide +kernel : numericMixedCheck b8611 = true), Bool.true_or]

private theorem pass8611 : (mixedCheck b8611 || distinguishes numericPairs b8611 || distinguishes (singletonReturnSignature [32]) b8611) = true := by
  rw [baseline8611, Bool.true_or]

def b8612 : Bucket := ([5561, 375, 1421], [[7, 7, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8612 : b8612.2.all (fun w => decide (numericShortKey w = b8612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8612 : (mixedCheck b8612 || distinguishes numericPairs b8612) = true := by
  rw [show mixedCheck b8612 = true from (numericMixedCheck_eq b8612).symm.trans (by decide +kernel : numericMixedCheck b8612 = true), Bool.true_or]

private theorem pass8612 : (mixedCheck b8612 || distinguishes numericPairs b8612 || distinguishes (singletonReturnSignature [32]) b8612) = true := by
  rw [baseline8612, Bool.true_or]

def b8613 : Bucket := ([5561, 396, 1555], [[10, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8613 : b8613.2.all (fun w => decide (numericShortKey w = b8613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8613 : (mixedCheck b8613 || distinguishes numericPairs b8613) = true := by
  rw [show mixedCheck b8613 = true from (numericMixedCheck_eq b8613).symm.trans (by decide +kernel : numericMixedCheck b8613 = true), Bool.true_or]

private theorem pass8613 : (mixedCheck b8613 || distinguishes numericPairs b8613 || distinguishes (singletonReturnSignature [32]) b8613) = true := by
  rw [baseline8613, Bool.true_or]

def b8614 : Bucket := ([5563, 369, 1383], [[7, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8614 : b8614.2.all (fun w => decide (numericShortKey w = b8614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8614 : (mixedCheck b8614 || distinguishes numericPairs b8614) = true := by
  rw [show mixedCheck b8614 = true from (numericMixedCheck_eq b8614).symm.trans (by decide +kernel : numericMixedCheck b8614 = true), Bool.true_or]

private theorem pass8614 : (mixedCheck b8614 || distinguishes numericPairs b8614 || distinguishes (singletonReturnSignature [32]) b8614) = true := by
  rw [baseline8614, Bool.true_or]

def b8615 : Bucket := ([5563, 371, 1404], [[7, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8615 : b8615.2.all (fun w => decide (numericShortKey w = b8615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8615 : (mixedCheck b8615 || distinguishes numericPairs b8615) = true := by
  rw [show mixedCheck b8615 = true from (numericMixedCheck_eq b8615).symm.trans (by decide +kernel : numericMixedCheck b8615 = true), Bool.true_or]

private theorem pass8615 : (mixedCheck b8615 || distinguishes numericPairs b8615 || distinguishes (singletonReturnSignature [32]) b8615) = true := by
  rw [baseline8615, Bool.true_or]

def b8616 : Bucket := ([5563, 371, 1414], [[8, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs8616 : b8616.2.all (fun w => decide (numericShortKey w = b8616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8616 : (mixedCheck b8616 || distinguishes numericPairs b8616) = true := by
  rw [show mixedCheck b8616 = true from (numericMixedCheck_eq b8616).symm.trans (by decide +kernel : numericMixedCheck b8616 = true), Bool.true_or]

private theorem pass8616 : (mixedCheck b8616 || distinguishes numericPairs b8616 || distinguishes (singletonReturnSignature [32]) b8616) = true := by
  rw [baseline8616, Bool.true_or]

def b8617 : Bucket := ([5564, 369, 1359], [[8, 8, 7, 4, 3, 2, 2, 2, 1]])

private theorem hs8617 : b8617.2.all (fun w => decide (numericShortKey w = b8617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8617 : (mixedCheck b8617 || distinguishes numericPairs b8617) = true := by
  rw [show mixedCheck b8617 = true from (numericMixedCheck_eq b8617).symm.trans (by decide +kernel : numericMixedCheck b8617 = true), Bool.true_or]

private theorem pass8617 : (mixedCheck b8617 || distinguishes numericPairs b8617 || distinguishes (singletonReturnSignature [32]) b8617) = true := by
  rw [baseline8617, Bool.true_or]

def b8618 : Bucket := ([5564, 374, 1429], [[9, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs8618 : b8618.2.all (fun w => decide (numericShortKey w = b8618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8618 : (mixedCheck b8618 || distinguishes numericPairs b8618) = true := by
  rw [show mixedCheck b8618 = true from (numericMixedCheck_eq b8618).symm.trans (by decide +kernel : numericMixedCheck b8618 = true), Bool.true_or]

private theorem pass8618 : (mixedCheck b8618 || distinguishes numericPairs b8618 || distinguishes (singletonReturnSignature [32]) b8618) = true := by
  rw [baseline8618, Bool.true_or]

def b8619 : Bucket := ([5564, 391, 1531], [[11, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8619 : b8619.2.all (fun w => decide (numericShortKey w = b8619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8619 : (mixedCheck b8619 || distinguishes numericPairs b8619) = true := by
  rw [show mixedCheck b8619 = true from (numericMixedCheck_eq b8619).symm.trans (by decide +kernel : numericMixedCheck b8619 = true), Bool.true_or]

private theorem pass8619 : (mixedCheck b8619 || distinguishes numericPairs b8619 || distinguishes (singletonReturnSignature [32]) b8619) = true := by
  rw [baseline8619, Bool.true_or]

def b8620 : Bucket := ([5565, 367, 1377], [[8, 7, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs8620 : b8620.2.all (fun w => decide (numericShortKey w = b8620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8620 : (mixedCheck b8620 || distinguishes numericPairs b8620) = true := by
  rw [show mixedCheck b8620 = true from (numericMixedCheck_eq b8620).symm.trans (by decide +kernel : numericMixedCheck b8620 = true), Bool.true_or]

private theorem pass8620 : (mixedCheck b8620 || distinguishes numericPairs b8620 || distinguishes (singletonReturnSignature [32]) b8620) = true := by
  rw [baseline8620, Bool.true_or]

def b8621 : Bucket := ([5566, 406, 1646], [[11, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8621 : b8621.2.all (fun w => decide (numericShortKey w = b8621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8621 : (mixedCheck b8621 || distinguishes numericPairs b8621) = true := by
  rw [show mixedCheck b8621 = true from (numericMixedCheck_eq b8621).symm.trans (by decide +kernel : numericMixedCheck b8621 = true), Bool.true_or]

private theorem pass8621 : (mixedCheck b8621 || distinguishes numericPairs b8621 || distinguishes (singletonReturnSignature [32]) b8621) = true := by
  rw [baseline8621, Bool.true_or]

def b8622 : Bucket := ([5567, 409, 1655], [[12, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8622 : b8622.2.all (fun w => decide (numericShortKey w = b8622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8622 : (mixedCheck b8622 || distinguishes numericPairs b8622) = true := by
  rw [show mixedCheck b8622 = true from (numericMixedCheck_eq b8622).symm.trans (by decide +kernel : numericMixedCheck b8622 = true), Bool.true_or]

private theorem pass8622 : (mixedCheck b8622 || distinguishes numericPairs b8622 || distinguishes (singletonReturnSignature [32]) b8622) = true := by
  rw [baseline8622, Bool.true_or]

def b8623 : Bucket := ([5568, 397, 1567], [[11, 8, 4, 2, 2, 2, 2, 2, 2, 1, 1], [11, 9, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8623 : b8623.2.all (fun w => decide (numericShortKey w = b8623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8623 : (mixedCheck b8623 || distinguishes numericPairs b8623) = true := by
  rw [show mixedCheck b8623 = true from (numericMixedCheck_eq b8623).symm.trans (by decide +kernel : numericMixedCheck b8623 = true), Bool.true_or]

private theorem pass8623 : (mixedCheck b8623 || distinguishes numericPairs b8623 || distinguishes (singletonReturnSignature [32]) b8623) = true := by
  rw [baseline8623, Bool.true_or]

def b8624 : Bucket := ([5569, 385, 1487], [[7, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8624 : b8624.2.all (fun w => decide (numericShortKey w = b8624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8624 : (mixedCheck b8624 || distinguishes numericPairs b8624) = true := by
  rw [show mixedCheck b8624 = true from (numericMixedCheck_eq b8624).symm.trans (by decide +kernel : numericMixedCheck b8624 = true), Bool.true_or]

private theorem pass8624 : (mixedCheck b8624 || distinguishes numericPairs b8624 || distinguishes (singletonReturnSignature [32]) b8624) = true := by
  rw [baseline8624, Bool.true_or]

def b8625 : Bucket := ([5570, 381, 1463], [[7, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8625 : b8625.2.all (fun w => decide (numericShortKey w = b8625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8625 : (mixedCheck b8625 || distinguishes numericPairs b8625) = true := by
  rw [show mixedCheck b8625 = true from (numericMixedCheck_eq b8625).symm.trans (by decide +kernel : numericMixedCheck b8625 = true), Bool.true_or]

private theorem pass8625 : (mixedCheck b8625 || distinguishes numericPairs b8625 || distinguishes (singletonReturnSignature [32]) b8625) = true := by
  rw [baseline8625, Bool.true_or]

def b8626 : Bucket := ([5570, 382, 1430], [[9, 8, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8626 : b8626.2.all (fun w => decide (numericShortKey w = b8626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8626 : (mixedCheck b8626 || distinguishes numericPairs b8626) = true := by
  rw [show mixedCheck b8626 = true from (numericMixedCheck_eq b8626).symm.trans (by decide +kernel : numericMixedCheck b8626 = true), Bool.true_or]

private theorem pass8626 : (mixedCheck b8626 || distinguishes numericPairs b8626 || distinguishes (singletonReturnSignature [32]) b8626) = true := by
  rw [baseline8626, Bool.true_or]

def b8627 : Bucket := ([5570, 387, 1523], [[9, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8627 : b8627.2.all (fun w => decide (numericShortKey w = b8627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8627 : (mixedCheck b8627 || distinguishes numericPairs b8627) = true := by
  rw [show mixedCheck b8627 = true from (numericMixedCheck_eq b8627).symm.trans (by decide +kernel : numericMixedCheck b8627 = true), Bool.true_or]

private theorem pass8627 : (mixedCheck b8627 || distinguishes numericPairs b8627 || distinguishes (singletonReturnSignature [32]) b8627) = true := by
  rw [baseline8627, Bool.true_or]

def b8628 : Bucket := ([5571, 367, 1372], [[7, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8628 : b8628.2.all (fun w => decide (numericShortKey w = b8628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8628 : (mixedCheck b8628 || distinguishes numericPairs b8628) = true := by
  rw [show mixedCheck b8628 = true from (numericMixedCheck_eq b8628).symm.trans (by decide +kernel : numericMixedCheck b8628 = true), Bool.true_or]

private theorem pass8628 : (mixedCheck b8628 || distinguishes numericPairs b8628 || distinguishes (singletonReturnSignature [32]) b8628) = true := by
  rw [baseline8628, Bool.true_or]

def b8629 : Bucket := ([5571, 370, 1396], [[8, 8, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs8629 : b8629.2.all (fun w => decide (numericShortKey w = b8629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8629 : (mixedCheck b8629 || distinguishes numericPairs b8629) = true := by
  rw [show mixedCheck b8629 = true from (numericMixedCheck_eq b8629).symm.trans (by decide +kernel : numericMixedCheck b8629 = true), Bool.true_or]

private theorem pass8629 : (mixedCheck b8629 || distinguishes numericPairs b8629 || distinguishes (singletonReturnSignature [32]) b8629) = true := by
  rw [baseline8629, Bool.true_or]

def b8630 : Bucket := ([5571, 391, 1509], [[10, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8630 : b8630.2.all (fun w => decide (numericShortKey w = b8630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8630 : (mixedCheck b8630 || distinguishes numericPairs b8630) = true := by
  rw [show mixedCheck b8630 = true from (numericMixedCheck_eq b8630).symm.trans (by decide +kernel : numericMixedCheck b8630 = true), Bool.true_or]

private theorem pass8630 : (mixedCheck b8630 || distinguishes numericPairs b8630 || distinguishes (singletonReturnSignature [32]) b8630) = true := by
  rw [baseline8630, Bool.true_or]

def b8631 : Bucket := ([5571, 401, 1571], [[10, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8631 : b8631.2.all (fun w => decide (numericShortKey w = b8631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8631 : (mixedCheck b8631 || distinguishes numericPairs b8631) = true := by
  rw [show mixedCheck b8631 = true from (numericMixedCheck_eq b8631).symm.trans (by decide +kernel : numericMixedCheck b8631 = true), Bool.true_or]

private theorem pass8631 : (mixedCheck b8631 || distinguishes numericPairs b8631 || distinguishes (singletonReturnSignature [32]) b8631) = true := by
  rw [baseline8631, Bool.true_or]

def b8632 : Bucket := ([5572, 398, 1588], [[9, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8632 : b8632.2.all (fun w => decide (numericShortKey w = b8632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8632 : (mixedCheck b8632 || distinguishes numericPairs b8632) = true := by
  rw [show mixedCheck b8632 = true from (numericMixedCheck_eq b8632).symm.trans (by decide +kernel : numericMixedCheck b8632 = true), Bool.true_or]

private theorem pass8632 : (mixedCheck b8632 || distinguishes numericPairs b8632 || distinguishes (singletonReturnSignature [32]) b8632) = true := by
  rw [baseline8632, Bool.true_or]

def b8633 : Bucket := ([5573, 379, 1420], [[9, 7, 7, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8633 : b8633.2.all (fun w => decide (numericShortKey w = b8633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8633 : (mixedCheck b8633 || distinguishes numericPairs b8633) = true := by
  rw [show mixedCheck b8633 = true from (numericMixedCheck_eq b8633).symm.trans (by decide +kernel : numericMixedCheck b8633 = true), Bool.true_or]

private theorem pass8633 : (mixedCheck b8633 || distinguishes numericPairs b8633 || distinguishes (singletonReturnSignature [32]) b8633) = true := by
  rw [baseline8633, Bool.true_or]

def b8634 : Bucket := ([5573, 392, 1569], [[10, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8634 : b8634.2.all (fun w => decide (numericShortKey w = b8634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8634 : (mixedCheck b8634 || distinguishes numericPairs b8634) = true := by
  rw [show mixedCheck b8634 = true from (numericMixedCheck_eq b8634).symm.trans (by decide +kernel : numericMixedCheck b8634 = true), Bool.true_or]

private theorem pass8634 : (mixedCheck b8634 || distinguishes numericPairs b8634 || distinguishes (singletonReturnSignature [32]) b8634) = true := by
  rw [baseline8634, Bool.true_or]

def b8635 : Bucket := ([5573, 399, 1606], [[10, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8635 : b8635.2.all (fun w => decide (numericShortKey w = b8635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8635 : (mixedCheck b8635 || distinguishes numericPairs b8635) = true := by
  rw [show mixedCheck b8635 = true from (numericMixedCheck_eq b8635).symm.trans (by decide +kernel : numericMixedCheck b8635 = true), Bool.true_or]

private theorem pass8635 : (mixedCheck b8635 || distinguishes numericPairs b8635 || distinguishes (singletonReturnSignature [32]) b8635) = true := by
  rw [baseline8635, Bool.true_or]

def b8636 : Bucket := ([5573, 403, 1607], [[10, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8636 : b8636.2.all (fun w => decide (numericShortKey w = b8636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8636 : (mixedCheck b8636 || distinguishes numericPairs b8636) = true := by
  rw [show mixedCheck b8636 = true from (numericMixedCheck_eq b8636).symm.trans (by decide +kernel : numericMixedCheck b8636 = true), Bool.true_or]

private theorem pass8636 : (mixedCheck b8636 || distinguishes numericPairs b8636 || distinguishes (singletonReturnSignature [32]) b8636) = true := by
  rw [baseline8636, Bool.true_or]

def b8637 : Bucket := ([5574, 370, 1409], [[8, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs8637 : b8637.2.all (fun w => decide (numericShortKey w = b8637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8637 : (mixedCheck b8637 || distinguishes numericPairs b8637) = true := by
  rw [show mixedCheck b8637 = true from (numericMixedCheck_eq b8637).symm.trans (by decide +kernel : numericMixedCheck b8637 = true), Bool.true_or]

private theorem pass8637 : (mixedCheck b8637 || distinguishes numericPairs b8637 || distinguishes (singletonReturnSignature [32]) b8637) = true := by
  rw [baseline8637, Bool.true_or]

def b8638 : Bucket := ([5574, 371, 1415], [[8, 5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8638 : b8638.2.all (fun w => decide (numericShortKey w = b8638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8638 : (mixedCheck b8638 || distinguishes numericPairs b8638) = true := by
  rw [show mixedCheck b8638 = true from (numericMixedCheck_eq b8638).symm.trans (by decide +kernel : numericMixedCheck b8638 = true), Bool.true_or]

private theorem pass8638 : (mixedCheck b8638 || distinguishes numericPairs b8638 || distinguishes (singletonReturnSignature [32]) b8638) = true := by
  rw [baseline8638, Bool.true_or]

def b8639 : Bucket := ([5574, 385, 1477], [[7, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8639 : b8639.2.all (fun w => decide (numericShortKey w = b8639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8639 : (mixedCheck b8639 || distinguishes numericPairs b8639) = true := by
  rw [show mixedCheck b8639 = true from (numericMixedCheck_eq b8639).symm.trans (by decide +kernel : numericMixedCheck b8639 = true), Bool.true_or]

private theorem pass8639 : (mixedCheck b8639 || distinguishes numericPairs b8639 || distinguishes (singletonReturnSignature [32]) b8639) = true := by
  rw [baseline8639, Bool.true_or]

def b8640 : Bucket := ([5574, 403, 1637], [[11, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8640 : b8640.2.all (fun w => decide (numericShortKey w = b8640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8640 : (mixedCheck b8640 || distinguishes numericPairs b8640) = true := by
  rw [show mixedCheck b8640 = true from (numericMixedCheck_eq b8640).symm.trans (by decide +kernel : numericMixedCheck b8640 = true), Bool.true_or]

private theorem pass8640 : (mixedCheck b8640 || distinguishes numericPairs b8640 || distinguishes (singletonReturnSignature [32]) b8640) = true := by
  rw [baseline8640, Bool.true_or]

def b8641 : Bucket := ([5575, 393, 1538], [[9, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8641 : b8641.2.all (fun w => decide (numericShortKey w = b8641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8641 : (mixedCheck b8641 || distinguishes numericPairs b8641) = true := by
  rw [show mixedCheck b8641 = true from (numericMixedCheck_eq b8641).symm.trans (by decide +kernel : numericMixedCheck b8641 = true), Bool.true_or]

private theorem pass8641 : (mixedCheck b8641 || distinguishes numericPairs b8641 || distinguishes (singletonReturnSignature [32]) b8641) = true := by
  rw [baseline8641, Bool.true_or]

def b8642 : Bucket := ([5575, 398, 1567], [[10, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8642 : b8642.2.all (fun w => decide (numericShortKey w = b8642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8642 : (mixedCheck b8642 || distinguishes numericPairs b8642) = true := by
  rw [show mixedCheck b8642 = true from (numericMixedCheck_eq b8642).symm.trans (by decide +kernel : numericMixedCheck b8642 = true), Bool.true_or]

private theorem pass8642 : (mixedCheck b8642 || distinguishes numericPairs b8642 || distinguishes (singletonReturnSignature [32]) b8642) = true := by
  rw [baseline8642, Bool.true_or]

def b8643 : Bucket := ([5575, 398, 1581], [[10, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8643 : b8643.2.all (fun w => decide (numericShortKey w = b8643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8643 : (mixedCheck b8643 || distinguishes numericPairs b8643) = true := by
  rw [show mixedCheck b8643 = true from (numericMixedCheck_eq b8643).symm.trans (by decide +kernel : numericMixedCheck b8643 = true), Bool.true_or]

private theorem pass8643 : (mixedCheck b8643 || distinguishes numericPairs b8643 || distinguishes (singletonReturnSignature [32]) b8643) = true := by
  rw [baseline8643, Bool.true_or]

def b8644 : Bucket := ([5576, 377, 1447], [[9, 7, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8644 : b8644.2.all (fun w => decide (numericShortKey w = b8644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8644 : (mixedCheck b8644 || distinguishes numericPairs b8644) = true := by
  rw [show mixedCheck b8644 = true from (numericMixedCheck_eq b8644).symm.trans (by decide +kernel : numericMixedCheck b8644 = true), Bool.true_or]

private theorem pass8644 : (mixedCheck b8644 || distinguishes numericPairs b8644 || distinguishes (singletonReturnSignature [32]) b8644) = true := by
  rw [baseline8644, Bool.true_or]

def b8645 : Bucket := ([5577, 378, 1418], [[8, 8, 6, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs8645 : b8645.2.all (fun w => decide (numericShortKey w = b8645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8645 : (mixedCheck b8645 || distinguishes numericPairs b8645) = true := by
  rw [show mixedCheck b8645 = true from (numericMixedCheck_eq b8645).symm.trans (by decide +kernel : numericMixedCheck b8645 = true), Bool.true_or]

private theorem pass8645 : (mixedCheck b8645 || distinguishes numericPairs b8645 || distinguishes (singletonReturnSignature [32]) b8645) = true := by
  rw [baseline8645, Bool.true_or]

def b8646 : Bucket := ([5578, 358, 1312], [[8, 7, 6, 6, 4, 2, 2, 1, 1]])

private theorem hs8646 : b8646.2.all (fun w => decide (numericShortKey w = b8646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8646 : (mixedCheck b8646 || distinguishes numericPairs b8646) = true := by
  rw [show mixedCheck b8646 = true from (numericMixedCheck_eq b8646).symm.trans (by decide +kernel : numericMixedCheck b8646 = true), Bool.true_or]

private theorem pass8646 : (mixedCheck b8646 || distinguishes numericPairs b8646 || distinguishes (singletonReturnSignature [32]) b8646) = true := by
  rw [baseline8646, Bool.true_or]

def b8647 : Bucket := ([5579, 384, 1466], [[7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8647 : b8647.2.all (fun w => decide (numericShortKey w = b8647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8647 : (mixedCheck b8647 || distinguishes numericPairs b8647) = true := by
  rw [show mixedCheck b8647 = true from (numericMixedCheck_eq b8647).symm.trans (by decide +kernel : numericMixedCheck b8647 = true), Bool.true_or]

private theorem pass8647 : (mixedCheck b8647 || distinguishes numericPairs b8647 || distinguishes (singletonReturnSignature [32]) b8647) = true := by
  rw [baseline8647, Bool.true_or]

def b8648 : Bucket := ([5582, 383, 1471], [[8, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8648 : b8648.2.all (fun w => decide (numericShortKey w = b8648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8648 : (mixedCheck b8648 || distinguishes numericPairs b8648) = true := by
  rw [show mixedCheck b8648 = true from (numericMixedCheck_eq b8648).symm.trans (by decide +kernel : numericMixedCheck b8648 = true), Bool.true_or]

private theorem pass8648 : (mixedCheck b8648 || distinguishes numericPairs b8648 || distinguishes (singletonReturnSignature [32]) b8648) = true := by
  rw [baseline8648, Bool.true_or]

def b8649 : Bucket := ([5582, 394, 1511], [[8, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8649 : b8649.2.all (fun w => decide (numericShortKey w = b8649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8649 : (mixedCheck b8649 || distinguishes numericPairs b8649) = true := by
  rw [show mixedCheck b8649 = true from (numericMixedCheck_eq b8649).symm.trans (by decide +kernel : numericMixedCheck b8649 = true), Bool.true_or]

private theorem pass8649 : (mixedCheck b8649 || distinguishes numericPairs b8649 || distinguishes (singletonReturnSignature [32]) b8649) = true := by
  rw [baseline8649, Bool.true_or]

def b8650 : Bucket := ([5583, 406, 1645], [[12, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8650 : b8650.2.all (fun w => decide (numericShortKey w = b8650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8650 : (mixedCheck b8650 || distinguishes numericPairs b8650) = true := by
  rw [show mixedCheck b8650 = true from (numericMixedCheck_eq b8650).symm.trans (by decide +kernel : numericMixedCheck b8650 = true), Bool.true_or]

private theorem pass8650 : (mixedCheck b8650 || distinguishes numericPairs b8650 || distinguishes (singletonReturnSignature [32]) b8650) = true := by
  rw [baseline8650, Bool.true_or]

def b8651 : Bucket := ([5585, 372, 1416], [[9, 8, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs8651 : b8651.2.all (fun w => decide (numericShortKey w = b8651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8651 : (mixedCheck b8651 || distinguishes numericPairs b8651) = true := by
  rw [show mixedCheck b8651 = true from (numericMixedCheck_eq b8651).symm.trans (by decide +kernel : numericMixedCheck b8651 = true), Bool.true_or]

private theorem pass8651 : (mixedCheck b8651 || distinguishes numericPairs b8651 || distinguishes (singletonReturnSignature [32]) b8651) = true := by
  rw [baseline8651, Bool.true_or]

def b8652 : Bucket := ([5586, 367, 1392], [[9, 6, 4, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs8652 : b8652.2.all (fun w => decide (numericShortKey w = b8652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8652 : (mixedCheck b8652 || distinguishes numericPairs b8652) = true := by
  rw [show mixedCheck b8652 = true from (numericMixedCheck_eq b8652).symm.trans (by decide +kernel : numericMixedCheck b8652 = true), Bool.true_or]

private theorem pass8652 : (mixedCheck b8652 || distinguishes numericPairs b8652 || distinguishes (singletonReturnSignature [32]) b8652) = true := by
  rw [baseline8652, Bool.true_or]

def b8653 : Bucket := ([5586, 379, 1463], [[10, 7, 6, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8653 : b8653.2.all (fun w => decide (numericShortKey w = b8653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8653 : (mixedCheck b8653 || distinguishes numericPairs b8653) = true := by
  rw [show mixedCheck b8653 = true from (numericMixedCheck_eq b8653).symm.trans (by decide +kernel : numericMixedCheck b8653 = true), Bool.true_or]

private theorem pass8653 : (mixedCheck b8653 || distinguishes numericPairs b8653 || distinguishes (singletonReturnSignature [32]) b8653) = true := by
  rw [baseline8653, Bool.true_or]

def b8654 : Bucket := ([5586, 382, 1505], [[10, 5, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs8654 : b8654.2.all (fun w => decide (numericShortKey w = b8654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8654 : (mixedCheck b8654 || distinguishes numericPairs b8654) = true := by
  rw [show mixedCheck b8654 = true from (numericMixedCheck_eq b8654).symm.trans (by decide +kernel : numericMixedCheck b8654 = true), Bool.true_or]

private theorem pass8654 : (mixedCheck b8654 || distinguishes numericPairs b8654 || distinguishes (singletonReturnSignature [32]) b8654) = true := by
  rw [baseline8654, Bool.true_or]

def b8655 : Bucket := ([5588, 379, 1442], [[8, 8, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8655 : b8655.2.all (fun w => decide (numericShortKey w = b8655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8655 : (mixedCheck b8655 || distinguishes numericPairs b8655) = true := by
  rw [show mixedCheck b8655 = true from (numericMixedCheck_eq b8655).symm.trans (by decide +kernel : numericMixedCheck b8655 = true), Bool.true_or]

private theorem pass8655 : (mixedCheck b8655 || distinguishes numericPairs b8655 || distinguishes (singletonReturnSignature [32]) b8655) = true := by
  rw [baseline8655, Bool.true_or]

def b8656 : Bucket := ([5588, 399, 1595], [[9, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8656 : b8656.2.all (fun w => decide (numericShortKey w = b8656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8656 : (mixedCheck b8656 || distinguishes numericPairs b8656) = true := by
  rw [show mixedCheck b8656 = true from (numericMixedCheck_eq b8656).symm.trans (by decide +kernel : numericMixedCheck b8656 = true), Bool.true_or]

private theorem pass8656 : (mixedCheck b8656 || distinguishes numericPairs b8656 || distinguishes (singletonReturnSignature [32]) b8656) = true := by
  rw [baseline8656, Bool.true_or]

def b8657 : Bucket := ([5589, 389, 1538], [[9, 7, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8657 : b8657.2.all (fun w => decide (numericShortKey w = b8657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8657 : (mixedCheck b8657 || distinguishes numericPairs b8657) = true := by
  rw [show mixedCheck b8657 = true from (numericMixedCheck_eq b8657).symm.trans (by decide +kernel : numericMixedCheck b8657 = true), Bool.true_or]

private theorem pass8657 : (mixedCheck b8657 || distinguishes numericPairs b8657 || distinguishes (singletonReturnSignature [32]) b8657) = true := by
  rw [baseline8657, Bool.true_or]

def b8658 : Bucket := ([5590, 367, 1370], [[8, 7, 7, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs8658 : b8658.2.all (fun w => decide (numericShortKey w = b8658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8658 : (mixedCheck b8658 || distinguishes numericPairs b8658) = true := by
  rw [show mixedCheck b8658 = true from (numericMixedCheck_eq b8658).symm.trans (by decide +kernel : numericMixedCheck b8658 = true), Bool.true_or]

private theorem pass8658 : (mixedCheck b8658 || distinguishes numericPairs b8658 || distinguishes (singletonReturnSignature [32]) b8658) = true := by
  rw [baseline8658, Bool.true_or]

def b8659 : Bucket := ([5590, 393, 1552], [[9, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8659 : b8659.2.all (fun w => decide (numericShortKey w = b8659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8659 : (mixedCheck b8659 || distinguishes numericPairs b8659) = true := by
  rw [show mixedCheck b8659 = true from (numericMixedCheck_eq b8659).symm.trans (by decide +kernel : numericMixedCheck b8659 = true), Bool.true_or]

private theorem pass8659 : (mixedCheck b8659 || distinguishes numericPairs b8659 || distinguishes (singletonReturnSignature [32]) b8659) = true := by
  rw [baseline8659, Bool.true_or]

def b8660 : Bucket := ([5590, 394, 1523], [[8, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8660 : b8660.2.all (fun w => decide (numericShortKey w = b8660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8660 : (mixedCheck b8660 || distinguishes numericPairs b8660) = true := by
  rw [show mixedCheck b8660 = true from (numericMixedCheck_eq b8660).symm.trans (by decide +kernel : numericMixedCheck b8660 = true), Bool.true_or]

private theorem pass8660 : (mixedCheck b8660 || distinguishes numericPairs b8660 || distinguishes (singletonReturnSignature [32]) b8660) = true := by
  rw [baseline8660, Bool.true_or]

def b8661 : Bucket := ([5590, 396, 1572], [[9, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8661 : b8661.2.all (fun w => decide (numericShortKey w = b8661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8661 : (mixedCheck b8661 || distinguishes numericPairs b8661) = true := by
  rw [show mixedCheck b8661 = true from (numericMixedCheck_eq b8661).symm.trans (by decide +kernel : numericMixedCheck b8661 = true), Bool.true_or]

private theorem pass8661 : (mixedCheck b8661 || distinguishes numericPairs b8661 || distinguishes (singletonReturnSignature [32]) b8661) = true := by
  rw [baseline8661, Bool.true_or]

def b8662 : Bucket := ([5591, 373, 1427], [[9, 8, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs8662 : b8662.2.all (fun w => decide (numericShortKey w = b8662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8662 : (mixedCheck b8662 || distinguishes numericPairs b8662) = true := by
  rw [show mixedCheck b8662 = true from (numericMixedCheck_eq b8662).symm.trans (by decide +kernel : numericMixedCheck b8662 = true), Bool.true_or]

private theorem pass8662 : (mixedCheck b8662 || distinguishes numericPairs b8662 || distinguishes (singletonReturnSignature [32]) b8662) = true := by
  rw [baseline8662, Bool.true_or]

def b8663 : Bucket := ([5591, 376, 1436], [[7, 7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8663 : b8663.2.all (fun w => decide (numericShortKey w = b8663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8663 : (mixedCheck b8663 || distinguishes numericPairs b8663) = true := by
  rw [show mixedCheck b8663 = true from (numericMixedCheck_eq b8663).symm.trans (by decide +kernel : numericMixedCheck b8663 = true), Bool.true_or]

private theorem pass8663 : (mixedCheck b8663 || distinguishes numericPairs b8663 || distinguishes (singletonReturnSignature [32]) b8663) = true := by
  rw [baseline8663, Bool.true_or]

def b8664 : Bucket := ([5591, 390, 1555], [[10, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8664 : b8664.2.all (fun w => decide (numericShortKey w = b8664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8664 : (mixedCheck b8664 || distinguishes numericPairs b8664) = true := by
  rw [show mixedCheck b8664 = true from (numericMixedCheck_eq b8664).symm.trans (by decide +kernel : numericMixedCheck b8664 = true), Bool.true_or]

private theorem pass8664 : (mixedCheck b8664 || distinguishes numericPairs b8664 || distinguishes (singletonReturnSignature [32]) b8664) = true := by
  rw [baseline8664, Bool.true_or]

def b8665 : Bucket := ([5591, 398, 1601], [[10, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8665 : b8665.2.all (fun w => decide (numericShortKey w = b8665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8665 : (mixedCheck b8665 || distinguishes numericPairs b8665) = true := by
  rw [show mixedCheck b8665 = true from (numericMixedCheck_eq b8665).symm.trans (by decide +kernel : numericMixedCheck b8665 = true), Bool.true_or]

private theorem pass8665 : (mixedCheck b8665 || distinguishes numericPairs b8665 || distinguishes (singletonReturnSignature [32]) b8665) = true := by
  rw [baseline8665, Bool.true_or]

def b8666 : Bucket := ([5591, 399, 1589], [[10, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8666 : b8666.2.all (fun w => decide (numericShortKey w = b8666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8666 : (mixedCheck b8666 || distinguishes numericPairs b8666) = true := by
  rw [show mixedCheck b8666 = true from (numericMixedCheck_eq b8666).symm.trans (by decide +kernel : numericMixedCheck b8666 = true), Bool.true_or]

private theorem pass8666 : (mixedCheck b8666 || distinguishes numericPairs b8666 || distinguishes (singletonReturnSignature [32]) b8666) = true := by
  rw [baseline8666, Bool.true_or]

def b8667 : Bucket := ([5591, 403, 1626], [[10, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8667 : b8667.2.all (fun w => decide (numericShortKey w = b8667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8667 : (mixedCheck b8667 || distinguishes numericPairs b8667) = true := by
  rw [show mixedCheck b8667 = true from (numericMixedCheck_eq b8667).symm.trans (by decide +kernel : numericMixedCheck b8667 = true), Bool.true_or]

private theorem pass8667 : (mixedCheck b8667 || distinguishes numericPairs b8667 || distinguishes (singletonReturnSignature [32]) b8667) = true := by
  rw [baseline8667, Bool.true_or]

def b8668 : Bucket := ([5592, 373, 1397], [[8, 7, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs8668 : b8668.2.all (fun w => decide (numericShortKey w = b8668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8668 : (mixedCheck b8668 || distinguishes numericPairs b8668) = true := by
  rw [show mixedCheck b8668 = true from (numericMixedCheck_eq b8668).symm.trans (by decide +kernel : numericMixedCheck b8668 = true), Bool.true_or]

private theorem pass8668 : (mixedCheck b8668 || distinguishes numericPairs b8668 || distinguishes (singletonReturnSignature [32]) b8668) = true := by
  rw [baseline8668, Bool.true_or]

def b8669 : Bucket := ([5592, 374, 1427], [[7, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8669 : b8669.2.all (fun w => decide (numericShortKey w = b8669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8669 : (mixedCheck b8669 || distinguishes numericPairs b8669) = true := by
  rw [show mixedCheck b8669 = true from (numericMixedCheck_eq b8669).symm.trans (by decide +kernel : numericMixedCheck b8669 = true), Bool.true_or]

private theorem pass8669 : (mixedCheck b8669 || distinguishes numericPairs b8669 || distinguishes (singletonReturnSignature [32]) b8669) = true := by
  rw [baseline8669, Bool.true_or]

def b8670 : Bucket := ([5592, 392, 1537], [[11, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8670 : b8670.2.all (fun w => decide (numericShortKey w = b8670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8670 : (mixedCheck b8670 || distinguishes numericPairs b8670) = true := by
  rw [show mixedCheck b8670 = true from (numericMixedCheck_eq b8670).symm.trans (by decide +kernel : numericMixedCheck b8670 = true), Bool.true_or]

private theorem pass8670 : (mixedCheck b8670 || distinguishes numericPairs b8670 || distinguishes (singletonReturnSignature [32]) b8670) = true := by
  rw [baseline8670, Bool.true_or]

def b8671 : Bucket := ([5593, 357, 1310], [[8, 7, 5, 5, 5, 3, 2, 1, 1]])

private theorem hs8671 : b8671.2.all (fun w => decide (numericShortKey w = b8671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8671 : (mixedCheck b8671 || distinguishes numericPairs b8671) = true := by
  rw [show mixedCheck b8671 = true from (numericMixedCheck_eq b8671).symm.trans (by decide +kernel : numericMixedCheck b8671 = true), Bool.true_or]

private theorem pass8671 : (mixedCheck b8671 || distinguishes numericPairs b8671 || distinguishes (singletonReturnSignature [32]) b8671) = true := by
  rw [baseline8671, Bool.true_or]

def b8672 : Bucket := ([5593, 385, 1498], [[8, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8672 : b8672.2.all (fun w => decide (numericShortKey w = b8672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8672 : (mixedCheck b8672 || distinguishes numericPairs b8672) = true := by
  rw [show mixedCheck b8672 = true from (numericMixedCheck_eq b8672).symm.trans (by decide +kernel : numericMixedCheck b8672 = true), Bool.true_or]

private theorem pass8672 : (mixedCheck b8672 || distinguishes numericPairs b8672 || distinguishes (singletonReturnSignature [32]) b8672) = true := by
  rw [baseline8672, Bool.true_or]

def b8673 : Bucket := ([5593, 401, 1601], [[10, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8673 : b8673.2.all (fun w => decide (numericShortKey w = b8673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8673 : (mixedCheck b8673 || distinguishes numericPairs b8673) = true := by
  rw [show mixedCheck b8673 = true from (numericMixedCheck_eq b8673).symm.trans (by decide +kernel : numericMixedCheck b8673 = true), Bool.true_or]

private theorem pass8673 : (mixedCheck b8673 || distinguishes numericPairs b8673 || distinguishes (singletonReturnSignature [32]) b8673) = true := by
  rw [baseline8673, Bool.true_or]

def b8674 : Bucket := ([5594, 386, 1469], [[8, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8674 : b8674.2.all (fun w => decide (numericShortKey w = b8674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8674 : (mixedCheck b8674 || distinguishes numericPairs b8674) = true := by
  rw [show mixedCheck b8674 = true from (numericMixedCheck_eq b8674).symm.trans (by decide +kernel : numericMixedCheck b8674 = true), Bool.true_or]

private theorem pass8674 : (mixedCheck b8674 || distinguishes numericPairs b8674 || distinguishes (singletonReturnSignature [32]) b8674) = true := by
  rw [baseline8674, Bool.true_or]

def b8675 : Bucket := ([5594, 402, 1601], [[11, 9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8675 : b8675.2.all (fun w => decide (numericShortKey w = b8675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8675 : (mixedCheck b8675 || distinguishes numericPairs b8675) = true := by
  rw [show mixedCheck b8675 = true from (numericMixedCheck_eq b8675).symm.trans (by decide +kernel : numericMixedCheck b8675 = true), Bool.true_or]

private theorem pass8675 : (mixedCheck b8675 || distinguishes numericPairs b8675 || distinguishes (singletonReturnSignature [32]) b8675) = true := by
  rw [baseline8675, Bool.true_or]

def b8676 : Bucket := ([5595, 393, 1547], [[10, 8, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8676 : b8676.2.all (fun w => decide (numericShortKey w = b8676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8676 : (mixedCheck b8676 || distinguishes numericPairs b8676) = true := by
  rw [show mixedCheck b8676 = true from (numericMixedCheck_eq b8676).symm.trans (by decide +kernel : numericMixedCheck b8676 = true), Bool.true_or]

private theorem pass8676 : (mixedCheck b8676 || distinguishes numericPairs b8676 || distinguishes (singletonReturnSignature [32]) b8676) = true := by
  rw [baseline8676, Bool.true_or]

def b8677 : Bucket := ([5595, 395, 1554], [[9, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8677 : b8677.2.all (fun w => decide (numericShortKey w = b8677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8677 : (mixedCheck b8677 || distinguishes numericPairs b8677) = true := by
  rw [show mixedCheck b8677 = true from (numericMixedCheck_eq b8677).symm.trans (by decide +kernel : numericMixedCheck b8677 = true), Bool.true_or]

private theorem pass8677 : (mixedCheck b8677 || distinguishes numericPairs b8677 || distinguishes (singletonReturnSignature [32]) b8677) = true := by
  rw [baseline8677, Bool.true_or]

def b8678 : Bucket := ([5595, 397, 1569], [[11, 8, 3, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8678 : b8678.2.all (fun w => decide (numericShortKey w = b8678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8678 : (mixedCheck b8678 || distinguishes numericPairs b8678) = true := by
  rw [show mixedCheck b8678 = true from (numericMixedCheck_eq b8678).symm.trans (by decide +kernel : numericMixedCheck b8678 = true), Bool.true_or]

private theorem pass8678 : (mixedCheck b8678 || distinguishes numericPairs b8678 || distinguishes (singletonReturnSignature [32]) b8678) = true := by
  rw [baseline8678, Bool.true_or]

def b8679 : Bucket := ([5595, 402, 1575], [[10, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8679 : b8679.2.all (fun w => decide (numericShortKey w = b8679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8679 : (mixedCheck b8679 || distinguishes numericPairs b8679) = true := by
  rw [show mixedCheck b8679 = true from (numericMixedCheck_eq b8679).symm.trans (by decide +kernel : numericMixedCheck b8679 = true), Bool.true_or]

private theorem pass8679 : (mixedCheck b8679 || distinguishes numericPairs b8679 || distinguishes (singletonReturnSignature [32]) b8679) = true := by
  rw [baseline8679, Bool.true_or]

def b8680 : Bucket := ([5596, 371, 1406], [[7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8680 : b8680.2.all (fun w => decide (numericShortKey w = b8680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8680 : (mixedCheck b8680 || distinguishes numericPairs b8680) = true := by
  rw [show mixedCheck b8680 = true from (numericMixedCheck_eq b8680).symm.trans (by decide +kernel : numericMixedCheck b8680 = true), Bool.true_or]

private theorem pass8680 : (mixedCheck b8680 || distinguishes numericPairs b8680 || distinguishes (singletonReturnSignature [32]) b8680) = true := by
  rw [baseline8680, Bool.true_or]

def b8681 : Bucket := ([5596, 374, 1399], [[8, 7, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs8681 : b8681.2.all (fun w => decide (numericShortKey w = b8681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8681 : (mixedCheck b8681 || distinguishes numericPairs b8681) = true := by
  rw [show mixedCheck b8681 = true from (numericMixedCheck_eq b8681).symm.trans (by decide +kernel : numericMixedCheck b8681 = true), Bool.true_or]

private theorem pass8681 : (mixedCheck b8681 || distinguishes numericPairs b8681 || distinguishes (singletonReturnSignature [32]) b8681) = true := by
  rw [baseline8681, Bool.true_or]

def b8682 : Bucket := ([5597, 368, 1383], [[9, 7, 4, 4, 4, 4, 2, 2, 1], [9, 8, 6, 6, 2, 2, 2, 1, 1]])

private theorem hs8682 : b8682.2.all (fun w => decide (numericShortKey w = b8682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8682 : (mixedCheck b8682 || distinguishes numericPairs b8682) = true := by
  rw [show mixedCheck b8682 = true from (numericMixedCheck_eq b8682).symm.trans (by decide +kernel : numericMixedCheck b8682 = true), Bool.true_or]

private theorem pass8682 : (mixedCheck b8682 || distinguishes numericPairs b8682 || distinguishes (singletonReturnSignature [32]) b8682) = true := by
  rw [baseline8682, Bool.true_or]

def b8683 : Bucket := ([5598, 373, 1403], [[7, 7, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs8683 : b8683.2.all (fun w => decide (numericShortKey w = b8683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8683 : (mixedCheck b8683 || distinguishes numericPairs b8683) = true := by
  rw [show mixedCheck b8683 = true from (numericMixedCheck_eq b8683).symm.trans (by decide +kernel : numericMixedCheck b8683 = true), Bool.true_or]

private theorem pass8683 : (mixedCheck b8683 || distinguishes numericPairs b8683 || distinguishes (singletonReturnSignature [32]) b8683) = true := by
  rw [baseline8683, Bool.true_or]

def b8684 : Bucket := ([5599, 396, 1582], [[10, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8684 : b8684.2.all (fun w => decide (numericShortKey w = b8684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8684 : (mixedCheck b8684 || distinguishes numericPairs b8684) = true := by
  rw [show mixedCheck b8684 = true from (numericMixedCheck_eq b8684).symm.trans (by decide +kernel : numericMixedCheck b8684 = true), Bool.true_or]

private theorem pass8684 : (mixedCheck b8684 || distinguishes numericPairs b8684 || distinguishes (singletonReturnSignature [32]) b8684) = true := by
  rw [baseline8684, Bool.true_or]

def b8685 : Bucket := ([5600, 377, 1457], [[9, 7, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8685 : b8685.2.all (fun w => decide (numericShortKey w = b8685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8685 : (mixedCheck b8685 || distinguishes numericPairs b8685) = true := by
  rw [show mixedCheck b8685 = true from (numericMixedCheck_eq b8685).symm.trans (by decide +kernel : numericMixedCheck b8685 = true), Bool.true_or]

private theorem pass8685 : (mixedCheck b8685 || distinguishes numericPairs b8685 || distinguishes (singletonReturnSignature [32]) b8685) = true := by
  rw [baseline8685, Bool.true_or]

def b8686 : Bucket := ([5600, 380, 1460], [[7, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8686 : b8686.2.all (fun w => decide (numericShortKey w = b8686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8686 : (mixedCheck b8686 || distinguishes numericPairs b8686) = true := by
  rw [show mixedCheck b8686 = true from (numericMixedCheck_eq b8686).symm.trans (by decide +kernel : numericMixedCheck b8686 = true), Bool.true_or]

private theorem pass8686 : (mixedCheck b8686 || distinguishes numericPairs b8686 || distinguishes (singletonReturnSignature [32]) b8686) = true := by
  rw [baseline8686, Bool.true_or]

def b8687 : Bucket := ([5600, 384, 1466], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8687 : b8687.2.all (fun w => decide (numericShortKey w = b8687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8687 : (mixedCheck b8687 || distinguishes numericPairs b8687) = true := by
  rw [show mixedCheck b8687 = true from (numericMixedCheck_eq b8687).symm.trans (by decide +kernel : numericMixedCheck b8687 = true), Bool.true_or]

private theorem pass8687 : (mixedCheck b8687 || distinguishes numericPairs b8687 || distinguishes (singletonReturnSignature [32]) b8687) = true := by
  rw [baseline8687, Bool.true_or]

def b8688 : Bucket := ([5601, 373, 1408], [[7, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8688 : b8688.2.all (fun w => decide (numericShortKey w = b8688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8688 : (mixedCheck b8688 || distinguishes numericPairs b8688) = true := by
  rw [show mixedCheck b8688 = true from (numericMixedCheck_eq b8688).symm.trans (by decide +kernel : numericMixedCheck b8688 = true), Bool.true_or]

private theorem pass8688 : (mixedCheck b8688 || distinguishes numericPairs b8688 || distinguishes (singletonReturnSignature [32]) b8688) = true := by
  rw [baseline8688, Bool.true_or]

def b8689 : Bucket := ([5601, 379, 1439], [[8, 8, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8689 : b8689.2.all (fun w => decide (numericShortKey w = b8689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8689 : (mixedCheck b8689 || distinguishes numericPairs b8689) = true := by
  rw [show mixedCheck b8689 = true from (numericMixedCheck_eq b8689).symm.trans (by decide +kernel : numericMixedCheck b8689 = true), Bool.true_or]

private theorem pass8689 : (mixedCheck b8689 || distinguishes numericPairs b8689 || distinguishes (singletonReturnSignature [32]) b8689) = true := by
  rw [baseline8689, Bool.true_or]

def b8690 : Bucket := ([5601, 393, 1555], [[10, 8, 6, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8690 : b8690.2.all (fun w => decide (numericShortKey w = b8690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8690 : (mixedCheck b8690 || distinguishes numericPairs b8690) = true := by
  rw [show mixedCheck b8690 = true from (numericMixedCheck_eq b8690).symm.trans (by decide +kernel : numericMixedCheck b8690 = true), Bool.true_or]

private theorem pass8690 : (mixedCheck b8690 || distinguishes numericPairs b8690 || distinguishes (singletonReturnSignature [32]) b8690) = true := by
  rw [baseline8690, Bool.true_or]

def b8691 : Bucket := ([5601, 396, 1597], [[10, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8691 : b8691.2.all (fun w => decide (numericShortKey w = b8691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8691 : (mixedCheck b8691 || distinguishes numericPairs b8691) = true := by
  rw [show mixedCheck b8691 = true from (numericMixedCheck_eq b8691).symm.trans (by decide +kernel : numericMixedCheck b8691 = true), Bool.true_or]

private theorem pass8691 : (mixedCheck b8691 || distinguishes numericPairs b8691 || distinguishes (singletonReturnSignature [32]) b8691) = true := by
  rw [baseline8691, Bool.true_or]

def b8692 : Bucket := ([5601, 405, 1605], [[11, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8692 : b8692.2.all (fun w => decide (numericShortKey w = b8692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8692 : (mixedCheck b8692 || distinguishes numericPairs b8692) = true := by
  rw [show mixedCheck b8692 = true from (numericMixedCheck_eq b8692).symm.trans (by decide +kernel : numericMixedCheck b8692 = true), Bool.true_or]

private theorem pass8692 : (mixedCheck b8692 || distinguishes numericPairs b8692 || distinguishes (singletonReturnSignature [32]) b8692) = true := by
  rw [baseline8692, Bool.true_or]

def b8693 : Bucket := ([5604, 370, 1404], [[7, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8693 : b8693.2.all (fun w => decide (numericShortKey w = b8693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8693 : (mixedCheck b8693 || distinguishes numericPairs b8693) = true := by
  rw [show mixedCheck b8693 = true from (numericMixedCheck_eq b8693).symm.trans (by decide +kernel : numericMixedCheck b8693 = true), Bool.true_or]

private theorem pass8693 : (mixedCheck b8693 || distinguishes numericPairs b8693 || distinguishes (singletonReturnSignature [32]) b8693) = true := by
  rw [baseline8693, Bool.true_or]

def b8694 : Bucket := ([5604, 371, 1395], [[9, 8, 8, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs8694 : b8694.2.all (fun w => decide (numericShortKey w = b8694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8694 : (mixedCheck b8694 || distinguishes numericPairs b8694) = true := by
  rw [show mixedCheck b8694 = true from (numericMixedCheck_eq b8694).symm.trans (by decide +kernel : numericMixedCheck b8694 = true), Bool.true_or]

private theorem pass8694 : (mixedCheck b8694 || distinguishes numericPairs b8694 || distinguishes (singletonReturnSignature [32]) b8694) = true := by
  rw [baseline8694, Bool.true_or]

def b8695 : Bucket := ([5605, 386, 1495], [[8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8695 : b8695.2.all (fun w => decide (numericShortKey w = b8695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8695 : (mixedCheck b8695 || distinguishes numericPairs b8695) = true := by
  rw [show mixedCheck b8695 = true from (numericMixedCheck_eq b8695).symm.trans (by decide +kernel : numericMixedCheck b8695 = true), Bool.true_or]

private theorem pass8695 : (mixedCheck b8695 || distinguishes numericPairs b8695 || distinguishes (singletonReturnSignature [32]) b8695) = true := by
  rw [baseline8695, Bool.true_or]

def b8696 : Bucket := ([5606, 379, 1454], [[7, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8696 : b8696.2.all (fun w => decide (numericShortKey w = b8696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8696 : (mixedCheck b8696 || distinguishes numericPairs b8696) = true := by
  rw [show mixedCheck b8696 = true from (numericMixedCheck_eq b8696).symm.trans (by decide +kernel : numericMixedCheck b8696 = true), Bool.true_or]

private theorem pass8696 : (mixedCheck b8696 || distinguishes numericPairs b8696 || distinguishes (singletonReturnSignature [32]) b8696) = true := by
  rw [baseline8696, Bool.true_or]

def b8697 : Bucket := ([5606, 388, 1499], [[9, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8697 : b8697.2.all (fun w => decide (numericShortKey w = b8697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8697 : (mixedCheck b8697 || distinguishes numericPairs b8697) = true := by
  rw [show mixedCheck b8697 = true from (numericMixedCheck_eq b8697).symm.trans (by decide +kernel : numericMixedCheck b8697 = true), Bool.true_or]

private theorem pass8697 : (mixedCheck b8697 || distinguishes numericPairs b8697 || distinguishes (singletonReturnSignature [32]) b8697) = true := by
  rw [baseline8697, Bool.true_or]

def b8698 : Bucket := ([5607, 373, 1406], [[7, 7, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8698 : b8698.2.all (fun w => decide (numericShortKey w = b8698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8698 : (mixedCheck b8698 || distinguishes numericPairs b8698) = true := by
  rw [show mixedCheck b8698 = true from (numericMixedCheck_eq b8698).symm.trans (by decide +kernel : numericMixedCheck b8698 = true), Bool.true_or]

private theorem pass8698 : (mixedCheck b8698 || distinguishes numericPairs b8698 || distinguishes (singletonReturnSignature [32]) b8698) = true := by
  rw [baseline8698, Bool.true_or]

def b8699 : Bucket := ([5607, 373, 1422], [[8, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8699 : b8699.2.all (fun w => decide (numericShortKey w = b8699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8699 : (mixedCheck b8699 || distinguishes numericPairs b8699) = true := by
  rw [show mixedCheck b8699 = true from (numericMixedCheck_eq b8699).symm.trans (by decide +kernel : numericMixedCheck b8699 = true), Bool.true_or]

private theorem pass8699 : (mixedCheck b8699 || distinguishes numericPairs b8699 || distinguishes (singletonReturnSignature [32]) b8699) = true := by
  rw [baseline8699, Bool.true_or]

def b8700 : Bucket := ([5607, 374, 1406], [[8, 8, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs8700 : b8700.2.all (fun w => decide (numericShortKey w = b8700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8700 : (mixedCheck b8700 || distinguishes numericPairs b8700) = true := by
  rw [show mixedCheck b8700 = true from (numericMixedCheck_eq b8700).symm.trans (by decide +kernel : numericMixedCheck b8700 = true), Bool.true_or]

private theorem pass8700 : (mixedCheck b8700 || distinguishes numericPairs b8700 || distinguishes (singletonReturnSignature [32]) b8700) = true := by
  rw [baseline8700, Bool.true_or]

def b8701 : Bucket := ([5609, 383, 1453], [[8, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8701 : b8701.2.all (fun w => decide (numericShortKey w = b8701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8701 : (mixedCheck b8701 || distinguishes numericPairs b8701) = true := by
  rw [show mixedCheck b8701 = true from (numericMixedCheck_eq b8701).symm.trans (by decide +kernel : numericMixedCheck b8701 = true), Bool.true_or]

private theorem pass8701 : (mixedCheck b8701 || distinguishes numericPairs b8701 || distinguishes (singletonReturnSignature [32]) b8701) = true := by
  rw [baseline8701, Bool.true_or]

def b8702 : Bucket := ([5609, 384, 1499], [[9, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8702 : b8702.2.all (fun w => decide (numericShortKey w = b8702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8702 : (mixedCheck b8702 || distinguishes numericPairs b8702) = true := by
  rw [show mixedCheck b8702 = true from (numericMixedCheck_eq b8702).symm.trans (by decide +kernel : numericMixedCheck b8702 = true), Bool.true_or]

private theorem pass8702 : (mixedCheck b8702 || distinguishes numericPairs b8702 || distinguishes (singletonReturnSignature [32]) b8702) = true := by
  rw [baseline8702, Bool.true_or]

def b8703 : Bucket := ([5610, 365, 1355], [[7, 6, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8703 : b8703.2.all (fun w => decide (numericShortKey w = b8703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8703 : (mixedCheck b8703 || distinguishes numericPairs b8703) = true := by
  rw [show mixedCheck b8703 = true from (numericMixedCheck_eq b8703).symm.trans (by decide +kernel : numericMixedCheck b8703 = true), Bool.true_or]

private theorem pass8703 : (mixedCheck b8703 || distinguishes numericPairs b8703 || distinguishes (singletonReturnSignature [32]) b8703) = true := by
  rw [baseline8703, Bool.true_or]

def chunk67 : List Bucket := [b8576, b8577, b8578, b8579, b8580, b8581, b8582, b8583, b8584, b8585, b8586, b8587, b8588, b8589, b8590, b8591, b8592, b8593, b8594, b8595, b8596, b8597, b8598, b8599, b8600, b8601, b8602, b8603, b8604, b8605, b8606, b8607, b8608, b8609, b8610, b8611, b8612, b8613, b8614, b8615, b8616, b8617, b8618, b8619, b8620, b8621, b8622, b8623, b8624, b8625, b8626, b8627, b8628, b8629, b8630, b8631, b8632, b8633, b8634, b8635, b8636, b8637, b8638, b8639, b8640, b8641, b8642, b8643, b8644, b8645, b8646, b8647, b8648, b8649, b8650, b8651, b8652, b8653, b8654, b8655, b8656, b8657, b8658, b8659, b8660, b8661, b8662, b8663, b8664, b8665, b8666, b8667, b8668, b8669, b8670, b8671, b8672, b8673, b8674, b8675, b8676, b8677, b8678, b8679, b8680, b8681, b8682, b8683, b8684, b8685, b8686, b8687, b8688, b8689, b8690, b8691, b8692, b8693, b8694, b8695, b8696, b8697, b8698, b8699, b8700, b8701, b8702, b8703]

theorem chunk67_checks : chunk67.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk67, List.all_cons, List.all_nil, Bool.true_and, pass8576, pass8577, pass8578, pass8579, pass8580, pass8581, pass8582, pass8583, pass8584, pass8585, pass8586, pass8587, pass8588, pass8589, pass8590, pass8591, pass8592, pass8593, pass8594, pass8595, pass8596, pass8597, pass8598, pass8599, pass8600, pass8601, pass8602, pass8603, pass8604, pass8605, pass8606, pass8607, pass8608, pass8609, pass8610, pass8611, pass8612, pass8613, pass8614, pass8615, pass8616, pass8617, pass8618, pass8619, pass8620, pass8621, pass8622, pass8623, pass8624, pass8625, pass8626, pass8627, pass8628, pass8629, pass8630, pass8631, pass8632, pass8633, pass8634, pass8635, pass8636, pass8637, pass8638, pass8639, pass8640, pass8641, pass8642, pass8643, pass8644, pass8645, pass8646, pass8647, pass8648, pass8649, pass8650, pass8651, pass8652, pass8653, pass8654, pass8655, pass8656, pass8657, pass8658, pass8659, pass8660, pass8661, pass8662, pass8663, pass8664, pass8665, pass8666, pass8667, pass8668, pass8669, pass8670, pass8671, pass8672, pass8673, pass8674, pass8675, pass8676, pass8677, pass8678, pass8679, pass8680, pass8681, pass8682, pass8683, pass8684, pass8685, pass8686, pass8687, pass8688, pass8689, pass8690, pass8691, pass8692, pass8693, pass8694, pass8695, pass8696, pass8697, pass8698, pass8699, pass8700, pass8701, pass8702, pass8703]

theorem chunk67_keys : chunk67.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk67, List.all_cons, List.all_nil, Bool.true_and, hs8576, hs8577, hs8578, hs8579, hs8580, hs8581, hs8582, hs8583, hs8584, hs8585, hs8586, hs8587, hs8588, hs8589, hs8590, hs8591, hs8592, hs8593, hs8594, hs8595, hs8596, hs8597, hs8598, hs8599, hs8600, hs8601, hs8602, hs8603, hs8604, hs8605, hs8606, hs8607, hs8608, hs8609, hs8610, hs8611, hs8612, hs8613, hs8614, hs8615, hs8616, hs8617, hs8618, hs8619, hs8620, hs8621, hs8622, hs8623, hs8624, hs8625, hs8626, hs8627, hs8628, hs8629, hs8630, hs8631, hs8632, hs8633, hs8634, hs8635, hs8636, hs8637, hs8638, hs8639, hs8640, hs8641, hs8642, hs8643, hs8644, hs8645, hs8646, hs8647, hs8648, hs8649, hs8650, hs8651, hs8652, hs8653, hs8654, hs8655, hs8656, hs8657, hs8658, hs8659, hs8660, hs8661, hs8662, hs8663, hs8664, hs8665, hs8666, hs8667, hs8668, hs8669, hs8670, hs8671, hs8672, hs8673, hs8674, hs8675, hs8676, hs8677, hs8678, hs8679, hs8680, hs8681, hs8682, hs8683, hs8684, hs8685, hs8686, hs8687, hs8688, hs8689, hs8690, hs8691, hs8692, hs8693, hs8694, hs8695, hs8696, hs8697, hs8698, hs8699, hs8700, hs8701, hs8702, hs8703]

end AllDiagrams.NumericCompact37
