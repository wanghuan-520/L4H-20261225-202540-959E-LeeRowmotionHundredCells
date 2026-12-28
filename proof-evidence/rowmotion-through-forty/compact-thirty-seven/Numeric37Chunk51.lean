import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6528 : Bucket := ([4588, 350, 1224], [[7, 6, 4, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs6528 : b6528.2.all (fun w => decide (numericShortKey w = b6528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6528 : (mixedCheck b6528 || distinguishes numericPairs b6528) = true := by
  rw [show mixedCheck b6528 = true from (numericMixedCheck_eq b6528).symm.trans (by decide +kernel : numericMixedCheck b6528 = true), Bool.true_or]

private theorem pass6528 : (mixedCheck b6528 || distinguishes numericPairs b6528 || distinguishes (singletonReturnSignature [32]) b6528) = true := by
  rw [baseline6528, Bool.true_or]

def b6529 : Bucket := ([4588, 372, 1376], [[7, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6529 : b6529.2.all (fun w => decide (numericShortKey w = b6529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6529 : (mixedCheck b6529 || distinguishes numericPairs b6529) = true := by
  rw [show mixedCheck b6529 = true from (numericMixedCheck_eq b6529).symm.trans (by decide +kernel : numericMixedCheck b6529 = true), Bool.true_or]

private theorem pass6529 : (mixedCheck b6529 || distinguishes numericPairs b6529 || distinguishes (singletonReturnSignature [32]) b6529) = true := by
  rw [baseline6529, Bool.true_or]

def b6530 : Bucket := ([4589, 346, 1188], [[7, 6, 6, 5, 4, 4, 2, 2, 1]])

private theorem hs6530 : b6530.2.all (fun w => decide (numericShortKey w = b6530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6530 : (mixedCheck b6530 || distinguishes numericPairs b6530) = true := by
  rw [show mixedCheck b6530 = true from (numericMixedCheck_eq b6530).symm.trans (by decide +kernel : numericMixedCheck b6530 = true), Bool.true_or]

private theorem pass6530 : (mixedCheck b6530 || distinguishes numericPairs b6530 || distinguishes (singletonReturnSignature [32]) b6530) = true := by
  rw [baseline6530, Bool.true_or]

def b6531 : Bucket := ([4589, 386, 1391], [[8, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6531 : b6531.2.all (fun w => decide (numericShortKey w = b6531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6531 : (mixedCheck b6531 || distinguishes numericPairs b6531) = true := by
  rw [show mixedCheck b6531 = true from (numericMixedCheck_eq b6531).symm.trans (by decide +kernel : numericMixedCheck b6531 = true), Bool.true_or]

private theorem pass6531 : (mixedCheck b6531 || distinguishes numericPairs b6531 || distinguishes (singletonReturnSignature [32]) b6531) = true := by
  rw [baseline6531, Bool.true_or]

def b6532 : Bucket := ([4589, 388, 1404], [[8, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6532 : b6532.2.all (fun w => decide (numericShortKey w = b6532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6532 : (mixedCheck b6532 || distinguishes numericPairs b6532) = true := by
  rw [show mixedCheck b6532 = true from (numericMixedCheck_eq b6532).symm.trans (by decide +kernel : numericMixedCheck b6532 = true), Bool.true_or]

private theorem pass6532 : (mixedCheck b6532 || distinguishes numericPairs b6532 || distinguishes (singletonReturnSignature [32]) b6532) = true := by
  rw [baseline6532, Bool.true_or]

def b6533 : Bucket := ([4590, 350, 1226], [[7, 6, 4, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs6533 : b6533.2.all (fun w => decide (numericShortKey w = b6533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6533 : (mixedCheck b6533 || distinguishes numericPairs b6533) = true := by
  rw [show mixedCheck b6533 = true from (numericMixedCheck_eq b6533).symm.trans (by decide +kernel : numericMixedCheck b6533 = true), Bool.true_or]

private theorem pass6533 : (mixedCheck b6533 || distinguishes numericPairs b6533 || distinguishes (singletonReturnSignature [32]) b6533) = true := by
  rw [baseline6533, Bool.true_or]

def b6534 : Bucket := ([4590, 391, 1451], [[11, 9, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6534 : b6534.2.all (fun w => decide (numericShortKey w = b6534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6534 : (mixedCheck b6534 || distinguishes numericPairs b6534) = true := by
  rw [show mixedCheck b6534 = true from (numericMixedCheck_eq b6534).symm.trans (by decide +kernel : numericMixedCheck b6534 = true), Bool.true_or]

private theorem pass6534 : (mixedCheck b6534 || distinguishes numericPairs b6534 || distinguishes (singletonReturnSignature [32]) b6534) = true := by
  rw [baseline6534, Bool.true_or]

def b6535 : Bucket := ([4591, 355, 1218], [[8, 7, 7, 4, 3, 3, 3, 2], [8, 8, 7, 4, 3, 3, 3, 1]])

private theorem hs6535 : b6535.2.all (fun w => decide (numericShortKey w = b6535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6535 : (mixedCheck b6535 || distinguishes numericPairs b6535) = true := by
  rw [show mixedCheck b6535 = true from (numericMixedCheck_eq b6535).symm.trans (by decide +kernel : numericMixedCheck b6535 = true), Bool.true_or]

private theorem pass6535 : (mixedCheck b6535 || distinguishes numericPairs b6535 || distinguishes (singletonReturnSignature [32]) b6535) = true := by
  rw [baseline6535, Bool.true_or]

def b6536 : Bucket := ([4592, 382, 1400], [[10, 7, 6, 2, 2, 2, 2, 2, 2, 2], [10, 10, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6536 : b6536.2.all (fun w => decide (numericShortKey w = b6536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6536 : (mixedCheck b6536 || distinguishes numericPairs b6536) = true := by
  rw [show mixedCheck b6536 = true from (numericMixedCheck_eq b6536).symm.trans (by decide +kernel : numericMixedCheck b6536 = true), Bool.true_or]

private theorem pass6536 : (mixedCheck b6536 || distinguishes numericPairs b6536 || distinguishes (singletonReturnSignature [32]) b6536) = true := by
  rw [baseline6536, Bool.true_or]

def b6537 : Bucket := ([4593, 352, 1251], [[8, 5, 4, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs6537 : b6537.2.all (fun w => decide (numericShortKey w = b6537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6537 : (mixedCheck b6537 || distinguishes numericPairs b6537) = true := by
  rw [show mixedCheck b6537 = true from (numericMixedCheck_eq b6537).symm.trans (by decide +kernel : numericMixedCheck b6537 = true), Bool.true_or]

private theorem pass6537 : (mixedCheck b6537 || distinguishes numericPairs b6537 || distinguishes (singletonReturnSignature [32]) b6537) = true := by
  rw [baseline6537, Bool.true_or]

def b6538 : Bucket := ([4593, 395, 1521], [[11, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6538 : b6538.2.all (fun w => decide (numericShortKey w = b6538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6538 : (mixedCheck b6538 || distinguishes numericPairs b6538) = true := by
  rw [show mixedCheck b6538 = true from (numericMixedCheck_eq b6538).symm.trans (by decide +kernel : numericMixedCheck b6538 = true), Bool.true_or]

private theorem pass6538 : (mixedCheck b6538 || distinguishes numericPairs b6538 || distinguishes (singletonReturnSignature [32]) b6538) = true := by
  rw [baseline6538, Bool.true_or]

def b6539 : Bucket := ([4595, 361, 1257], [[8, 8, 5, 3, 3, 3, 3, 3, 1]])

private theorem hs6539 : b6539.2.all (fun w => decide (numericShortKey w = b6539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6539 : (mixedCheck b6539 || distinguishes numericPairs b6539) = true := by
  rw [show mixedCheck b6539 = true from (numericMixedCheck_eq b6539).symm.trans (by decide +kernel : numericMixedCheck b6539 = true), Bool.true_or]

private theorem pass6539 : (mixedCheck b6539 || distinguishes numericPairs b6539 || distinguishes (singletonReturnSignature [32]) b6539) = true := by
  rw [baseline6539, Bool.true_or]

def b6540 : Bucket := ([4595, 361, 1284], [[7, 7, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs6540 : b6540.2.all (fun w => decide (numericShortKey w = b6540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6540 : (mixedCheck b6540 || distinguishes numericPairs b6540) = true := by
  rw [show mixedCheck b6540 = true from (numericMixedCheck_eq b6540).symm.trans (by decide +kernel : numericMixedCheck b6540 = true), Bool.true_or]

private theorem pass6540 : (mixedCheck b6540 || distinguishes numericPairs b6540 || distinguishes (singletonReturnSignature [32]) b6540) = true := by
  rw [baseline6540, Bool.true_or]

def b6541 : Bucket := ([4595, 377, 1374], [[6, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6541 : b6541.2.all (fun w => decide (numericShortKey w = b6541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6541 : (mixedCheck b6541 || distinguishes numericPairs b6541) = true := by
  rw [show mixedCheck b6541 = true from (numericMixedCheck_eq b6541).symm.trans (by decide +kernel : numericMixedCheck b6541 = true), Bool.true_or]

private theorem pass6541 : (mixedCheck b6541 || distinguishes numericPairs b6541 || distinguishes (singletonReturnSignature [32]) b6541) = true := by
  rw [baseline6541, Bool.true_or]

def b6542 : Bucket := ([4595, 385, 1403], [[8, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6542 : b6542.2.all (fun w => decide (numericShortKey w = b6542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6542 : (mixedCheck b6542 || distinguishes numericPairs b6542) = true := by
  rw [show mixedCheck b6542 = true from (numericMixedCheck_eq b6542).symm.trans (by decide +kernel : numericMixedCheck b6542 = true), Bool.true_or]

private theorem pass6542 : (mixedCheck b6542 || distinguishes numericPairs b6542 || distinguishes (singletonReturnSignature [32]) b6542) = true := by
  rw [baseline6542, Bool.true_or]

def b6543 : Bucket := ([4595, 390, 1500], [[9, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6543 : b6543.2.all (fun w => decide (numericShortKey w = b6543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6543 : (mixedCheck b6543 || distinguishes numericPairs b6543) = true := by
  rw [show mixedCheck b6543 = true from (numericMixedCheck_eq b6543).symm.trans (by decide +kernel : numericMixedCheck b6543 = true), Bool.true_or]

private theorem pass6543 : (mixedCheck b6543 || distinguishes numericPairs b6543 || distinguishes (singletonReturnSignature [32]) b6543) = true := by
  rw [baseline6543, Bool.true_or]

def b6544 : Bucket := ([4595, 392, 1481], [[10, 9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6544 : b6544.2.all (fun w => decide (numericShortKey w = b6544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6544 : (mixedCheck b6544 || distinguishes numericPairs b6544) = true := by
  rw [show mixedCheck b6544 = true from (numericMixedCheck_eq b6544).symm.trans (by decide +kernel : numericMixedCheck b6544 = true), Bool.true_or]

private theorem pass6544 : (mixedCheck b6544 || distinguishes numericPairs b6544 || distinguishes (singletonReturnSignature [32]) b6544) = true := by
  rw [baseline6544, Bool.true_or]

def b6545 : Bucket := ([4595, 393, 1466], [[9, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6545 : b6545.2.all (fun w => decide (numericShortKey w = b6545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6545 : (mixedCheck b6545 || distinguishes numericPairs b6545) = true := by
  rw [show mixedCheck b6545 = true from (numericMixedCheck_eq b6545).symm.trans (by decide +kernel : numericMixedCheck b6545 = true), Bool.true_or]

private theorem pass6545 : (mixedCheck b6545 || distinguishes numericPairs b6545 || distinguishes (singletonReturnSignature [32]) b6545) = true := by
  rw [baseline6545, Bool.true_or]

def b6546 : Bucket := ([4595, 397, 1505], [[10, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6546 : b6546.2.all (fun w => decide (numericShortKey w = b6546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6546 : (mixedCheck b6546 || distinguishes numericPairs b6546) = true := by
  rw [show mixedCheck b6546 = true from (numericMixedCheck_eq b6546).symm.trans (by decide +kernel : numericMixedCheck b6546 = true), Bool.true_or]

private theorem pass6546 : (mixedCheck b6546 || distinguishes numericPairs b6546 || distinguishes (singletonReturnSignature [32]) b6546) = true := by
  rw [baseline6546, Bool.true_or]

def b6547 : Bucket := ([4595, 400, 1540], [[11, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6547 : b6547.2.all (fun w => decide (numericShortKey w = b6547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6547 : (mixedCheck b6547 || distinguishes numericPairs b6547) = true := by
  rw [show mixedCheck b6547 = true from (numericMixedCheck_eq b6547).symm.trans (by decide +kernel : numericMixedCheck b6547 = true), Bool.true_or]

private theorem pass6547 : (mixedCheck b6547 || distinguishes numericPairs b6547 || distinguishes (singletonReturnSignature [32]) b6547) = true := by
  rw [baseline6547, Bool.true_or]

def b6548 : Bucket := ([4596, 348, 1230], [[8, 6, 4, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs6548 : b6548.2.all (fun w => decide (numericShortKey w = b6548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6548 : (mixedCheck b6548 || distinguishes numericPairs b6548) = true := by
  rw [show mixedCheck b6548 = true from (numericMixedCheck_eq b6548).symm.trans (by decide +kernel : numericMixedCheck b6548 = true), Bool.true_or]

private theorem pass6548 : (mixedCheck b6548 || distinguishes numericPairs b6548 || distinguishes (singletonReturnSignature [32]) b6548) = true := by
  rw [baseline6548, Bool.true_or]

def b6549 : Bucket := ([4596, 382, 1396], [[10, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6549 : b6549.2.all (fun w => decide (numericShortKey w = b6549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6549 : (mixedCheck b6549 || distinguishes numericPairs b6549) = true := by
  rw [show mixedCheck b6549 = true from (numericMixedCheck_eq b6549).symm.trans (by decide +kernel : numericMixedCheck b6549 = true), Bool.true_or]

private theorem pass6549 : (mixedCheck b6549 || distinguishes numericPairs b6549 || distinguishes (singletonReturnSignature [32]) b6549) = true := by
  rw [baseline6549, Bool.true_or]

def b6550 : Bucket := ([4597, 360, 1287], [[8, 8, 7, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs6550 : b6550.2.all (fun w => decide (numericShortKey w = b6550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6550 : (mixedCheck b6550 || distinguishes numericPairs b6550) = true := by
  rw [show mixedCheck b6550 = true from (numericMixedCheck_eq b6550).symm.trans (by decide +kernel : numericMixedCheck b6550 = true), Bool.true_or]

private theorem pass6550 : (mixedCheck b6550 || distinguishes numericPairs b6550 || distinguishes (singletonReturnSignature [32]) b6550) = true := by
  rw [baseline6550, Bool.true_or]

def b6551 : Bucket := ([4598, 366, 1294], [[7, 7, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6551 : b6551.2.all (fun w => decide (numericShortKey w = b6551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6551 : (mixedCheck b6551 || distinguishes numericPairs b6551) = true := by
  rw [show mixedCheck b6551 = true from (numericMixedCheck_eq b6551).symm.trans (by decide +kernel : numericMixedCheck b6551 = true), Bool.true_or]

private theorem pass6551 : (mixedCheck b6551 || distinguishes numericPairs b6551 || distinguishes (singletonReturnSignature [32]) b6551) = true := by
  rw [baseline6551, Bool.true_or]

def b6552 : Bucket := ([4599, 367, 1331], [[8, 8, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6552 : b6552.2.all (fun w => decide (numericShortKey w = b6552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6552 : (mixedCheck b6552 || distinguishes numericPairs b6552) = true := by
  rw [show mixedCheck b6552 = true from (numericMixedCheck_eq b6552).symm.trans (by decide +kernel : numericMixedCheck b6552 = true), Bool.true_or]

private theorem pass6552 : (mixedCheck b6552 || distinguishes numericPairs b6552 || distinguishes (singletonReturnSignature [32]) b6552) = true := by
  rw [baseline6552, Bool.true_or]

def b6553 : Bucket := ([4599, 383, 1424], [[9, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6553 : b6553.2.all (fun w => decide (numericShortKey w = b6553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6553 : (mixedCheck b6553 || distinguishes numericPairs b6553) = true := by
  rw [show mixedCheck b6553 = true from (numericMixedCheck_eq b6553).symm.trans (by decide +kernel : numericMixedCheck b6553 = true), Bool.true_or]

private theorem pass6553 : (mixedCheck b6553 || distinguishes numericPairs b6553 || distinguishes (singletonReturnSignature [32]) b6553) = true := by
  rw [baseline6553, Bool.true_or]

def b6554 : Bucket := ([4599, 384, 1444], [[10, 8, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6554 : b6554.2.all (fun w => decide (numericShortKey w = b6554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6554 : (mixedCheck b6554 || distinguishes numericPairs b6554) = true := by
  rw [show mixedCheck b6554 = true from (numericMixedCheck_eq b6554).symm.trans (by decide +kernel : numericMixedCheck b6554 = true), Bool.true_or]

private theorem pass6554 : (mixedCheck b6554 || distinguishes numericPairs b6554 || distinguishes (singletonReturnSignature [32]) b6554) = true := by
  rw [baseline6554, Bool.true_or]

def b6555 : Bucket := ([4599, 390, 1486], [[9, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6555 : b6555.2.all (fun w => decide (numericShortKey w = b6555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6555 : (mixedCheck b6555 || distinguishes numericPairs b6555) = true := by
  rw [show mixedCheck b6555 = true from (numericMixedCheck_eq b6555).symm.trans (by decide +kernel : numericMixedCheck b6555 = true), Bool.true_or]

private theorem pass6555 : (mixedCheck b6555 || distinguishes numericPairs b6555 || distinguishes (singletonReturnSignature [32]) b6555) = true := by
  rw [baseline6555, Bool.true_or]

def b6556 : Bucket := ([4600, 377, 1418], [[8, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6556 : b6556.2.all (fun w => decide (numericShortKey w = b6556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6556 : (mixedCheck b6556 || distinguishes numericPairs b6556) = true := by
  rw [show mixedCheck b6556 = true from (numericMixedCheck_eq b6556).symm.trans (by decide +kernel : numericMixedCheck b6556 = true), Bool.true_or]

private theorem pass6556 : (mixedCheck b6556 || distinguishes numericPairs b6556 || distinguishes (singletonReturnSignature [32]) b6556) = true := by
  rw [baseline6556, Bool.true_or]

def b6557 : Bucket := ([4600, 378, 1360], [[7, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6557 : b6557.2.all (fun w => decide (numericShortKey w = b6557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6557 : (mixedCheck b6557 || distinguishes numericPairs b6557) = true := by
  rw [show mixedCheck b6557 = true from (numericMixedCheck_eq b6557).symm.trans (by decide +kernel : numericMixedCheck b6557 = true), Bool.true_or]

private theorem pass6557 : (mixedCheck b6557 || distinguishes numericPairs b6557 || distinguishes (singletonReturnSignature [32]) b6557) = true := by
  rw [baseline6557, Bool.true_or]

def b6558 : Bucket := ([4600, 387, 1486], [[10, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6558 : b6558.2.all (fun w => decide (numericShortKey w = b6558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6558 : (mixedCheck b6558 || distinguishes numericPairs b6558) = true := by
  rw [show mixedCheck b6558 = true from (numericMixedCheck_eq b6558).symm.trans (by decide +kernel : numericMixedCheck b6558 = true), Bool.true_or]

private theorem pass6558 : (mixedCheck b6558 || distinguishes numericPairs b6558 || distinguishes (singletonReturnSignature [32]) b6558) = true := by
  rw [baseline6558, Bool.true_or]

def b6559 : Bucket := ([4601, 348, 1203], [[7, 7, 6, 6, 4, 3, 2, 1, 1]])

private theorem hs6559 : b6559.2.all (fun w => decide (numericShortKey w = b6559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6559 : (mixedCheck b6559 || distinguishes numericPairs b6559) = true := by
  rw [show mixedCheck b6559 = true from (numericMixedCheck_eq b6559).symm.trans (by decide +kernel : numericMixedCheck b6559 = true), Bool.true_or]

private theorem pass6559 : (mixedCheck b6559 || distinguishes numericPairs b6559 || distinguishes (singletonReturnSignature [32]) b6559) = true := by
  rw [baseline6559, Bool.true_or]

def b6560 : Bucket := ([4601, 349, 1202], [[7, 6, 5, 5, 4, 3, 3, 2, 2]])

private theorem hs6560 : b6560.2.all (fun w => decide (numericShortKey w = b6560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6560 : (mixedCheck b6560 || distinguishes numericPairs b6560) = true := by
  rw [show mixedCheck b6560 = true from (numericMixedCheck_eq b6560).symm.trans (by decide +kernel : numericMixedCheck b6560 = true), Bool.true_or]

private theorem pass6560 : (mixedCheck b6560 || distinguishes numericPairs b6560 || distinguishes (singletonReturnSignature [32]) b6560) = true := by
  rw [baseline6560, Bool.true_or]

def b6561 : Bucket := ([4601, 367, 1287], [[8, 8, 7, 3, 3, 2, 2, 2, 2]])

private theorem hs6561 : b6561.2.all (fun w => decide (numericShortKey w = b6561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6561 : (mixedCheck b6561 || distinguishes numericPairs b6561) = true := by
  rw [show mixedCheck b6561 = true from (numericMixedCheck_eq b6561).symm.trans (by decide +kernel : numericMixedCheck b6561 = true), Bool.true_or]

private theorem pass6561 : (mixedCheck b6561 || distinguishes numericPairs b6561 || distinguishes (singletonReturnSignature [32]) b6561) = true := by
  rw [baseline6561, Bool.true_or]

def b6562 : Bucket := ([4601, 368, 1367], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6562 : b6562.2.all (fun w => decide (numericShortKey w = b6562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6562 : (mixedCheck b6562 || distinguishes numericPairs b6562) = true := by
  rw [show mixedCheck b6562 = true from (numericMixedCheck_eq b6562).symm.trans (by decide +kernel : numericMixedCheck b6562 = true), Bool.true_or]

private theorem pass6562 : (mixedCheck b6562 || distinguishes numericPairs b6562 || distinguishes (singletonReturnSignature [32]) b6562) = true := by
  rw [baseline6562, Bool.true_or]

def b6563 : Bucket := ([4601, 397, 1489], [[10, 8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6563 : b6563.2.all (fun w => decide (numericShortKey w = b6563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6563 : (mixedCheck b6563 || distinguishes numericPairs b6563) = true := by
  rw [show mixedCheck b6563 = true from (numericMixedCheck_eq b6563).symm.trans (by decide +kernel : numericMixedCheck b6563 = true), Bool.true_or]

private theorem pass6563 : (mixedCheck b6563 || distinguishes numericPairs b6563 || distinguishes (singletonReturnSignature [32]) b6563) = true := by
  rw [baseline6563, Bool.true_or]

def b6564 : Bucket := ([4601, 403, 1529], [[12, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6564 : b6564.2.all (fun w => decide (numericShortKey w = b6564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6564 : (mixedCheck b6564 || distinguishes numericPairs b6564) = true := by
  rw [show mixedCheck b6564 = true from (numericMixedCheck_eq b6564).symm.trans (by decide +kernel : numericMixedCheck b6564 = true), Bool.true_or]

private theorem pass6564 : (mixedCheck b6564 || distinguishes numericPairs b6564 || distinguishes (singletonReturnSignature [32]) b6564) = true := by
  rw [baseline6564, Bool.true_or]

def b6565 : Bucket := ([4602, 349, 1230], [[9, 6, 4, 4, 4, 4, 4, 1, 1], [9, 7, 7, 7, 2, 2, 1, 1, 1]])

private theorem hs6565 : b6565.2.all (fun w => decide (numericShortKey w = b6565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6565 : (mixedCheck b6565 || distinguishes numericPairs b6565) = true := by
  rw [show mixedCheck b6565 = true from (numericMixedCheck_eq b6565).symm.trans (by decide +kernel : numericMixedCheck b6565 = true), Bool.true_or]

private theorem pass6565 : (mixedCheck b6565 || distinguishes numericPairs b6565 || distinguishes (singletonReturnSignature [32]) b6565) = true := by
  rw [baseline6565, Bool.true_or]

def b6566 : Bucket := ([4602, 365, 1334], [[8, 5, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6566 : b6566.2.all (fun w => decide (numericShortKey w = b6566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6566 : (mixedCheck b6566 || distinguishes numericPairs b6566) = true := by
  rw [show mixedCheck b6566 = true from (numericMixedCheck_eq b6566).symm.trans (by decide +kernel : numericMixedCheck b6566 = true), Bool.true_or]

private theorem pass6566 : (mixedCheck b6566 || distinguishes numericPairs b6566 || distinguishes (singletonReturnSignature [32]) b6566) = true := by
  rw [baseline6566, Bool.true_or]

def b6567 : Bucket := ([4602, 370, 1360], [[8, 6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6567 : b6567.2.all (fun w => decide (numericShortKey w = b6567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6567 : (mixedCheck b6567 || distinguishes numericPairs b6567) = true := by
  rw [show mixedCheck b6567 = true from (numericMixedCheck_eq b6567).symm.trans (by decide +kernel : numericMixedCheck b6567 = true), Bool.true_or]

private theorem pass6567 : (mixedCheck b6567 || distinguishes numericPairs b6567 || distinguishes (singletonReturnSignature [32]) b6567) = true := by
  rw [baseline6567, Bool.true_or]

def b6568 : Bucket := ([4604, 347, 1202], [[7, 7, 6, 5, 5, 3, 2, 1, 1]])

private theorem hs6568 : b6568.2.all (fun w => decide (numericShortKey w = b6568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6568 : (mixedCheck b6568 || distinguishes numericPairs b6568) = true := by
  rw [show mixedCheck b6568 = true from (numericMixedCheck_eq b6568).symm.trans (by decide +kernel : numericMixedCheck b6568 = true), Bool.true_or]

private theorem pass6568 : (mixedCheck b6568 || distinguishes numericPairs b6568 || distinguishes (singletonReturnSignature [32]) b6568) = true := by
  rw [baseline6568, Bool.true_or]

def b6569 : Bucket := ([4604, 348, 1190], [[8, 7, 6, 6, 3, 3, 3, 1], [8, 7, 7, 4, 4, 4, 2, 1]])

private theorem hs6569 : b6569.2.all (fun w => decide (numericShortKey w = b6569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6569 : (mixedCheck b6569 || distinguishes numericPairs b6569) = true := by
  rw [show mixedCheck b6569 = true from (numericMixedCheck_eq b6569).symm.trans (by decide +kernel : numericMixedCheck b6569 = true), Bool.true_or]

private theorem pass6569 : (mixedCheck b6569 || distinguishes numericPairs b6569 || distinguishes (singletonReturnSignature [32]) b6569) = true := by
  rw [baseline6569, Bool.true_or]

def b6570 : Bucket := ([4604, 352, 1224], [[7, 7, 6, 4, 4, 4, 2, 2, 1]])

private theorem hs6570 : b6570.2.all (fun w => decide (numericShortKey w = b6570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6570 : (mixedCheck b6570 || distinguishes numericPairs b6570) = true := by
  rw [show mixedCheck b6570 = true from (numericMixedCheck_eq b6570).symm.trans (by decide +kernel : numericMixedCheck b6570 = true), Bool.true_or]

private theorem pass6570 : (mixedCheck b6570 || distinguishes numericPairs b6570 || distinguishes (singletonReturnSignature [32]) b6570) = true := by
  rw [baseline6570, Bool.true_or]

def b6571 : Bucket := ([4604, 355, 1250], [[6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1], [6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs6571 : b6571.2.all (fun w => decide (numericShortKey w = b6571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6571 : (mixedCheck b6571 || distinguishes numericPairs b6571) = true := by
  have hleft := numericPairs_eq_prefix [6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1] 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1] 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1] ≠ numericPairs [6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b6571 = true :=
    distinguishes_of_doubleton (a := [6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1]) (b := [6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass6571 : (mixedCheck b6571 || distinguishes numericPairs b6571 || distinguishes (singletonReturnSignature [32]) b6571) = true := by
  rw [baseline6571, Bool.true_or]

def b6572 : Bucket := ([4604, 374, 1339], [[7, 7, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6572 : b6572.2.all (fun w => decide (numericShortKey w = b6572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6572 : (mixedCheck b6572 || distinguishes numericPairs b6572) = true := by
  rw [show mixedCheck b6572 = true from (numericMixedCheck_eq b6572).symm.trans (by decide +kernel : numericMixedCheck b6572 = true), Bool.true_or]

private theorem pass6572 : (mixedCheck b6572 || distinguishes numericPairs b6572 || distinguishes (singletonReturnSignature [32]) b6572) = true := by
  rw [baseline6572, Bool.true_or]

def b6573 : Bucket := ([4604, 389, 1482], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6573 : b6573.2.all (fun w => decide (numericShortKey w = b6573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6573 : (mixedCheck b6573 || distinguishes numericPairs b6573) = true := by
  rw [show mixedCheck b6573 = true from (numericMixedCheck_eq b6573).symm.trans (by decide +kernel : numericMixedCheck b6573 = true), Bool.true_or]

private theorem pass6573 : (mixedCheck b6573 || distinguishes numericPairs b6573 || distinguishes (singletonReturnSignature [32]) b6573) = true := by
  rw [baseline6573, Bool.true_or]

def b6574 : Bucket := ([4604, 397, 1551], [[11, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6574 : b6574.2.all (fun w => decide (numericShortKey w = b6574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6574 : (mixedCheck b6574 || distinguishes numericPairs b6574) = true := by
  rw [show mixedCheck b6574 = true from (numericMixedCheck_eq b6574).symm.trans (by decide +kernel : numericMixedCheck b6574 = true), Bool.true_or]

private theorem pass6574 : (mixedCheck b6574 || distinguishes numericPairs b6574 || distinguishes (singletonReturnSignature [32]) b6574) = true := by
  rw [baseline6574, Bool.true_or]

def b6575 : Bucket := ([4604, 404, 1554], [[13, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6575 : b6575.2.all (fun w => decide (numericShortKey w = b6575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6575 : (mixedCheck b6575 || distinguishes numericPairs b6575) = true := by
  rw [show mixedCheck b6575 = true from (numericMixedCheck_eq b6575).symm.trans (by decide +kernel : numericMixedCheck b6575 = true), Bool.true_or]

private theorem pass6575 : (mixedCheck b6575 || distinguishes numericPairs b6575 || distinguishes (singletonReturnSignature [32]) b6575) = true := by
  rw [baseline6575, Bool.true_or]

def b6576 : Bucket := ([4605, 369, 1366], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6576 : b6576.2.all (fun w => decide (numericShortKey w = b6576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6576 : (mixedCheck b6576 || distinguishes numericPairs b6576) = true := by
  rw [show mixedCheck b6576 = true from (numericMixedCheck_eq b6576).symm.trans (by decide +kernel : numericMixedCheck b6576 = true), Bool.true_or]

private theorem pass6576 : (mixedCheck b6576 || distinguishes numericPairs b6576 || distinguishes (singletonReturnSignature [32]) b6576) = true := by
  rw [baseline6576, Bool.true_or]

def b6577 : Bucket := ([4605, 373, 1329], [[8, 8, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6577 : b6577.2.all (fun w => decide (numericShortKey w = b6577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6577 : (mixedCheck b6577 || distinguishes numericPairs b6577) = true := by
  rw [show mixedCheck b6577 = true from (numericMixedCheck_eq b6577).symm.trans (by decide +kernel : numericMixedCheck b6577 = true), Bool.true_or]

private theorem pass6577 : (mixedCheck b6577 || distinguishes numericPairs b6577 || distinguishes (singletonReturnSignature [32]) b6577) = true := by
  rw [baseline6577, Bool.true_or]

def b6578 : Bucket := ([4605, 392, 1493], [[12, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], [12, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6578 : b6578.2.all (fun w => decide (numericShortKey w = b6578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6578 : (mixedCheck b6578 || distinguishes numericPairs b6578) = true := by
  rw [show mixedCheck b6578 = true from (numericMixedCheck_eq b6578).symm.trans (by decide +kernel : numericMixedCheck b6578 = true), Bool.true_or]

private theorem pass6578 : (mixedCheck b6578 || distinguishes numericPairs b6578 || distinguishes (singletonReturnSignature [32]) b6578) = true := by
  rw [baseline6578, Bool.true_or]

def b6579 : Bucket := ([4606, 363, 1280], [[8, 6, 6, 6, 2, 2, 2, 2, 2, 1]])

private theorem hs6579 : b6579.2.all (fun w => decide (numericShortKey w = b6579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6579 : (mixedCheck b6579 || distinguishes numericPairs b6579) = true := by
  rw [show mixedCheck b6579 = true from (numericMixedCheck_eq b6579).symm.trans (by decide +kernel : numericMixedCheck b6579 = true), Bool.true_or]

private theorem pass6579 : (mixedCheck b6579 || distinguishes numericPairs b6579 || distinguishes (singletonReturnSignature [32]) b6579) = true := by
  rw [baseline6579, Bool.true_or]

def b6580 : Bucket := ([4606, 369, 1336], [[8, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6580 : b6580.2.all (fun w => decide (numericShortKey w = b6580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6580 : (mixedCheck b6580 || distinguishes numericPairs b6580) = true := by
  rw [show mixedCheck b6580 = true from (numericMixedCheck_eq b6580).symm.trans (by decide +kernel : numericMixedCheck b6580 = true), Bool.true_or]

private theorem pass6580 : (mixedCheck b6580 || distinguishes numericPairs b6580 || distinguishes (singletonReturnSignature [32]) b6580) = true := by
  rw [baseline6580, Bool.true_or]

def b6581 : Bucket := ([4606, 381, 1386], [[7, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6581 : b6581.2.all (fun w => decide (numericShortKey w = b6581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6581 : (mixedCheck b6581 || distinguishes numericPairs b6581) = true := by
  rw [show mixedCheck b6581 = true from (numericMixedCheck_eq b6581).symm.trans (by decide +kernel : numericMixedCheck b6581 = true), Bool.true_or]

private theorem pass6581 : (mixedCheck b6581 || distinguishes numericPairs b6581 || distinguishes (singletonReturnSignature [32]) b6581) = true := by
  rw [baseline6581, Bool.true_or]

def b6582 : Bucket := ([4607, 351, 1215], [[7, 7, 7, 5, 4, 3, 2, 1, 1]])

private theorem hs6582 : b6582.2.all (fun w => decide (numericShortKey w = b6582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6582 : (mixedCheck b6582 || distinguishes numericPairs b6582) = true := by
  rw [show mixedCheck b6582 = true from (numericMixedCheck_eq b6582).symm.trans (by decide +kernel : numericMixedCheck b6582 = true), Bool.true_or]

private theorem pass6582 : (mixedCheck b6582 || distinguishes numericPairs b6582 || distinguishes (singletonReturnSignature [32]) b6582) = true := by
  rw [baseline6582, Bool.true_or]

def b6583 : Bucket := ([4607, 379, 1418], [[10, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6583 : b6583.2.all (fun w => decide (numericShortKey w = b6583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6583 : (mixedCheck b6583 || distinguishes numericPairs b6583) = true := by
  rw [show mixedCheck b6583 = true from (numericMixedCheck_eq b6583).symm.trans (by decide +kernel : numericMixedCheck b6583 = true), Bool.true_or]

private theorem pass6583 : (mixedCheck b6583 || distinguishes numericPairs b6583 || distinguishes (singletonReturnSignature [32]) b6583) = true := by
  rw [baseline6583, Bool.true_or]

def b6584 : Bucket := ([4608, 374, 1344], [[6, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6584 : b6584.2.all (fun w => decide (numericShortKey w = b6584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6584 : (mixedCheck b6584 || distinguishes numericPairs b6584) = true := by
  rw [show mixedCheck b6584 = true from (numericMixedCheck_eq b6584).symm.trans (by decide +kernel : numericMixedCheck b6584 = true), Bool.true_or]

private theorem pass6584 : (mixedCheck b6584 || distinguishes numericPairs b6584 || distinguishes (singletonReturnSignature [32]) b6584) = true := by
  rw [baseline6584, Bool.true_or]

def b6585 : Bucket := ([4608, 381, 1385], [[7, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6585 : b6585.2.all (fun w => decide (numericShortKey w = b6585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6585 : (mixedCheck b6585 || distinguishes numericPairs b6585) = true := by
  rw [show mixedCheck b6585 = true from (numericMixedCheck_eq b6585).symm.trans (by decide +kernel : numericMixedCheck b6585 = true), Bool.true_or]

private theorem pass6585 : (mixedCheck b6585 || distinguishes numericPairs b6585 || distinguishes (singletonReturnSignature [32]) b6585) = true := by
  rw [baseline6585, Bool.true_or]

def b6586 : Bucket := ([4608, 382, 1414], [[11, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2], [11, 11, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6586 : b6586.2.all (fun w => decide (numericShortKey w = b6586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6586 : (mixedCheck b6586 || distinguishes numericPairs b6586) = true := by
  rw [show mixedCheck b6586 = true from (numericMixedCheck_eq b6586).symm.trans (by decide +kernel : numericMixedCheck b6586 = true), Bool.true_or]

private theorem pass6586 : (mixedCheck b6586 || distinguishes numericPairs b6586 || distinguishes (singletonReturnSignature [32]) b6586) = true := by
  rw [baseline6586, Bool.true_or]

def b6587 : Bucket := ([4608, 395, 1480], [[10, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6587 : b6587.2.all (fun w => decide (numericShortKey w = b6587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6587 : (mixedCheck b6587 || distinguishes numericPairs b6587) = true := by
  rw [show mixedCheck b6587 = true from (numericMixedCheck_eq b6587).symm.trans (by decide +kernel : numericMixedCheck b6587 = true), Bool.true_or]

private theorem pass6587 : (mixedCheck b6587 || distinguishes numericPairs b6587 || distinguishes (singletonReturnSignature [32]) b6587) = true := by
  rw [baseline6587, Bool.true_or]

def b6588 : Bucket := ([4608, 400, 1520], [[11, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6588 : b6588.2.all (fun w => decide (numericShortKey w = b6588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6588 : (mixedCheck b6588 || distinguishes numericPairs b6588) = true := by
  rw [show mixedCheck b6588 = true from (numericMixedCheck_eq b6588).symm.trans (by decide +kernel : numericMixedCheck b6588 = true), Bool.true_or]

private theorem pass6588 : (mixedCheck b6588 || distinguishes numericPairs b6588 || distinguishes (singletonReturnSignature [32]) b6588) = true := by
  rw [baseline6588, Bool.true_or]

def b6589 : Bucket := ([4609, 397, 1517], [[12, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6589 : b6589.2.all (fun w => decide (numericShortKey w = b6589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6589 : (mixedCheck b6589 || distinguishes numericPairs b6589) = true := by
  rw [show mixedCheck b6589 = true from (numericMixedCheck_eq b6589).symm.trans (by decide +kernel : numericMixedCheck b6589 = true), Bool.true_or]

private theorem pass6589 : (mixedCheck b6589 || distinguishes numericPairs b6589 || distinguishes (singletonReturnSignature [32]) b6589) = true := by
  rw [baseline6589, Bool.true_or]

def b6590 : Bucket := ([4610, 370, 1345], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6590 : b6590.2.all (fun w => decide (numericShortKey w = b6590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6590 : (mixedCheck b6590 || distinguishes numericPairs b6590) = true := by
  rw [show mixedCheck b6590 = true from (numericMixedCheck_eq b6590).symm.trans (by decide +kernel : numericMixedCheck b6590 = true), Bool.true_or]

private theorem pass6590 : (mixedCheck b6590 || distinguishes numericPairs b6590 || distinguishes (singletonReturnSignature [32]) b6590) = true := by
  rw [baseline6590, Bool.true_or]

def b6591 : Bucket := ([4610, 371, 1340], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6591 : b6591.2.all (fun w => decide (numericShortKey w = b6591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6591 : (mixedCheck b6591 || distinguishes numericPairs b6591) = true := by
  rw [show mixedCheck b6591 = true from (numericMixedCheck_eq b6591).symm.trans (by decide +kernel : numericMixedCheck b6591 = true), Bool.true_or]

private theorem pass6591 : (mixedCheck b6591 || distinguishes numericPairs b6591 || distinguishes (singletonReturnSignature [32]) b6591) = true := by
  rw [baseline6591, Bool.true_or]

def b6592 : Bucket := ([4610, 373, 1373], [[9, 6, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs6592 : b6592.2.all (fun w => decide (numericShortKey w = b6592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6592 : (mixedCheck b6592 || distinguishes numericPairs b6592) = true := by
  rw [show mixedCheck b6592 = true from (numericMixedCheck_eq b6592).symm.trans (by decide +kernel : numericMixedCheck b6592 = true), Bool.true_or]

private theorem pass6592 : (mixedCheck b6592 || distinguishes numericPairs b6592 || distinguishes (singletonReturnSignature [32]) b6592) = true := by
  rw [baseline6592, Bool.true_or]

def b6593 : Bucket := ([4610, 381, 1397], [[9, 7, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6593 : b6593.2.all (fun w => decide (numericShortKey w = b6593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6593 : (mixedCheck b6593 || distinguishes numericPairs b6593) = true := by
  rw [show mixedCheck b6593 = true from (numericMixedCheck_eq b6593).symm.trans (by decide +kernel : numericMixedCheck b6593 = true), Bool.true_or]

private theorem pass6593 : (mixedCheck b6593 || distinguishes numericPairs b6593 || distinguishes (singletonReturnSignature [32]) b6593) = true := by
  rw [baseline6593, Bool.true_or]

def b6594 : Bucket := ([4610, 385, 1457], [[10, 8, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6594 : b6594.2.all (fun w => decide (numericShortKey w = b6594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6594 : (mixedCheck b6594 || distinguishes numericPairs b6594) = true := by
  rw [show mixedCheck b6594 = true from (numericMixedCheck_eq b6594).symm.trans (by decide +kernel : numericMixedCheck b6594 = true), Bool.true_or]

private theorem pass6594 : (mixedCheck b6594 || distinguishes numericPairs b6594 || distinguishes (singletonReturnSignature [32]) b6594) = true := by
  rw [baseline6594, Bool.true_or]

def b6595 : Bucket := ([4610, 387, 1475], [[9, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6595 : b6595.2.all (fun w => decide (numericShortKey w = b6595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6595 : (mixedCheck b6595 || distinguishes numericPairs b6595) = true := by
  rw [show mixedCheck b6595 = true from (numericMixedCheck_eq b6595).symm.trans (by decide +kernel : numericMixedCheck b6595 = true), Bool.true_or]

private theorem pass6595 : (mixedCheck b6595 || distinguishes numericPairs b6595 || distinguishes (singletonReturnSignature [32]) b6595) = true := by
  rw [baseline6595, Bool.true_or]

def b6596 : Bucket := ([4610, 402, 1565], [[13, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], [13, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6596 : b6596.2.all (fun w => decide (numericShortKey w = b6596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6596 : (mixedCheck b6596 || distinguishes numericPairs b6596) = true := by
  rw [show mixedCheck b6596 = true from (numericMixedCheck_eq b6596).symm.trans (by decide +kernel : numericMixedCheck b6596 = true), Bool.true_or]

private theorem pass6596 : (mixedCheck b6596 || distinguishes numericPairs b6596 || distinguishes (singletonReturnSignature [32]) b6596) = true := by
  rw [baseline6596, Bool.true_or]

def b6597 : Bucket := ([4612, 350, 1213], [[8, 7, 5, 4, 4, 4, 3, 2], [8, 8, 7, 6, 3, 2, 2, 1]])

private theorem hs6597 : b6597.2.all (fun w => decide (numericShortKey w = b6597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6597 : (mixedCheck b6597 || distinguishes numericPairs b6597) = true := by
  rw [show mixedCheck b6597 = true from (numericMixedCheck_eq b6597).symm.trans (by decide +kernel : numericMixedCheck b6597 = true), Bool.true_or]

private theorem pass6597 : (mixedCheck b6597 || distinguishes numericPairs b6597 || distinguishes (singletonReturnSignature [32]) b6597) = true := by
  rw [baseline6597, Bool.true_or]

def b6598 : Bucket := ([4612, 367, 1295], [[7, 7, 5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6598 : b6598.2.all (fun w => decide (numericShortKey w = b6598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6598 : (mixedCheck b6598 || distinguishes numericPairs b6598) = true := by
  rw [show mixedCheck b6598 = true from (numericMixedCheck_eq b6598).symm.trans (by decide +kernel : numericMixedCheck b6598 = true), Bool.true_or]

private theorem pass6598 : (mixedCheck b6598 || distinguishes numericPairs b6598 || distinguishes (singletonReturnSignature [32]) b6598) = true := by
  rw [baseline6598, Bool.true_or]

def b6599 : Bucket := ([4612, 384, 1434], [[8, 7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6599 : b6599.2.all (fun w => decide (numericShortKey w = b6599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6599 : (mixedCheck b6599 || distinguishes numericPairs b6599) = true := by
  rw [show mixedCheck b6599 = true from (numericMixedCheck_eq b6599).symm.trans (by decide +kernel : numericMixedCheck b6599 = true), Bool.true_or]

private theorem pass6599 : (mixedCheck b6599 || distinguishes numericPairs b6599 || distinguishes (singletonReturnSignature [32]) b6599) = true := by
  rw [baseline6599, Bool.true_or]

def b6600 : Bucket := ([4613, 380, 1421], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6600 : b6600.2.all (fun w => decide (numericShortKey w = b6600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6600 : (mixedCheck b6600 || distinguishes numericPairs b6600) = true := by
  rw [show mixedCheck b6600 = true from (numericMixedCheck_eq b6600).symm.trans (by decide +kernel : numericMixedCheck b6600 = true), Bool.true_or]

private theorem pass6600 : (mixedCheck b6600 || distinguishes numericPairs b6600 || distinguishes (singletonReturnSignature [32]) b6600) = true := by
  rw [baseline6600, Bool.true_or]

def b6601 : Bucket := ([4613, 391, 1460], [[9, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6601 : b6601.2.all (fun w => decide (numericShortKey w = b6601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6601 : (mixedCheck b6601 || distinguishes numericPairs b6601) = true := by
  rw [show mixedCheck b6601 = true from (numericMixedCheck_eq b6601).symm.trans (by decide +kernel : numericMixedCheck b6601 = true), Bool.true_or]

private theorem pass6601 : (mixedCheck b6601 || distinguishes numericPairs b6601 || distinguishes (singletonReturnSignature [32]) b6601) = true := by
  rw [baseline6601, Bool.true_or]

def b6602 : Bucket := ([4614, 359, 1259], [[8, 7, 5, 3, 3, 3, 3, 3, 2]])

private theorem hs6602 : b6602.2.all (fun w => decide (numericShortKey w = b6602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6602 : (mixedCheck b6602 || distinguishes numericPairs b6602) = true := by
  rw [show mixedCheck b6602 = true from (numericMixedCheck_eq b6602).symm.trans (by decide +kernel : numericMixedCheck b6602 = true), Bool.true_or]

private theorem pass6602 : (mixedCheck b6602 || distinguishes numericPairs b6602 || distinguishes (singletonReturnSignature [32]) b6602) = true := by
  rw [baseline6602, Bool.true_or]

def b6603 : Bucket := ([4614, 376, 1396], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6603 : b6603.2.all (fun w => decide (numericShortKey w = b6603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6603 : (mixedCheck b6603 || distinguishes numericPairs b6603) = true := by
  rw [show mixedCheck b6603 = true from (numericMixedCheck_eq b6603).symm.trans (by decide +kernel : numericMixedCheck b6603 = true), Bool.true_or]

private theorem pass6603 : (mixedCheck b6603 || distinguishes numericPairs b6603 || distinguishes (singletonReturnSignature [32]) b6603) = true := by
  rw [baseline6603, Bool.true_or]

def b6604 : Bucket := ([4614, 379, 1397], [[7, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6604 : b6604.2.all (fun w => decide (numericShortKey w = b6604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6604 : (mixedCheck b6604 || distinguishes numericPairs b6604) = true := by
  rw [show mixedCheck b6604 = true from (numericMixedCheck_eq b6604).symm.trans (by decide +kernel : numericMixedCheck b6604 = true), Bool.true_or]

private theorem pass6604 : (mixedCheck b6604 || distinguishes numericPairs b6604 || distinguishes (singletonReturnSignature [32]) b6604) = true := by
  rw [baseline6604, Bool.true_or]

def b6605 : Bucket := ([4614, 384, 1447], [[8, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6605 : b6605.2.all (fun w => decide (numericShortKey w = b6605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6605 : (mixedCheck b6605 || distinguishes numericPairs b6605) = true := by
  rw [show mixedCheck b6605 = true from (numericMixedCheck_eq b6605).symm.trans (by decide +kernel : numericMixedCheck b6605 = true), Bool.true_or]

private theorem pass6605 : (mixedCheck b6605 || distinguishes numericPairs b6605 || distinguishes (singletonReturnSignature [32]) b6605) = true := by
  rw [baseline6605, Bool.true_or]

def b6606 : Bucket := ([4615, 396, 1534], [[10, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6606 : b6606.2.all (fun w => decide (numericShortKey w = b6606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6606 : (mixedCheck b6606 || distinguishes numericPairs b6606) = true := by
  rw [show mixedCheck b6606 = true from (numericMixedCheck_eq b6606).symm.trans (by decide +kernel : numericMixedCheck b6606 = true), Bool.true_or]

private theorem pass6606 : (mixedCheck b6606 || distinguishes numericPairs b6606 || distinguishes (singletonReturnSignature [32]) b6606) = true := by
  rw [baseline6606, Bool.true_or]

def b6607 : Bucket := ([4615, 397, 1511], [[12, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6607 : b6607.2.all (fun w => decide (numericShortKey w = b6607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6607 : (mixedCheck b6607 || distinguishes numericPairs b6607) = true := by
  rw [show mixedCheck b6607 = true from (numericMixedCheck_eq b6607).symm.trans (by decide +kernel : numericMixedCheck b6607 = true), Bool.true_or]

private theorem pass6607 : (mixedCheck b6607 || distinguishes numericPairs b6607 || distinguishes (singletonReturnSignature [32]) b6607) = true := by
  rw [baseline6607, Bool.true_or]

def b6608 : Bucket := ([4615, 398, 1531], [[12, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6608 : b6608.2.all (fun w => decide (numericShortKey w = b6608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6608 : (mixedCheck b6608 || distinguishes numericPairs b6608) = true := by
  rw [show mixedCheck b6608 = true from (numericMixedCheck_eq b6608).symm.trans (by decide +kernel : numericMixedCheck b6608 = true), Bool.true_or]

private theorem pass6608 : (mixedCheck b6608 || distinguishes numericPairs b6608 || distinguishes (singletonReturnSignature [32]) b6608) = true := by
  rw [baseline6608, Bool.true_or]

def b6609 : Bucket := ([4616, 351, 1237], [[7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs6609 : b6609.2.all (fun w => decide (numericShortKey w = b6609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6609 : (mixedCheck b6609 || distinguishes numericPairs b6609) = true := by
  rw [show mixedCheck b6609 = true from (numericMixedCheck_eq b6609).symm.trans (by decide +kernel : numericMixedCheck b6609 = true), Bool.true_or]

private theorem pass6609 : (mixedCheck b6609 || distinguishes numericPairs b6609 || distinguishes (singletonReturnSignature [32]) b6609) = true := by
  rw [baseline6609, Bool.true_or]

def b6610 : Bucket := ([4616, 367, 1301], [[8, 8, 6, 5, 2, 2, 2, 2, 2]])

private theorem hs6610 : b6610.2.all (fun w => decide (numericShortKey w = b6610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6610 : (mixedCheck b6610 || distinguishes numericPairs b6610) = true := by
  rw [show mixedCheck b6610 = true from (numericMixedCheck_eq b6610).symm.trans (by decide +kernel : numericMixedCheck b6610 = true), Bool.true_or]

private theorem pass6610 : (mixedCheck b6610 || distinguishes numericPairs b6610 || distinguishes (singletonReturnSignature [32]) b6610) = true := by
  rw [baseline6610, Bool.true_or]

def b6611 : Bucket := ([4616, 380, 1365], [[7, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6611 : b6611.2.all (fun w => decide (numericShortKey w = b6611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6611 : (mixedCheck b6611 || distinguishes numericPairs b6611) = true := by
  rw [show mixedCheck b6611 = true from (numericMixedCheck_eq b6611).symm.trans (by decide +kernel : numericMixedCheck b6611 = true), Bool.true_or]

private theorem pass6611 : (mixedCheck b6611 || distinguishes numericPairs b6611 || distinguishes (singletonReturnSignature [32]) b6611) = true := by
  rw [baseline6611, Bool.true_or]

def b6612 : Bucket := ([4616, 382, 1397], [[7, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6612 : b6612.2.all (fun w => decide (numericShortKey w = b6612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6612 : (mixedCheck b6612 || distinguishes numericPairs b6612) = true := by
  rw [show mixedCheck b6612 = true from (numericMixedCheck_eq b6612).symm.trans (by decide +kernel : numericMixedCheck b6612 = true), Bool.true_or]

private theorem pass6612 : (mixedCheck b6612 || distinguishes numericPairs b6612 || distinguishes (singletonReturnSignature [32]) b6612) = true := by
  rw [baseline6612, Bool.true_or]

def b6613 : Bucket := ([4616, 393, 1494], [[10, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6613 : b6613.2.all (fun w => decide (numericShortKey w = b6613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6613 : (mixedCheck b6613 || distinguishes numericPairs b6613) = true := by
  rw [show mixedCheck b6613 = true from (numericMixedCheck_eq b6613).symm.trans (by decide +kernel : numericMixedCheck b6613 = true), Bool.true_or]

private theorem pass6613 : (mixedCheck b6613 || distinguishes numericPairs b6613 || distinguishes (singletonReturnSignature [32]) b6613) = true := by
  rw [baseline6613, Bool.true_or]

def b6614 : Bucket := ([4617, 352, 1253], [[8, 5, 5, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs6614 : b6614.2.all (fun w => decide (numericShortKey w = b6614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6614 : (mixedCheck b6614 || distinguishes numericPairs b6614) = true := by
  rw [show mixedCheck b6614 = true from (numericMixedCheck_eq b6614).symm.trans (by decide +kernel : numericMixedCheck b6614 = true), Bool.true_or]

private theorem pass6614 : (mixedCheck b6614 || distinguishes numericPairs b6614 || distinguishes (singletonReturnSignature [32]) b6614) = true := by
  rw [baseline6614, Bool.true_or]

def b6615 : Bucket := ([4617, 360, 1280], [[6, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6615 : b6615.2.all (fun w => decide (numericShortKey w = b6615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6615 : (mixedCheck b6615 || distinguishes numericPairs b6615) = true := by
  rw [show mixedCheck b6615 = true from (numericMixedCheck_eq b6615).symm.trans (by decide +kernel : numericMixedCheck b6615 = true), Bool.true_or]

private theorem pass6615 : (mixedCheck b6615 || distinguishes numericPairs b6615 || distinguishes (singletonReturnSignature [32]) b6615) = true := by
  rw [baseline6615, Bool.true_or]

def b6616 : Bucket := ([4617, 379, 1426], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6616 : b6616.2.all (fun w => decide (numericShortKey w = b6616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6616 : (mixedCheck b6616 || distinguishes numericPairs b6616) = true := by
  rw [show mixedCheck b6616 = true from (numericMixedCheck_eq b6616).symm.trans (by decide +kernel : numericMixedCheck b6616 = true), Bool.true_or]

private theorem pass6616 : (mixedCheck b6616 || distinguishes numericPairs b6616 || distinguishes (singletonReturnSignature [32]) b6616) = true := by
  rw [baseline6616, Bool.true_or]

def b6617 : Bucket := ([4617, 381, 1403], [[10, 7, 7, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6617 : b6617.2.all (fun w => decide (numericShortKey w = b6617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6617 : (mixedCheck b6617 || distinguishes numericPairs b6617) = true := by
  rw [show mixedCheck b6617 = true from (numericMixedCheck_eq b6617).symm.trans (by decide +kernel : numericMixedCheck b6617 = true), Bool.true_or]

private theorem pass6617 : (mixedCheck b6617 || distinguishes numericPairs b6617 || distinguishes (singletonReturnSignature [32]) b6617) = true := by
  rw [baseline6617, Bool.true_or]

def b6618 : Bucket := ([4617, 385, 1422], [[11, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6618 : b6618.2.all (fun w => decide (numericShortKey w = b6618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6618 : (mixedCheck b6618 || distinguishes numericPairs b6618) = true := by
  rw [show mixedCheck b6618 = true from (numericMixedCheck_eq b6618).symm.trans (by decide +kernel : numericMixedCheck b6618 = true), Bool.true_or]

private theorem pass6618 : (mixedCheck b6618 || distinguishes numericPairs b6618 || distinguishes (singletonReturnSignature [32]) b6618) = true := by
  rw [baseline6618, Bool.true_or]

def b6619 : Bucket := ([4617, 397, 1477], [[10, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6619 : b6619.2.all (fun w => decide (numericShortKey w = b6619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6619 : (mixedCheck b6619 || distinguishes numericPairs b6619) = true := by
  rw [show mixedCheck b6619 = true from (numericMixedCheck_eq b6619).symm.trans (by decide +kernel : numericMixedCheck b6619 = true), Bool.true_or]

private theorem pass6619 : (mixedCheck b6619 || distinguishes numericPairs b6619 || distinguishes (singletonReturnSignature [32]) b6619) = true := by
  rw [baseline6619, Bool.true_or]

def b6620 : Bucket := ([4617, 402, 1553], [[11, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6620 : b6620.2.all (fun w => decide (numericShortKey w = b6620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6620 : (mixedCheck b6620 || distinguishes numericPairs b6620) = true := by
  rw [show mixedCheck b6620 = true from (numericMixedCheck_eq b6620).symm.trans (by decide +kernel : numericMixedCheck b6620 = true), Bool.true_or]

private theorem pass6620 : (mixedCheck b6620 || distinguishes numericPairs b6620 || distinguishes (singletonReturnSignature [32]) b6620) = true := by
  rw [baseline6620, Bool.true_or]

def b6621 : Bucket := ([4618, 354, 1250], [[7, 5, 5, 5, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6621 : b6621.2.all (fun w => decide (numericShortKey w = b6621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6621 : (mixedCheck b6621 || distinguishes numericPairs b6621) = true := by
  rw [show mixedCheck b6621 = true from (numericMixedCheck_eq b6621).symm.trans (by decide +kernel : numericMixedCheck b6621 = true), Bool.true_or]

private theorem pass6621 : (mixedCheck b6621 || distinguishes numericPairs b6621 || distinguishes (singletonReturnSignature [32]) b6621) = true := by
  rw [baseline6621, Bool.true_or]

def b6622 : Bucket := ([4619, 350, 1218], [[7, 7, 5, 5, 4, 4, 2, 2, 1]])

private theorem hs6622 : b6622.2.all (fun w => decide (numericShortKey w = b6622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6622 : (mixedCheck b6622 || distinguishes numericPairs b6622) = true := by
  rw [show mixedCheck b6622 = true from (numericMixedCheck_eq b6622).symm.trans (by decide +kernel : numericMixedCheck b6622 = true), Bool.true_or]

private theorem pass6622 : (mixedCheck b6622 || distinguishes numericPairs b6622 || distinguishes (singletonReturnSignature [32]) b6622) = true := by
  rw [baseline6622, Bool.true_or]

def b6623 : Bucket := ([4619, 371, 1335], [[6, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6623 : b6623.2.all (fun w => decide (numericShortKey w = b6623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6623 : (mixedCheck b6623 || distinguishes numericPairs b6623) = true := by
  rw [show mixedCheck b6623 = true from (numericMixedCheck_eq b6623).symm.trans (by decide +kernel : numericMixedCheck b6623 = true), Bool.true_or]

private theorem pass6623 : (mixedCheck b6623 || distinguishes numericPairs b6623 || distinguishes (singletonReturnSignature [32]) b6623) = true := by
  rw [baseline6623, Bool.true_or]

def b6624 : Bucket := ([4619, 376, 1377], [[6, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6624 : b6624.2.all (fun w => decide (numericShortKey w = b6624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6624 : (mixedCheck b6624 || distinguishes numericPairs b6624) = true := by
  rw [show mixedCheck b6624 = true from (numericMixedCheck_eq b6624).symm.trans (by decide +kernel : numericMixedCheck b6624 = true), Bool.true_or]

private theorem pass6624 : (mixedCheck b6624 || distinguishes numericPairs b6624 || distinguishes (singletonReturnSignature [32]) b6624) = true := by
  rw [baseline6624, Bool.true_or]

def b6625 : Bucket := ([4619, 401, 1565], [[12, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6625 : b6625.2.all (fun w => decide (numericShortKey w = b6625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6625 : (mixedCheck b6625 || distinguishes numericPairs b6625) = true := by
  rw [show mixedCheck b6625 = true from (numericMixedCheck_eq b6625).symm.trans (by decide +kernel : numericMixedCheck b6625 = true), Bool.true_or]

private theorem pass6625 : (mixedCheck b6625 || distinguishes numericPairs b6625 || distinguishes (singletonReturnSignature [32]) b6625) = true := by
  rw [baseline6625, Bool.true_or]

def b6626 : Bucket := ([4620, 353, 1226], [[7, 6, 5, 5, 5, 2, 2, 2, 2, 1]])

private theorem hs6626 : b6626.2.all (fun w => decide (numericShortKey w = b6626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6626 : (mixedCheck b6626 || distinguishes numericPairs b6626) = true := by
  rw [show mixedCheck b6626 = true from (numericMixedCheck_eq b6626).symm.trans (by decide +kernel : numericMixedCheck b6626 = true), Bool.true_or]

private theorem pass6626 : (mixedCheck b6626 || distinguishes numericPairs b6626 || distinguishes (singletonReturnSignature [32]) b6626) = true := by
  rw [baseline6626, Bool.true_or]

def b6627 : Bucket := ([4620, 385, 1408], [[8, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6627 : b6627.2.all (fun w => decide (numericShortKey w = b6627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6627 : (mixedCheck b6627 || distinguishes numericPairs b6627) = true := by
  rw [show mixedCheck b6627 = true from (numericMixedCheck_eq b6627).symm.trans (by decide +kernel : numericMixedCheck b6627 = true), Bool.true_or]

private theorem pass6627 : (mixedCheck b6627 || distinguishes numericPairs b6627 || distinguishes (singletonReturnSignature [32]) b6627) = true := by
  rw [baseline6627, Bool.true_or]

def b6628 : Bucket := ([4620, 386, 1476], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6628 : b6628.2.all (fun w => decide (numericShortKey w = b6628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6628 : (mixedCheck b6628 || distinguishes numericPairs b6628) = true := by
  rw [show mixedCheck b6628 = true from (numericMixedCheck_eq b6628).symm.trans (by decide +kernel : numericMixedCheck b6628 = true), Bool.true_or]

private theorem pass6628 : (mixedCheck b6628 || distinguishes numericPairs b6628 || distinguishes (singletonReturnSignature [32]) b6628) = true := by
  rw [baseline6628, Bool.true_or]

def b6629 : Bucket := ([4621, 370, 1377], [[9, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6629 : b6629.2.all (fun w => decide (numericShortKey w = b6629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6629 : (mixedCheck b6629 || distinguishes numericPairs b6629) = true := by
  rw [show mixedCheck b6629 = true from (numericMixedCheck_eq b6629).symm.trans (by decide +kernel : numericMixedCheck b6629 = true), Bool.true_or]

private theorem pass6629 : (mixedCheck b6629 || distinguishes numericPairs b6629 || distinguishes (singletonReturnSignature [32]) b6629) = true := by
  rw [baseline6629, Bool.true_or]

def b6630 : Bucket := ([4621, 388, 1421], [[8, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6630 : b6630.2.all (fun w => decide (numericShortKey w = b6630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6630 : (mixedCheck b6630 || distinguishes numericPairs b6630) = true := by
  rw [show mixedCheck b6630 = true from (numericMixedCheck_eq b6630).symm.trans (by decide +kernel : numericMixedCheck b6630 = true), Bool.true_or]

private theorem pass6630 : (mixedCheck b6630 || distinguishes numericPairs b6630 || distinguishes (singletonReturnSignature [32]) b6630) = true := by
  rw [baseline6630, Bool.true_or]

def b6631 : Bucket := ([4622, 380, 1379], [[8, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6631 : b6631.2.all (fun w => decide (numericShortKey w = b6631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6631 : (mixedCheck b6631 || distinguishes numericPairs b6631) = true := by
  rw [show mixedCheck b6631 = true from (numericMixedCheck_eq b6631).symm.trans (by decide +kernel : numericMixedCheck b6631 = true), Bool.true_or]

private theorem pass6631 : (mixedCheck b6631 || distinguishes numericPairs b6631 || distinguishes (singletonReturnSignature [32]) b6631) = true := by
  rw [baseline6631, Bool.true_or]

def b6632 : Bucket := ([4623, 364, 1302], [[6, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6632 : b6632.2.all (fun w => decide (numericShortKey w = b6632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6632 : (mixedCheck b6632 || distinguishes numericPairs b6632) = true := by
  rw [show mixedCheck b6632 = true from (numericMixedCheck_eq b6632).symm.trans (by decide +kernel : numericMixedCheck b6632 = true), Bool.true_or]

private theorem pass6632 : (mixedCheck b6632 || distinguishes numericPairs b6632 || distinguishes (singletonReturnSignature [32]) b6632) = true := by
  rw [baseline6632, Bool.true_or]

def b6633 : Bucket := ([4623, 379, 1377], [[7, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6633 : b6633.2.all (fun w => decide (numericShortKey w = b6633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6633 : (mixedCheck b6633 || distinguishes numericPairs b6633) = true := by
  rw [show mixedCheck b6633 = true from (numericMixedCheck_eq b6633).symm.trans (by decide +kernel : numericMixedCheck b6633 = true), Bool.true_or]

private theorem pass6633 : (mixedCheck b6633 || distinguishes numericPairs b6633 || distinguishes (singletonReturnSignature [32]) b6633) = true := by
  rw [baseline6633, Bool.true_or]

def b6634 : Bucket := ([4623, 401, 1531], [[12, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6634 : b6634.2.all (fun w => decide (numericShortKey w = b6634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6634 : (mixedCheck b6634 || distinguishes numericPairs b6634) = true := by
  rw [show mixedCheck b6634 = true from (numericMixedCheck_eq b6634).symm.trans (by decide +kernel : numericMixedCheck b6634 = true), Bool.true_or]

private theorem pass6634 : (mixedCheck b6634 || distinguishes numericPairs b6634 || distinguishes (singletonReturnSignature [32]) b6634) = true := by
  rw [baseline6634, Bool.true_or]

def b6635 : Bucket := ([4624, 358, 1248], [[7, 7, 6, 5, 3, 3, 2, 2, 2]])

private theorem hs6635 : b6635.2.all (fun w => decide (numericShortKey w = b6635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6635 : (mixedCheck b6635 || distinguishes numericPairs b6635) = true := by
  rw [show mixedCheck b6635 = true from (numericMixedCheck_eq b6635).symm.trans (by decide +kernel : numericMixedCheck b6635 = true), Bool.true_or]

private theorem pass6635 : (mixedCheck b6635 || distinguishes numericPairs b6635 || distinguishes (singletonReturnSignature [32]) b6635) = true := by
  rw [baseline6635, Bool.true_or]

def b6636 : Bucket := ([4624, 390, 1454], [[8, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6636 : b6636.2.all (fun w => decide (numericShortKey w = b6636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6636 : (mixedCheck b6636 || distinguishes numericPairs b6636) = true := by
  rw [show mixedCheck b6636 = true from (numericMixedCheck_eq b6636).symm.trans (by decide +kernel : numericMixedCheck b6636 = true), Bool.true_or]

private theorem pass6636 : (mixedCheck b6636 || distinguishes numericPairs b6636 || distinguishes (singletonReturnSignature [32]) b6636) = true := by
  rw [baseline6636, Bool.true_or]

def b6637 : Bucket := ([4624, 390, 1455], [[8, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6637 : b6637.2.all (fun w => decide (numericShortKey w = b6637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6637 : (mixedCheck b6637 || distinguishes numericPairs b6637) = true := by
  rw [show mixedCheck b6637 = true from (numericMixedCheck_eq b6637).symm.trans (by decide +kernel : numericMixedCheck b6637 = true), Bool.true_or]

private theorem pass6637 : (mixedCheck b6637 || distinguishes numericPairs b6637 || distinguishes (singletonReturnSignature [32]) b6637) = true := by
  rw [baseline6637, Bool.true_or]

def b6638 : Bucket := ([4625, 361, 1297], [[9, 5, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs6638 : b6638.2.all (fun w => decide (numericShortKey w = b6638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6638 : (mixedCheck b6638 || distinguishes numericPairs b6638) = true := by
  rw [show mixedCheck b6638 = true from (numericMixedCheck_eq b6638).symm.trans (by decide +kernel : numericMixedCheck b6638 = true), Bool.true_or]

private theorem pass6638 : (mixedCheck b6638 || distinguishes numericPairs b6638 || distinguishes (singletonReturnSignature [32]) b6638) = true := by
  rw [baseline6638, Bool.true_or]

def b6639 : Bucket := ([4625, 406, 1574], [[13, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6639 : b6639.2.all (fun w => decide (numericShortKey w = b6639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6639 : (mixedCheck b6639 || distinguishes numericPairs b6639) = true := by
  rw [show mixedCheck b6639 = true from (numericMixedCheck_eq b6639).symm.trans (by decide +kernel : numericMixedCheck b6639 = true), Bool.true_or]

private theorem pass6639 : (mixedCheck b6639 || distinguishes numericPairs b6639 || distinguishes (singletonReturnSignature [32]) b6639) = true := by
  rw [baseline6639, Bool.true_or]

def b6640 : Bucket := ([4625, 407, 1577], [[14, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6640 : b6640.2.all (fun w => decide (numericShortKey w = b6640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6640 : (mixedCheck b6640 || distinguishes numericPairs b6640) = true := by
  rw [show mixedCheck b6640 = true from (numericMixedCheck_eq b6640).symm.trans (by decide +kernel : numericMixedCheck b6640 = true), Bool.true_or]

private theorem pass6640 : (mixedCheck b6640 || distinguishes numericPairs b6640 || distinguishes (singletonReturnSignature [32]) b6640) = true := by
  rw [baseline6640, Bool.true_or]

def b6641 : Bucket := ([4626, 347, 1217], [[8, 7, 5, 5, 5, 4, 1, 1, 1]])

private theorem hs6641 : b6641.2.all (fun w => decide (numericShortKey w = b6641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6641 : (mixedCheck b6641 || distinguishes numericPairs b6641) = true := by
  rw [show mixedCheck b6641 = true from (numericMixedCheck_eq b6641).symm.trans (by decide +kernel : numericMixedCheck b6641 = true), Bool.true_or]

private theorem pass6641 : (mixedCheck b6641 || distinguishes numericPairs b6641 || distinguishes (singletonReturnSignature [32]) b6641) = true := by
  rw [baseline6641, Bool.true_or]

def b6642 : Bucket := ([4627, 360, 1283], [[7, 6, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6642 : b6642.2.all (fun w => decide (numericShortKey w = b6642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6642 : (mixedCheck b6642 || distinguishes numericPairs b6642) = true := by
  rw [show mixedCheck b6642 = true from (numericMixedCheck_eq b6642).symm.trans (by decide +kernel : numericMixedCheck b6642 = true), Bool.true_or]

private theorem pass6642 : (mixedCheck b6642 || distinguishes numericPairs b6642 || distinguishes (singletonReturnSignature [32]) b6642) = true := by
  rw [baseline6642, Bool.true_or]

def b6643 : Bucket := ([4627, 377, 1417], [[8, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6643 : b6643.2.all (fun w => decide (numericShortKey w = b6643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6643 : (mixedCheck b6643 || distinguishes numericPairs b6643) = true := by
  rw [show mixedCheck b6643 = true from (numericMixedCheck_eq b6643).symm.trans (by decide +kernel : numericMixedCheck b6643 = true), Bool.true_or]

private theorem pass6643 : (mixedCheck b6643 || distinguishes numericPairs b6643 || distinguishes (singletonReturnSignature [32]) b6643) = true := by
  rw [baseline6643, Bool.true_or]

def b6644 : Bucket := ([4628, 355, 1239], [[7, 7, 5, 4, 4, 3, 3, 2, 2]])

private theorem hs6644 : b6644.2.all (fun w => decide (numericShortKey w = b6644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6644 : (mixedCheck b6644 || distinguishes numericPairs b6644) = true := by
  rw [show mixedCheck b6644 = true from (numericMixedCheck_eq b6644).symm.trans (by decide +kernel : numericMixedCheck b6644 = true), Bool.true_or]

private theorem pass6644 : (mixedCheck b6644 || distinguishes numericPairs b6644 || distinguishes (singletonReturnSignature [32]) b6644) = true := by
  rw [baseline6644, Bool.true_or]

def b6645 : Bucket := ([4628, 360, 1275], [[7, 6, 6, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6645 : b6645.2.all (fun w => decide (numericShortKey w = b6645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6645 : (mixedCheck b6645 || distinguishes numericPairs b6645) = true := by
  rw [show mixedCheck b6645 = true from (numericMixedCheck_eq b6645).symm.trans (by decide +kernel : numericMixedCheck b6645 = true), Bool.true_or]

private theorem pass6645 : (mixedCheck b6645 || distinguishes numericPairs b6645 || distinguishes (singletonReturnSignature [32]) b6645) = true := by
  rw [baseline6645, Bool.true_or]

def b6646 : Bucket := ([4628, 376, 1377], [[6, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6646 : b6646.2.all (fun w => decide (numericShortKey w = b6646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6646 : (mixedCheck b6646 || distinguishes numericPairs b6646) = true := by
  rw [show mixedCheck b6646 = true from (numericMixedCheck_eq b6646).symm.trans (by decide +kernel : numericMixedCheck b6646 = true), Bool.true_or]

private theorem pass6646 : (mixedCheck b6646 || distinguishes numericPairs b6646 || distinguishes (singletonReturnSignature [32]) b6646) = true := by
  rw [baseline6646, Bool.true_or]

def b6647 : Bucket := ([4628, 378, 1380], [[7, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6647 : b6647.2.all (fun w => decide (numericShortKey w = b6647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6647 : (mixedCheck b6647 || distinguishes numericPairs b6647) = true := by
  rw [show mixedCheck b6647 = true from (numericMixedCheck_eq b6647).symm.trans (by decide +kernel : numericMixedCheck b6647 = true), Bool.true_or]

private theorem pass6647 : (mixedCheck b6647 || distinguishes numericPairs b6647 || distinguishes (singletonReturnSignature [32]) b6647) = true := by
  rw [baseline6647, Bool.true_or]

def b6648 : Bucket := ([4628, 384, 1429], [[10, 9, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6648 : b6648.2.all (fun w => decide (numericShortKey w = b6648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6648 : (mixedCheck b6648 || distinguishes numericPairs b6648) = true := by
  rw [show mixedCheck b6648 = true from (numericMixedCheck_eq b6648).symm.trans (by decide +kernel : numericMixedCheck b6648 = true), Bool.true_or]

private theorem pass6648 : (mixedCheck b6648 || distinguishes numericPairs b6648 || distinguishes (singletonReturnSignature [32]) b6648) = true := by
  rw [baseline6648, Bool.true_or]

def b6649 : Bucket := ([4629, 348, 1207], [[7, 7, 6, 5, 4, 4, 2, 1, 1]])

private theorem hs6649 : b6649.2.all (fun w => decide (numericShortKey w = b6649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6649 : (mixedCheck b6649 || distinguishes numericPairs b6649) = true := by
  rw [show mixedCheck b6649 = true from (numericMixedCheck_eq b6649).symm.trans (by decide +kernel : numericMixedCheck b6649 = true), Bool.true_or]

private theorem pass6649 : (mixedCheck b6649 || distinguishes numericPairs b6649 || distinguishes (singletonReturnSignature [32]) b6649) = true := by
  rw [baseline6649, Bool.true_or]

def b6650 : Bucket := ([4629, 383, 1425], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6650 : b6650.2.all (fun w => decide (numericShortKey w = b6650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6650 : (mixedCheck b6650 || distinguishes numericPairs b6650) = true := by
  rw [show mixedCheck b6650 = true from (numericMixedCheck_eq b6650).symm.trans (by decide +kernel : numericMixedCheck b6650 = true), Bool.true_or]

private theorem pass6650 : (mixedCheck b6650 || distinguishes numericPairs b6650 || distinguishes (singletonReturnSignature [32]) b6650) = true := by
  rw [baseline6650, Bool.true_or]

def b6651 : Bucket := ([4629, 385, 1435], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6651 : b6651.2.all (fun w => decide (numericShortKey w = b6651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6651 : (mixedCheck b6651 || distinguishes numericPairs b6651) = true := by
  rw [show mixedCheck b6651 = true from (numericMixedCheck_eq b6651).symm.trans (by decide +kernel : numericMixedCheck b6651 = true), Bool.true_or]

private theorem pass6651 : (mixedCheck b6651 || distinguishes numericPairs b6651 || distinguishes (singletonReturnSignature [32]) b6651) = true := by
  rw [baseline6651, Bool.true_or]

def b6652 : Bucket := ([4630, 367, 1317], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6652 : b6652.2.all (fun w => decide (numericShortKey w = b6652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6652 : (mixedCheck b6652 || distinguishes numericPairs b6652) = true := by
  rw [show mixedCheck b6652 = true from (numericMixedCheck_eq b6652).symm.trans (by decide +kernel : numericMixedCheck b6652 = true), Bool.true_or]

private theorem pass6652 : (mixedCheck b6652 || distinguishes numericPairs b6652 || distinguishes (singletonReturnSignature [32]) b6652) = true := by
  rw [baseline6652, Bool.true_or]

def b6653 : Bucket := ([4630, 389, 1488], [[9, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6653 : b6653.2.all (fun w => decide (numericShortKey w = b6653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6653 : (mixedCheck b6653 || distinguishes numericPairs b6653) = true := by
  rw [show mixedCheck b6653 = true from (numericMixedCheck_eq b6653).symm.trans (by decide +kernel : numericMixedCheck b6653 = true), Bool.true_or]

private theorem pass6653 : (mixedCheck b6653 || distinguishes numericPairs b6653 || distinguishes (singletonReturnSignature [32]) b6653) = true := by
  rw [baseline6653, Bool.true_or]

def b6654 : Bucket := ([4630, 401, 1524], [[11, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6654 : b6654.2.all (fun w => decide (numericShortKey w = b6654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6654 : (mixedCheck b6654 || distinguishes numericPairs b6654) = true := by
  rw [show mixedCheck b6654 = true from (numericMixedCheck_eq b6654).symm.trans (by decide +kernel : numericMixedCheck b6654 = true), Bool.true_or]

private theorem pass6654 : (mixedCheck b6654 || distinguishes numericPairs b6654 || distinguishes (singletonReturnSignature [32]) b6654) = true := by
  rw [baseline6654, Bool.true_or]

def b6655 : Bucket := ([4631, 395, 1518], [[10, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6655 : b6655.2.all (fun w => decide (numericShortKey w = b6655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6655 : (mixedCheck b6655 || distinguishes numericPairs b6655) = true := by
  rw [show mixedCheck b6655 = true from (numericMixedCheck_eq b6655).symm.trans (by decide +kernel : numericMixedCheck b6655 = true), Bool.true_or]

private theorem pass6655 : (mixedCheck b6655 || distinguishes numericPairs b6655 || distinguishes (singletonReturnSignature [32]) b6655) = true := by
  rw [baseline6655, Bool.true_or]

def chunk51 : List Bucket := [b6528, b6529, b6530, b6531, b6532, b6533, b6534, b6535, b6536, b6537, b6538, b6539, b6540, b6541, b6542, b6543, b6544, b6545, b6546, b6547, b6548, b6549, b6550, b6551, b6552, b6553, b6554, b6555, b6556, b6557, b6558, b6559, b6560, b6561, b6562, b6563, b6564, b6565, b6566, b6567, b6568, b6569, b6570, b6571, b6572, b6573, b6574, b6575, b6576, b6577, b6578, b6579, b6580, b6581, b6582, b6583, b6584, b6585, b6586, b6587, b6588, b6589, b6590, b6591, b6592, b6593, b6594, b6595, b6596, b6597, b6598, b6599, b6600, b6601, b6602, b6603, b6604, b6605, b6606, b6607, b6608, b6609, b6610, b6611, b6612, b6613, b6614, b6615, b6616, b6617, b6618, b6619, b6620, b6621, b6622, b6623, b6624, b6625, b6626, b6627, b6628, b6629, b6630, b6631, b6632, b6633, b6634, b6635, b6636, b6637, b6638, b6639, b6640, b6641, b6642, b6643, b6644, b6645, b6646, b6647, b6648, b6649, b6650, b6651, b6652, b6653, b6654, b6655]

theorem chunk51_checks : chunk51.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk51, List.all_cons, List.all_nil, Bool.true_and, pass6528, pass6529, pass6530, pass6531, pass6532, pass6533, pass6534, pass6535, pass6536, pass6537, pass6538, pass6539, pass6540, pass6541, pass6542, pass6543, pass6544, pass6545, pass6546, pass6547, pass6548, pass6549, pass6550, pass6551, pass6552, pass6553, pass6554, pass6555, pass6556, pass6557, pass6558, pass6559, pass6560, pass6561, pass6562, pass6563, pass6564, pass6565, pass6566, pass6567, pass6568, pass6569, pass6570, pass6571, pass6572, pass6573, pass6574, pass6575, pass6576, pass6577, pass6578, pass6579, pass6580, pass6581, pass6582, pass6583, pass6584, pass6585, pass6586, pass6587, pass6588, pass6589, pass6590, pass6591, pass6592, pass6593, pass6594, pass6595, pass6596, pass6597, pass6598, pass6599, pass6600, pass6601, pass6602, pass6603, pass6604, pass6605, pass6606, pass6607, pass6608, pass6609, pass6610, pass6611, pass6612, pass6613, pass6614, pass6615, pass6616, pass6617, pass6618, pass6619, pass6620, pass6621, pass6622, pass6623, pass6624, pass6625, pass6626, pass6627, pass6628, pass6629, pass6630, pass6631, pass6632, pass6633, pass6634, pass6635, pass6636, pass6637, pass6638, pass6639, pass6640, pass6641, pass6642, pass6643, pass6644, pass6645, pass6646, pass6647, pass6648, pass6649, pass6650, pass6651, pass6652, pass6653, pass6654, pass6655]

theorem chunk51_keys : chunk51.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk51, List.all_cons, List.all_nil, Bool.true_and, hs6528, hs6529, hs6530, hs6531, hs6532, hs6533, hs6534, hs6535, hs6536, hs6537, hs6538, hs6539, hs6540, hs6541, hs6542, hs6543, hs6544, hs6545, hs6546, hs6547, hs6548, hs6549, hs6550, hs6551, hs6552, hs6553, hs6554, hs6555, hs6556, hs6557, hs6558, hs6559, hs6560, hs6561, hs6562, hs6563, hs6564, hs6565, hs6566, hs6567, hs6568, hs6569, hs6570, hs6571, hs6572, hs6573, hs6574, hs6575, hs6576, hs6577, hs6578, hs6579, hs6580, hs6581, hs6582, hs6583, hs6584, hs6585, hs6586, hs6587, hs6588, hs6589, hs6590, hs6591, hs6592, hs6593, hs6594, hs6595, hs6596, hs6597, hs6598, hs6599, hs6600, hs6601, hs6602, hs6603, hs6604, hs6605, hs6606, hs6607, hs6608, hs6609, hs6610, hs6611, hs6612, hs6613, hs6614, hs6615, hs6616, hs6617, hs6618, hs6619, hs6620, hs6621, hs6622, hs6623, hs6624, hs6625, hs6626, hs6627, hs6628, hs6629, hs6630, hs6631, hs6632, hs6633, hs6634, hs6635, hs6636, hs6637, hs6638, hs6639, hs6640, hs6641, hs6642, hs6643, hs6644, hs6645, hs6646, hs6647, hs6648, hs6649, hs6650, hs6651, hs6652, hs6653, hs6654, hs6655]

end AllDiagrams.NumericCompact37
