import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11520 : Bucket := ([7152, 403, 1653], [[9, 6, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs11520 : b11520.2.all (fun w => decide (numericShortKey w = b11520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11520 : (mixedCheck b11520 || distinguishes numericPairs b11520) = true := by
  rw [show mixedCheck b11520 = true from (numericMixedCheck_eq b11520).symm.trans (by decide +kernel : numericMixedCheck b11520 = true), Bool.true_or]

private theorem pass11520 : (mixedCheck b11520 || distinguishes numericPairs b11520 || distinguishes area38Feature b11520) = true := by
  rw [baseline11520, Bool.true_or]

def b11521 : Bucket := ([7152, 408, 1689], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11521 : b11521.2.all (fun w => decide (numericShortKey w = b11521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11521 : (mixedCheck b11521 || distinguishes numericPairs b11521) = true := by
  rw [show mixedCheck b11521 = true from (numericMixedCheck_eq b11521).symm.trans (by decide +kernel : numericMixedCheck b11521 = true), Bool.true_or]

private theorem pass11521 : (mixedCheck b11521 || distinguishes numericPairs b11521 || distinguishes area38Feature b11521) = true := by
  rw [baseline11521, Bool.true_or]

def b11522 : Bucket := ([7153, 401, 1618], [[8, 8, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11522 : b11522.2.all (fun w => decide (numericShortKey w = b11522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11522 : (mixedCheck b11522 || distinguishes numericPairs b11522) = true := by
  rw [show mixedCheck b11522 = true from (numericMixedCheck_eq b11522).symm.trans (by decide +kernel : numericMixedCheck b11522 = true), Bool.true_or]

private theorem pass11522 : (mixedCheck b11522 || distinguishes numericPairs b11522 || distinguishes area38Feature b11522) = true := by
  rw [baseline11522, Bool.true_or]

def b11523 : Bucket := ([7156, 402, 1618], [[9, 8, 7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11523 : b11523.2.all (fun w => decide (numericShortKey w = b11523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11523 : (mixedCheck b11523 || distinguishes numericPairs b11523) = true := by
  rw [show mixedCheck b11523 = true from (numericMixedCheck_eq b11523).symm.trans (by decide +kernel : numericMixedCheck b11523 = true), Bool.true_or]

private theorem pass11523 : (mixedCheck b11523 || distinguishes numericPairs b11523 || distinguishes area38Feature b11523) = true := by
  rw [baseline11523, Bool.true_or]

def b11524 : Bucket := ([7157, 403, 1621], [[8, 7, 6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11524 : b11524.2.all (fun w => decide (numericShortKey w = b11524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11524 : (mixedCheck b11524 || distinguishes numericPairs b11524) = true := by
  rw [show mixedCheck b11524 = true from (numericMixedCheck_eq b11524).symm.trans (by decide +kernel : numericMixedCheck b11524 = true), Bool.true_or]

private theorem pass11524 : (mixedCheck b11524 || distinguishes numericPairs b11524 || distinguishes area38Feature b11524) = true := by
  rw [baseline11524, Bool.true_or]

def b11525 : Bucket := ([7157, 412, 1682], [[9, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11525 : b11525.2.all (fun w => decide (numericShortKey w = b11525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11525 : (mixedCheck b11525 || distinguishes numericPairs b11525) = true := by
  rw [show mixedCheck b11525 = true from (numericMixedCheck_eq b11525).symm.trans (by decide +kernel : numericMixedCheck b11525 = true), Bool.true_or]

private theorem pass11525 : (mixedCheck b11525 || distinguishes numericPairs b11525 || distinguishes area38Feature b11525) = true := by
  rw [baseline11525, Bool.true_or]

def b11526 : Bucket := ([7158, 391, 1543], [[8, 7, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs11526 : b11526.2.all (fun w => decide (numericShortKey w = b11526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11526 : (mixedCheck b11526 || distinguishes numericPairs b11526) = true := by
  rw [show mixedCheck b11526 = true from (numericMixedCheck_eq b11526).symm.trans (by decide +kernel : numericMixedCheck b11526 = true), Bool.true_or]

private theorem pass11526 : (mixedCheck b11526 || distinguishes numericPairs b11526 || distinguishes area38Feature b11526) = true := by
  rw [baseline11526, Bool.true_or]

def b11527 : Bucket := ([7159, 411, 1681], [[9, 8, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11527 : b11527.2.all (fun w => decide (numericShortKey w = b11527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11527 : (mixedCheck b11527 || distinguishes numericPairs b11527) = true := by
  rw [show mixedCheck b11527 = true from (numericMixedCheck_eq b11527).symm.trans (by decide +kernel : numericMixedCheck b11527 = true), Bool.true_or]

private theorem pass11527 : (mixedCheck b11527 || distinguishes numericPairs b11527 || distinguishes area38Feature b11527) = true := by
  rw [baseline11527, Bool.true_or]

def b11528 : Bucket := ([7159, 433, 1877], [[12, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11528 : b11528.2.all (fun w => decide (numericShortKey w = b11528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11528 : (mixedCheck b11528 || distinguishes numericPairs b11528) = true := by
  rw [show mixedCheck b11528 = true from (numericMixedCheck_eq b11528).symm.trans (by decide +kernel : numericMixedCheck b11528 = true), Bool.true_or]

private theorem pass11528 : (mixedCheck b11528 || distinguishes numericPairs b11528 || distinguishes area38Feature b11528) = true := by
  rw [baseline11528, Bool.true_or]

def b11529 : Bucket := ([7160, 409, 1680], [[8, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11529 : b11529.2.all (fun w => decide (numericShortKey w = b11529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11529 : (mixedCheck b11529 || distinguishes numericPairs b11529) = true := by
  rw [show mixedCheck b11529 = true from (numericMixedCheck_eq b11529).symm.trans (by decide +kernel : numericMixedCheck b11529 = true), Bool.true_or]

private theorem pass11529 : (mixedCheck b11529 || distinguishes numericPairs b11529 || distinguishes area38Feature b11529) = true := by
  rw [baseline11529, Bool.true_or]

def b11530 : Bucket := ([7161, 386, 1519], [[9, 7, 5, 5, 5, 3, 2, 1, 1], [9, 7, 6, 5, 5, 2, 2, 1, 1]])

private theorem hs11530 : b11530.2.all (fun w => decide (numericShortKey w = b11530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11530 : (mixedCheck b11530 || distinguishes numericPairs b11530) = true := by
  rw [show mixedCheck b11530 = true from (numericMixedCheck_eq b11530).symm.trans (by decide +kernel : numericMixedCheck b11530 = true), Bool.true_or]

private theorem pass11530 : (mixedCheck b11530 || distinguishes numericPairs b11530 || distinguishes area38Feature b11530) = true := by
  rw [baseline11530, Bool.true_or]

def b11531 : Bucket := ([7161, 391, 1538], [[9, 7, 6, 6, 3, 2, 2, 2, 1], [9, 8, 5, 4, 4, 4, 2, 1, 1]])

private theorem hs11531 : b11531.2.all (fun w => decide (numericShortKey w = b11531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11531 : (mixedCheck b11531 || distinguishes numericPairs b11531) = true := by
  rw [show mixedCheck b11531 = true from (numericMixedCheck_eq b11531).symm.trans (by decide +kernel : numericMixedCheck b11531 = true), Bool.true_or]

private theorem pass11531 : (mixedCheck b11531 || distinguishes numericPairs b11531 || distinguishes area38Feature b11531) = true := by
  rw [baseline11531, Bool.true_or]

def b11532 : Bucket := ([7161, 406, 1684], [[10, 5, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs11532 : b11532.2.all (fun w => decide (numericShortKey w = b11532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11532 : (mixedCheck b11532 || distinguishes numericPairs b11532) = true := by
  rw [show mixedCheck b11532 = true from (numericMixedCheck_eq b11532).symm.trans (by decide +kernel : numericMixedCheck b11532 = true), Bool.true_or]

private theorem pass11532 : (mixedCheck b11532 || distinguishes numericPairs b11532 || distinguishes area38Feature b11532) = true := by
  rw [baseline11532, Bool.true_or]

def b11533 : Bucket := ([7162, 400, 1634], [[9, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs11533 : b11533.2.all (fun w => decide (numericShortKey w = b11533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11533 : (mixedCheck b11533 || distinguishes numericPairs b11533) = true := by
  rw [show mixedCheck b11533 = true from (numericMixedCheck_eq b11533).symm.trans (by decide +kernel : numericMixedCheck b11533 = true), Bool.true_or]

private theorem pass11533 : (mixedCheck b11533 || distinguishes numericPairs b11533 || distinguishes area38Feature b11533) = true := by
  rw [baseline11533, Bool.true_or]

def b11534 : Bucket := ([7162, 404, 1644], [[9, 7, 7, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11534 : b11534.2.all (fun w => decide (numericShortKey w = b11534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11534 : (mixedCheck b11534 || distinguishes numericPairs b11534) = true := by
  rw [show mixedCheck b11534 = true from (numericMixedCheck_eq b11534).symm.trans (by decide +kernel : numericMixedCheck b11534 = true), Bool.true_or]

private theorem pass11534 : (mixedCheck b11534 || distinguishes numericPairs b11534 || distinguishes area38Feature b11534) = true := by
  rw [baseline11534, Bool.true_or]

def b11535 : Bucket := ([7162, 418, 1728], [[9, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11535 : b11535.2.all (fun w => decide (numericShortKey w = b11535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11535 : (mixedCheck b11535 || distinguishes numericPairs b11535) = true := by
  rw [show mixedCheck b11535 = true from (numericMixedCheck_eq b11535).symm.trans (by decide +kernel : numericMixedCheck b11535 = true), Bool.true_or]

private theorem pass11535 : (mixedCheck b11535 || distinguishes numericPairs b11535 || distinguishes area38Feature b11535) = true := by
  rw [baseline11535, Bool.true_or]

def b11536 : Bucket := ([7163, 431, 1823], [[11, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11536 : b11536.2.all (fun w => decide (numericShortKey w = b11536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11536 : (mixedCheck b11536 || distinguishes numericPairs b11536) = true := by
  rw [show mixedCheck b11536 = true from (numericMixedCheck_eq b11536).symm.trans (by decide +kernel : numericMixedCheck b11536 = true), Bool.true_or]

private theorem pass11536 : (mixedCheck b11536 || distinguishes numericPairs b11536 || distinguishes area38Feature b11536) = true := by
  rw [baseline11536, Bool.true_or]

def b11537 : Bucket := ([7164, 395, 1568], [[8, 7, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11537 : b11537.2.all (fun w => decide (numericShortKey w = b11537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11537 : (mixedCheck b11537 || distinguishes numericPairs b11537) = true := by
  rw [show mixedCheck b11537 = true from (numericMixedCheck_eq b11537).symm.trans (by decide +kernel : numericMixedCheck b11537 = true), Bool.true_or]

private theorem pass11537 : (mixedCheck b11537 || distinguishes numericPairs b11537 || distinguishes area38Feature b11537) = true := by
  rw [baseline11537, Bool.true_or]

def b11538 : Bucket := ([7165, 401, 1635], [[9, 7, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11538 : b11538.2.all (fun w => decide (numericShortKey w = b11538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11538 : (mixedCheck b11538 || distinguishes numericPairs b11538) = true := by
  rw [show mixedCheck b11538 = true from (numericMixedCheck_eq b11538).symm.trans (by decide +kernel : numericMixedCheck b11538 = true), Bool.true_or]

private theorem pass11538 : (mixedCheck b11538 || distinguishes numericPairs b11538 || distinguishes area38Feature b11538) = true := by
  rw [baseline11538, Bool.true_or]

def b11539 : Bucket := ([7165, 417, 1744], [[9, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11539 : b11539.2.all (fun w => decide (numericShortKey w = b11539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11539 : (mixedCheck b11539 || distinguishes numericPairs b11539) = true := by
  rw [show mixedCheck b11539 = true from (numericMixedCheck_eq b11539).symm.trans (by decide +kernel : numericMixedCheck b11539 = true), Bool.true_or]

private theorem pass11539 : (mixedCheck b11539 || distinguishes numericPairs b11539 || distinguishes area38Feature b11539) = true := by
  rw [baseline11539, Bool.true_or]

def b11540 : Bucket := ([7165, 425, 1820], [[12, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11540 : b11540.2.all (fun w => decide (numericShortKey w = b11540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11540 : (mixedCheck b11540 || distinguishes numericPairs b11540) = true := by
  rw [show mixedCheck b11540 = true from (numericMixedCheck_eq b11540).symm.trans (by decide +kernel : numericMixedCheck b11540 = true), Bool.true_or]

private theorem pass11540 : (mixedCheck b11540 || distinguishes numericPairs b11540 || distinguishes area38Feature b11540) = true := by
  rw [baseline11540, Bool.true_or]

def b11541 : Bucket := ([7166, 406, 1647], [[8, 7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11541 : b11541.2.all (fun w => decide (numericShortKey w = b11541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11541 : (mixedCheck b11541 || distinguishes numericPairs b11541) = true := by
  rw [show mixedCheck b11541 = true from (numericMixedCheck_eq b11541).symm.trans (by decide +kernel : numericMixedCheck b11541 = true), Bool.true_or]

private theorem pass11541 : (mixedCheck b11541 || distinguishes numericPairs b11541 || distinguishes area38Feature b11541) = true := by
  rw [baseline11541, Bool.true_or]

def b11542 : Bucket := ([7166, 419, 1729], [[9, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11542 : b11542.2.all (fun w => decide (numericShortKey w = b11542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11542 : (mixedCheck b11542 || distinguishes numericPairs b11542) = true := by
  rw [show mixedCheck b11542 = true from (numericMixedCheck_eq b11542).symm.trans (by decide +kernel : numericMixedCheck b11542 = true), Bool.true_or]

private theorem pass11542 : (mixedCheck b11542 || distinguishes numericPairs b11542 || distinguishes area38Feature b11542) = true := by
  rw [baseline11542, Bool.true_or]

def b11543 : Bucket := ([7166, 427, 1789], [[10, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11543 : b11543.2.all (fun w => decide (numericShortKey w = b11543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11543 : (mixedCheck b11543 || distinguishes numericPairs b11543) = true := by
  rw [show mixedCheck b11543 = true from (numericMixedCheck_eq b11543).symm.trans (by decide +kernel : numericMixedCheck b11543 = true), Bool.true_or]

private theorem pass11543 : (mixedCheck b11543 || distinguishes numericPairs b11543 || distinguishes area38Feature b11543) = true := by
  rw [baseline11543, Bool.true_or]

def b11544 : Bucket := ([7167, 418, 1723], [[8, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11544 : b11544.2.all (fun w => decide (numericShortKey w = b11544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11544 : (mixedCheck b11544 || distinguishes numericPairs b11544) = true := by
  rw [show mixedCheck b11544 = true from (numericMixedCheck_eq b11544).symm.trans (by decide +kernel : numericMixedCheck b11544 = true), Bool.true_or]

private theorem pass11544 : (mixedCheck b11544 || distinguishes numericPairs b11544 || distinguishes area38Feature b11544) = true := by
  rw [baseline11544, Bool.true_or]

def b11545 : Bucket := ([7168, 428, 1792], [[10, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11545 : b11545.2.all (fun w => decide (numericShortKey w = b11545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11545 : (mixedCheck b11545 || distinguishes numericPairs b11545) = true := by
  rw [show mixedCheck b11545 = true from (numericMixedCheck_eq b11545).symm.trans (by decide +kernel : numericMixedCheck b11545 = true), Bool.true_or]

private theorem pass11545 : (mixedCheck b11545 || distinguishes numericPairs b11545 || distinguishes area38Feature b11545) = true := by
  rw [baseline11545, Bool.true_or]

def b11546 : Bucket := ([7170, 411, 1668], [[9, 8, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11546 : b11546.2.all (fun w => decide (numericShortKey w = b11546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11546 : (mixedCheck b11546 || distinguishes numericPairs b11546) = true := by
  rw [show mixedCheck b11546 = true from (numericMixedCheck_eq b11546).symm.trans (by decide +kernel : numericMixedCheck b11546 = true), Bool.true_or]

private theorem pass11546 : (mixedCheck b11546 || distinguishes numericPairs b11546 || distinguishes area38Feature b11546) = true := by
  rw [baseline11546, Bool.true_or]

def b11547 : Bucket := ([7171, 400, 1614], [[8, 7, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs11547 : b11547.2.all (fun w => decide (numericShortKey w = b11547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11547 : (mixedCheck b11547 || distinguishes numericPairs b11547) = true := by
  rw [show mixedCheck b11547 = true from (numericMixedCheck_eq b11547).symm.trans (by decide +kernel : numericMixedCheck b11547 = true), Bool.true_or]

private theorem pass11547 : (mixedCheck b11547 || distinguishes numericPairs b11547 || distinguishes area38Feature b11547) = true := by
  rw [baseline11547, Bool.true_or]

def b11548 : Bucket := ([7172, 414, 1718], [[9, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11548 : b11548.2.all (fun w => decide (numericShortKey w = b11548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11548 : (mixedCheck b11548 || distinguishes numericPairs b11548) = true := by
  rw [show mixedCheck b11548 = true from (numericMixedCheck_eq b11548).symm.trans (by decide +kernel : numericMixedCheck b11548 = true), Bool.true_or]

private theorem pass11548 : (mixedCheck b11548 || distinguishes numericPairs b11548 || distinguishes area38Feature b11548) = true := by
  rw [baseline11548, Bool.true_or]

def b11549 : Bucket := ([7173, 392, 1564], [[8, 6, 5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11549 : b11549.2.all (fun w => decide (numericShortKey w = b11549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11549 : (mixedCheck b11549 || distinguishes numericPairs b11549) = true := by
  rw [show mixedCheck b11549 = true from (numericMixedCheck_eq b11549).symm.trans (by decide +kernel : numericMixedCheck b11549 = true), Bool.true_or]

private theorem pass11549 : (mixedCheck b11549 || distinguishes numericPairs b11549 || distinguishes area38Feature b11549) = true := by
  rw [baseline11549, Bool.true_or]

def b11550 : Bucket := ([7173, 398, 1612], [[9, 6, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11550 : b11550.2.all (fun w => decide (numericShortKey w = b11550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11550 : (mixedCheck b11550 || distinguishes numericPairs b11550) = true := by
  rw [show mixedCheck b11550 = true from (numericMixedCheck_eq b11550).symm.trans (by decide +kernel : numericMixedCheck b11550 = true), Bool.true_or]

private theorem pass11550 : (mixedCheck b11550 || distinguishes numericPairs b11550 || distinguishes area38Feature b11550) = true := by
  rw [baseline11550, Bool.true_or]

def b11551 : Bucket := ([7176, 391, 1559], [[9, 7, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs11551 : b11551.2.all (fun w => decide (numericShortKey w = b11551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11551 : (mixedCheck b11551 || distinguishes numericPairs b11551) = true := by
  rw [show mixedCheck b11551 = true from (numericMixedCheck_eq b11551).symm.trans (by decide +kernel : numericMixedCheck b11551 = true), Bool.true_or]

private theorem pass11551 : (mixedCheck b11551 || distinguishes numericPairs b11551 || distinguishes area38Feature b11551) = true := by
  rw [baseline11551, Bool.true_or]

def b11552 : Bucket := ([7176, 407, 1657], [[10, 6, 5, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11552 : b11552.2.all (fun w => decide (numericShortKey w = b11552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11552 : (mixedCheck b11552 || distinguishes numericPairs b11552) = true := by
  rw [show mixedCheck b11552 = true from (numericMixedCheck_eq b11552).symm.trans (by decide +kernel : numericMixedCheck b11552 = true), Bool.true_or]

private theorem pass11552 : (mixedCheck b11552 || distinguishes numericPairs b11552 || distinguishes area38Feature b11552) = true := by
  rw [baseline11552, Bool.true_or]

def b11553 : Bucket := ([7176, 424, 1812], [[10, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11553 : b11553.2.all (fun w => decide (numericShortKey w = b11553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11553 : (mixedCheck b11553 || distinguishes numericPairs b11553) = true := by
  rw [show mixedCheck b11553 = true from (numericMixedCheck_eq b11553).symm.trans (by decide +kernel : numericMixedCheck b11553 = true), Bool.true_or]

private theorem pass11553 : (mixedCheck b11553 || distinguishes numericPairs b11553 || distinguishes area38Feature b11553) = true := by
  rw [baseline11553, Bool.true_or]

def b11554 : Bucket := ([7177, 397, 1572], [[8, 8, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs11554 : b11554.2.all (fun w => decide (numericShortKey w = b11554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11554 : (mixedCheck b11554 || distinguishes numericPairs b11554) = true := by
  rw [show mixedCheck b11554 = true from (numericMixedCheck_eq b11554).symm.trans (by decide +kernel : numericMixedCheck b11554 = true), Bool.true_or]

private theorem pass11554 : (mixedCheck b11554 || distinguishes numericPairs b11554 || distinguishes area38Feature b11554) = true := by
  rw [baseline11554, Bool.true_or]

def b11555 : Bucket := ([7177, 411, 1679], [[8, 8, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11555 : b11555.2.all (fun w => decide (numericShortKey w = b11555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11555 : (mixedCheck b11555 || distinguishes numericPairs b11555) = true := by
  rw [show mixedCheck b11555 = true from (numericMixedCheck_eq b11555).symm.trans (by decide +kernel : numericMixedCheck b11555 = true), Bool.true_or]

private theorem pass11555 : (mixedCheck b11555 || distinguishes numericPairs b11555 || distinguishes area38Feature b11555) = true := by
  rw [baseline11555, Bool.true_or]

def b11556 : Bucket := ([7177, 416, 1722], [[8, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11556 : b11556.2.all (fun w => decide (numericShortKey w = b11556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11556 : (mixedCheck b11556 || distinguishes numericPairs b11556) = true := by
  rw [show mixedCheck b11556 = true from (numericMixedCheck_eq b11556).symm.trans (by decide +kernel : numericMixedCheck b11556 = true), Bool.true_or]

private theorem pass11556 : (mixedCheck b11556 || distinguishes numericPairs b11556 || distinguishes area38Feature b11556) = true := by
  rw [baseline11556, Bool.true_or]

def b11557 : Bucket := ([7178, 424, 1768], [[9, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11557 : b11557.2.all (fun w => decide (numericShortKey w = b11557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11557 : (mixedCheck b11557 || distinguishes numericPairs b11557) = true := by
  rw [show mixedCheck b11557 = true from (numericMixedCheck_eq b11557).symm.trans (by decide +kernel : numericMixedCheck b11557 = true), Bool.true_or]

private theorem pass11557 : (mixedCheck b11557 || distinguishes numericPairs b11557 || distinguishes area38Feature b11557) = true := by
  rw [baseline11557, Bool.true_or]

def b11558 : Bucket := ([7179, 396, 1560], [[8, 7, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs11558 : b11558.2.all (fun w => decide (numericShortKey w = b11558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11558 : (mixedCheck b11558 || distinguishes numericPairs b11558) = true := by
  rw [show mixedCheck b11558 = true from (numericMixedCheck_eq b11558).symm.trans (by decide +kernel : numericMixedCheck b11558 = true), Bool.true_or]

private theorem pass11558 : (mixedCheck b11558 || distinguishes numericPairs b11558 || distinguishes area38Feature b11558) = true := by
  rw [baseline11558, Bool.true_or]

def b11559 : Bucket := ([7179, 411, 1705], [[10, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11559 : b11559.2.all (fun w => decide (numericShortKey w = b11559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11559 : (mixedCheck b11559 || distinguishes numericPairs b11559) = true := by
  rw [show mixedCheck b11559 = true from (numericMixedCheck_eq b11559).symm.trans (by decide +kernel : numericMixedCheck b11559 = true), Bool.true_or]

private theorem pass11559 : (mixedCheck b11559 || distinguishes numericPairs b11559 || distinguishes area38Feature b11559) = true := by
  rw [baseline11559, Bool.true_or]

def b11560 : Bucket := ([7180, 410, 1665], [[10, 7, 5, 4, 2, 2, 2, 2, 2, 2], [10, 10, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs11560 : b11560.2.all (fun w => decide (numericShortKey w = b11560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11560 : (mixedCheck b11560 || distinguishes numericPairs b11560) = true := by
  rw [show mixedCheck b11560 = true from (numericMixedCheck_eq b11560).symm.trans (by decide +kernel : numericMixedCheck b11560 = true), Bool.true_or]

private theorem pass11560 : (mixedCheck b11560 || distinguishes numericPairs b11560 || distinguishes area38Feature b11560) = true := by
  rw [baseline11560, Bool.true_or]

def b11561 : Bucket := ([7181, 415, 1714], [[9, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11561 : b11561.2.all (fun w => decide (numericShortKey w = b11561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11561 : (mixedCheck b11561 || distinguishes numericPairs b11561) = true := by
  rw [show mixedCheck b11561 = true from (numericMixedCheck_eq b11561).symm.trans (by decide +kernel : numericMixedCheck b11561 = true), Bool.true_or]

private theorem pass11561 : (mixedCheck b11561 || distinguishes numericPairs b11561 || distinguishes area38Feature b11561) = true := by
  rw [baseline11561, Bool.true_or]

def b11562 : Bucket := ([7181, 429, 1846], [[11, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11562 : b11562.2.all (fun w => decide (numericShortKey w = b11562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11562 : (mixedCheck b11562 || distinguishes numericPairs b11562) = true := by
  rw [show mixedCheck b11562 = true from (numericMixedCheck_eq b11562).symm.trans (by decide +kernel : numericMixedCheck b11562 = true), Bool.true_or]

private theorem pass11562 : (mixedCheck b11562 || distinguishes numericPairs b11562 || distinguishes area38Feature b11562) = true := by
  rw [baseline11562, Bool.true_or]

def b11563 : Bucket := ([7182, 410, 1702], [[10, 8, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11563 : b11563.2.all (fun w => decide (numericShortKey w = b11563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11563 : (mixedCheck b11563 || distinguishes numericPairs b11563) = true := by
  rw [show mixedCheck b11563 = true from (numericMixedCheck_eq b11563).symm.trans (by decide +kernel : numericMixedCheck b11563 = true), Bool.true_or]

private theorem pass11563 : (mixedCheck b11563 || distinguishes numericPairs b11563 || distinguishes area38Feature b11563) = true := by
  rw [baseline11563, Bool.true_or]

def b11564 : Bucket := ([7183, 403, 1650], [[8, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11564 : b11564.2.all (fun w => decide (numericShortKey w = b11564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11564 : (mixedCheck b11564 || distinguishes numericPairs b11564) = true := by
  rw [show mixedCheck b11564 = true from (numericMixedCheck_eq b11564).symm.trans (by decide +kernel : numericMixedCheck b11564 = true), Bool.true_or]

private theorem pass11564 : (mixedCheck b11564 || distinguishes numericPairs b11564 || distinguishes area38Feature b11564) = true := by
  rw [baseline11564, Bool.true_or]

def b11565 : Bucket := ([7184, 433, 1880], [[12, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11565 : b11565.2.all (fun w => decide (numericShortKey w = b11565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11565 : (mixedCheck b11565 || distinguishes numericPairs b11565) = true := by
  rw [show mixedCheck b11565 = true from (numericMixedCheck_eq b11565).symm.trans (by decide +kernel : numericMixedCheck b11565 = true), Bool.true_or]

private theorem pass11565 : (mixedCheck b11565 || distinguishes numericPairs b11565 || distinguishes area38Feature b11565) = true := by
  rw [baseline11565, Bool.true_or]

def b11566 : Bucket := ([7185, 423, 1792], [[10, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11566 : b11566.2.all (fun w => decide (numericShortKey w = b11566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11566 : (mixedCheck b11566 || distinguishes numericPairs b11566) = true := by
  rw [show mixedCheck b11566 = true from (numericMixedCheck_eq b11566).symm.trans (by decide +kernel : numericMixedCheck b11566 = true), Bool.true_or]

private theorem pass11566 : (mixedCheck b11566 || distinguishes numericPairs b11566 || distinguishes area38Feature b11566) = true := by
  rw [baseline11566, Bool.true_or]

def b11567 : Bucket := ([7185, 426, 1815], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11567 : b11567.2.all (fun w => decide (numericShortKey w = b11567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11567 : (mixedCheck b11567 || distinguishes numericPairs b11567) = true := by
  rw [show mixedCheck b11567 = true from (numericMixedCheck_eq b11567).symm.trans (by decide +kernel : numericMixedCheck b11567 = true), Bool.true_or]

private theorem pass11567 : (mixedCheck b11567 || distinguishes numericPairs b11567 || distinguishes area38Feature b11567) = true := by
  rw [baseline11567, Bool.true_or]

def b11568 : Bucket := ([7185, 428, 1821], [[12, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11568 : b11568.2.all (fun w => decide (numericShortKey w = b11568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11568 : (mixedCheck b11568 || distinguishes numericPairs b11568) = true := by
  rw [show mixedCheck b11568 = true from (numericMixedCheck_eq b11568).symm.trans (by decide +kernel : numericMixedCheck b11568 = true), Bool.true_or]

private theorem pass11568 : (mixedCheck b11568 || distinguishes numericPairs b11568 || distinguishes area38Feature b11568) = true := by
  rw [baseline11568, Bool.true_or]

def b11569 : Bucket := ([7186, 410, 1674], [[9, 8, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11569 : b11569.2.all (fun w => decide (numericShortKey w = b11569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11569 : (mixedCheck b11569 || distinguishes numericPairs b11569) = true := by
  rw [show mixedCheck b11569 = true from (numericMixedCheck_eq b11569).symm.trans (by decide +kernel : numericMixedCheck b11569 = true), Bool.true_or]

private theorem pass11569 : (mixedCheck b11569 || distinguishes numericPairs b11569 || distinguishes area38Feature b11569) = true := by
  rw [baseline11569, Bool.true_or]

def b11570 : Bucket := ([7187, 413, 1708], [[8, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11570 : b11570.2.all (fun w => decide (numericShortKey w = b11570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11570 : (mixedCheck b11570 || distinguishes numericPairs b11570) = true := by
  rw [show mixedCheck b11570 = true from (numericMixedCheck_eq b11570).symm.trans (by decide +kernel : numericMixedCheck b11570 = true), Bool.true_or]

private theorem pass11570 : (mixedCheck b11570 || distinguishes numericPairs b11570 || distinguishes area38Feature b11570) = true := by
  rw [baseline11570, Bool.true_or]

def b11571 : Bucket := ([7188, 428, 1838], [[11, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11571 : b11571.2.all (fun w => decide (numericShortKey w = b11571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11571 : (mixedCheck b11571 || distinguishes numericPairs b11571) = true := by
  rw [show mixedCheck b11571 = true from (numericMixedCheck_eq b11571).symm.trans (by decide +kernel : numericMixedCheck b11571 = true), Bool.true_or]

private theorem pass11571 : (mixedCheck b11571 || distinguishes numericPairs b11571 || distinguishes area38Feature b11571) = true := by
  rw [baseline11571, Bool.true_or]

def b11572 : Bucket := ([7189, 400, 1628], [[10, 6, 4, 4, 4, 4, 2, 2, 1, 1], [10, 8, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs11572 : b11572.2.all (fun w => decide (numericShortKey w = b11572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11572 : (mixedCheck b11572 || distinguishes numericPairs b11572) = true := by
  rw [show mixedCheck b11572 = true from (numericMixedCheck_eq b11572).symm.trans (by decide +kernel : numericMixedCheck b11572 = true), Bool.true_or]

private theorem pass11572 : (mixedCheck b11572 || distinguishes numericPairs b11572 || distinguishes area38Feature b11572) = true := by
  rw [baseline11572, Bool.true_or]

def b11573 : Bucket := ([7190, 402, 1612], [[8, 8, 7, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11573 : b11573.2.all (fun w => decide (numericShortKey w = b11573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11573 : (mixedCheck b11573 || distinguishes numericPairs b11573) = true := by
  rw [show mixedCheck b11573 = true from (numericMixedCheck_eq b11573).symm.trans (by decide +kernel : numericMixedCheck b11573 = true), Bool.true_or]

private theorem pass11573 : (mixedCheck b11573 || distinguishes numericPairs b11573 || distinguishes area38Feature b11573) = true := by
  rw [baseline11573, Bool.true_or]

def b11574 : Bucket := ([7191, 410, 1704], [[10, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11574 : b11574.2.all (fun w => decide (numericShortKey w = b11574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11574 : (mixedCheck b11574 || distinguishes numericPairs b11574) = true := by
  rw [show mixedCheck b11574 = true from (numericMixedCheck_eq b11574).symm.trans (by decide +kernel : numericMixedCheck b11574 = true), Bool.true_or]

private theorem pass11574 : (mixedCheck b11574 || distinguishes numericPairs b11574 || distinguishes area38Feature b11574) = true := by
  rw [baseline11574, Bool.true_or]

def b11575 : Bucket := ([7191, 429, 1835], [[11, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11575 : b11575.2.all (fun w => decide (numericShortKey w = b11575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11575 : (mixedCheck b11575 || distinguishes numericPairs b11575) = true := by
  rw [show mixedCheck b11575 = true from (numericMixedCheck_eq b11575).symm.trans (by decide +kernel : numericMixedCheck b11575 = true), Bool.true_or]

private theorem pass11575 : (mixedCheck b11575 || distinguishes numericPairs b11575 || distinguishes area38Feature b11575) = true := by
  rw [baseline11575, Bool.true_or]

def b11576 : Bucket := ([7192, 415, 1696], [[10, 10, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11576 : b11576.2.all (fun w => decide (numericShortKey w = b11576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11576 : (mixedCheck b11576 || distinguishes numericPairs b11576) = true := by
  rw [show mixedCheck b11576 = true from (numericMixedCheck_eq b11576).symm.trans (by decide +kernel : numericMixedCheck b11576 = true), Bool.true_or]

private theorem pass11576 : (mixedCheck b11576 || distinguishes numericPairs b11576 || distinguishes area38Feature b11576) = true := by
  rw [baseline11576, Bool.true_or]

def b11577 : Bucket := ([7194, 416, 1741], [[10, 8, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11577 : b11577.2.all (fun w => decide (numericShortKey w = b11577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11577 : (mixedCheck b11577 || distinguishes numericPairs b11577) = true := by
  rw [show mixedCheck b11577 = true from (numericMixedCheck_eq b11577).symm.trans (by decide +kernel : numericMixedCheck b11577 = true), Bool.true_or]

private theorem pass11577 : (mixedCheck b11577 || distinguishes numericPairs b11577 || distinguishes area38Feature b11577) = true := by
  rw [baseline11577, Bool.true_or]

def b11578 : Bucket := ([7196, 399, 1619], [[8, 5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11578 : b11578.2.all (fun w => decide (numericShortKey w = b11578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11578 : (mixedCheck b11578 || distinguishes numericPairs b11578) = true := by
  rw [show mixedCheck b11578 = true from (numericMixedCheck_eq b11578).symm.trans (by decide +kernel : numericMixedCheck b11578 = true), Bool.true_or]

private theorem pass11578 : (mixedCheck b11578 || distinguishes numericPairs b11578 || distinguishes area38Feature b11578) = true := by
  rw [baseline11578, Bool.true_or]

def b11579 : Bucket := ([7197, 402, 1616], [[9, 7, 7, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11579 : b11579.2.all (fun w => decide (numericShortKey w = b11579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11579 : (mixedCheck b11579 || distinguishes numericPairs b11579) = true := by
  rw [show mixedCheck b11579 = true from (numericMixedCheck_eq b11579).symm.trans (by decide +kernel : numericMixedCheck b11579 = true), Bool.true_or]

private theorem pass11579 : (mixedCheck b11579 || distinguishes numericPairs b11579 || distinguishes area38Feature b11579) = true := by
  rw [baseline11579, Bool.true_or]

def b11580 : Bucket := ([7197, 405, 1647], [[8, 6, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11580 : b11580.2.all (fun w => decide (numericShortKey w = b11580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11580 : (mixedCheck b11580 || distinguishes numericPairs b11580) = true := by
  rw [show mixedCheck b11580 = true from (numericMixedCheck_eq b11580).symm.trans (by decide +kernel : numericMixedCheck b11580 = true), Bool.true_or]

private theorem pass11580 : (mixedCheck b11580 || distinguishes numericPairs b11580 || distinguishes area38Feature b11580) = true := by
  rw [baseline11580, Bool.true_or]

def b11581 : Bucket := ([7197, 415, 1734], [[9, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11581 : b11581.2.all (fun w => decide (numericShortKey w = b11581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11581 : (mixedCheck b11581 || distinguishes numericPairs b11581) = true := by
  rw [show mixedCheck b11581 = true from (numericMixedCheck_eq b11581).symm.trans (by decide +kernel : numericMixedCheck b11581 = true), Bool.true_or]

private theorem pass11581 : (mixedCheck b11581 || distinguishes numericPairs b11581 || distinguishes area38Feature b11581) = true := by
  rw [baseline11581, Bool.true_or]

def b11582 : Bucket := ([7199, 431, 1860], [[12, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11582 : b11582.2.all (fun w => decide (numericShortKey w = b11582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11582 : (mixedCheck b11582 || distinguishes numericPairs b11582) = true := by
  rw [show mixedCheck b11582 = true from (numericMixedCheck_eq b11582).symm.trans (by decide +kernel : numericMixedCheck b11582 = true), Bool.true_or]

private theorem pass11582 : (mixedCheck b11582 || distinguishes numericPairs b11582 || distinguishes area38Feature b11582) = true := by
  rw [baseline11582, Bool.true_or]

def b11583 : Bucket := ([7200, 413, 1708], [[8, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11583 : b11583.2.all (fun w => decide (numericShortKey w = b11583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11583 : (mixedCheck b11583 || distinguishes numericPairs b11583) = true := by
  rw [show mixedCheck b11583 = true from (numericMixedCheck_eq b11583).symm.trans (by decide +kernel : numericMixedCheck b11583 = true), Bool.true_or]

private theorem pass11583 : (mixedCheck b11583 || distinguishes numericPairs b11583 || distinguishes area38Feature b11583) = true := by
  rw [baseline11583, Bool.true_or]

def b11584 : Bucket := ([7201, 413, 1735], [[10, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11584 : b11584.2.all (fun w => decide (numericShortKey w = b11584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11584 : (mixedCheck b11584 || distinguishes numericPairs b11584) = true := by
  rw [show mixedCheck b11584 = true from (numericMixedCheck_eq b11584).symm.trans (by decide +kernel : numericMixedCheck b11584 = true), Bool.true_or]

private theorem pass11584 : (mixedCheck b11584 || distinguishes numericPairs b11584 || distinguishes area38Feature b11584) = true := by
  rw [baseline11584, Bool.true_or]

def b11585 : Bucket := ([7203, 390, 1535], [[8, 6, 5, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs11585 : b11585.2.all (fun w => decide (numericShortKey w = b11585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11585 : (mixedCheck b11585 || distinguishes numericPairs b11585) = true := by
  rw [show mixedCheck b11585 = true from (numericMixedCheck_eq b11585).symm.trans (by decide +kernel : numericMixedCheck b11585 = true), Bool.true_or]

private theorem pass11585 : (mixedCheck b11585 || distinguishes numericPairs b11585 || distinguishes area38Feature b11585) = true := by
  rw [baseline11585, Bool.true_or]

def b11586 : Bucket := ([7205, 404, 1656], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11586 : b11586.2.all (fun w => decide (numericShortKey w = b11586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11586 : (mixedCheck b11586 || distinguishes numericPairs b11586) = true := by
  rw [show mixedCheck b11586 = true from (numericMixedCheck_eq b11586).symm.trans (by decide +kernel : numericMixedCheck b11586 = true), Bool.true_or]

private theorem pass11586 : (mixedCheck b11586 || distinguishes numericPairs b11586 || distinguishes area38Feature b11586) = true := by
  rw [baseline11586, Bool.true_or]

def b11587 : Bucket := ([7205, 406, 1645], [[7, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11587 : b11587.2.all (fun w => decide (numericShortKey w = b11587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11587 : (mixedCheck b11587 || distinguishes numericPairs b11587) = true := by
  rw [show mixedCheck b11587 = true from (numericMixedCheck_eq b11587).symm.trans (by decide +kernel : numericMixedCheck b11587 = true), Bool.true_or]

private theorem pass11587 : (mixedCheck b11587 || distinguishes numericPairs b11587 || distinguishes area38Feature b11587) = true := by
  rw [baseline11587, Bool.true_or]

def b11588 : Bucket := ([7205, 411, 1676], [[8, 8, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11588 : b11588.2.all (fun w => decide (numericShortKey w = b11588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11588 : (mixedCheck b11588 || distinguishes numericPairs b11588) = true := by
  rw [show mixedCheck b11588 = true from (numericMixedCheck_eq b11588).symm.trans (by decide +kernel : numericMixedCheck b11588 = true), Bool.true_or]

private theorem pass11588 : (mixedCheck b11588 || distinguishes numericPairs b11588 || distinguishes area38Feature b11588) = true := by
  rw [baseline11588, Bool.true_or]

def b11589 : Bucket := ([7206, 405, 1663], [[10, 7, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11589 : b11589.2.all (fun w => decide (numericShortKey w = b11589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11589 : (mixedCheck b11589 || distinguishes numericPairs b11589) = true := by
  rw [show mixedCheck b11589 = true from (numericMixedCheck_eq b11589).symm.trans (by decide +kernel : numericMixedCheck b11589 = true), Bool.true_or]

private theorem pass11589 : (mixedCheck b11589 || distinguishes numericPairs b11589 || distinguishes area38Feature b11589) = true := by
  rw [baseline11589, Bool.true_or]

def b11590 : Bucket := ([7207, 395, 1572], [[7, 6, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11590 : b11590.2.all (fun w => decide (numericShortKey w = b11590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11590 : (mixedCheck b11590 || distinguishes numericPairs b11590) = true := by
  rw [show mixedCheck b11590 = true from (numericMixedCheck_eq b11590).symm.trans (by decide +kernel : numericMixedCheck b11590 = true), Bool.true_or]

private theorem pass11590 : (mixedCheck b11590 || distinguishes numericPairs b11590 || distinguishes area38Feature b11590) = true := by
  rw [baseline11590, Bool.true_or]

def b11591 : Bucket := ([7207, 417, 1757], [[11, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11591 : b11591.2.all (fun w => decide (numericShortKey w = b11591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11591 : (mixedCheck b11591 || distinguishes numericPairs b11591) = true := by
  rw [show mixedCheck b11591 = true from (numericMixedCheck_eq b11591).symm.trans (by decide +kernel : numericMixedCheck b11591 = true), Bool.true_or]

private theorem pass11591 : (mixedCheck b11591 || distinguishes numericPairs b11591 || distinguishes area38Feature b11591) = true := by
  rw [baseline11591, Bool.true_or]

def b11592 : Bucket := ([7208, 409, 1685], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11592 : b11592.2.all (fun w => decide (numericShortKey w = b11592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11592 : (mixedCheck b11592 || distinguishes numericPairs b11592) = true := by
  rw [show mixedCheck b11592 = true from (numericMixedCheck_eq b11592).symm.trans (by decide +kernel : numericMixedCheck b11592 = true), Bool.true_or]

private theorem pass11592 : (mixedCheck b11592 || distinguishes numericPairs b11592 || distinguishes area38Feature b11592) = true := by
  rw [baseline11592, Bool.true_or]

def b11593 : Bucket := ([7208, 416, 1727], [[9, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11593 : b11593.2.all (fun w => decide (numericShortKey w = b11593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11593 : (mixedCheck b11593 || distinguishes numericPairs b11593) = true := by
  rw [show mixedCheck b11593 = true from (numericMixedCheck_eq b11593).symm.trans (by decide +kernel : numericMixedCheck b11593 = true), Bool.true_or]

private theorem pass11593 : (mixedCheck b11593 || distinguishes numericPairs b11593 || distinguishes area38Feature b11593) = true := by
  rw [baseline11593, Bool.true_or]

def b11594 : Bucket := ([7209, 416, 1725], [[8, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11594 : b11594.2.all (fun w => decide (numericShortKey w = b11594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11594 : (mixedCheck b11594 || distinguishes numericPairs b11594) = true := by
  rw [show mixedCheck b11594 = true from (numericMixedCheck_eq b11594).symm.trans (by decide +kernel : numericMixedCheck b11594 = true), Bool.true_or]

private theorem pass11594 : (mixedCheck b11594 || distinguishes numericPairs b11594 || distinguishes area38Feature b11594) = true := by
  rw [baseline11594, Bool.true_or]

def b11595 : Bucket := ([7213, 389, 1532], [[8, 6, 5, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs11595 : b11595.2.all (fun w => decide (numericShortKey w = b11595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11595 : (mixedCheck b11595 || distinguishes numericPairs b11595) = true := by
  rw [show mixedCheck b11595 = true from (numericMixedCheck_eq b11595).symm.trans (by decide +kernel : numericMixedCheck b11595 = true), Bool.true_or]

private theorem pass11595 : (mixedCheck b11595 || distinguishes numericPairs b11595 || distinguishes area38Feature b11595) = true := by
  rw [baseline11595, Bool.true_or]

def b11596 : Bucket := ([7214, 429, 1852], [[11, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11596 : b11596.2.all (fun w => decide (numericShortKey w = b11596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11596 : (mixedCheck b11596 || distinguishes numericPairs b11596) = true := by
  rw [show mixedCheck b11596 = true from (numericMixedCheck_eq b11596).symm.trans (by decide +kernel : numericMixedCheck b11596 = true), Bool.true_or]

private theorem pass11596 : (mixedCheck b11596 || distinguishes numericPairs b11596 || distinguishes area38Feature b11596) = true := by
  rw [baseline11596, Bool.true_or]

def b11597 : Bucket := ([7215, 399, 1600], [[8, 6, 6, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs11597 : b11597.2.all (fun w => decide (numericShortKey w = b11597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11597 : (mixedCheck b11597 || distinguishes numericPairs b11597) = true := by
  rw [show mixedCheck b11597 = true from (numericMixedCheck_eq b11597).symm.trans (by decide +kernel : numericMixedCheck b11597 = true), Bool.true_or]

private theorem pass11597 : (mixedCheck b11597 || distinguishes numericPairs b11597 || distinguishes area38Feature b11597) = true := by
  rw [baseline11597, Bool.true_or]

def b11598 : Bucket := ([7217, 420, 1736], [[9, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11598 : b11598.2.all (fun w => decide (numericShortKey w = b11598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11598 : (mixedCheck b11598 || distinguishes numericPairs b11598) = true := by
  rw [show mixedCheck b11598 = true from (numericMixedCheck_eq b11598).symm.trans (by decide +kernel : numericMixedCheck b11598 = true), Bool.true_or]

private theorem pass11598 : (mixedCheck b11598 || distinguishes numericPairs b11598 || distinguishes area38Feature b11598) = true := by
  rw [baseline11598, Bool.true_or]

def b11599 : Bucket := ([7218, 416, 1738], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11599 : b11599.2.all (fun w => decide (numericShortKey w = b11599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11599 : (mixedCheck b11599 || distinguishes numericPairs b11599) = true := by
  rw [show mixedCheck b11599 = true from (numericMixedCheck_eq b11599).symm.trans (by decide +kernel : numericMixedCheck b11599 = true), Bool.true_or]

private theorem pass11599 : (mixedCheck b11599 || distinguishes numericPairs b11599 || distinguishes area38Feature b11599) = true := by
  rw [baseline11599, Bool.true_or]

def b11600 : Bucket := ([7219, 400, 1633], [[9, 6, 6, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs11600 : b11600.2.all (fun w => decide (numericShortKey w = b11600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11600 : (mixedCheck b11600 || distinguishes numericPairs b11600) = true := by
  rw [show mixedCheck b11600 = true from (numericMixedCheck_eq b11600).symm.trans (by decide +kernel : numericMixedCheck b11600 = true), Bool.true_or]

private theorem pass11600 : (mixedCheck b11600 || distinguishes numericPairs b11600 || distinguishes area38Feature b11600) = true := by
  rw [baseline11600, Bool.true_or]

def b11601 : Bucket := ([7219, 402, 1619], [[8, 8, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11601 : b11601.2.all (fun w => decide (numericShortKey w = b11601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11601 : (mixedCheck b11601 || distinguishes numericPairs b11601) = true := by
  rw [show mixedCheck b11601 = true from (numericMixedCheck_eq b11601).symm.trans (by decide +kernel : numericMixedCheck b11601 = true), Bool.true_or]

private theorem pass11601 : (mixedCheck b11601 || distinguishes numericPairs b11601 || distinguishes area38Feature b11601) = true := by
  rw [baseline11601, Bool.true_or]

def b11602 : Bucket := ([7220, 387, 1522], [[8, 6, 5, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs11602 : b11602.2.all (fun w => decide (numericShortKey w = b11602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11602 : (mixedCheck b11602 || distinguishes numericPairs b11602) = true := by
  rw [show mixedCheck b11602 = true from (numericMixedCheck_eq b11602).symm.trans (by decide +kernel : numericMixedCheck b11602 = true), Bool.true_or]

private theorem pass11602 : (mixedCheck b11602 || distinguishes numericPairs b11602 || distinguishes area38Feature b11602) = true := by
  rw [baseline11602, Bool.true_or]

def b11603 : Bucket := ([7220, 400, 1627], [[9, 7, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs11603 : b11603.2.all (fun w => decide (numericShortKey w = b11603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11603 : (mixedCheck b11603 || distinguishes numericPairs b11603) = true := by
  rw [show mixedCheck b11603 = true from (numericMixedCheck_eq b11603).symm.trans (by decide +kernel : numericMixedCheck b11603 = true), Bool.true_or]

private theorem pass11603 : (mixedCheck b11603 || distinguishes numericPairs b11603 || distinguishes area38Feature b11603) = true := by
  rw [baseline11603, Bool.true_or]

def b11604 : Bucket := ([7220, 408, 1662], [[9, 8, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11604 : b11604.2.all (fun w => decide (numericShortKey w = b11604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11604 : (mixedCheck b11604 || distinguishes numericPairs b11604) = true := by
  rw [show mixedCheck b11604 = true from (numericMixedCheck_eq b11604).symm.trans (by decide +kernel : numericMixedCheck b11604 = true), Bool.true_or]

private theorem pass11604 : (mixedCheck b11604 || distinguishes numericPairs b11604 || distinguishes area38Feature b11604) = true := by
  rw [baseline11604, Bool.true_or]

def b11605 : Bucket := ([7220, 413, 1728], [[10, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11605 : b11605.2.all (fun w => decide (numericShortKey w = b11605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11605 : (mixedCheck b11605 || distinguishes numericPairs b11605) = true := by
  rw [show mixedCheck b11605 = true from (numericMixedCheck_eq b11605).symm.trans (by decide +kernel : numericMixedCheck b11605 = true), Bool.true_or]

private theorem pass11605 : (mixedCheck b11605 || distinguishes numericPairs b11605 || distinguishes area38Feature b11605) = true := by
  rw [baseline11605, Bool.true_or]

def b11606 : Bucket := ([7221, 404, 1659], [[10, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11606 : b11606.2.all (fun w => decide (numericShortKey w = b11606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11606 : (mixedCheck b11606 || distinguishes numericPairs b11606) = true := by
  rw [show mixedCheck b11606 = true from (numericMixedCheck_eq b11606).symm.trans (by decide +kernel : numericMixedCheck b11606 = true), Bool.true_or]

private theorem pass11606 : (mixedCheck b11606 || distinguishes numericPairs b11606 || distinguishes area38Feature b11606) = true := by
  rw [baseline11606, Bool.true_or]

def b11607 : Bucket := ([7224, 409, 1684], [[8, 7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11607 : b11607.2.all (fun w => decide (numericShortKey w = b11607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11607 : (mixedCheck b11607 || distinguishes numericPairs b11607) = true := by
  rw [show mixedCheck b11607 = true from (numericMixedCheck_eq b11607).symm.trans (by decide +kernel : numericMixedCheck b11607 = true), Bool.true_or]

private theorem pass11607 : (mixedCheck b11607 || distinguishes numericPairs b11607 || distinguishes area38Feature b11607) = true := by
  rw [baseline11607, Bool.true_or]

def b11608 : Bucket := ([7224, 411, 1703], [[9, 6, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11608 : b11608.2.all (fun w => decide (numericShortKey w = b11608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11608 : (mixedCheck b11608 || distinguishes numericPairs b11608) = true := by
  rw [show mixedCheck b11608 = true from (numericMixedCheck_eq b11608).symm.trans (by decide +kernel : numericMixedCheck b11608 = true), Bool.true_or]

private theorem pass11608 : (mixedCheck b11608 || distinguishes numericPairs b11608 || distinguishes area38Feature b11608) = true := by
  rw [baseline11608, Bool.true_or]

def b11609 : Bucket := ([7226, 410, 1683], [[10, 9, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11609 : b11609.2.all (fun w => decide (numericShortKey w = b11609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11609 : (mixedCheck b11609 || distinguishes numericPairs b11609) = true := by
  rw [show mixedCheck b11609 = true from (numericMixedCheck_eq b11609).symm.trans (by decide +kernel : numericMixedCheck b11609 = true), Bool.true_or]

private theorem pass11609 : (mixedCheck b11609 || distinguishes numericPairs b11609 || distinguishes area38Feature b11609) = true := by
  rw [baseline11609, Bool.true_or]

def b11610 : Bucket := ([7226, 420, 1736], [[9, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11610 : b11610.2.all (fun w => decide (numericShortKey w = b11610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11610 : (mixedCheck b11610 || distinguishes numericPairs b11610) = true := by
  rw [show mixedCheck b11610 = true from (numericMixedCheck_eq b11610).symm.trans (by decide +kernel : numericMixedCheck b11610 = true), Bool.true_or]

private theorem pass11610 : (mixedCheck b11610 || distinguishes numericPairs b11610 || distinguishes area38Feature b11610) = true := by
  rw [baseline11610, Bool.true_or]

def b11611 : Bucket := ([7226, 422, 1772], [[10, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11611 : b11611.2.all (fun w => decide (numericShortKey w = b11611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11611 : (mixedCheck b11611 || distinguishes numericPairs b11611) = true := by
  rw [show mixedCheck b11611 = true from (numericMixedCheck_eq b11611).symm.trans (by decide +kernel : numericMixedCheck b11611 = true), Bool.true_or]

private theorem pass11611 : (mixedCheck b11611 || distinguishes numericPairs b11611 || distinguishes area38Feature b11611) = true := by
  rw [baseline11611, Bool.true_or]

def b11612 : Bucket := ([7227, 387, 1526], [[9, 7, 5, 5, 4, 4, 2, 1, 1], [9, 7, 6, 6, 4, 2, 2, 1, 1]])

private theorem hs11612 : b11612.2.all (fun w => decide (numericShortKey w = b11612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11612 : (mixedCheck b11612 || distinguishes numericPairs b11612) = true := by
  rw [show mixedCheck b11612 = true from (numericMixedCheck_eq b11612).symm.trans (by decide +kernel : numericMixedCheck b11612 = true), Bool.true_or]

private theorem pass11612 : (mixedCheck b11612 || distinguishes numericPairs b11612 || distinguishes area38Feature b11612) = true := by
  rw [baseline11612, Bool.true_or]

def b11613 : Bucket := ([7227, 407, 1645], [[9, 9, 6, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11613 : b11613.2.all (fun w => decide (numericShortKey w = b11613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11613 : (mixedCheck b11613 || distinguishes numericPairs b11613) = true := by
  rw [show mixedCheck b11613 = true from (numericMixedCheck_eq b11613).symm.trans (by decide +kernel : numericMixedCheck b11613 = true), Bool.true_or]

private theorem pass11613 : (mixedCheck b11613 || distinguishes numericPairs b11613 || distinguishes area38Feature b11613) = true := by
  rw [baseline11613, Bool.true_or]

def b11614 : Bucket := ([7227, 418, 1767], [[10, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11614 : b11614.2.all (fun w => decide (numericShortKey w = b11614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11614 : (mixedCheck b11614 || distinguishes numericPairs b11614) = true := by
  rw [show mixedCheck b11614 = true from (numericMixedCheck_eq b11614).symm.trans (by decide +kernel : numericMixedCheck b11614 = true), Bool.true_or]

private theorem pass11614 : (mixedCheck b11614 || distinguishes numericPairs b11614 || distinguishes area38Feature b11614) = true := by
  rw [baseline11614, Bool.true_or]

def b11615 : Bucket := ([7227, 429, 1846], [[11, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11615 : b11615.2.all (fun w => decide (numericShortKey w = b11615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11615 : (mixedCheck b11615 || distinguishes numericPairs b11615) = true := by
  rw [show mixedCheck b11615 = true from (numericMixedCheck_eq b11615).symm.trans (by decide +kernel : numericMixedCheck b11615 = true), Bool.true_or]

private theorem pass11615 : (mixedCheck b11615 || distinguishes numericPairs b11615 || distinguishes area38Feature b11615) = true := by
  rw [baseline11615, Bool.true_or]

def b11616 : Bucket := ([7228, 406, 1654], [[10, 6, 4, 4, 3, 3, 2, 2, 2, 2], [10, 10, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11616 : b11616.2.all (fun w => decide (numericShortKey w = b11616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11616 : (mixedCheck b11616 || distinguishes numericPairs b11616) = true := by
  rw [show mixedCheck b11616 = true from (numericMixedCheck_eq b11616).symm.trans (by decide +kernel : numericMixedCheck b11616 = true), Bool.true_or]

private theorem pass11616 : (mixedCheck b11616 || distinguishes numericPairs b11616 || distinguishes area38Feature b11616) = true := by
  rw [baseline11616, Bool.true_or]

def b11617 : Bucket := ([7228, 418, 1748], [[11, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11617 : b11617.2.all (fun w => decide (numericShortKey w = b11617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11617 : (mixedCheck b11617 || distinguishes numericPairs b11617) = true := by
  rw [show mixedCheck b11617 = true from (numericMixedCheck_eq b11617).symm.trans (by decide +kernel : numericMixedCheck b11617 = true), Bool.true_or]

private theorem pass11617 : (mixedCheck b11617 || distinguishes numericPairs b11617 || distinguishes area38Feature b11617) = true := by
  rw [baseline11617, Bool.true_or]

def b11618 : Bucket := ([7228, 423, 1774], [[9, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11618 : b11618.2.all (fun w => decide (numericShortKey w = b11618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11618 : (mixedCheck b11618 || distinguishes numericPairs b11618) = true := by
  rw [show mixedCheck b11618 = true from (numericMixedCheck_eq b11618).symm.trans (by decide +kernel : numericMixedCheck b11618 = true), Bool.true_or]

private theorem pass11618 : (mixedCheck b11618 || distinguishes numericPairs b11618 || distinguishes area38Feature b11618) = true := by
  rw [baseline11618, Bool.true_or]

def b11619 : Bucket := ([7228, 425, 1782], [[11, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11619 : b11619.2.all (fun w => decide (numericShortKey w = b11619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11619 : (mixedCheck b11619 || distinguishes numericPairs b11619) = true := by
  rw [show mixedCheck b11619 = true from (numericMixedCheck_eq b11619).symm.trans (by decide +kernel : numericMixedCheck b11619 = true), Bool.true_or]

private theorem pass11619 : (mixedCheck b11619 || distinguishes numericPairs b11619 || distinguishes area38Feature b11619) = true := by
  rw [baseline11619, Bool.true_or]

def b11620 : Bucket := ([7230, 390, 1541], [[8, 7, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs11620 : b11620.2.all (fun w => decide (numericShortKey w = b11620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11620 : (mixedCheck b11620 || distinguishes numericPairs b11620) = true := by
  rw [show mixedCheck b11620 = true from (numericMixedCheck_eq b11620).symm.trans (by decide +kernel : numericMixedCheck b11620 = true), Bool.true_or]

private theorem pass11620 : (mixedCheck b11620 || distinguishes numericPairs b11620 || distinguishes area38Feature b11620) = true := by
  rw [baseline11620, Bool.true_or]

def b11621 : Bucket := ([7230, 396, 1570], [[9, 7, 5, 4, 3, 3, 3, 2, 2], [9, 9, 7, 4, 3, 2, 2, 1, 1]])

private theorem hs11621 : b11621.2.all (fun w => decide (numericShortKey w = b11621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11621 : (mixedCheck b11621 || distinguishes numericPairs b11621) = true := by
  rw [show mixedCheck b11621 = true from (numericMixedCheck_eq b11621).symm.trans (by decide +kernel : numericMixedCheck b11621 = true), Bool.true_or]

private theorem pass11621 : (mixedCheck b11621 || distinguishes numericPairs b11621 || distinguishes area38Feature b11621) = true := by
  rw [baseline11621, Bool.true_or]

def b11622 : Bucket := ([7230, 398, 1585], [[8, 8, 6, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs11622 : b11622.2.all (fun w => decide (numericShortKey w = b11622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11622 : (mixedCheck b11622 || distinguishes numericPairs b11622) = true := by
  rw [show mixedCheck b11622 = true from (numericMixedCheck_eq b11622).symm.trans (by decide +kernel : numericMixedCheck b11622 = true), Bool.true_or]

private theorem pass11622 : (mixedCheck b11622 || distinguishes numericPairs b11622 || distinguishes area38Feature b11622) = true := by
  rw [baseline11622, Bool.true_or]

def b11623 : Bucket := ([7230, 398, 1588], [[8, 8, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs11623 : b11623.2.all (fun w => decide (numericShortKey w = b11623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11623 : (mixedCheck b11623 || distinguishes numericPairs b11623) = true := by
  rw [show mixedCheck b11623 = true from (numericMixedCheck_eq b11623).symm.trans (by decide +kernel : numericMixedCheck b11623 = true), Bool.true_or]

private theorem pass11623 : (mixedCheck b11623 || distinguishes numericPairs b11623 || distinguishes area38Feature b11623) = true := by
  rw [baseline11623, Bool.true_or]

def b11624 : Bucket := ([7230, 407, 1681], [[10, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs11624 : b11624.2.all (fun w => decide (numericShortKey w = b11624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11624 : (mixedCheck b11624 || distinguishes numericPairs b11624) = true := by
  rw [show mixedCheck b11624 = true from (numericMixedCheck_eq b11624).symm.trans (by decide +kernel : numericMixedCheck b11624 = true), Bool.true_or]

private theorem pass11624 : (mixedCheck b11624 || distinguishes numericPairs b11624 || distinguishes area38Feature b11624) = true := by
  rw [baseline11624, Bool.true_or]

def b11625 : Bucket := ([7231, 410, 1676], [[8, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11625 : b11625.2.all (fun w => decide (numericShortKey w = b11625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11625 : (mixedCheck b11625 || distinguishes numericPairs b11625) = true := by
  rw [show mixedCheck b11625 = true from (numericMixedCheck_eq b11625).symm.trans (by decide +kernel : numericMixedCheck b11625 = true), Bool.true_or]

private theorem pass11625 : (mixedCheck b11625 || distinguishes numericPairs b11625 || distinguishes area38Feature b11625) = true := by
  rw [baseline11625, Bool.true_or]

def b11626 : Bucket := ([7231, 418, 1757], [[11, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11626 : b11626.2.all (fun w => decide (numericShortKey w = b11626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11626 : (mixedCheck b11626 || distinguishes numericPairs b11626) = true := by
  rw [show mixedCheck b11626 = true from (numericMixedCheck_eq b11626).symm.trans (by decide +kernel : numericMixedCheck b11626 = true), Bool.true_or]

private theorem pass11626 : (mixedCheck b11626 || distinguishes numericPairs b11626 || distinguishes area38Feature b11626) = true := by
  rw [baseline11626, Bool.true_or]

def b11627 : Bucket := ([7232, 414, 1703], [[8, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11627 : b11627.2.all (fun w => decide (numericShortKey w = b11627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11627 : (mixedCheck b11627 || distinguishes numericPairs b11627) = true := by
  rw [show mixedCheck b11627 = true from (numericMixedCheck_eq b11627).symm.trans (by decide +kernel : numericMixedCheck b11627 = true), Bool.true_or]

private theorem pass11627 : (mixedCheck b11627 || distinguishes numericPairs b11627 || distinguishes area38Feature b11627) = true := by
  rw [baseline11627, Bool.true_or]

def b11628 : Bucket := ([7232, 418, 1745], [[10, 9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11628 : b11628.2.all (fun w => decide (numericShortKey w = b11628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11628 : (mixedCheck b11628 || distinguishes numericPairs b11628) = true := by
  rw [show mixedCheck b11628 = true from (numericMixedCheck_eq b11628).symm.trans (by decide +kernel : numericMixedCheck b11628 = true), Bool.true_or]

private theorem pass11628 : (mixedCheck b11628 || distinguishes numericPairs b11628 || distinguishes area38Feature b11628) = true := by
  rw [baseline11628, Bool.true_or]

def b11629 : Bucket := ([7232, 427, 1801], [[10, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11629 : b11629.2.all (fun w => decide (numericShortKey w = b11629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11629 : (mixedCheck b11629 || distinguishes numericPairs b11629) = true := by
  rw [show mixedCheck b11629 = true from (numericMixedCheck_eq b11629).symm.trans (by decide +kernel : numericMixedCheck b11629 = true), Bool.true_or]

private theorem pass11629 : (mixedCheck b11629 || distinguishes numericPairs b11629 || distinguishes area38Feature b11629) = true := by
  rw [baseline11629, Bool.true_or]

def b11630 : Bucket := ([7235, 406, 1673], [[10, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11630 : b11630.2.all (fun w => decide (numericShortKey w = b11630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11630 : (mixedCheck b11630 || distinguishes numericPairs b11630) = true := by
  rw [show mixedCheck b11630 = true from (numericMixedCheck_eq b11630).symm.trans (by decide +kernel : numericMixedCheck b11630 = true), Bool.true_or]

private theorem pass11630 : (mixedCheck b11630 || distinguishes numericPairs b11630 || distinguishes area38Feature b11630) = true := by
  rw [baseline11630, Bool.true_or]

def b11631 : Bucket := ([7235, 407, 1642], [[9, 9, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11631 : b11631.2.all (fun w => decide (numericShortKey w = b11631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11631 : (mixedCheck b11631 || distinguishes numericPairs b11631) = true := by
  rw [show mixedCheck b11631 = true from (numericMixedCheck_eq b11631).symm.trans (by decide +kernel : numericMixedCheck b11631 = true), Bool.true_or]

private theorem pass11631 : (mixedCheck b11631 || distinguishes numericPairs b11631 || distinguishes area38Feature b11631) = true := by
  rw [baseline11631, Bool.true_or]

def b11632 : Bucket := ([7235, 430, 1851], [[12, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11632 : b11632.2.all (fun w => decide (numericShortKey w = b11632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11632 : (mixedCheck b11632 || distinguishes numericPairs b11632) = true := by
  rw [show mixedCheck b11632 = true from (numericMixedCheck_eq b11632).symm.trans (by decide +kernel : numericMixedCheck b11632 = true), Bool.true_or]

private theorem pass11632 : (mixedCheck b11632 || distinguishes numericPairs b11632 || distinguishes area38Feature b11632) = true := by
  rw [baseline11632, Bool.true_or]

def b11633 : Bucket := ([7236, 399, 1630], [[9, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs11633 : b11633.2.all (fun w => decide (numericShortKey w = b11633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11633 : (mixedCheck b11633 || distinguishes numericPairs b11633) = true := by
  rw [show mixedCheck b11633 = true from (numericMixedCheck_eq b11633).symm.trans (by decide +kernel : numericMixedCheck b11633 = true), Bool.true_or]

private theorem pass11633 : (mixedCheck b11633 || distinguishes numericPairs b11633 || distinguishes area38Feature b11633) = true := by
  rw [baseline11633, Bool.true_or]

def b11634 : Bucket := ([7237, 392, 1560], [[8, 6, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11634 : b11634.2.all (fun w => decide (numericShortKey w = b11634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11634 : (mixedCheck b11634 || distinguishes numericPairs b11634) = true := by
  rw [show mixedCheck b11634 = true from (numericMixedCheck_eq b11634).symm.trans (by decide +kernel : numericMixedCheck b11634 = true), Bool.true_or]

private theorem pass11634 : (mixedCheck b11634 || distinguishes numericPairs b11634 || distinguishes area38Feature b11634) = true := by
  rw [baseline11634, Bool.true_or]

def b11635 : Bucket := ([7239, 408, 1653], [[8, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11635 : b11635.2.all (fun w => decide (numericShortKey w = b11635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11635 : (mixedCheck b11635 || distinguishes numericPairs b11635) = true := by
  rw [show mixedCheck b11635 = true from (numericMixedCheck_eq b11635).symm.trans (by decide +kernel : numericMixedCheck b11635 = true), Bool.true_or]

private theorem pass11635 : (mixedCheck b11635 || distinguishes numericPairs b11635 || distinguishes area38Feature b11635) = true := by
  rw [baseline11635, Bool.true_or]

def b11636 : Bucket := ([7241, 430, 1858], [[12, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11636 : b11636.2.all (fun w => decide (numericShortKey w = b11636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11636 : (mixedCheck b11636 || distinguishes numericPairs b11636) = true := by
  rw [show mixedCheck b11636 = true from (numericMixedCheck_eq b11636).symm.trans (by decide +kernel : numericMixedCheck b11636 = true), Bool.true_or]

private theorem pass11636 : (mixedCheck b11636 || distinguishes numericPairs b11636 || distinguishes area38Feature b11636) = true := by
  rw [baseline11636, Bool.true_or]

def b11637 : Bucket := ([7244, 411, 1700], [[9, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11637 : b11637.2.all (fun w => decide (numericShortKey w = b11637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11637 : (mixedCheck b11637 || distinguishes numericPairs b11637) = true := by
  rw [show mixedCheck b11637 = true from (numericMixedCheck_eq b11637).symm.trans (by decide +kernel : numericMixedCheck b11637 = true), Bool.true_or]

private theorem pass11637 : (mixedCheck b11637 || distinguishes numericPairs b11637 || distinguishes area38Feature b11637) = true := by
  rw [baseline11637, Bool.true_or]

def b11638 : Bucket := ([7245, 399, 1594], [[8, 6, 6, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11638 : b11638.2.all (fun w => decide (numericShortKey w = b11638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11638 : (mixedCheck b11638 || distinguishes numericPairs b11638) = true := by
  rw [show mixedCheck b11638 = true from (numericMixedCheck_eq b11638).symm.trans (by decide +kernel : numericMixedCheck b11638 = true), Bool.true_or]

private theorem pass11638 : (mixedCheck b11638 || distinguishes numericPairs b11638 || distinguishes area38Feature b11638) = true := by
  rw [baseline11638, Bool.true_or]

def b11639 : Bucket := ([7245, 405, 1660], [[8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11639 : b11639.2.all (fun w => decide (numericShortKey w = b11639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11639 : (mixedCheck b11639 || distinguishes numericPairs b11639) = true := by
  rw [show mixedCheck b11639 = true from (numericMixedCheck_eq b11639).symm.trans (by decide +kernel : numericMixedCheck b11639 = true), Bool.true_or]

private theorem pass11639 : (mixedCheck b11639 || distinguishes numericPairs b11639 || distinguishes area38Feature b11639) = true := by
  rw [baseline11639, Bool.true_or]

def b11640 : Bucket := ([7245, 410, 1680], [[8, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11640 : b11640.2.all (fun w => decide (numericShortKey w = b11640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11640 : (mixedCheck b11640 || distinguishes numericPairs b11640) = true := by
  rw [show mixedCheck b11640 = true from (numericMixedCheck_eq b11640).symm.trans (by decide +kernel : numericMixedCheck b11640 = true), Bool.true_or]

private theorem pass11640 : (mixedCheck b11640 || distinguishes numericPairs b11640 || distinguishes area38Feature b11640) = true := by
  rw [baseline11640, Bool.true_or]

def b11641 : Bucket := ([7245, 417, 1716], [[9, 9, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11641 : b11641.2.all (fun w => decide (numericShortKey w = b11641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11641 : (mixedCheck b11641 || distinguishes numericPairs b11641) = true := by
  rw [show mixedCheck b11641 = true from (numericMixedCheck_eq b11641).symm.trans (by decide +kernel : numericMixedCheck b11641 = true), Bool.true_or]

private theorem pass11641 : (mixedCheck b11641 || distinguishes numericPairs b11641 || distinguishes area38Feature b11641) = true := by
  rw [baseline11641, Bool.true_or]

def b11642 : Bucket := ([7245, 419, 1737], [[9, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11642 : b11642.2.all (fun w => decide (numericShortKey w = b11642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11642 : (mixedCheck b11642 || distinguishes numericPairs b11642) = true := by
  rw [show mixedCheck b11642 = true from (numericMixedCheck_eq b11642).symm.trans (by decide +kernel : numericMixedCheck b11642 = true), Bool.true_or]

private theorem pass11642 : (mixedCheck b11642 || distinguishes numericPairs b11642 || distinguishes area38Feature b11642) = true := by
  rw [baseline11642, Bool.true_or]

def b11643 : Bucket := ([7246, 404, 1665], [[10, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs11643 : b11643.2.all (fun w => decide (numericShortKey w = b11643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11643 : (mixedCheck b11643 || distinguishes numericPairs b11643) = true := by
  rw [show mixedCheck b11643 = true from (numericMixedCheck_eq b11643).symm.trans (by decide +kernel : numericMixedCheck b11643 = true), Bool.true_or]

private theorem pass11643 : (mixedCheck b11643 || distinguishes numericPairs b11643 || distinguishes area38Feature b11643) = true := by
  rw [baseline11643, Bool.true_or]

def b11644 : Bucket := ([7247, 397, 1590], [[8, 6, 5, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs11644 : b11644.2.all (fun w => decide (numericShortKey w = b11644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11644 : (mixedCheck b11644 || distinguishes numericPairs b11644) = true := by
  rw [show mixedCheck b11644 = true from (numericMixedCheck_eq b11644).symm.trans (by decide +kernel : numericMixedCheck b11644 = true), Bool.true_or]

private theorem pass11644 : (mixedCheck b11644 || distinguishes numericPairs b11644 || distinguishes area38Feature b11644) = true := by
  rw [baseline11644, Bool.true_or]

def b11645 : Bucket := ([7248, 410, 1706], [[10, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs11645 : b11645.2.all (fun w => decide (numericShortKey w = b11645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11645 : (mixedCheck b11645 || distinguishes numericPairs b11645) = true := by
  rw [show mixedCheck b11645 = true from (numericMixedCheck_eq b11645).symm.trans (by decide +kernel : numericMixedCheck b11645 = true), Bool.true_or]

private theorem pass11645 : (mixedCheck b11645 || distinguishes numericPairs b11645 || distinguishes area38Feature b11645) = true := by
  rw [baseline11645, Bool.true_or]

def b11646 : Bucket := ([7248, 415, 1717], [[8, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11646 : b11646.2.all (fun w => decide (numericShortKey w = b11646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11646 : (mixedCheck b11646 || distinguishes numericPairs b11646) = true := by
  rw [show mixedCheck b11646 = true from (numericMixedCheck_eq b11646).symm.trans (by decide +kernel : numericMixedCheck b11646 = true), Bool.true_or]

private theorem pass11646 : (mixedCheck b11646 || distinguishes numericPairs b11646 || distinguishes area38Feature b11646) = true := by
  rw [baseline11646, Bool.true_or]

def b11647 : Bucket := ([7250, 410, 1703], [[9, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11647 : b11647.2.all (fun w => decide (numericShortKey w = b11647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11647 : (mixedCheck b11647 || distinguishes numericPairs b11647) = true := by
  rw [show mixedCheck b11647 = true from (numericMixedCheck_eq b11647).symm.trans (by decide +kernel : numericMixedCheck b11647 = true), Bool.true_or]

private theorem pass11647 : (mixedCheck b11647 || distinguishes numericPairs b11647 || distinguishes area38Feature b11647) = true := by
  rw [baseline11647, Bool.true_or]

def chunk90 : List Bucket := [b11520, b11521, b11522, b11523, b11524, b11525, b11526, b11527, b11528, b11529, b11530, b11531, b11532, b11533, b11534, b11535, b11536, b11537, b11538, b11539, b11540, b11541, b11542, b11543, b11544, b11545, b11546, b11547, b11548, b11549, b11550, b11551, b11552, b11553, b11554, b11555, b11556, b11557, b11558, b11559, b11560, b11561, b11562, b11563, b11564, b11565, b11566, b11567, b11568, b11569, b11570, b11571, b11572, b11573, b11574, b11575, b11576, b11577, b11578, b11579, b11580, b11581, b11582, b11583, b11584, b11585, b11586, b11587, b11588, b11589, b11590, b11591, b11592, b11593, b11594, b11595, b11596, b11597, b11598, b11599, b11600, b11601, b11602, b11603, b11604, b11605, b11606, b11607, b11608, b11609, b11610, b11611, b11612, b11613, b11614, b11615, b11616, b11617, b11618, b11619, b11620, b11621, b11622, b11623, b11624, b11625, b11626, b11627, b11628, b11629, b11630, b11631, b11632, b11633, b11634, b11635, b11636, b11637, b11638, b11639, b11640, b11641, b11642, b11643, b11644, b11645, b11646, b11647]

theorem chunk90_checks : chunk90.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk90, List.all_cons, List.all_nil, Bool.true_and, pass11520, pass11521, pass11522, pass11523, pass11524, pass11525, pass11526, pass11527, pass11528, pass11529, pass11530, pass11531, pass11532, pass11533, pass11534, pass11535, pass11536, pass11537, pass11538, pass11539, pass11540, pass11541, pass11542, pass11543, pass11544, pass11545, pass11546, pass11547, pass11548, pass11549, pass11550, pass11551, pass11552, pass11553, pass11554, pass11555, pass11556, pass11557, pass11558, pass11559, pass11560, pass11561, pass11562, pass11563, pass11564, pass11565, pass11566, pass11567, pass11568, pass11569, pass11570, pass11571, pass11572, pass11573, pass11574, pass11575, pass11576, pass11577, pass11578, pass11579, pass11580, pass11581, pass11582, pass11583, pass11584, pass11585, pass11586, pass11587, pass11588, pass11589, pass11590, pass11591, pass11592, pass11593, pass11594, pass11595, pass11596, pass11597, pass11598, pass11599, pass11600, pass11601, pass11602, pass11603, pass11604, pass11605, pass11606, pass11607, pass11608, pass11609, pass11610, pass11611, pass11612, pass11613, pass11614, pass11615, pass11616, pass11617, pass11618, pass11619, pass11620, pass11621, pass11622, pass11623, pass11624, pass11625, pass11626, pass11627, pass11628, pass11629, pass11630, pass11631, pass11632, pass11633, pass11634, pass11635, pass11636, pass11637, pass11638, pass11639, pass11640, pass11641, pass11642, pass11643, pass11644, pass11645, pass11646, pass11647]

theorem chunk90_keys : chunk90.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk90, List.all_cons, List.all_nil, Bool.true_and, hs11520, hs11521, hs11522, hs11523, hs11524, hs11525, hs11526, hs11527, hs11528, hs11529, hs11530, hs11531, hs11532, hs11533, hs11534, hs11535, hs11536, hs11537, hs11538, hs11539, hs11540, hs11541, hs11542, hs11543, hs11544, hs11545, hs11546, hs11547, hs11548, hs11549, hs11550, hs11551, hs11552, hs11553, hs11554, hs11555, hs11556, hs11557, hs11558, hs11559, hs11560, hs11561, hs11562, hs11563, hs11564, hs11565, hs11566, hs11567, hs11568, hs11569, hs11570, hs11571, hs11572, hs11573, hs11574, hs11575, hs11576, hs11577, hs11578, hs11579, hs11580, hs11581, hs11582, hs11583, hs11584, hs11585, hs11586, hs11587, hs11588, hs11589, hs11590, hs11591, hs11592, hs11593, hs11594, hs11595, hs11596, hs11597, hs11598, hs11599, hs11600, hs11601, hs11602, hs11603, hs11604, hs11605, hs11606, hs11607, hs11608, hs11609, hs11610, hs11611, hs11612, hs11613, hs11614, hs11615, hs11616, hs11617, hs11618, hs11619, hs11620, hs11621, hs11622, hs11623, hs11624, hs11625, hs11626, hs11627, hs11628, hs11629, hs11630, hs11631, hs11632, hs11633, hs11634, hs11635, hs11636, hs11637, hs11638, hs11639, hs11640, hs11641, hs11642, hs11643, hs11644, hs11645, hs11646, hs11647]

end AllDiagrams.NumericCompact38
