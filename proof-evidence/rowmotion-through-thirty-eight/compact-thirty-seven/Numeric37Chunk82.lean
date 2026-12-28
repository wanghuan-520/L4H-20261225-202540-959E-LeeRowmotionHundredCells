import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10496 : Bucket := ([7063, 391, 1591], [[9, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10496 : b10496.2.all (fun w => decide (numericShortKey w = b10496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10496 : (mixedCheck b10496 || distinguishes numericPairs b10496) = true := by
  rw [show mixedCheck b10496 = true from (numericMixedCheck_eq b10496).symm.trans (by decide +kernel : numericMixedCheck b10496 = true), Bool.true_or]

private theorem pass10496 : (mixedCheck b10496 || distinguishes numericPairs b10496 || distinguishes (singletonReturnSignature [32]) b10496) = true := by
  rw [baseline10496, Bool.true_or]

def b10497 : Bucket := ([7063, 401, 1683], [[10, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10497 : b10497.2.all (fun w => decide (numericShortKey w = b10497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10497 : (mixedCheck b10497 || distinguishes numericPairs b10497) = true := by
  rw [show mixedCheck b10497 = true from (numericMixedCheck_eq b10497).symm.trans (by decide +kernel : numericMixedCheck b10497 = true), Bool.true_or]

private theorem pass10497 : (mixedCheck b10497 || distinguishes numericPairs b10497 || distinguishes (singletonReturnSignature [32]) b10497) = true := by
  rw [baseline10497, Bool.true_or]

def b10498 : Bucket := ([7067, 377, 1487], [[9, 7, 5, 4, 4, 3, 2, 2, 1], [9, 8, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs10498 : b10498.2.all (fun w => decide (numericShortKey w = b10498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10498 : (mixedCheck b10498 || distinguishes numericPairs b10498) = true := by
  rw [show mixedCheck b10498 = true from (numericMixedCheck_eq b10498).symm.trans (by decide +kernel : numericMixedCheck b10498 = true), Bool.true_or]

private theorem pass10498 : (mixedCheck b10498 || distinguishes numericPairs b10498 || distinguishes (singletonReturnSignature [32]) b10498) = true := by
  rw [baseline10498, Bool.true_or]

def b10499 : Bucket := ([7067, 377, 1504], [[9, 6, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs10499 : b10499.2.all (fun w => decide (numericShortKey w = b10499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10499 : (mixedCheck b10499 || distinguishes numericPairs b10499) = true := by
  rw [show mixedCheck b10499 = true from (numericMixedCheck_eq b10499).symm.trans (by decide +kernel : numericMixedCheck b10499 = true), Bool.true_or]

private theorem pass10499 : (mixedCheck b10499 || distinguishes numericPairs b10499 || distinguishes (singletonReturnSignature [32]) b10499) = true := by
  rw [baseline10499, Bool.true_or]

def b10500 : Bucket := ([7071, 392, 1618], [[10, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10500 : b10500.2.all (fun w => decide (numericShortKey w = b10500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10500 : (mixedCheck b10500 || distinguishes numericPairs b10500) = true := by
  rw [show mixedCheck b10500 = true from (numericMixedCheck_eq b10500).symm.trans (by decide +kernel : numericMixedCheck b10500 = true), Bool.true_or]

private theorem pass10500 : (mixedCheck b10500 || distinguishes numericPairs b10500 || distinguishes (singletonReturnSignature [32]) b10500) = true := by
  rw [baseline10500, Bool.true_or]

def b10501 : Bucket := ([7071, 405, 1696], [[10, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10501 : b10501.2.all (fun w => decide (numericShortKey w = b10501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10501 : (mixedCheck b10501 || distinguishes numericPairs b10501) = true := by
  rw [show mixedCheck b10501 = true from (numericMixedCheck_eq b10501).symm.trans (by decide +kernel : numericMixedCheck b10501 = true), Bool.true_or]

private theorem pass10501 : (mixedCheck b10501 || distinguishes numericPairs b10501 || distinguishes (singletonReturnSignature [32]) b10501) = true := by
  rw [baseline10501, Bool.true_or]

def b10502 : Bucket := ([7072, 385, 1553], [[8, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10502 : b10502.2.all (fun w => decide (numericShortKey w = b10502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10502 : (mixedCheck b10502 || distinguishes numericPairs b10502) = true := by
  rw [show mixedCheck b10502 = true from (numericMixedCheck_eq b10502).symm.trans (by decide +kernel : numericMixedCheck b10502 = true), Bool.true_or]

private theorem pass10502 : (mixedCheck b10502 || distinguishes numericPairs b10502 || distinguishes (singletonReturnSignature [32]) b10502) = true := by
  rw [baseline10502, Bool.true_or]

def b10503 : Bucket := ([7072, 390, 1605], [[10, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs10503 : b10503.2.all (fun w => decide (numericShortKey w = b10503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10503 : (mixedCheck b10503 || distinguishes numericPairs b10503) = true := by
  rw [show mixedCheck b10503 = true from (numericMixedCheck_eq b10503).symm.trans (by decide +kernel : numericMixedCheck b10503 = true), Bool.true_or]

private theorem pass10503 : (mixedCheck b10503 || distinguishes numericPairs b10503 || distinguishes (singletonReturnSignature [32]) b10503) = true := by
  rw [baseline10503, Bool.true_or]

def b10504 : Bucket := ([7073, 398, 1648], [[9, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10504 : b10504.2.all (fun w => decide (numericShortKey w = b10504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10504 : (mixedCheck b10504 || distinguishes numericPairs b10504) = true := by
  rw [show mixedCheck b10504 = true from (numericMixedCheck_eq b10504).symm.trans (by decide +kernel : numericMixedCheck b10504 = true), Bool.true_or]

private theorem pass10504 : (mixedCheck b10504 || distinguishes numericPairs b10504 || distinguishes (singletonReturnSignature [32]) b10504) = true := by
  rw [baseline10504, Bool.true_or]

def b10505 : Bucket := ([7073, 402, 1680], [[10, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10505 : b10505.2.all (fun w => decide (numericShortKey w = b10505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10505 : (mixedCheck b10505 || distinguishes numericPairs b10505) = true := by
  rw [show mixedCheck b10505 = true from (numericMixedCheck_eq b10505).symm.trans (by decide +kernel : numericMixedCheck b10505 = true), Bool.true_or]

private theorem pass10505 : (mixedCheck b10505 || distinguishes numericPairs b10505 || distinguishes (singletonReturnSignature [32]) b10505) = true := by
  rw [baseline10505, Bool.true_or]

def b10506 : Bucket := ([7073, 404, 1700], [[11, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10506 : b10506.2.all (fun w => decide (numericShortKey w = b10506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10506 : (mixedCheck b10506 || distinguishes numericPairs b10506) = true := by
  rw [show mixedCheck b10506 = true from (numericMixedCheck_eq b10506).symm.trans (by decide +kernel : numericMixedCheck b10506 = true), Bool.true_or]

private theorem pass10506 : (mixedCheck b10506 || distinguishes numericPairs b10506 || distinguishes (singletonReturnSignature [32]) b10506) = true := by
  rw [baseline10506, Bool.true_or]

def b10507 : Bucket := ([7079, 387, 1558], [[8, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10507 : b10507.2.all (fun w => decide (numericShortKey w = b10507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10507 : (mixedCheck b10507 || distinguishes numericPairs b10507) = true := by
  rw [show mixedCheck b10507 = true from (numericMixedCheck_eq b10507).symm.trans (by decide +kernel : numericMixedCheck b10507 = true), Bool.true_or]

private theorem pass10507 : (mixedCheck b10507 || distinguishes numericPairs b10507 || distinguishes (singletonReturnSignature [32]) b10507) = true := by
  rw [baseline10507, Bool.true_or]

def b10508 : Bucket := ([7079, 405, 1703], [[10, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10508 : b10508.2.all (fun w => decide (numericShortKey w = b10508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10508 : (mixedCheck b10508 || distinguishes numericPairs b10508) = true := by
  rw [show mixedCheck b10508 = true from (numericMixedCheck_eq b10508).symm.trans (by decide +kernel : numericMixedCheck b10508 = true), Bool.true_or]

private theorem pass10508 : (mixedCheck b10508 || distinguishes numericPairs b10508 || distinguishes (singletonReturnSignature [32]) b10508) = true := by
  rw [baseline10508, Bool.true_or]

def b10509 : Bucket := ([7079, 408, 1712], [[11, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10509 : b10509.2.all (fun w => decide (numericShortKey w = b10509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10509 : (mixedCheck b10509 || distinguishes numericPairs b10509) = true := by
  rw [show mixedCheck b10509 = true from (numericMixedCheck_eq b10509).symm.trans (by decide +kernel : numericMixedCheck b10509 = true), Bool.true_or]

private theorem pass10509 : (mixedCheck b10509 || distinguishes numericPairs b10509 || distinguishes (singletonReturnSignature [32]) b10509) = true := by
  rw [baseline10509, Bool.true_or]

def b10510 : Bucket := ([7080, 381, 1523], [[9, 8, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs10510 : b10510.2.all (fun w => decide (numericShortKey w = b10510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10510 : (mixedCheck b10510 || distinguishes numericPairs b10510) = true := by
  rw [show mixedCheck b10510 = true from (numericMixedCheck_eq b10510).symm.trans (by decide +kernel : numericMixedCheck b10510 = true), Bool.true_or]

private theorem pass10510 : (mixedCheck b10510 || distinguishes numericPairs b10510 || distinguishes (singletonReturnSignature [32]) b10510) = true := by
  rw [baseline10510, Bool.true_or]

def b10511 : Bucket := ([7082, 383, 1540], [[8, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10511 : b10511.2.all (fun w => decide (numericShortKey w = b10511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10511 : (mixedCheck b10511 || distinguishes numericPairs b10511) = true := by
  rw [show mixedCheck b10511 = true from (numericMixedCheck_eq b10511).symm.trans (by decide +kernel : numericMixedCheck b10511 = true), Bool.true_or]

private theorem pass10511 : (mixedCheck b10511 || distinguishes numericPairs b10511 || distinguishes (singletonReturnSignature [32]) b10511) = true := by
  rw [baseline10511, Bool.true_or]

def b10512 : Bucket := ([7086, 394, 1631], [[10, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10512 : b10512.2.all (fun w => decide (numericShortKey w = b10512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10512 : (mixedCheck b10512 || distinguishes numericPairs b10512) = true := by
  rw [show mixedCheck b10512 = true from (numericMixedCheck_eq b10512).symm.trans (by decide +kernel : numericMixedCheck b10512 = true), Bool.true_or]

private theorem pass10512 : (mixedCheck b10512 || distinguishes numericPairs b10512 || distinguishes (singletonReturnSignature [32]) b10512) = true := by
  rw [baseline10512, Bool.true_or]

def b10513 : Bucket := ([7086, 402, 1688], [[11, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10513 : b10513.2.all (fun w => decide (numericShortKey w = b10513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10513 : (mixedCheck b10513 || distinguishes numericPairs b10513) = true := by
  rw [show mixedCheck b10513 = true from (numericMixedCheck_eq b10513).symm.trans (by decide +kernel : numericMixedCheck b10513 = true), Bool.true_or]

private theorem pass10513 : (mixedCheck b10513 || distinguishes numericPairs b10513 || distinguishes (singletonReturnSignature [32]) b10513) = true := by
  rw [baseline10513, Bool.true_or]

def b10514 : Bucket := ([7087, 375, 1477], [[9, 7, 6, 4, 4, 3, 2, 1, 1], [9, 7, 6, 5, 3, 3, 2, 1, 1]])

private theorem hs10514 : b10514.2.all (fun w => decide (numericShortKey w = b10514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10514 : (mixedCheck b10514 || distinguishes numericPairs b10514) = true := by
  rw [show mixedCheck b10514 = true from (numericMixedCheck_eq b10514).symm.trans (by decide +kernel : numericMixedCheck b10514 = true), Bool.true_or]

private theorem pass10514 : (mixedCheck b10514 || distinguishes numericPairs b10514 || distinguishes (singletonReturnSignature [32]) b10514) = true := by
  rw [baseline10514, Bool.true_or]

def b10515 : Bucket := ([7088, 388, 1578], [[9, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10515 : b10515.2.all (fun w => decide (numericShortKey w = b10515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10515 : (mixedCheck b10515 || distinguishes numericPairs b10515) = true := by
  rw [show mixedCheck b10515 = true from (numericMixedCheck_eq b10515).symm.trans (by decide +kernel : numericMixedCheck b10515 = true), Bool.true_or]

private theorem pass10515 : (mixedCheck b10515 || distinguishes numericPairs b10515 || distinguishes (singletonReturnSignature [32]) b10515) = true := by
  rw [baseline10515, Bool.true_or]

def b10516 : Bucket := ([7089, 391, 1605], [[9, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10516 : b10516.2.all (fun w => decide (numericShortKey w = b10516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10516 : (mixedCheck b10516 || distinguishes numericPairs b10516) = true := by
  rw [show mixedCheck b10516 = true from (numericMixedCheck_eq b10516).symm.trans (by decide +kernel : numericMixedCheck b10516 = true), Bool.true_or]

private theorem pass10516 : (mixedCheck b10516 || distinguishes numericPairs b10516 || distinguishes (singletonReturnSignature [32]) b10516) = true := by
  rw [baseline10516, Bool.true_or]

def b10517 : Bucket := ([7089, 394, 1620], [[9, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10517 : b10517.2.all (fun w => decide (numericShortKey w = b10517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10517 : (mixedCheck b10517 || distinguishes numericPairs b10517) = true := by
  rw [show mixedCheck b10517 = true from (numericMixedCheck_eq b10517).symm.trans (by decide +kernel : numericMixedCheck b10517 = true), Bool.true_or]

private theorem pass10517 : (mixedCheck b10517 || distinguishes numericPairs b10517 || distinguishes (singletonReturnSignature [32]) b10517) = true := by
  rw [baseline10517, Bool.true_or]

def b10518 : Bucket := ([7093, 397, 1628], [[10, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10518 : b10518.2.all (fun w => decide (numericShortKey w = b10518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10518 : (mixedCheck b10518 || distinguishes numericPairs b10518) = true := by
  rw [show mixedCheck b10518 = true from (numericMixedCheck_eq b10518).symm.trans (by decide +kernel : numericMixedCheck b10518 = true), Bool.true_or]

private theorem pass10518 : (mixedCheck b10518 || distinguishes numericPairs b10518 || distinguishes (singletonReturnSignature [32]) b10518) = true := by
  rw [baseline10518, Bool.true_or]

def b10519 : Bucket := ([7094, 392, 1620], [[10, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10519 : b10519.2.all (fun w => decide (numericShortKey w = b10519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10519 : (mixedCheck b10519 || distinguishes numericPairs b10519) = true := by
  rw [show mixedCheck b10519 = true from (numericMixedCheck_eq b10519).symm.trans (by decide +kernel : numericMixedCheck b10519 = true), Bool.true_or]

private theorem pass10519 : (mixedCheck b10519 || distinguishes numericPairs b10519 || distinguishes (singletonReturnSignature [32]) b10519) = true := by
  rw [baseline10519, Bool.true_or]

def b10520 : Bucket := ([7105, 391, 1593], [[9, 7, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10520 : b10520.2.all (fun w => decide (numericShortKey w = b10520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10520 : (mixedCheck b10520 || distinguishes numericPairs b10520) = true := by
  rw [show mixedCheck b10520 = true from (numericMixedCheck_eq b10520).symm.trans (by decide +kernel : numericMixedCheck b10520 = true), Bool.true_or]

private theorem pass10520 : (mixedCheck b10520 || distinguishes numericPairs b10520 || distinguishes (singletonReturnSignature [32]) b10520) = true := by
  rw [baseline10520, Bool.true_or]

def b10521 : Bucket := ([7106, 381, 1523], [[8, 7, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10521 : b10521.2.all (fun w => decide (numericShortKey w = b10521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10521 : (mixedCheck b10521 || distinguishes numericPairs b10521) = true := by
  rw [show mixedCheck b10521 = true from (numericMixedCheck_eq b10521).symm.trans (by decide +kernel : numericMixedCheck b10521 = true), Bool.true_or]

private theorem pass10521 : (mixedCheck b10521 || distinguishes numericPairs b10521 || distinguishes (singletonReturnSignature [32]) b10521) = true := by
  rw [baseline10521, Bool.true_or]

def b10522 : Bucket := ([7107, 405, 1689], [[10, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10522 : b10522.2.all (fun w => decide (numericShortKey w = b10522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10522 : (mixedCheck b10522 || distinguishes numericPairs b10522) = true := by
  rw [show mixedCheck b10522 = true from (numericMixedCheck_eq b10522).symm.trans (by decide +kernel : numericMixedCheck b10522 = true), Bool.true_or]

private theorem pass10522 : (mixedCheck b10522 || distinguishes numericPairs b10522 || distinguishes (singletonReturnSignature [32]) b10522) = true := by
  rw [baseline10522, Bool.true_or]

def b10523 : Bucket := ([7110, 406, 1693], [[10, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10523 : b10523.2.all (fun w => decide (numericShortKey w = b10523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10523 : (mixedCheck b10523 || distinguishes numericPairs b10523) = true := by
  rw [show mixedCheck b10523 = true from (numericMixedCheck_eq b10523).symm.trans (by decide +kernel : numericMixedCheck b10523 = true), Bool.true_or]

private theorem pass10523 : (mixedCheck b10523 || distinguishes numericPairs b10523 || distinguishes (singletonReturnSignature [32]) b10523) = true := by
  rw [baseline10523, Bool.true_or]

def b10524 : Bucket := ([7111, 396, 1638], [[10, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10524 : b10524.2.all (fun w => decide (numericShortKey w = b10524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10524 : (mixedCheck b10524 || distinguishes numericPairs b10524) = true := by
  rw [show mixedCheck b10524 = true from (numericMixedCheck_eq b10524).symm.trans (by decide +kernel : numericMixedCheck b10524 = true), Bool.true_or]

private theorem pass10524 : (mixedCheck b10524 || distinguishes numericPairs b10524 || distinguishes (singletonReturnSignature [32]) b10524) = true := by
  rw [baseline10524, Bool.true_or]

def b10525 : Bucket := ([7113, 402, 1668], [[10, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10525 : b10525.2.all (fun w => decide (numericShortKey w = b10525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10525 : (mixedCheck b10525 || distinguishes numericPairs b10525) = true := by
  rw [show mixedCheck b10525 = true from (numericMixedCheck_eq b10525).symm.trans (by decide +kernel : numericMixedCheck b10525 = true), Bool.true_or]

private theorem pass10525 : (mixedCheck b10525 || distinguishes numericPairs b10525 || distinguishes (singletonReturnSignature [32]) b10525) = true := by
  rw [baseline10525, Bool.true_or]

def b10526 : Bucket := ([7114, 388, 1586], [[10, 7, 4, 4, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs10526 : b10526.2.all (fun w => decide (numericShortKey w = b10526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10526 : (mixedCheck b10526 || distinguishes numericPairs b10526) = true := by
  rw [show mixedCheck b10526 = true from (numericMixedCheck_eq b10526).symm.trans (by decide +kernel : numericMixedCheck b10526 = true), Bool.true_or]

private theorem pass10526 : (mixedCheck b10526 || distinguishes numericPairs b10526 || distinguishes (singletonReturnSignature [32]) b10526) = true := by
  rw [baseline10526, Bool.true_or]

def b10527 : Bucket := ([7115, 387, 1550], [[9, 9, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10527 : b10527.2.all (fun w => decide (numericShortKey w = b10527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10527 : (mixedCheck b10527 || distinguishes numericPairs b10527) = true := by
  rw [show mixedCheck b10527 = true from (numericMixedCheck_eq b10527).symm.trans (by decide +kernel : numericMixedCheck b10527 = true), Bool.true_or]

private theorem pass10527 : (mixedCheck b10527 || distinguishes numericPairs b10527 || distinguishes (singletonReturnSignature [32]) b10527) = true := by
  rw [baseline10527, Bool.true_or]

def b10528 : Bucket := ([7115, 392, 1598], [[10, 7, 4, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10528 : b10528.2.all (fun w => decide (numericShortKey w = b10528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10528 : (mixedCheck b10528 || distinguishes numericPairs b10528) = true := by
  rw [show mixedCheck b10528 = true from (numericMixedCheck_eq b10528).symm.trans (by decide +kernel : numericMixedCheck b10528 = true), Bool.true_or]

private theorem pass10528 : (mixedCheck b10528 || distinguishes numericPairs b10528 || distinguishes (singletonReturnSignature [32]) b10528) = true := by
  rw [baseline10528, Bool.true_or]

def b10529 : Bucket := ([7115, 399, 1649], [[10, 8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10529 : b10529.2.all (fun w => decide (numericShortKey w = b10529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10529 : (mixedCheck b10529 || distinguishes numericPairs b10529) = true := by
  rw [show mixedCheck b10529 = true from (numericMixedCheck_eq b10529).symm.trans (by decide +kernel : numericMixedCheck b10529 = true), Bool.true_or]

private theorem pass10529 : (mixedCheck b10529 || distinguishes numericPairs b10529 || distinguishes (singletonReturnSignature [32]) b10529) = true := by
  rw [baseline10529, Bool.true_or]

def b10530 : Bucket := ([7118, 399, 1669], [[11, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10530 : b10530.2.all (fun w => decide (numericShortKey w = b10530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10530 : (mixedCheck b10530 || distinguishes numericPairs b10530) = true := by
  rw [show mixedCheck b10530 = true from (numericMixedCheck_eq b10530).symm.trans (by decide +kernel : numericMixedCheck b10530 = true), Bool.true_or]

private theorem pass10530 : (mixedCheck b10530 || distinguishes numericPairs b10530 || distinguishes (singletonReturnSignature [32]) b10530) = true := by
  rw [baseline10530, Bool.true_or]

def b10531 : Bucket := ([7119, 396, 1627], [[10, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10531 : b10531.2.all (fun w => decide (numericShortKey w = b10531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10531 : (mixedCheck b10531 || distinguishes numericPairs b10531) = true := by
  rw [show mixedCheck b10531 = true from (numericMixedCheck_eq b10531).symm.trans (by decide +kernel : numericMixedCheck b10531 = true), Bool.true_or]

private theorem pass10531 : (mixedCheck b10531 || distinguishes numericPairs b10531 || distinguishes (singletonReturnSignature [32]) b10531) = true := by
  rw [baseline10531, Bool.true_or]

def b10532 : Bucket := ([7123, 393, 1616], [[10, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10532 : b10532.2.all (fun w => decide (numericShortKey w = b10532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10532 : (mixedCheck b10532 || distinguishes numericPairs b10532) = true := by
  rw [show mixedCheck b10532 = true from (numericMixedCheck_eq b10532).symm.trans (by decide +kernel : numericMixedCheck b10532 = true), Bool.true_or]

private theorem pass10532 : (mixedCheck b10532 || distinguishes numericPairs b10532 || distinguishes (singletonReturnSignature [32]) b10532) = true := by
  rw [baseline10532, Bool.true_or]

def b10533 : Bucket := ([7126, 399, 1667], [[10, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10533 : b10533.2.all (fun w => decide (numericShortKey w = b10533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10533 : (mixedCheck b10533 || distinguishes numericPairs b10533) = true := by
  rw [show mixedCheck b10533 = true from (numericMixedCheck_eq b10533).symm.trans (by decide +kernel : numericMixedCheck b10533 = true), Bool.true_or]

private theorem pass10533 : (mixedCheck b10533 || distinguishes numericPairs b10533 || distinguishes (singletonReturnSignature [32]) b10533) = true := by
  rw [baseline10533, Bool.true_or]

def b10534 : Bucket := ([7127, 385, 1538], [[8, 7, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10534 : b10534.2.all (fun w => decide (numericShortKey w = b10534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10534 : (mixedCheck b10534 || distinguishes numericPairs b10534) = true := by
  rw [show mixedCheck b10534 = true from (numericMixedCheck_eq b10534).symm.trans (by decide +kernel : numericMixedCheck b10534 = true), Bool.true_or]

private theorem pass10534 : (mixedCheck b10534 || distinguishes numericPairs b10534 || distinguishes (singletonReturnSignature [32]) b10534) = true := by
  rw [baseline10534, Bool.true_or]

def b10535 : Bucket := ([7127, 386, 1564], [[9, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10535 : b10535.2.all (fun w => decide (numericShortKey w = b10535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10535 : (mixedCheck b10535 || distinguishes numericPairs b10535) = true := by
  rw [show mixedCheck b10535 = true from (numericMixedCheck_eq b10535).symm.trans (by decide +kernel : numericMixedCheck b10535 = true), Bool.true_or]

private theorem pass10535 : (mixedCheck b10535 || distinguishes numericPairs b10535 || distinguishes (singletonReturnSignature [32]) b10535) = true := by
  rw [baseline10535, Bool.true_or]

def b10536 : Bucket := ([7130, 384, 1557], [[9, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10536 : b10536.2.all (fun w => decide (numericShortKey w = b10536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10536 : (mixedCheck b10536 || distinguishes numericPairs b10536) = true := by
  rw [show mixedCheck b10536 = true from (numericMixedCheck_eq b10536).symm.trans (by decide +kernel : numericMixedCheck b10536 = true), Bool.true_or]

private theorem pass10536 : (mixedCheck b10536 || distinguishes numericPairs b10536 || distinguishes (singletonReturnSignature [32]) b10536) = true := by
  rw [baseline10536, Bool.true_or]

def b10537 : Bucket := ([7130, 390, 1588], [[9, 8, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10537 : b10537.2.all (fun w => decide (numericShortKey w = b10537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10537 : (mixedCheck b10537 || distinguishes numericPairs b10537) = true := by
  rw [show mixedCheck b10537 = true from (numericMixedCheck_eq b10537).symm.trans (by decide +kernel : numericMixedCheck b10537 = true), Bool.true_or]

private theorem pass10537 : (mixedCheck b10537 || distinguishes numericPairs b10537 || distinguishes (singletonReturnSignature [32]) b10537) = true := by
  rw [baseline10537, Bool.true_or]

def b10538 : Bucket := ([7132, 393, 1605], [[9, 8, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10538 : b10538.2.all (fun w => decide (numericShortKey w = b10538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10538 : (mixedCheck b10538 || distinguishes numericPairs b10538) = true := by
  rw [show mixedCheck b10538 = true from (numericMixedCheck_eq b10538).symm.trans (by decide +kernel : numericMixedCheck b10538 = true), Bool.true_or]

private theorem pass10538 : (mixedCheck b10538 || distinguishes numericPairs b10538 || distinguishes (singletonReturnSignature [32]) b10538) = true := by
  rw [baseline10538, Bool.true_or]

def b10539 : Bucket := ([7136, 386, 1570], [[9, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10539 : b10539.2.all (fun w => decide (numericShortKey w = b10539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10539 : (mixedCheck b10539 || distinguishes numericPairs b10539) = true := by
  rw [show mixedCheck b10539 = true from (numericMixedCheck_eq b10539).symm.trans (by decide +kernel : numericMixedCheck b10539 = true), Bool.true_or]

private theorem pass10539 : (mixedCheck b10539 || distinguishes numericPairs b10539 || distinguishes (singletonReturnSignature [32]) b10539) = true := by
  rw [baseline10539, Bool.true_or]

def b10540 : Bucket := ([7139, 399, 1645], [[9, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10540 : b10540.2.all (fun w => decide (numericShortKey w = b10540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10540 : (mixedCheck b10540 || distinguishes numericPairs b10540) = true := by
  rw [show mixedCheck b10540 = true from (numericMixedCheck_eq b10540).symm.trans (by decide +kernel : numericMixedCheck b10540 = true), Bool.true_or]

private theorem pass10540 : (mixedCheck b10540 || distinguishes numericPairs b10540 || distinguishes (singletonReturnSignature [32]) b10540) = true := by
  rw [baseline10540, Bool.true_or]

def b10541 : Bucket := ([7151, 402, 1672], [[9, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10541 : b10541.2.all (fun w => decide (numericShortKey w = b10541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10541 : (mixedCheck b10541 || distinguishes numericPairs b10541) = true := by
  rw [show mixedCheck b10541 = true from (numericMixedCheck_eq b10541).symm.trans (by decide +kernel : numericMixedCheck b10541 = true), Bool.true_or]

private theorem pass10541 : (mixedCheck b10541 || distinguishes numericPairs b10541 || distinguishes (singletonReturnSignature [32]) b10541) = true := by
  rw [baseline10541, Bool.true_or]

def b10542 : Bucket := ([7152, 411, 1746], [[12, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10542 : b10542.2.all (fun w => decide (numericShortKey w = b10542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10542 : (mixedCheck b10542 || distinguishes numericPairs b10542) = true := by
  rw [show mixedCheck b10542 = true from (numericMixedCheck_eq b10542).symm.trans (by decide +kernel : numericMixedCheck b10542 = true), Bool.true_or]

private theorem pass10542 : (mixedCheck b10542 || distinguishes numericPairs b10542 || distinguishes (singletonReturnSignature [32]) b10542) = true := by
  rw [baseline10542, Bool.true_or]

def b10543 : Bucket := ([7154, 398, 1655], [[9, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10543 : b10543.2.all (fun w => decide (numericShortKey w = b10543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10543 : (mixedCheck b10543 || distinguishes numericPairs b10543) = true := by
  rw [show mixedCheck b10543 = true from (numericMixedCheck_eq b10543).symm.trans (by decide +kernel : numericMixedCheck b10543 = true), Bool.true_or]

private theorem pass10543 : (mixedCheck b10543 || distinguishes numericPairs b10543 || distinguishes (singletonReturnSignature [32]) b10543) = true := by
  rw [baseline10543, Bool.true_or]

def b10544 : Bucket := ([7158, 391, 1615], [[10, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10544 : b10544.2.all (fun w => decide (numericShortKey w = b10544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10544 : (mixedCheck b10544 || distinguishes numericPairs b10544) = true := by
  rw [show mixedCheck b10544 = true from (numericMixedCheck_eq b10544).symm.trans (by decide +kernel : numericMixedCheck b10544 = true), Bool.true_or]

private theorem pass10544 : (mixedCheck b10544 || distinguishes numericPairs b10544 || distinguishes (singletonReturnSignature [32]) b10544) = true := by
  rw [baseline10544, Bool.true_or]

def b10545 : Bucket := ([7160, 391, 1595], [[9, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10545 : b10545.2.all (fun w => decide (numericShortKey w = b10545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10545 : (mixedCheck b10545 || distinguishes numericPairs b10545) = true := by
  rw [show mixedCheck b10545 = true from (numericMixedCheck_eq b10545).symm.trans (by decide +kernel : numericMixedCheck b10545 = true), Bool.true_or]

private theorem pass10545 : (mixedCheck b10545 || distinguishes numericPairs b10545 || distinguishes (singletonReturnSignature [32]) b10545) = true := by
  rw [baseline10545, Bool.true_or]

def b10546 : Bucket := ([7162, 393, 1627], [[10, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10546 : b10546.2.all (fun w => decide (numericShortKey w = b10546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10546 : (mixedCheck b10546 || distinguishes numericPairs b10546) = true := by
  rw [show mixedCheck b10546 = true from (numericMixedCheck_eq b10546).symm.trans (by decide +kernel : numericMixedCheck b10546 = true), Bool.true_or]

private theorem pass10546 : (mixedCheck b10546 || distinguishes numericPairs b10546 || distinguishes (singletonReturnSignature [32]) b10546) = true := by
  rw [baseline10546, Bool.true_or]

def b10547 : Bucket := ([7163, 395, 1624], [[9, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10547 : b10547.2.all (fun w => decide (numericShortKey w = b10547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10547 : (mixedCheck b10547 || distinguishes numericPairs b10547) = true := by
  rw [show mixedCheck b10547 = true from (numericMixedCheck_eq b10547).symm.trans (by decide +kernel : numericMixedCheck b10547 = true), Bool.true_or]

private theorem pass10547 : (mixedCheck b10547 || distinguishes numericPairs b10547 || distinguishes (singletonReturnSignature [32]) b10547) = true := by
  rw [baseline10547, Bool.true_or]

def b10548 : Bucket := ([7163, 410, 1739], [[11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10548 : b10548.2.all (fun w => decide (numericShortKey w = b10548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10548 : (mixedCheck b10548 || distinguishes numericPairs b10548) = true := by
  rw [show mixedCheck b10548 = true from (numericMixedCheck_eq b10548).symm.trans (by decide +kernel : numericMixedCheck b10548 = true), Bool.true_or]

private theorem pass10548 : (mixedCheck b10548 || distinguishes numericPairs b10548 || distinguishes (singletonReturnSignature [32]) b10548) = true := by
  rw [baseline10548, Bool.true_or]

def b10549 : Bucket := ([7163, 411, 1748], [[12, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10549 : b10549.2.all (fun w => decide (numericShortKey w = b10549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10549 : (mixedCheck b10549 || distinguishes numericPairs b10549) = true := by
  rw [show mixedCheck b10549 = true from (numericMixedCheck_eq b10549).symm.trans (by decide +kernel : numericMixedCheck b10549 = true), Bool.true_or]

private theorem pass10549 : (mixedCheck b10549 || distinguishes numericPairs b10549 || distinguishes (singletonReturnSignature [32]) b10549) = true := by
  rw [baseline10549, Bool.true_or]

def b10550 : Bucket := ([7164, 383, 1532], [[8, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10550 : b10550.2.all (fun w => decide (numericShortKey w = b10550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10550 : (mixedCheck b10550 || distinguishes numericPairs b10550) = true := by
  rw [show mixedCheck b10550 = true from (numericMixedCheck_eq b10550).symm.trans (by decide +kernel : numericMixedCheck b10550 = true), Bool.true_or]

private theorem pass10550 : (mixedCheck b10550 || distinguishes numericPairs b10550 || distinguishes (singletonReturnSignature [32]) b10550) = true := by
  rw [baseline10550, Bool.true_or]

def b10551 : Bucket := ([7164, 397, 1633], [[10, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10551 : b10551.2.all (fun w => decide (numericShortKey w = b10551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10551 : (mixedCheck b10551 || distinguishes numericPairs b10551) = true := by
  rw [show mixedCheck b10551 = true from (numericMixedCheck_eq b10551).symm.trans (by decide +kernel : numericMixedCheck b10551 = true), Bool.true_or]

private theorem pass10551 : (mixedCheck b10551 || distinguishes numericPairs b10551 || distinguishes (singletonReturnSignature [32]) b10551) = true := by
  rw [baseline10551, Bool.true_or]

def b10552 : Bucket := ([7165, 390, 1593], [[9, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10552 : b10552.2.all (fun w => decide (numericShortKey w = b10552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10552 : (mixedCheck b10552 || distinguishes numericPairs b10552) = true := by
  rw [show mixedCheck b10552 = true from (numericMixedCheck_eq b10552).symm.trans (by decide +kernel : numericMixedCheck b10552 = true), Bool.true_or]

private theorem pass10552 : (mixedCheck b10552 || distinguishes numericPairs b10552 || distinguishes (singletonReturnSignature [32]) b10552) = true := by
  rw [baseline10552, Bool.true_or]

def b10553 : Bucket := ([7165, 392, 1601], [[9, 8, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10553 : b10553.2.all (fun w => decide (numericShortKey w = b10553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10553 : (mixedCheck b10553 || distinguishes numericPairs b10553) = true := by
  rw [show mixedCheck b10553 = true from (numericMixedCheck_eq b10553).symm.trans (by decide +kernel : numericMixedCheck b10553 = true), Bool.true_or]

private theorem pass10553 : (mixedCheck b10553 || distinguishes numericPairs b10553 || distinguishes (singletonReturnSignature [32]) b10553) = true := by
  rw [baseline10553, Bool.true_or]

def b10554 : Bucket := ([7166, 387, 1576], [[9, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10554 : b10554.2.all (fun w => decide (numericShortKey w = b10554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10554 : (mixedCheck b10554 || distinguishes numericPairs b10554) = true := by
  rw [show mixedCheck b10554 = true from (numericMixedCheck_eq b10554).symm.trans (by decide +kernel : numericMixedCheck b10554 = true), Bool.true_or]

private theorem pass10554 : (mixedCheck b10554 || distinguishes numericPairs b10554 || distinguishes (singletonReturnSignature [32]) b10554) = true := by
  rw [baseline10554, Bool.true_or]

def b10555 : Bucket := ([7167, 408, 1736], [[11, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10555 : b10555.2.all (fun w => decide (numericShortKey w = b10555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10555 : (mixedCheck b10555 || distinguishes numericPairs b10555) = true := by
  rw [show mixedCheck b10555 = true from (numericMixedCheck_eq b10555).symm.trans (by decide +kernel : numericMixedCheck b10555 = true), Bool.true_or]

private theorem pass10555 : (mixedCheck b10555 || distinguishes numericPairs b10555 || distinguishes (singletonReturnSignature [32]) b10555) = true := by
  rw [baseline10555, Bool.true_or]

def b10556 : Bucket := ([7168, 379, 1498], [[9, 7, 6, 4, 3, 3, 2, 2, 1], [9, 8, 6, 4, 3, 3, 2, 1, 1]])

private theorem hs10556 : b10556.2.all (fun w => decide (numericShortKey w = b10556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10556 : (mixedCheck b10556 || distinguishes numericPairs b10556) = true := by
  rw [show mixedCheck b10556 = true from (numericMixedCheck_eq b10556).symm.trans (by decide +kernel : numericMixedCheck b10556 = true), Bool.true_or]

private theorem pass10556 : (mixedCheck b10556 || distinguishes numericPairs b10556 || distinguishes (singletonReturnSignature [32]) b10556) = true := by
  rw [baseline10556, Bool.true_or]

def b10557 : Bucket := ([7171, 404, 1681], [[10, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10557 : b10557.2.all (fun w => decide (numericShortKey w = b10557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10557 : (mixedCheck b10557 || distinguishes numericPairs b10557) = true := by
  rw [show mixedCheck b10557 = true from (numericMixedCheck_eq b10557).symm.trans (by decide +kernel : numericMixedCheck b10557 = true), Bool.true_or]

private theorem pass10557 : (mixedCheck b10557 || distinguishes numericPairs b10557 || distinguishes (singletonReturnSignature [32]) b10557) = true := by
  rw [baseline10557, Bool.true_or]

def b10558 : Bucket := ([7174, 407, 1711], [[10, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10558 : b10558.2.all (fun w => decide (numericShortKey w = b10558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10558 : (mixedCheck b10558 || distinguishes numericPairs b10558) = true := by
  rw [show mixedCheck b10558 = true from (numericMixedCheck_eq b10558).symm.trans (by decide +kernel : numericMixedCheck b10558 = true), Bool.true_or]

private theorem pass10558 : (mixedCheck b10558 || distinguishes numericPairs b10558 || distinguishes (singletonReturnSignature [32]) b10558) = true := by
  rw [baseline10558, Bool.true_or]

def b10559 : Bucket := ([7175, 403, 1704], [[11, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10559 : b10559.2.all (fun w => decide (numericShortKey w = b10559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10559 : (mixedCheck b10559 || distinguishes numericPairs b10559) = true := by
  rw [show mixedCheck b10559 = true from (numericMixedCheck_eq b10559).symm.trans (by decide +kernel : numericMixedCheck b10559 = true), Bool.true_or]

private theorem pass10559 : (mixedCheck b10559 || distinguishes numericPairs b10559 || distinguishes (singletonReturnSignature [32]) b10559) = true := by
  rw [baseline10559, Bool.true_or]

def b10560 : Bucket := ([7178, 394, 1607], [[8, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10560 : b10560.2.all (fun w => decide (numericShortKey w = b10560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10560 : (mixedCheck b10560 || distinguishes numericPairs b10560) = true := by
  rw [show mixedCheck b10560 = true from (numericMixedCheck_eq b10560).symm.trans (by decide +kernel : numericMixedCheck b10560 = true), Bool.true_or]

private theorem pass10560 : (mixedCheck b10560 || distinguishes numericPairs b10560 || distinguishes (singletonReturnSignature [32]) b10560) = true := by
  rw [baseline10560, Bool.true_or]

def b10561 : Bucket := ([7184, 397, 1637], [[9, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10561 : b10561.2.all (fun w => decide (numericShortKey w = b10561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10561 : (mixedCheck b10561 || distinguishes numericPairs b10561) = true := by
  rw [show mixedCheck b10561 = true from (numericMixedCheck_eq b10561).symm.trans (by decide +kernel : numericMixedCheck b10561 = true), Bool.true_or]

private theorem pass10561 : (mixedCheck b10561 || distinguishes numericPairs b10561 || distinguishes (singletonReturnSignature [32]) b10561) = true := by
  rw [baseline10561, Bool.true_or]

def b10562 : Bucket := ([7186, 406, 1709], [[10, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10562 : b10562.2.all (fun w => decide (numericShortKey w = b10562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10562 : (mixedCheck b10562 || distinguishes numericPairs b10562) = true := by
  rw [show mixedCheck b10562 = true from (numericMixedCheck_eq b10562).symm.trans (by decide +kernel : numericMixedCheck b10562 = true), Bool.true_or]

private theorem pass10562 : (mixedCheck b10562 || distinguishes numericPairs b10562 || distinguishes (singletonReturnSignature [32]) b10562) = true := by
  rw [baseline10562, Bool.true_or]

def b10563 : Bucket := ([7188, 405, 1716], [[11, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10563 : b10563.2.all (fun w => decide (numericShortKey w = b10563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10563 : (mixedCheck b10563 || distinguishes numericPairs b10563) = true := by
  rw [show mixedCheck b10563 = true from (numericMixedCheck_eq b10563).symm.trans (by decide +kernel : numericMixedCheck b10563 = true), Bool.true_or]

private theorem pass10563 : (mixedCheck b10563 || distinguishes numericPairs b10563 || distinguishes (singletonReturnSignature [32]) b10563) = true := by
  rw [baseline10563, Bool.true_or]

def b10564 : Bucket := ([7190, 396, 1643], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10564 : b10564.2.all (fun w => decide (numericShortKey w = b10564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10564 : (mixedCheck b10564 || distinguishes numericPairs b10564) = true := by
  rw [show mixedCheck b10564 = true from (numericMixedCheck_eq b10564).symm.trans (by decide +kernel : numericMixedCheck b10564 = true), Bool.true_or]

private theorem pass10564 : (mixedCheck b10564 || distinguishes numericPairs b10564 || distinguishes (singletonReturnSignature [32]) b10564) = true := by
  rw [baseline10564, Bool.true_or]

def b10565 : Bucket := ([7191, 397, 1639], [[9, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10565 : b10565.2.all (fun w => decide (numericShortKey w = b10565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10565 : (mixedCheck b10565 || distinguishes numericPairs b10565) = true := by
  rw [show mixedCheck b10565 = true from (numericMixedCheck_eq b10565).symm.trans (by decide +kernel : numericMixedCheck b10565 = true), Bool.true_or]

private theorem pass10565 : (mixedCheck b10565 || distinguishes numericPairs b10565 || distinguishes (singletonReturnSignature [32]) b10565) = true := by
  rw [baseline10565, Bool.true_or]

def b10566 : Bucket := ([7199, 381, 1522], [[8, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10566 : b10566.2.all (fun w => decide (numericShortKey w = b10566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10566 : (mixedCheck b10566 || distinguishes numericPairs b10566) = true := by
  rw [show mixedCheck b10566 = true from (numericMixedCheck_eq b10566).symm.trans (by decide +kernel : numericMixedCheck b10566 = true), Bool.true_or]

private theorem pass10566 : (mixedCheck b10566 || distinguishes numericPairs b10566 || distinguishes (singletonReturnSignature [32]) b10566) = true := by
  rw [baseline10566, Bool.true_or]

def b10567 : Bucket := ([7200, 398, 1668], [[10, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10567 : b10567.2.all (fun w => decide (numericShortKey w = b10567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10567 : (mixedCheck b10567 || distinguishes numericPairs b10567) = true := by
  rw [show mixedCheck b10567 = true from (numericMixedCheck_eq b10567).symm.trans (by decide +kernel : numericMixedCheck b10567 = true), Bool.true_or]

private theorem pass10567 : (mixedCheck b10567 || distinguishes numericPairs b10567 || distinguishes (singletonReturnSignature [32]) b10567) = true := by
  rw [baseline10567, Bool.true_or]

def b10568 : Bucket := ([7202, 400, 1660], [[9, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10568 : b10568.2.all (fun w => decide (numericShortKey w = b10568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10568 : (mixedCheck b10568 || distinguishes numericPairs b10568) = true := by
  rw [show mixedCheck b10568 = true from (numericMixedCheck_eq b10568).symm.trans (by decide +kernel : numericMixedCheck b10568 = true), Bool.true_or]

private theorem pass10568 : (mixedCheck b10568 || distinguishes numericPairs b10568 || distinguishes (singletonReturnSignature [32]) b10568) = true := by
  rw [baseline10568, Bool.true_or]

def b10569 : Bucket := ([7204, 386, 1569], [[9, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10569 : b10569.2.all (fun w => decide (numericShortKey w = b10569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10569 : (mixedCheck b10569 || distinguishes numericPairs b10569) = true := by
  rw [show mixedCheck b10569 = true from (numericMixedCheck_eq b10569).symm.trans (by decide +kernel : numericMixedCheck b10569 = true), Bool.true_or]

private theorem pass10569 : (mixedCheck b10569 || distinguishes numericPairs b10569 || distinguishes (singletonReturnSignature [32]) b10569) = true := by
  rw [baseline10569, Bool.true_or]

def b10570 : Bucket := ([7205, 392, 1601], [[9, 8, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10570 : b10570.2.all (fun w => decide (numericShortKey w = b10570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10570 : (mixedCheck b10570 || distinguishes numericPairs b10570) = true := by
  rw [show mixedCheck b10570 = true from (numericMixedCheck_eq b10570).symm.trans (by decide +kernel : numericMixedCheck b10570 = true), Bool.true_or]

private theorem pass10570 : (mixedCheck b10570 || distinguishes numericPairs b10570 || distinguishes (singletonReturnSignature [32]) b10570) = true := by
  rw [baseline10570, Bool.true_or]

def b10571 : Bucket := ([7206, 397, 1659], [[10, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10571 : b10571.2.all (fun w => decide (numericShortKey w = b10571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10571 : (mixedCheck b10571 || distinguishes numericPairs b10571) = true := by
  rw [show mixedCheck b10571 = true from (numericMixedCheck_eq b10571).symm.trans (by decide +kernel : numericMixedCheck b10571 = true), Bool.true_or]

private theorem pass10571 : (mixedCheck b10571 || distinguishes numericPairs b10571 || distinguishes (singletonReturnSignature [32]) b10571) = true := by
  rw [baseline10571, Bool.true_or]

def b10572 : Bucket := ([7209, 380, 1521], [[9, 6, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs10572 : b10572.2.all (fun w => decide (numericShortKey w = b10572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10572 : (mixedCheck b10572 || distinguishes numericPairs b10572) = true := by
  rw [show mixedCheck b10572 = true from (numericMixedCheck_eq b10572).symm.trans (by decide +kernel : numericMixedCheck b10572 = true), Bool.true_or]

private theorem pass10572 : (mixedCheck b10572 || distinguishes numericPairs b10572 || distinguishes (singletonReturnSignature [32]) b10572) = true := by
  rw [baseline10572, Bool.true_or]

def b10573 : Bucket := ([7210, 405, 1711], [[10, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10573 : b10573.2.all (fun w => decide (numericShortKey w = b10573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10573 : (mixedCheck b10573 || distinguishes numericPairs b10573) = true := by
  rw [show mixedCheck b10573 = true from (numericMixedCheck_eq b10573).symm.trans (by decide +kernel : numericMixedCheck b10573 = true), Bool.true_or]

private theorem pass10573 : (mixedCheck b10573 || distinguishes numericPairs b10573 || distinguishes (singletonReturnSignature [32]) b10573) = true := by
  rw [baseline10573, Bool.true_or]

def b10574 : Bucket := ([7212, 379, 1515], [[8, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10574 : b10574.2.all (fun w => decide (numericShortKey w = b10574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10574 : (mixedCheck b10574 || distinguishes numericPairs b10574) = true := by
  rw [show mixedCheck b10574 = true from (numericMixedCheck_eq b10574).symm.trans (by decide +kernel : numericMixedCheck b10574 = true), Bool.true_or]

private theorem pass10574 : (mixedCheck b10574 || distinguishes numericPairs b10574 || distinguishes (singletonReturnSignature [32]) b10574) = true := by
  rw [baseline10574, Bool.true_or]

def b10575 : Bucket := ([7213, 382, 1527], [[9, 7, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10575 : b10575.2.all (fun w => decide (numericShortKey w = b10575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10575 : (mixedCheck b10575 || distinguishes numericPairs b10575) = true := by
  rw [show mixedCheck b10575 = true from (numericMixedCheck_eq b10575).symm.trans (by decide +kernel : numericMixedCheck b10575 = true), Bool.true_or]

private theorem pass10575 : (mixedCheck b10575 || distinguishes numericPairs b10575 || distinguishes (singletonReturnSignature [32]) b10575) = true := by
  rw [baseline10575, Bool.true_or]

def b10576 : Bucket := ([7214, 381, 1530], [[9, 6, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs10576 : b10576.2.all (fun w => decide (numericShortKey w = b10576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10576 : (mixedCheck b10576 || distinguishes numericPairs b10576) = true := by
  rw [show mixedCheck b10576 = true from (numericMixedCheck_eq b10576).symm.trans (by decide +kernel : numericMixedCheck b10576 = true), Bool.true_or]

private theorem pass10576 : (mixedCheck b10576 || distinguishes numericPairs b10576 || distinguishes (singletonReturnSignature [32]) b10576) = true := by
  rw [baseline10576, Bool.true_or]

def b10577 : Bucket := ([7220, 401, 1676], [[10, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10577 : b10577.2.all (fun w => decide (numericShortKey w = b10577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10577 : (mixedCheck b10577 || distinguishes numericPairs b10577) = true := by
  rw [show mixedCheck b10577 = true from (numericMixedCheck_eq b10577).symm.trans (by decide +kernel : numericMixedCheck b10577 = true), Bool.true_or]

private theorem pass10577 : (mixedCheck b10577 || distinguishes numericPairs b10577 || distinguishes (singletonReturnSignature [32]) b10577) = true := by
  rw [baseline10577, Bool.true_or]

def b10578 : Bucket := ([7220, 409, 1745], [[12, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10578 : b10578.2.all (fun w => decide (numericShortKey w = b10578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10578 : (mixedCheck b10578 || distinguishes numericPairs b10578) = true := by
  rw [show mixedCheck b10578 = true from (numericMixedCheck_eq b10578).symm.trans (by decide +kernel : numericMixedCheck b10578 = true), Bool.true_or]

private theorem pass10578 : (mixedCheck b10578 || distinguishes numericPairs b10578 || distinguishes (singletonReturnSignature [32]) b10578) = true := by
  rw [baseline10578, Bool.true_or]

def b10579 : Bucket := ([7221, 397, 1642], [[10, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10579 : b10579.2.all (fun w => decide (numericShortKey w = b10579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10579 : (mixedCheck b10579 || distinguishes numericPairs b10579) = true := by
  rw [show mixedCheck b10579 = true from (numericMixedCheck_eq b10579).symm.trans (by decide +kernel : numericMixedCheck b10579 = true), Bool.true_or]

private theorem pass10579 : (mixedCheck b10579 || distinguishes numericPairs b10579 || distinguishes (singletonReturnSignature [32]) b10579) = true := by
  rw [baseline10579, Bool.true_or]

def b10580 : Bucket := ([7222, 407, 1723], [[11, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10580 : b10580.2.all (fun w => decide (numericShortKey w = b10580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10580 : (mixedCheck b10580 || distinguishes numericPairs b10580) = true := by
  rw [show mixedCheck b10580 = true from (numericMixedCheck_eq b10580).symm.trans (by decide +kernel : numericMixedCheck b10580 = true), Bool.true_or]

private theorem pass10580 : (mixedCheck b10580 || distinguishes numericPairs b10580 || distinguishes (singletonReturnSignature [32]) b10580) = true := by
  rw [baseline10580, Bool.true_or]

def b10581 : Bucket := ([7229, 392, 1608], [[9, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10581 : b10581.2.all (fun w => decide (numericShortKey w = b10581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10581 : (mixedCheck b10581 || distinguishes numericPairs b10581) = true := by
  rw [show mixedCheck b10581 = true from (numericMixedCheck_eq b10581).symm.trans (by decide +kernel : numericMixedCheck b10581 = true), Bool.true_or]

private theorem pass10581 : (mixedCheck b10581 || distinguishes numericPairs b10581 || distinguishes (singletonReturnSignature [32]) b10581) = true := by
  rw [baseline10581, Bool.true_or]

def b10582 : Bucket := ([7231, 385, 1570], [[10, 6, 5, 5, 4, 2, 2, 1, 1, 1], [10, 7, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs10582 : b10582.2.all (fun w => decide (numericShortKey w = b10582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10582 : (mixedCheck b10582 || distinguishes numericPairs b10582) = true := by
  rw [show mixedCheck b10582 = true from (numericMixedCheck_eq b10582).symm.trans (by decide +kernel : numericMixedCheck b10582 = true), Bool.true_or]

private theorem pass10582 : (mixedCheck b10582 || distinguishes numericPairs b10582 || distinguishes (singletonReturnSignature [32]) b10582) = true := by
  rw [baseline10582, Bool.true_or]

def b10583 : Bucket := ([7232, 400, 1683], [[11, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10583 : b10583.2.all (fun w => decide (numericShortKey w = b10583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10583 : (mixedCheck b10583 || distinguishes numericPairs b10583) = true := by
  rw [show mixedCheck b10583 = true from (numericMixedCheck_eq b10583).symm.trans (by decide +kernel : numericMixedCheck b10583 = true), Bool.true_or]

private theorem pass10583 : (mixedCheck b10583 || distinguishes numericPairs b10583 || distinguishes (singletonReturnSignature [32]) b10583) = true := by
  rw [baseline10583, Bool.true_or]

def b10584 : Bucket := ([7235, 402, 1692], [[10, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10584 : b10584.2.all (fun w => decide (numericShortKey w = b10584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10584 : (mixedCheck b10584 || distinguishes numericPairs b10584) = true := by
  rw [show mixedCheck b10584 = true from (numericMixedCheck_eq b10584).symm.trans (by decide +kernel : numericMixedCheck b10584 = true), Bool.true_or]

private theorem pass10584 : (mixedCheck b10584 || distinguishes numericPairs b10584 || distinguishes (singletonReturnSignature [32]) b10584) = true := by
  rw [baseline10584, Bool.true_or]

def b10585 : Bucket := ([7236, 385, 1543], [[8, 7, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10585 : b10585.2.all (fun w => decide (numericShortKey w = b10585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10585 : (mixedCheck b10585 || distinguishes numericPairs b10585) = true := by
  rw [show mixedCheck b10585 = true from (numericMixedCheck_eq b10585).symm.trans (by decide +kernel : numericMixedCheck b10585 = true), Bool.true_or]

private theorem pass10585 : (mixedCheck b10585 || distinguishes numericPairs b10585 || distinguishes (singletonReturnSignature [32]) b10585) = true := by
  rw [baseline10585, Bool.true_or]

def b10586 : Bucket := ([7236, 400, 1677], [[10, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10586 : b10586.2.all (fun w => decide (numericShortKey w = b10586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10586 : (mixedCheck b10586 || distinguishes numericPairs b10586) = true := by
  rw [show mixedCheck b10586 = true from (numericMixedCheck_eq b10586).symm.trans (by decide +kernel : numericMixedCheck b10586 = true), Bool.true_or]

private theorem pass10586 : (mixedCheck b10586 || distinguishes numericPairs b10586 || distinguishes (singletonReturnSignature [32]) b10586) = true := by
  rw [baseline10586, Bool.true_or]

def b10587 : Bucket := ([7240, 388, 1582], [[9, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10587 : b10587.2.all (fun w => decide (numericShortKey w = b10587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10587 : (mixedCheck b10587 || distinguishes numericPairs b10587) = true := by
  rw [show mixedCheck b10587 = true from (numericMixedCheck_eq b10587).symm.trans (by decide +kernel : numericMixedCheck b10587 = true), Bool.true_or]

private theorem pass10587 : (mixedCheck b10587 || distinguishes numericPairs b10587 || distinguishes (singletonReturnSignature [32]) b10587) = true := by
  rw [baseline10587, Bool.true_or]

def b10588 : Bucket := ([7242, 395, 1628], [[9, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10588 : b10588.2.all (fun w => decide (numericShortKey w = b10588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10588 : (mixedCheck b10588 || distinguishes numericPairs b10588) = true := by
  rw [show mixedCheck b10588 = true from (numericMixedCheck_eq b10588).symm.trans (by decide +kernel : numericMixedCheck b10588 = true), Bool.true_or]

private theorem pass10588 : (mixedCheck b10588 || distinguishes numericPairs b10588 || distinguishes (singletonReturnSignature [32]) b10588) = true := by
  rw [baseline10588, Bool.true_or]

def b10589 : Bucket := ([7247, 381, 1535], [[9, 7, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs10589 : b10589.2.all (fun w => decide (numericShortKey w = b10589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10589 : (mixedCheck b10589 || distinguishes numericPairs b10589) = true := by
  rw [show mixedCheck b10589 = true from (numericMixedCheck_eq b10589).symm.trans (by decide +kernel : numericMixedCheck b10589 = true), Bool.true_or]

private theorem pass10589 : (mixedCheck b10589 || distinguishes numericPairs b10589 || distinguishes (singletonReturnSignature [32]) b10589) = true := by
  rw [baseline10589, Bool.true_or]

def b10590 : Bucket := ([7247, 392, 1607], [[9, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10590 : b10590.2.all (fun w => decide (numericShortKey w = b10590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10590 : (mixedCheck b10590 || distinguishes numericPairs b10590) = true := by
  rw [show mixedCheck b10590 = true from (numericMixedCheck_eq b10590).symm.trans (by decide +kernel : numericMixedCheck b10590 = true), Bool.true_or]

private theorem pass10590 : (mixedCheck b10590 || distinguishes numericPairs b10590 || distinguishes (singletonReturnSignature [32]) b10590) = true := by
  rw [baseline10590, Bool.true_or]

def b10591 : Bucket := ([7247, 400, 1669], [[9, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10591 : b10591.2.all (fun w => decide (numericShortKey w = b10591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10591 : (mixedCheck b10591 || distinguishes numericPairs b10591) = true := by
  rw [show mixedCheck b10591 = true from (numericMixedCheck_eq b10591).symm.trans (by decide +kernel : numericMixedCheck b10591 = true), Bool.true_or]

private theorem pass10591 : (mixedCheck b10591 || distinguishes numericPairs b10591 || distinguishes (singletonReturnSignature [32]) b10591) = true := by
  rw [baseline10591, Bool.true_or]

def b10592 : Bucket := ([7250, 407, 1727], [[11, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10592 : b10592.2.all (fun w => decide (numericShortKey w = b10592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10592 : (mixedCheck b10592 || distinguishes numericPairs b10592) = true := by
  rw [show mixedCheck b10592 = true from (numericMixedCheck_eq b10592).symm.trans (by decide +kernel : numericMixedCheck b10592 = true), Bool.true_or]

private theorem pass10592 : (mixedCheck b10592 || distinguishes numericPairs b10592 || distinguishes (singletonReturnSignature [32]) b10592) = true := by
  rw [baseline10592, Bool.true_or]

def b10593 : Bucket := ([7253, 398, 1667], [[11, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10593 : b10593.2.all (fun w => decide (numericShortKey w = b10593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10593 : (mixedCheck b10593 || distinguishes numericPairs b10593) = true := by
  rw [show mixedCheck b10593 = true from (numericMixedCheck_eq b10593).symm.trans (by decide +kernel : numericMixedCheck b10593 = true), Bool.true_or]

private theorem pass10593 : (mixedCheck b10593 || distinguishes numericPairs b10593 || distinguishes (singletonReturnSignature [32]) b10593) = true := by
  rw [baseline10593, Bool.true_or]

def b10594 : Bucket := ([7254, 387, 1585], [[10, 6, 6, 4, 4, 2, 2, 1, 1, 1], [10, 7, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs10594 : b10594.2.all (fun w => decide (numericShortKey w = b10594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10594 : (mixedCheck b10594 || distinguishes numericPairs b10594) = true := by
  rw [show mixedCheck b10594 = true from (numericMixedCheck_eq b10594).symm.trans (by decide +kernel : numericMixedCheck b10594 = true), Bool.true_or]

private theorem pass10594 : (mixedCheck b10594 || distinguishes numericPairs b10594 || distinguishes (singletonReturnSignature [32]) b10594) = true := by
  rw [baseline10594, Bool.true_or]

def b10595 : Bucket := ([7256, 397, 1653], [[9, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10595 : b10595.2.all (fun w => decide (numericShortKey w = b10595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10595 : (mixedCheck b10595 || distinguishes numericPairs b10595) = true := by
  rw [show mixedCheck b10595 = true from (numericMixedCheck_eq b10595).symm.trans (by decide +kernel : numericMixedCheck b10595 = true), Bool.true_or]

private theorem pass10595 : (mixedCheck b10595 || distinguishes numericPairs b10595 || distinguishes (singletonReturnSignature [32]) b10595) = true := by
  rw [baseline10595, Bool.true_or]

def b10596 : Bucket := ([7257, 412, 1755], [[12, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10596 : b10596.2.all (fun w => decide (numericShortKey w = b10596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10596 : (mixedCheck b10596 || distinguishes numericPairs b10596) = true := by
  rw [show mixedCheck b10596 = true from (numericMixedCheck_eq b10596).symm.trans (by decide +kernel : numericMixedCheck b10596 = true), Bool.true_or]

private theorem pass10596 : (mixedCheck b10596 || distinguishes numericPairs b10596 || distinguishes (singletonReturnSignature [32]) b10596) = true := by
  rw [baseline10596, Bool.true_or]

def b10597 : Bucket := ([7259, 400, 1673], [[9, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10597 : b10597.2.all (fun w => decide (numericShortKey w = b10597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10597 : (mixedCheck b10597 || distinguishes numericPairs b10597) = true := by
  rw [show mixedCheck b10597 = true from (numericMixedCheck_eq b10597).symm.trans (by decide +kernel : numericMixedCheck b10597 = true), Bool.true_or]

private theorem pass10597 : (mixedCheck b10597 || distinguishes numericPairs b10597 || distinguishes (singletonReturnSignature [32]) b10597) = true := by
  rw [baseline10597, Bool.true_or]

def b10598 : Bucket := ([7260, 385, 1566], [[9, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10598 : b10598.2.all (fun w => decide (numericShortKey w = b10598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10598 : (mixedCheck b10598 || distinguishes numericPairs b10598) = true := by
  rw [show mixedCheck b10598 = true from (numericMixedCheck_eq b10598).symm.trans (by decide +kernel : numericMixedCheck b10598 = true), Bool.true_or]

private theorem pass10598 : (mixedCheck b10598 || distinguishes numericPairs b10598 || distinguishes (singletonReturnSignature [32]) b10598) = true := by
  rw [baseline10598, Bool.true_or]

def b10599 : Bucket := ([7262, 396, 1649], [[9, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10599 : b10599.2.all (fun w => decide (numericShortKey w = b10599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10599 : (mixedCheck b10599 || distinguishes numericPairs b10599) = true := by
  rw [show mixedCheck b10599 = true from (numericMixedCheck_eq b10599).symm.trans (by decide +kernel : numericMixedCheck b10599 = true), Bool.true_or]

private theorem pass10599 : (mixedCheck b10599 || distinguishes numericPairs b10599 || distinguishes (singletonReturnSignature [32]) b10599) = true := by
  rw [baseline10599, Bool.true_or]

def b10600 : Bucket := ([7266, 397, 1643], [[10, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10600 : b10600.2.all (fun w => decide (numericShortKey w = b10600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10600 : (mixedCheck b10600 || distinguishes numericPairs b10600) = true := by
  rw [show mixedCheck b10600 = true from (numericMixedCheck_eq b10600).symm.trans (by decide +kernel : numericMixedCheck b10600 = true), Bool.true_or]

private theorem pass10600 : (mixedCheck b10600 || distinguishes numericPairs b10600 || distinguishes (singletonReturnSignature [32]) b10600) = true := by
  rw [baseline10600, Bool.true_or]

def b10601 : Bucket := ([7270, 389, 1574], [[8, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10601 : b10601.2.all (fun w => decide (numericShortKey w = b10601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10601 : (mixedCheck b10601 || distinguishes numericPairs b10601) = true := by
  rw [show mixedCheck b10601 = true from (numericMixedCheck_eq b10601).symm.trans (by decide +kernel : numericMixedCheck b10601 = true), Bool.true_or]

private theorem pass10601 : (mixedCheck b10601 || distinguishes numericPairs b10601 || distinguishes (singletonReturnSignature [32]) b10601) = true := by
  rw [baseline10601, Bool.true_or]

def b10602 : Bucket := ([7271, 396, 1646], [[10, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10602 : b10602.2.all (fun w => decide (numericShortKey w = b10602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10602 : (mixedCheck b10602 || distinguishes numericPairs b10602) = true := by
  rw [show mixedCheck b10602 = true from (numericMixedCheck_eq b10602).symm.trans (by decide +kernel : numericMixedCheck b10602 = true), Bool.true_or]

private theorem pass10602 : (mixedCheck b10602 || distinguishes numericPairs b10602 || distinguishes (singletonReturnSignature [32]) b10602) = true := by
  rw [baseline10602, Bool.true_or]

def b10603 : Bucket := ([7274, 387, 1567], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10603 : b10603.2.all (fun w => decide (numericShortKey w = b10603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10603 : (mixedCheck b10603 || distinguishes numericPairs b10603) = true := by
  rw [show mixedCheck b10603 = true from (numericMixedCheck_eq b10603).symm.trans (by decide +kernel : numericMixedCheck b10603 = true), Bool.true_or]

private theorem pass10603 : (mixedCheck b10603 || distinguishes numericPairs b10603 || distinguishes (singletonReturnSignature [32]) b10603) = true := by
  rw [baseline10603, Bool.true_or]

def b10604 : Bucket := ([7277, 396, 1648], [[10, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10604 : b10604.2.all (fun w => decide (numericShortKey w = b10604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10604 : (mixedCheck b10604 || distinguishes numericPairs b10604) = true := by
  rw [show mixedCheck b10604 = true from (numericMixedCheck_eq b10604).symm.trans (by decide +kernel : numericMixedCheck b10604 = true), Bool.true_or]

private theorem pass10604 : (mixedCheck b10604 || distinguishes numericPairs b10604 || distinguishes (singletonReturnSignature [32]) b10604) = true := by
  rw [baseline10604, Bool.true_or]

def b10605 : Bucket := ([7278, 382, 1534], [[9, 7, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs10605 : b10605.2.all (fun w => decide (numericShortKey w = b10605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10605 : (mixedCheck b10605 || distinguishes numericPairs b10605) = true := by
  rw [show mixedCheck b10605 = true from (numericMixedCheck_eq b10605).symm.trans (by decide +kernel : numericMixedCheck b10605 = true), Bool.true_or]

private theorem pass10605 : (mixedCheck b10605 || distinguishes numericPairs b10605 || distinguishes (singletonReturnSignature [32]) b10605) = true := by
  rw [baseline10605, Bool.true_or]

def b10606 : Bucket := ([7283, 390, 1591], [[8, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10606 : b10606.2.all (fun w => decide (numericShortKey w = b10606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10606 : (mixedCheck b10606 || distinguishes numericPairs b10606) = true := by
  rw [show mixedCheck b10606 = true from (numericMixedCheck_eq b10606).symm.trans (by decide +kernel : numericMixedCheck b10606 = true), Bool.true_or]

private theorem pass10606 : (mixedCheck b10606 || distinguishes numericPairs b10606 || distinguishes (singletonReturnSignature [32]) b10606) = true := by
  rw [baseline10606, Bool.true_or]

def b10607 : Bucket := ([7284, 403, 1684], [[11, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10607 : b10607.2.all (fun w => decide (numericShortKey w = b10607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10607 : (mixedCheck b10607 || distinguishes numericPairs b10607) = true := by
  rw [show mixedCheck b10607 = true from (numericMixedCheck_eq b10607).symm.trans (by decide +kernel : numericMixedCheck b10607 = true), Bool.true_or]

private theorem pass10607 : (mixedCheck b10607 || distinguishes numericPairs b10607 || distinguishes (singletonReturnSignature [32]) b10607) = true := by
  rw [baseline10607, Bool.true_or]

def b10608 : Bucket := ([7286, 396, 1646], [[10, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10608 : b10608.2.all (fun w => decide (numericShortKey w = b10608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10608 : (mixedCheck b10608 || distinguishes numericPairs b10608) = true := by
  rw [show mixedCheck b10608 = true from (numericMixedCheck_eq b10608).symm.trans (by decide +kernel : numericMixedCheck b10608 = true), Bool.true_or]

private theorem pass10608 : (mixedCheck b10608 || distinguishes numericPairs b10608 || distinguishes (singletonReturnSignature [32]) b10608) = true := by
  rw [baseline10608, Bool.true_or]

def b10609 : Bucket := ([7289, 395, 1635], [[9, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10609 : b10609.2.all (fun w => decide (numericShortKey w = b10609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10609 : (mixedCheck b10609 || distinguishes numericPairs b10609) = true := by
  rw [show mixedCheck b10609 = true from (numericMixedCheck_eq b10609).symm.trans (by decide +kernel : numericMixedCheck b10609 = true), Bool.true_or]

private theorem pass10609 : (mixedCheck b10609 || distinguishes numericPairs b10609 || distinguishes (singletonReturnSignature [32]) b10609) = true := by
  rw [baseline10609, Bool.true_or]

def b10610 : Bucket := ([7289, 396, 1649], [[9, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10610 : b10610.2.all (fun w => decide (numericShortKey w = b10610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10610 : (mixedCheck b10610 || distinguishes numericPairs b10610) = true := by
  rw [show mixedCheck b10610 = true from (numericMixedCheck_eq b10610).symm.trans (by decide +kernel : numericMixedCheck b10610 = true), Bool.true_or]

private theorem pass10610 : (mixedCheck b10610 || distinguishes numericPairs b10610 || distinguishes (singletonReturnSignature [32]) b10610) = true := by
  rw [baseline10610, Bool.true_or]

def b10611 : Bucket := ([7291, 383, 1539], [[9, 6, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs10611 : b10611.2.all (fun w => decide (numericShortKey w = b10611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10611 : (mixedCheck b10611 || distinguishes numericPairs b10611) = true := by
  rw [show mixedCheck b10611 = true from (numericMixedCheck_eq b10611).symm.trans (by decide +kernel : numericMixedCheck b10611 = true), Bool.true_or]

private theorem pass10611 : (mixedCheck b10611 || distinguishes numericPairs b10611 || distinguishes (singletonReturnSignature [32]) b10611) = true := by
  rw [baseline10611, Bool.true_or]

def b10612 : Bucket := ([7291, 383, 1543], [[9, 6, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10612 : b10612.2.all (fun w => decide (numericShortKey w = b10612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10612 : (mixedCheck b10612 || distinguishes numericPairs b10612) = true := by
  rw [show mixedCheck b10612 = true from (numericMixedCheck_eq b10612).symm.trans (by decide +kernel : numericMixedCheck b10612 = true), Bool.true_or]

private theorem pass10612 : (mixedCheck b10612 || distinguishes numericPairs b10612 || distinguishes (singletonReturnSignature [32]) b10612) = true := by
  rw [baseline10612, Bool.true_or]

def b10613 : Bucket := ([7292, 386, 1567], [[9, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10613 : b10613.2.all (fun w => decide (numericShortKey w = b10613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10613 : (mixedCheck b10613 || distinguishes numericPairs b10613) = true := by
  rw [show mixedCheck b10613 = true from (numericMixedCheck_eq b10613).symm.trans (by decide +kernel : numericMixedCheck b10613 = true), Bool.true_or]

private theorem pass10613 : (mixedCheck b10613 || distinguishes numericPairs b10613 || distinguishes (singletonReturnSignature [32]) b10613) = true := by
  rw [baseline10613, Bool.true_or]

def b10614 : Bucket := ([7297, 392, 1610], [[10, 7, 6, 4, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs10614 : b10614.2.all (fun w => decide (numericShortKey w = b10614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10614 : (mixedCheck b10614 || distinguishes numericPairs b10614) = true := by
  rw [show mixedCheck b10614 = true from (numericMixedCheck_eq b10614).symm.trans (by decide +kernel : numericMixedCheck b10614 = true), Bool.true_or]

private theorem pass10614 : (mixedCheck b10614 || distinguishes numericPairs b10614 || distinguishes (singletonReturnSignature [32]) b10614) = true := by
  rw [baseline10614, Bool.true_or]

def b10615 : Bucket := ([7302, 400, 1667], [[11, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10615 : b10615.2.all (fun w => decide (numericShortKey w = b10615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10615 : (mixedCheck b10615 || distinguishes numericPairs b10615) = true := by
  rw [show mixedCheck b10615 = true from (numericMixedCheck_eq b10615).symm.trans (by decide +kernel : numericMixedCheck b10615 = true), Bool.true_or]

private theorem pass10615 : (mixedCheck b10615 || distinguishes numericPairs b10615 || distinguishes (singletonReturnSignature [32]) b10615) = true := by
  rw [baseline10615, Bool.true_or]

def b10616 : Bucket := ([7304, 412, 1760], [[12, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10616 : b10616.2.all (fun w => decide (numericShortKey w = b10616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10616 : (mixedCheck b10616 || distinguishes numericPairs b10616) = true := by
  rw [show mixedCheck b10616 = true from (numericMixedCheck_eq b10616).symm.trans (by decide +kernel : numericMixedCheck b10616 = true), Bool.true_or]

private theorem pass10616 : (mixedCheck b10616 || distinguishes numericPairs b10616 || distinguishes (singletonReturnSignature [32]) b10616) = true := by
  rw [baseline10616, Bool.true_or]

def b10617 : Bucket := ([7305, 395, 1644], [[10, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10617 : b10617.2.all (fun w => decide (numericShortKey w = b10617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10617 : (mixedCheck b10617 || distinguishes numericPairs b10617) = true := by
  rw [show mixedCheck b10617 = true from (numericMixedCheck_eq b10617).symm.trans (by decide +kernel : numericMixedCheck b10617 = true), Bool.true_or]

private theorem pass10617 : (mixedCheck b10617 || distinguishes numericPairs b10617 || distinguishes (singletonReturnSignature [32]) b10617) = true := by
  rw [baseline10617, Bool.true_or]

def b10618 : Bucket := ([7305, 408, 1734], [[11, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10618 : b10618.2.all (fun w => decide (numericShortKey w = b10618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10618 : (mixedCheck b10618 || distinguishes numericPairs b10618) = true := by
  rw [show mixedCheck b10618 = true from (numericMixedCheck_eq b10618).symm.trans (by decide +kernel : numericMixedCheck b10618 = true), Bool.true_or]

private theorem pass10618 : (mixedCheck b10618 || distinguishes numericPairs b10618 || distinguishes (singletonReturnSignature [32]) b10618) = true := by
  rw [baseline10618, Bool.true_or]

def b10619 : Bucket := ([7305, 409, 1737], [[12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10619 : b10619.2.all (fun w => decide (numericShortKey w = b10619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10619 : (mixedCheck b10619 || distinguishes numericPairs b10619) = true := by
  rw [show mixedCheck b10619 = true from (numericMixedCheck_eq b10619).symm.trans (by decide +kernel : numericMixedCheck b10619 = true), Bool.true_or]

private theorem pass10619 : (mixedCheck b10619 || distinguishes numericPairs b10619 || distinguishes (singletonReturnSignature [32]) b10619) = true := by
  rw [baseline10619, Bool.true_or]

def b10620 : Bucket := ([7307, 401, 1675], [[9, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10620 : b10620.2.all (fun w => decide (numericShortKey w = b10620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10620 : (mixedCheck b10620 || distinguishes numericPairs b10620) = true := by
  rw [show mixedCheck b10620 = true from (numericMixedCheck_eq b10620).symm.trans (by decide +kernel : numericMixedCheck b10620 = true), Bool.true_or]

private theorem pass10620 : (mixedCheck b10620 || distinguishes numericPairs b10620 || distinguishes (singletonReturnSignature [32]) b10620) = true := by
  rw [baseline10620, Bool.true_or]

def b10621 : Bucket := ([7310, 393, 1625], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10621 : b10621.2.all (fun w => decide (numericShortKey w = b10621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10621 : (mixedCheck b10621 || distinguishes numericPairs b10621) = true := by
  rw [show mixedCheck b10621 = true from (numericMixedCheck_eq b10621).symm.trans (by decide +kernel : numericMixedCheck b10621 = true), Bool.true_or]

private theorem pass10621 : (mixedCheck b10621 || distinguishes numericPairs b10621 || distinguishes (singletonReturnSignature [32]) b10621) = true := by
  rw [baseline10621, Bool.true_or]

def b10622 : Bucket := ([7311, 385, 1555], [[9, 8, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs10622 : b10622.2.all (fun w => decide (numericShortKey w = b10622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10622 : (mixedCheck b10622 || distinguishes numericPairs b10622) = true := by
  rw [show mixedCheck b10622 = true from (numericMixedCheck_eq b10622).symm.trans (by decide +kernel : numericMixedCheck b10622 = true), Bool.true_or]

private theorem pass10622 : (mixedCheck b10622 || distinguishes numericPairs b10622 || distinguishes (singletonReturnSignature [32]) b10622) = true := by
  rw [baseline10622, Bool.true_or]

def b10623 : Bucket := ([7311, 393, 1607], [[10, 7, 5, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10623 : b10623.2.all (fun w => decide (numericShortKey w = b10623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10623 : (mixedCheck b10623 || distinguishes numericPairs b10623) = true := by
  rw [show mixedCheck b10623 = true from (numericMixedCheck_eq b10623).symm.trans (by decide +kernel : numericMixedCheck b10623 = true), Bool.true_or]

private theorem pass10623 : (mixedCheck b10623 || distinguishes numericPairs b10623 || distinguishes (singletonReturnSignature [32]) b10623) = true := by
  rw [baseline10623, Bool.true_or]

def chunk82 : List Bucket := [b10496, b10497, b10498, b10499, b10500, b10501, b10502, b10503, b10504, b10505, b10506, b10507, b10508, b10509, b10510, b10511, b10512, b10513, b10514, b10515, b10516, b10517, b10518, b10519, b10520, b10521, b10522, b10523, b10524, b10525, b10526, b10527, b10528, b10529, b10530, b10531, b10532, b10533, b10534, b10535, b10536, b10537, b10538, b10539, b10540, b10541, b10542, b10543, b10544, b10545, b10546, b10547, b10548, b10549, b10550, b10551, b10552, b10553, b10554, b10555, b10556, b10557, b10558, b10559, b10560, b10561, b10562, b10563, b10564, b10565, b10566, b10567, b10568, b10569, b10570, b10571, b10572, b10573, b10574, b10575, b10576, b10577, b10578, b10579, b10580, b10581, b10582, b10583, b10584, b10585, b10586, b10587, b10588, b10589, b10590, b10591, b10592, b10593, b10594, b10595, b10596, b10597, b10598, b10599, b10600, b10601, b10602, b10603, b10604, b10605, b10606, b10607, b10608, b10609, b10610, b10611, b10612, b10613, b10614, b10615, b10616, b10617, b10618, b10619, b10620, b10621, b10622, b10623]

theorem chunk82_checks : chunk82.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk82, List.all_cons, List.all_nil, Bool.true_and, pass10496, pass10497, pass10498, pass10499, pass10500, pass10501, pass10502, pass10503, pass10504, pass10505, pass10506, pass10507, pass10508, pass10509, pass10510, pass10511, pass10512, pass10513, pass10514, pass10515, pass10516, pass10517, pass10518, pass10519, pass10520, pass10521, pass10522, pass10523, pass10524, pass10525, pass10526, pass10527, pass10528, pass10529, pass10530, pass10531, pass10532, pass10533, pass10534, pass10535, pass10536, pass10537, pass10538, pass10539, pass10540, pass10541, pass10542, pass10543, pass10544, pass10545, pass10546, pass10547, pass10548, pass10549, pass10550, pass10551, pass10552, pass10553, pass10554, pass10555, pass10556, pass10557, pass10558, pass10559, pass10560, pass10561, pass10562, pass10563, pass10564, pass10565, pass10566, pass10567, pass10568, pass10569, pass10570, pass10571, pass10572, pass10573, pass10574, pass10575, pass10576, pass10577, pass10578, pass10579, pass10580, pass10581, pass10582, pass10583, pass10584, pass10585, pass10586, pass10587, pass10588, pass10589, pass10590, pass10591, pass10592, pass10593, pass10594, pass10595, pass10596, pass10597, pass10598, pass10599, pass10600, pass10601, pass10602, pass10603, pass10604, pass10605, pass10606, pass10607, pass10608, pass10609, pass10610, pass10611, pass10612, pass10613, pass10614, pass10615, pass10616, pass10617, pass10618, pass10619, pass10620, pass10621, pass10622, pass10623]

theorem chunk82_keys : chunk82.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk82, List.all_cons, List.all_nil, Bool.true_and, hs10496, hs10497, hs10498, hs10499, hs10500, hs10501, hs10502, hs10503, hs10504, hs10505, hs10506, hs10507, hs10508, hs10509, hs10510, hs10511, hs10512, hs10513, hs10514, hs10515, hs10516, hs10517, hs10518, hs10519, hs10520, hs10521, hs10522, hs10523, hs10524, hs10525, hs10526, hs10527, hs10528, hs10529, hs10530, hs10531, hs10532, hs10533, hs10534, hs10535, hs10536, hs10537, hs10538, hs10539, hs10540, hs10541, hs10542, hs10543, hs10544, hs10545, hs10546, hs10547, hs10548, hs10549, hs10550, hs10551, hs10552, hs10553, hs10554, hs10555, hs10556, hs10557, hs10558, hs10559, hs10560, hs10561, hs10562, hs10563, hs10564, hs10565, hs10566, hs10567, hs10568, hs10569, hs10570, hs10571, hs10572, hs10573, hs10574, hs10575, hs10576, hs10577, hs10578, hs10579, hs10580, hs10581, hs10582, hs10583, hs10584, hs10585, hs10586, hs10587, hs10588, hs10589, hs10590, hs10591, hs10592, hs10593, hs10594, hs10595, hs10596, hs10597, hs10598, hs10599, hs10600, hs10601, hs10602, hs10603, hs10604, hs10605, hs10606, hs10607, hs10608, hs10609, hs10610, hs10611, hs10612, hs10613, hs10614, hs10615, hs10616, hs10617, hs10618, hs10619, hs10620, hs10621, hs10622, hs10623]

end AllDiagrams.NumericCompact37
