import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10112 : Bucket := ([6599, 386, 1549], [[9, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10112 : b10112.2.all (fun w => decide (numericShortKey w = b10112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10112 : (mixedCheck b10112 || distinguishes numericPairs b10112) = true := by
  rw [show mixedCheck b10112 = true from (numericMixedCheck_eq b10112).symm.trans (by decide +kernel : numericMixedCheck b10112 = true), Bool.true_or]

private theorem pass10112 : (mixedCheck b10112 || distinguishes numericPairs b10112 || distinguishes (singletonReturnSignature [32]) b10112) = true := by
  rw [baseline10112, Bool.true_or]

def b10113 : Bucket := ([6599, 406, 1667], [[10, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10113 : b10113.2.all (fun w => decide (numericShortKey w = b10113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10113 : (mixedCheck b10113 || distinguishes numericPairs b10113) = true := by
  rw [show mixedCheck b10113 = true from (numericMixedCheck_eq b10113).symm.trans (by decide +kernel : numericMixedCheck b10113 = true), Bool.true_or]

private theorem pass10113 : (mixedCheck b10113 || distinguishes numericPairs b10113 || distinguishes (singletonReturnSignature [32]) b10113) = true := by
  rw [baseline10113, Bool.true_or]

def b10114 : Bucket := ([6600, 399, 1620], [[9, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10114 : b10114.2.all (fun w => decide (numericShortKey w = b10114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10114 : (mixedCheck b10114 || distinguishes numericPairs b10114) = true := by
  rw [show mixedCheck b10114 = true from (numericMixedCheck_eq b10114).symm.trans (by decide +kernel : numericMixedCheck b10114 = true), Bool.true_or]

private theorem pass10114 : (mixedCheck b10114 || distinguishes numericPairs b10114 || distinguishes (singletonReturnSignature [32]) b10114) = true := by
  rw [baseline10114, Bool.true_or]

def b10115 : Bucket := ([6602, 382, 1506], [[7, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10115 : b10115.2.all (fun w => decide (numericShortKey w = b10115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10115 : (mixedCheck b10115 || distinguishes numericPairs b10115) = true := by
  rw [show mixedCheck b10115 = true from (numericMixedCheck_eq b10115).symm.trans (by decide +kernel : numericMixedCheck b10115 = true), Bool.true_or]

private theorem pass10115 : (mixedCheck b10115 || distinguishes numericPairs b10115 || distinguishes (singletonReturnSignature [32]) b10115) = true := by
  rw [baseline10115, Bool.true_or]

def b10116 : Bucket := ([6602, 398, 1619], [[9, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10116 : b10116.2.all (fun w => decide (numericShortKey w = b10116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10116 : (mixedCheck b10116 || distinguishes numericPairs b10116) = true := by
  rw [show mixedCheck b10116 = true from (numericMixedCheck_eq b10116).symm.trans (by decide +kernel : numericMixedCheck b10116 = true), Bool.true_or]

private theorem pass10116 : (mixedCheck b10116 || distinguishes numericPairs b10116 || distinguishes (singletonReturnSignature [32]) b10116) = true := by
  rw [baseline10116, Bool.true_or]

def b10117 : Bucket := ([6605, 377, 1481], [[8, 6, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10117 : b10117.2.all (fun w => decide (numericShortKey w = b10117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10117 : (mixedCheck b10117 || distinguishes numericPairs b10117) = true := by
  rw [show mixedCheck b10117 = true from (numericMixedCheck_eq b10117).symm.trans (by decide +kernel : numericMixedCheck b10117 = true), Bool.true_or]

private theorem pass10117 : (mixedCheck b10117 || distinguishes numericPairs b10117 || distinguishes (singletonReturnSignature [32]) b10117) = true := by
  rw [baseline10117, Bool.true_or]

def b10118 : Bucket := ([6605, 385, 1544], [[9, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs10118 : b10118.2.all (fun w => decide (numericShortKey w = b10118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10118 : (mixedCheck b10118 || distinguishes numericPairs b10118) = true := by
  rw [show mixedCheck b10118 = true from (numericMixedCheck_eq b10118).symm.trans (by decide +kernel : numericMixedCheck b10118 = true), Bool.true_or]

private theorem pass10118 : (mixedCheck b10118 || distinguishes numericPairs b10118 || distinguishes (singletonReturnSignature [32]) b10118) = true := by
  rw [baseline10118, Bool.true_or]

def b10119 : Bucket := ([6606, 372, 1440], [[9, 7, 5, 4, 4, 3, 3, 1, 1], [9, 7, 7, 5, 3, 2, 2, 1, 1]])

private theorem hs10119 : b10119.2.all (fun w => decide (numericShortKey w = b10119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10119 : (mixedCheck b10119 || distinguishes numericPairs b10119) = true := by
  rw [show mixedCheck b10119 = true from (numericMixedCheck_eq b10119).symm.trans (by decide +kernel : numericMixedCheck b10119 = true), Bool.true_or]

private theorem pass10119 : (mixedCheck b10119 || distinguishes numericPairs b10119 || distinguishes (singletonReturnSignature [32]) b10119) = true := by
  rw [baseline10119, Bool.true_or]

def b10120 : Bucket := ([6608, 375, 1463], [[9, 7, 5, 5, 4, 2, 2, 2, 1], [9, 8, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs10120 : b10120.2.all (fun w => decide (numericShortKey w = b10120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10120 : (mixedCheck b10120 || distinguishes numericPairs b10120) = true := by
  rw [show mixedCheck b10120 = true from (numericMixedCheck_eq b10120).symm.trans (by decide +kernel : numericMixedCheck b10120 = true), Bool.true_or]

private theorem pass10120 : (mixedCheck b10120 || distinguishes numericPairs b10120 || distinguishes (singletonReturnSignature [32]) b10120) = true := by
  rw [baseline10120, Bool.true_or]

def b10121 : Bucket := ([6608, 381, 1511], [[9, 8, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs10121 : b10121.2.all (fun w => decide (numericShortKey w = b10121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10121 : (mixedCheck b10121 || distinguishes numericPairs b10121) = true := by
  rw [show mixedCheck b10121 = true from (numericMixedCheck_eq b10121).symm.trans (by decide +kernel : numericMixedCheck b10121 = true), Bool.true_or]

private theorem pass10121 : (mixedCheck b10121 || distinguishes numericPairs b10121 || distinguishes (singletonReturnSignature [32]) b10121) = true := by
  rw [baseline10121, Bool.true_or]

def b10122 : Bucket := ([6609, 391, 1598], [[10, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs10122 : b10122.2.all (fun w => decide (numericShortKey w = b10122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10122 : (mixedCheck b10122 || distinguishes numericPairs b10122) = true := by
  rw [show mixedCheck b10122 = true from (numericMixedCheck_eq b10122).symm.trans (by decide +kernel : numericMixedCheck b10122 = true), Bool.true_or]

private theorem pass10122 : (mixedCheck b10122 || distinguishes numericPairs b10122 || distinguishes (singletonReturnSignature [32]) b10122) = true := by
  rw [baseline10122, Bool.true_or]

def b10123 : Bucket := ([6611, 381, 1508], [[8, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10123 : b10123.2.all (fun w => decide (numericShortKey w = b10123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10123 : (mixedCheck b10123 || distinguishes numericPairs b10123) = true := by
  rw [show mixedCheck b10123 = true from (numericMixedCheck_eq b10123).symm.trans (by decide +kernel : numericMixedCheck b10123 = true), Bool.true_or]

private theorem pass10123 : (mixedCheck b10123 || distinguishes numericPairs b10123 || distinguishes (singletonReturnSignature [32]) b10123) = true := by
  rw [baseline10123, Bool.true_or]

def b10124 : Bucket := ([6616, 406, 1694], [[11, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10124 : b10124.2.all (fun w => decide (numericShortKey w = b10124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10124 : (mixedCheck b10124 || distinguishes numericPairs b10124) = true := by
  rw [show mixedCheck b10124 = true from (numericMixedCheck_eq b10124).symm.trans (by decide +kernel : numericMixedCheck b10124 = true), Bool.true_or]

private theorem pass10124 : (mixedCheck b10124 || distinguishes numericPairs b10124 || distinguishes (singletonReturnSignature [32]) b10124) = true := by
  rw [baseline10124, Bool.true_or]

def b10125 : Bucket := ([6618, 379, 1487], [[8, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10125 : b10125.2.all (fun w => decide (numericShortKey w = b10125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10125 : (mixedCheck b10125 || distinguishes numericPairs b10125) = true := by
  rw [show mixedCheck b10125 = true from (numericMixedCheck_eq b10125).symm.trans (by decide +kernel : numericMixedCheck b10125 = true), Bool.true_or]

private theorem pass10125 : (mixedCheck b10125 || distinguishes numericPairs b10125 || distinguishes (singletonReturnSignature [32]) b10125) = true := by
  rw [baseline10125, Bool.true_or]

def b10126 : Bucket := ([6619, 376, 1475], [[9, 7, 7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs10126 : b10126.2.all (fun w => decide (numericShortKey w = b10126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10126 : (mixedCheck b10126 || distinguishes numericPairs b10126) = true := by
  rw [show mixedCheck b10126 = true from (numericMixedCheck_eq b10126).symm.trans (by decide +kernel : numericMixedCheck b10126 = true), Bool.true_or]

private theorem pass10126 : (mixedCheck b10126 || distinguishes numericPairs b10126 || distinguishes (singletonReturnSignature [32]) b10126) = true := by
  rw [baseline10126, Bool.true_or]

def b10127 : Bucket := ([6620, 391, 1559], [[9, 8, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10127 : b10127.2.all (fun w => decide (numericShortKey w = b10127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10127 : (mixedCheck b10127 || distinguishes numericPairs b10127) = true := by
  rw [show mixedCheck b10127 = true from (numericMixedCheck_eq b10127).symm.trans (by decide +kernel : numericMixedCheck b10127 = true), Bool.true_or]

private theorem pass10127 : (mixedCheck b10127 || distinguishes numericPairs b10127 || distinguishes (singletonReturnSignature [32]) b10127) = true := by
  rw [baseline10127, Bool.true_or]

def b10128 : Bucket := ([6621, 388, 1563], [[9, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10128 : b10128.2.all (fun w => decide (numericShortKey w = b10128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10128 : (mixedCheck b10128 || distinguishes numericPairs b10128) = true := by
  rw [show mixedCheck b10128 = true from (numericMixedCheck_eq b10128).symm.trans (by decide +kernel : numericMixedCheck b10128 = true), Bool.true_or]

private theorem pass10128 : (mixedCheck b10128 || distinguishes numericPairs b10128 || distinguishes (singletonReturnSignature [32]) b10128) = true := by
  rw [baseline10128, Bool.true_or]

def b10129 : Bucket := ([6622, 397, 1642], [[11, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10129 : b10129.2.all (fun w => decide (numericShortKey w = b10129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10129 : (mixedCheck b10129 || distinguishes numericPairs b10129) = true := by
  rw [show mixedCheck b10129 = true from (numericMixedCheck_eq b10129).symm.trans (by decide +kernel : numericMixedCheck b10129 = true), Bool.true_or]

private theorem pass10129 : (mixedCheck b10129 || distinguishes numericPairs b10129 || distinguishes (singletonReturnSignature [32]) b10129) = true := by
  rw [baseline10129, Bool.true_or]

def b10130 : Bucket := ([6623, 390, 1551], [[8, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10130 : b10130.2.all (fun w => decide (numericShortKey w = b10130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10130 : (mixedCheck b10130 || distinguishes numericPairs b10130) = true := by
  rw [show mixedCheck b10130 = true from (numericMixedCheck_eq b10130).symm.trans (by decide +kernel : numericMixedCheck b10130 = true), Bool.true_or]

private theorem pass10130 : (mixedCheck b10130 || distinguishes numericPairs b10130 || distinguishes (singletonReturnSignature [32]) b10130) = true := by
  rw [baseline10130, Bool.true_or]

def b10131 : Bucket := ([6624, 391, 1586], [[9, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10131 : b10131.2.all (fun w => decide (numericShortKey w = b10131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10131 : (mixedCheck b10131 || distinguishes numericPairs b10131) = true := by
  rw [show mixedCheck b10131 = true from (numericMixedCheck_eq b10131).symm.trans (by decide +kernel : numericMixedCheck b10131 = true), Bool.true_or]

private theorem pass10131 : (mixedCheck b10131 || distinguishes numericPairs b10131 || distinguishes (singletonReturnSignature [32]) b10131) = true := by
  rw [baseline10131, Bool.true_or]

def b10132 : Bucket := ([6625, 397, 1627], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10132 : b10132.2.all (fun w => decide (numericShortKey w = b10132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10132 : (mixedCheck b10132 || distinguishes numericPairs b10132) = true := by
  rw [show mixedCheck b10132 = true from (numericMixedCheck_eq b10132).symm.trans (by decide +kernel : numericMixedCheck b10132 = true), Bool.true_or]

private theorem pass10132 : (mixedCheck b10132 || distinguishes numericPairs b10132 || distinguishes (singletonReturnSignature [32]) b10132) = true := by
  rw [baseline10132, Bool.true_or]

def b10133 : Bucket := ([6626, 381, 1527], [[10, 6, 5, 5, 4, 3, 1, 1, 1, 1], [10, 6, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs10133 : b10133.2.all (fun w => decide (numericShortKey w = b10133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10133 : (mixedCheck b10133 || distinguishes numericPairs b10133) = true := by
  rw [show mixedCheck b10133 = true from (numericMixedCheck_eq b10133).symm.trans (by decide +kernel : numericMixedCheck b10133 = true), Bool.true_or]

private theorem pass10133 : (mixedCheck b10133 || distinguishes numericPairs b10133 || distinguishes (singletonReturnSignature [32]) b10133) = true := by
  rw [baseline10133, Bool.true_or]

def b10134 : Bucket := ([6626, 383, 1541], [[10, 6, 6, 4, 4, 3, 1, 1, 1, 1], [10, 6, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs10134 : b10134.2.all (fun w => decide (numericShortKey w = b10134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10134 : (mixedCheck b10134 || distinguishes numericPairs b10134) = true := by
  rw [show mixedCheck b10134 = true from (numericMixedCheck_eq b10134).symm.trans (by decide +kernel : numericMixedCheck b10134 = true), Bool.true_or]

private theorem pass10134 : (mixedCheck b10134 || distinguishes numericPairs b10134 || distinguishes (singletonReturnSignature [32]) b10134) = true := by
  rw [baseline10134, Bool.true_or]

def b10135 : Bucket := ([6626, 405, 1695], [[12, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10135 : b10135.2.all (fun w => decide (numericShortKey w = b10135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10135 : (mixedCheck b10135 || distinguishes numericPairs b10135) = true := by
  rw [show mixedCheck b10135 = true from (numericMixedCheck_eq b10135).symm.trans (by decide +kernel : numericMixedCheck b10135 = true), Bool.true_or]

private theorem pass10135 : (mixedCheck b10135 || distinguishes numericPairs b10135 || distinguishes (singletonReturnSignature [32]) b10135) = true := by
  rw [baseline10135, Bool.true_or]

def b10136 : Bucket := ([6627, 381, 1519], [[8, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10136 : b10136.2.all (fun w => decide (numericShortKey w = b10136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10136 : (mixedCheck b10136 || distinguishes numericPairs b10136) = true := by
  rw [show mixedCheck b10136 = true from (numericMixedCheck_eq b10136).symm.trans (by decide +kernel : numericMixedCheck b10136 = true), Bool.true_or]

private theorem pass10136 : (mixedCheck b10136 || distinguishes numericPairs b10136 || distinguishes (singletonReturnSignature [32]) b10136) = true := by
  rw [baseline10136, Bool.true_or]

def b10137 : Bucket := ([6627, 385, 1519], [[9, 7, 6, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs10137 : b10137.2.all (fun w => decide (numericShortKey w = b10137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10137 : (mixedCheck b10137 || distinguishes numericPairs b10137) = true := by
  rw [show mixedCheck b10137 = true from (numericMixedCheck_eq b10137).symm.trans (by decide +kernel : numericMixedCheck b10137 = true), Bool.true_or]

private theorem pass10137 : (mixedCheck b10137 || distinguishes numericPairs b10137 || distinguishes (singletonReturnSignature [32]) b10137) = true := by
  rw [baseline10137, Bool.true_or]

def b10138 : Bucket := ([6627, 390, 1592], [[10, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10138 : b10138.2.all (fun w => decide (numericShortKey w = b10138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10138 : (mixedCheck b10138 || distinguishes numericPairs b10138) = true := by
  rw [show mixedCheck b10138 = true from (numericMixedCheck_eq b10138).symm.trans (by decide +kernel : numericMixedCheck b10138 = true), Bool.true_or]

private theorem pass10138 : (mixedCheck b10138 || distinguishes numericPairs b10138 || distinguishes (singletonReturnSignature [32]) b10138) = true := by
  rw [baseline10138, Bool.true_or]

def b10139 : Bucket := ([6627, 395, 1600], [[8, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10139 : b10139.2.all (fun w => decide (numericShortKey w = b10139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10139 : (mixedCheck b10139 || distinguishes numericPairs b10139) = true := by
  rw [show mixedCheck b10139 = true from (numericMixedCheck_eq b10139).symm.trans (by decide +kernel : numericMixedCheck b10139 = true), Bool.true_or]

private theorem pass10139 : (mixedCheck b10139 || distinguishes numericPairs b10139 || distinguishes (singletonReturnSignature [32]) b10139) = true := by
  rw [baseline10139, Bool.true_or]

def b10140 : Bucket := ([6627, 399, 1623], [[10, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10140 : b10140.2.all (fun w => decide (numericShortKey w = b10140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10140 : (mixedCheck b10140 || distinguishes numericPairs b10140) = true := by
  rw [show mixedCheck b10140 = true from (numericMixedCheck_eq b10140).symm.trans (by decide +kernel : numericMixedCheck b10140 = true), Bool.true_or]

private theorem pass10140 : (mixedCheck b10140 || distinguishes numericPairs b10140 || distinguishes (singletonReturnSignature [32]) b10140) = true := by
  rw [baseline10140, Bool.true_or]

def b10141 : Bucket := ([6627, 400, 1644], [[9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10141 : b10141.2.all (fun w => decide (numericShortKey w = b10141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10141 : (mixedCheck b10141 || distinguishes numericPairs b10141) = true := by
  rw [show mixedCheck b10141 = true from (numericMixedCheck_eq b10141).symm.trans (by decide +kernel : numericMixedCheck b10141 = true), Bool.true_or]

private theorem pass10141 : (mixedCheck b10141 || distinguishes numericPairs b10141 || distinguishes (singletonReturnSignature [32]) b10141) = true := by
  rw [baseline10141, Bool.true_or]

def b10142 : Bucket := ([6627, 405, 1659], [[10, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10142 : b10142.2.all (fun w => decide (numericShortKey w = b10142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10142 : (mixedCheck b10142 || distinguishes numericPairs b10142) = true := by
  rw [show mixedCheck b10142 = true from (numericMixedCheck_eq b10142).symm.trans (by decide +kernel : numericMixedCheck b10142 = true), Bool.true_or]

private theorem pass10142 : (mixedCheck b10142 || distinguishes numericPairs b10142 || distinguishes (singletonReturnSignature [32]) b10142) = true := by
  rw [baseline10142, Bool.true_or]

def b10143 : Bucket := ([6628, 389, 1567], [[9, 8, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10143 : b10143.2.all (fun w => decide (numericShortKey w = b10143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10143 : (mixedCheck b10143 || distinguishes numericPairs b10143) = true := by
  rw [show mixedCheck b10143 = true from (numericMixedCheck_eq b10143).symm.trans (by decide +kernel : numericMixedCheck b10143 = true), Bool.true_or]

private theorem pass10143 : (mixedCheck b10143 || distinguishes numericPairs b10143 || distinguishes (singletonReturnSignature [32]) b10143) = true := by
  rw [baseline10143, Bool.true_or]

def b10144 : Bucket := ([6631, 403, 1679], [[10, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10144 : b10144.2.all (fun w => decide (numericShortKey w = b10144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10144 : (mixedCheck b10144 || distinguishes numericPairs b10144) = true := by
  rw [show mixedCheck b10144 = true from (numericMixedCheck_eq b10144).symm.trans (by decide +kernel : numericMixedCheck b10144 = true), Bool.true_or]

private theorem pass10144 : (mixedCheck b10144 || distinguishes numericPairs b10144 || distinguishes (singletonReturnSignature [32]) b10144) = true := by
  rw [baseline10144, Bool.true_or]

def b10145 : Bucket := ([6632, 391, 1579], [[8, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10145 : b10145.2.all (fun w => decide (numericShortKey w = b10145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10145 : (mixedCheck b10145 || distinguishes numericPairs b10145) = true := by
  rw [show mixedCheck b10145 = true from (numericMixedCheck_eq b10145).symm.trans (by decide +kernel : numericMixedCheck b10145 = true), Bool.true_or]

private theorem pass10145 : (mixedCheck b10145 || distinguishes numericPairs b10145 || distinguishes (singletonReturnSignature [32]) b10145) = true := by
  rw [baseline10145, Bool.true_or]

def b10146 : Bucket := ([6633, 387, 1527], [[9, 8, 5, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs10146 : b10146.2.all (fun w => decide (numericShortKey w = b10146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10146 : (mixedCheck b10146 || distinguishes numericPairs b10146) = true := by
  rw [show mixedCheck b10146 = true from (numericMixedCheck_eq b10146).symm.trans (by decide +kernel : numericMixedCheck b10146 = true), Bool.true_or]

private theorem pass10146 : (mixedCheck b10146 || distinguishes numericPairs b10146 || distinguishes (singletonReturnSignature [32]) b10146) = true := by
  rw [baseline10146, Bool.true_or]

def b10147 : Bucket := ([6633, 391, 1583], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10147 : b10147.2.all (fun w => decide (numericShortKey w = b10147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10147 : (mixedCheck b10147 || distinguishes numericPairs b10147) = true := by
  rw [show mixedCheck b10147 = true from (numericMixedCheck_eq b10147).symm.trans (by decide +kernel : numericMixedCheck b10147 = true), Bool.true_or]

private theorem pass10147 : (mixedCheck b10147 || distinguishes numericPairs b10147 || distinguishes (singletonReturnSignature [32]) b10147) = true := by
  rw [baseline10147, Bool.true_or]

def b10148 : Bucket := ([6634, 391, 1578], [[8, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10148 : b10148.2.all (fun w => decide (numericShortKey w = b10148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10148 : (mixedCheck b10148 || distinguishes numericPairs b10148) = true := by
  rw [show mixedCheck b10148 = true from (numericMixedCheck_eq b10148).symm.trans (by decide +kernel : numericMixedCheck b10148 = true), Bool.true_or]

private theorem pass10148 : (mixedCheck b10148 || distinguishes numericPairs b10148 || distinguishes (singletonReturnSignature [32]) b10148) = true := by
  rw [baseline10148, Bool.true_or]

def b10149 : Bucket := ([6634, 395, 1598], [[8, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10149 : b10149.2.all (fun w => decide (numericShortKey w = b10149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10149 : (mixedCheck b10149 || distinguishes numericPairs b10149) = true := by
  rw [show mixedCheck b10149 = true from (numericMixedCheck_eq b10149).symm.trans (by decide +kernel : numericMixedCheck b10149 = true), Bool.true_or]

private theorem pass10149 : (mixedCheck b10149 || distinguishes numericPairs b10149 || distinguishes (singletonReturnSignature [32]) b10149) = true := by
  rw [baseline10149, Bool.true_or]

def b10150 : Bucket := ([6636, 390, 1570], [[10, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10150 : b10150.2.all (fun w => decide (numericShortKey w = b10150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10150 : (mixedCheck b10150 || distinguishes numericPairs b10150) = true := by
  rw [show mixedCheck b10150 = true from (numericMixedCheck_eq b10150).symm.trans (by decide +kernel : numericMixedCheck b10150 = true), Bool.true_or]

private theorem pass10150 : (mixedCheck b10150 || distinguishes numericPairs b10150 || distinguishes (singletonReturnSignature [32]) b10150) = true := by
  rw [baseline10150, Bool.true_or]

def b10151 : Bucket := ([6638, 394, 1577], [[8, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10151 : b10151.2.all (fun w => decide (numericShortKey w = b10151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10151 : (mixedCheck b10151 || distinguishes numericPairs b10151) = true := by
  rw [show mixedCheck b10151 = true from (numericMixedCheck_eq b10151).symm.trans (by decide +kernel : numericMixedCheck b10151 = true), Bool.true_or]

private theorem pass10151 : (mixedCheck b10151 || distinguishes numericPairs b10151 || distinguishes (singletonReturnSignature [32]) b10151) = true := by
  rw [baseline10151, Bool.true_or]

def b10152 : Bucket := ([6639, 393, 1587], [[8, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10152 : b10152.2.all (fun w => decide (numericShortKey w = b10152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10152 : (mixedCheck b10152 || distinguishes numericPairs b10152) = true := by
  rw [show mixedCheck b10152 = true from (numericMixedCheck_eq b10152).symm.trans (by decide +kernel : numericMixedCheck b10152 = true), Bool.true_or]

private theorem pass10152 : (mixedCheck b10152 || distinguishes numericPairs b10152 || distinguishes (singletonReturnSignature [32]) b10152) = true := by
  rw [baseline10152, Bool.true_or]

def b10153 : Bucket := ([6641, 396, 1631], [[10, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10153 : b10153.2.all (fun w => decide (numericShortKey w = b10153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10153 : (mixedCheck b10153 || distinguishes numericPairs b10153) = true := by
  rw [show mixedCheck b10153 = true from (numericMixedCheck_eq b10153).symm.trans (by decide +kernel : numericMixedCheck b10153 = true), Bool.true_or]

private theorem pass10153 : (mixedCheck b10153 || distinguishes numericPairs b10153 || distinguishes (singletonReturnSignature [32]) b10153) = true := by
  rw [baseline10153, Bool.true_or]

def b10154 : Bucket := ([6642, 372, 1446], [[8, 7, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs10154 : b10154.2.all (fun w => decide (numericShortKey w = b10154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10154 : (mixedCheck b10154 || distinguishes numericPairs b10154) = true := by
  rw [show mixedCheck b10154 = true from (numericMixedCheck_eq b10154).symm.trans (by decide +kernel : numericMixedCheck b10154 = true), Bool.true_or]

private theorem pass10154 : (mixedCheck b10154 || distinguishes numericPairs b10154 || distinguishes (singletonReturnSignature [32]) b10154) = true := by
  rw [baseline10154, Bool.true_or]

def b10155 : Bucket := ([6642, 382, 1534], [[9, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10155 : b10155.2.all (fun w => decide (numericShortKey w = b10155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10155 : (mixedCheck b10155 || distinguishes numericPairs b10155) = true := by
  rw [show mixedCheck b10155 = true from (numericMixedCheck_eq b10155).symm.trans (by decide +kernel : numericMixedCheck b10155 = true), Bool.true_or]

private theorem pass10155 : (mixedCheck b10155 || distinguishes numericPairs b10155 || distinguishes (singletonReturnSignature [32]) b10155) = true := by
  rw [baseline10155, Bool.true_or]

def b10156 : Bucket := ([6644, 383, 1516], [[8, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10156 : b10156.2.all (fun w => decide (numericShortKey w = b10156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10156 : (mixedCheck b10156 || distinguishes numericPairs b10156) = true := by
  rw [show mixedCheck b10156 = true from (numericMixedCheck_eq b10156).symm.trans (by decide +kernel : numericMixedCheck b10156 = true), Bool.true_or]

private theorem pass10156 : (mixedCheck b10156 || distinguishes numericPairs b10156 || distinguishes (singletonReturnSignature [32]) b10156) = true := by
  rw [baseline10156, Bool.true_or]

def b10157 : Bucket := ([6644, 389, 1567], [[9, 8, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10157 : b10157.2.all (fun w => decide (numericShortKey w = b10157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10157 : (mixedCheck b10157 || distinguishes numericPairs b10157) = true := by
  rw [show mixedCheck b10157 = true from (numericMixedCheck_eq b10157).symm.trans (by decide +kernel : numericMixedCheck b10157 = true), Bool.true_or]

private theorem pass10157 : (mixedCheck b10157 || distinguishes numericPairs b10157 || distinguishes (singletonReturnSignature [32]) b10157) = true := by
  rw [baseline10157, Bool.true_or]

def b10158 : Bucket := ([6645, 391, 1565], [[9, 8, 6, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10158 : b10158.2.all (fun w => decide (numericShortKey w = b10158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10158 : (mixedCheck b10158 || distinguishes numericPairs b10158) = true := by
  rw [show mixedCheck b10158 = true from (numericMixedCheck_eq b10158).symm.trans (by decide +kernel : numericMixedCheck b10158 = true), Bool.true_or]

private theorem pass10158 : (mixedCheck b10158 || distinguishes numericPairs b10158 || distinguishes (singletonReturnSignature [32]) b10158) = true := by
  rw [baseline10158, Bool.true_or]

def b10159 : Bucket := ([6645, 396, 1596], [[10, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10159 : b10159.2.all (fun w => decide (numericShortKey w = b10159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10159 : (mixedCheck b10159 || distinguishes numericPairs b10159) = true := by
  rw [show mixedCheck b10159 = true from (numericMixedCheck_eq b10159).symm.trans (by decide +kernel : numericMixedCheck b10159 = true), Bool.true_or]

private theorem pass10159 : (mixedCheck b10159 || distinguishes numericPairs b10159 || distinguishes (singletonReturnSignature [32]) b10159) = true := by
  rw [baseline10159, Bool.true_or]

def b10160 : Bucket := ([6646, 377, 1493], [[9, 7, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs10160 : b10160.2.all (fun w => decide (numericShortKey w = b10160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10160 : (mixedCheck b10160 || distinguishes numericPairs b10160) = true := by
  rw [show mixedCheck b10160 = true from (numericMixedCheck_eq b10160).symm.trans (by decide +kernel : numericMixedCheck b10160 = true), Bool.true_or]

private theorem pass10160 : (mixedCheck b10160 || distinguishes numericPairs b10160 || distinguishes (singletonReturnSignature [32]) b10160) = true := by
  rw [baseline10160, Bool.true_or]

def b10161 : Bucket := ([6646, 391, 1597], [[10, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10161 : b10161.2.all (fun w => decide (numericShortKey w = b10161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10161 : (mixedCheck b10161 || distinguishes numericPairs b10161) = true := by
  rw [show mixedCheck b10161 = true from (numericMixedCheck_eq b10161).symm.trans (by decide +kernel : numericMixedCheck b10161 = true), Bool.true_or]

private theorem pass10161 : (mixedCheck b10161 || distinguishes numericPairs b10161 || distinguishes (singletonReturnSignature [32]) b10161) = true := by
  rw [baseline10161, Bool.true_or]

def b10162 : Bucket := ([6650, 386, 1554], [[8, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10162 : b10162.2.all (fun w => decide (numericShortKey w = b10162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10162 : (mixedCheck b10162 || distinguishes numericPairs b10162) = true := by
  rw [show mixedCheck b10162 = true from (numericMixedCheck_eq b10162).symm.trans (by decide +kernel : numericMixedCheck b10162 = true), Bool.true_or]

private theorem pass10162 : (mixedCheck b10162 || distinguishes numericPairs b10162 || distinguishes (singletonReturnSignature [32]) b10162) = true := by
  rw [baseline10162, Bool.true_or]

def b10163 : Bucket := ([6650, 395, 1629], [[11, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10163 : b10163.2.all (fun w => decide (numericShortKey w = b10163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10163 : (mixedCheck b10163 || distinguishes numericPairs b10163) = true := by
  rw [show mixedCheck b10163 = true from (numericMixedCheck_eq b10163).symm.trans (by decide +kernel : numericMixedCheck b10163 = true), Bool.true_or]

private theorem pass10163 : (mixedCheck b10163 || distinguishes numericPairs b10163 || distinguishes (singletonReturnSignature [32]) b10163) = true := by
  rw [baseline10163, Bool.true_or]

def b10164 : Bucket := ([6651, 399, 1639], [[10, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10164 : b10164.2.all (fun w => decide (numericShortKey w = b10164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10164 : (mixedCheck b10164 || distinguishes numericPairs b10164) = true := by
  rw [show mixedCheck b10164 = true from (numericMixedCheck_eq b10164).symm.trans (by decide +kernel : numericMixedCheck b10164 = true), Bool.true_or]

private theorem pass10164 : (mixedCheck b10164 || distinguishes numericPairs b10164 || distinguishes (singletonReturnSignature [32]) b10164) = true := by
  rw [baseline10164, Bool.true_or]

def b10165 : Bucket := ([6651, 401, 1673], [[11, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10165 : b10165.2.all (fun w => decide (numericShortKey w = b10165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10165 : (mixedCheck b10165 || distinguishes numericPairs b10165) = true := by
  rw [show mixedCheck b10165 = true from (numericMixedCheck_eq b10165).symm.trans (by decide +kernel : numericMixedCheck b10165 = true), Bool.true_or]

private theorem pass10165 : (mixedCheck b10165 || distinguishes numericPairs b10165 || distinguishes (singletonReturnSignature [32]) b10165) = true := by
  rw [baseline10165, Bool.true_or]

def b10166 : Bucket := ([6651, 405, 1674], [[10, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10166 : b10166.2.all (fun w => decide (numericShortKey w = b10166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10166 : (mixedCheck b10166 || distinguishes numericPairs b10166) = true := by
  rw [show mixedCheck b10166 = true from (numericMixedCheck_eq b10166).symm.trans (by decide +kernel : numericMixedCheck b10166 = true), Bool.true_or]

private theorem pass10166 : (mixedCheck b10166 || distinguishes numericPairs b10166 || distinguishes (singletonReturnSignature [32]) b10166) = true := by
  rw [baseline10166, Bool.true_or]

def b10167 : Bucket := ([6653, 373, 1464], [[9, 6, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs10167 : b10167.2.all (fun w => decide (numericShortKey w = b10167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10167 : (mixedCheck b10167 || distinguishes numericPairs b10167) = true := by
  rw [show mixedCheck b10167 = true from (numericMixedCheck_eq b10167).symm.trans (by decide +kernel : numericMixedCheck b10167 = true), Bool.true_or]

private theorem pass10167 : (mixedCheck b10167 || distinguishes numericPairs b10167 || distinguishes (singletonReturnSignature [32]) b10167) = true := by
  rw [baseline10167, Bool.true_or]

def b10168 : Bucket := ([6657, 388, 1569], [[9, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10168 : b10168.2.all (fun w => decide (numericShortKey w = b10168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10168 : (mixedCheck b10168 || distinguishes numericPairs b10168) = true := by
  rw [show mixedCheck b10168 = true from (numericMixedCheck_eq b10168).symm.trans (by decide +kernel : numericMixedCheck b10168 = true), Bool.true_or]

private theorem pass10168 : (mixedCheck b10168 || distinguishes numericPairs b10168 || distinguishes (singletonReturnSignature [32]) b10168) = true := by
  rw [baseline10168, Bool.true_or]

def b10169 : Bucket := ([6657, 388, 1581], [[10, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10169 : b10169.2.all (fun w => decide (numericShortKey w = b10169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10169 : (mixedCheck b10169 || distinguishes numericPairs b10169) = true := by
  rw [show mixedCheck b10169 = true from (numericMixedCheck_eq b10169).symm.trans (by decide +kernel : numericMixedCheck b10169 = true), Bool.true_or]

private theorem pass10169 : (mixedCheck b10169 || distinguishes numericPairs b10169 || distinguishes (singletonReturnSignature [32]) b10169) = true := by
  rw [baseline10169, Bool.true_or]

def b10170 : Bucket := ([6657, 408, 1705], [[11, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10170 : b10170.2.all (fun w => decide (numericShortKey w = b10170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10170 : (mixedCheck b10170 || distinguishes numericPairs b10170) = true := by
  rw [show mixedCheck b10170 = true from (numericMixedCheck_eq b10170).symm.trans (by decide +kernel : numericMixedCheck b10170 = true), Bool.true_or]

private theorem pass10170 : (mixedCheck b10170 || distinguishes numericPairs b10170 || distinguishes (singletonReturnSignature [32]) b10170) = true := by
  rw [baseline10170, Bool.true_or]

def b10171 : Bucket := ([6659, 394, 1623], [[10, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10171 : b10171.2.all (fun w => decide (numericShortKey w = b10171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10171 : (mixedCheck b10171 || distinguishes numericPairs b10171) = true := by
  rw [show mixedCheck b10171 = true from (numericMixedCheck_eq b10171).symm.trans (by decide +kernel : numericMixedCheck b10171 = true), Bool.true_or]

private theorem pass10171 : (mixedCheck b10171 || distinguishes numericPairs b10171 || distinguishes (singletonReturnSignature [32]) b10171) = true := by
  rw [baseline10171, Bool.true_or]

def b10172 : Bucket := ([6659, 400, 1644], [[11, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10172 : b10172.2.all (fun w => decide (numericShortKey w = b10172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10172 : (mixedCheck b10172 || distinguishes numericPairs b10172) = true := by
  rw [show mixedCheck b10172 = true from (numericMixedCheck_eq b10172).symm.trans (by decide +kernel : numericMixedCheck b10172 = true), Bool.true_or]

private theorem pass10172 : (mixedCheck b10172 || distinguishes numericPairs b10172 || distinguishes (singletonReturnSignature [32]) b10172) = true := by
  rw [baseline10172, Bool.true_or]

def b10173 : Bucket := ([6659, 404, 1679], [[12, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10173 : b10173.2.all (fun w => decide (numericShortKey w = b10173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10173 : (mixedCheck b10173 || distinguishes numericPairs b10173) = true := by
  rw [show mixedCheck b10173 = true from (numericMixedCheck_eq b10173).symm.trans (by decide +kernel : numericMixedCheck b10173 = true), Bool.true_or]

private theorem pass10173 : (mixedCheck b10173 || distinguishes numericPairs b10173 || distinguishes (singletonReturnSignature [32]) b10173) = true := by
  rw [baseline10173, Bool.true_or]

def b10174 : Bucket := ([6660, 379, 1481], [[9, 8, 5, 4, 4, 2, 2, 2, 1], [9, 8, 5, 5, 3, 2, 2, 2, 1]])

private theorem hs10174 : b10174.2.all (fun w => decide (numericShortKey w = b10174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10174 : (mixedCheck b10174 || distinguishes numericPairs b10174) = true := by
  rw [show mixedCheck b10174 = true from (numericMixedCheck_eq b10174).symm.trans (by decide +kernel : numericMixedCheck b10174 = true), Bool.true_or]

private theorem pass10174 : (mixedCheck b10174 || distinguishes numericPairs b10174 || distinguishes (singletonReturnSignature [32]) b10174) = true := by
  rw [baseline10174, Bool.true_or]

def b10175 : Bucket := ([6660, 388, 1554], [[9, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10175 : b10175.2.all (fun w => decide (numericShortKey w = b10175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10175 : (mixedCheck b10175 || distinguishes numericPairs b10175) = true := by
  rw [show mixedCheck b10175 = true from (numericMixedCheck_eq b10175).symm.trans (by decide +kernel : numericMixedCheck b10175 = true), Bool.true_or]

private theorem pass10175 : (mixedCheck b10175 || distinguishes numericPairs b10175 || distinguishes (singletonReturnSignature [32]) b10175) = true := by
  rw [baseline10175, Bool.true_or]

def b10176 : Bucket := ([6660, 396, 1620], [[11, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10176 : b10176.2.all (fun w => decide (numericShortKey w = b10176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10176 : (mixedCheck b10176 || distinguishes numericPairs b10176) = true := by
  rw [show mixedCheck b10176 = true from (numericMixedCheck_eq b10176).symm.trans (by decide +kernel : numericMixedCheck b10176 = true), Bool.true_or]

private theorem pass10176 : (mixedCheck b10176 || distinguishes numericPairs b10176 || distinguishes (singletonReturnSignature [32]) b10176) = true := by
  rw [baseline10176, Bool.true_or]

def b10177 : Bucket := ([6661, 378, 1491], [[9, 6, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs10177 : b10177.2.all (fun w => decide (numericShortKey w = b10177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10177 : (mixedCheck b10177 || distinguishes numericPairs b10177) = true := by
  rw [show mixedCheck b10177 = true from (numericMixedCheck_eq b10177).symm.trans (by decide +kernel : numericMixedCheck b10177 = true), Bool.true_or]

private theorem pass10177 : (mixedCheck b10177 || distinguishes numericPairs b10177 || distinguishes (singletonReturnSignature [32]) b10177) = true := by
  rw [baseline10177, Bool.true_or]

def b10178 : Bucket := ([6661, 392, 1564], [[10, 8, 5, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10178 : b10178.2.all (fun w => decide (numericShortKey w = b10178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10178 : (mixedCheck b10178 || distinguishes numericPairs b10178) = true := by
  rw [show mixedCheck b10178 = true from (numericMixedCheck_eq b10178).symm.trans (by decide +kernel : numericMixedCheck b10178 = true), Bool.true_or]

private theorem pass10178 : (mixedCheck b10178 || distinguishes numericPairs b10178 || distinguishes (singletonReturnSignature [32]) b10178) = true := by
  rw [baseline10178, Bool.true_or]

def b10179 : Bucket := ([6661, 405, 1671], [[11, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10179 : b10179.2.all (fun w => decide (numericShortKey w = b10179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10179 : (mixedCheck b10179 || distinguishes numericPairs b10179) = true := by
  rw [show mixedCheck b10179 = true from (numericMixedCheck_eq b10179).symm.trans (by decide +kernel : numericMixedCheck b10179 = true), Bool.true_or]

private theorem pass10179 : (mixedCheck b10179 || distinguishes numericPairs b10179 || distinguishes (singletonReturnSignature [32]) b10179) = true := by
  rw [baseline10179, Bool.true_or]

def b10180 : Bucket := ([6662, 377, 1483], [[8, 6, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10180 : b10180.2.all (fun w => decide (numericShortKey w = b10180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10180 : (mixedCheck b10180 || distinguishes numericPairs b10180) = true := by
  rw [show mixedCheck b10180 = true from (numericMixedCheck_eq b10180).symm.trans (by decide +kernel : numericMixedCheck b10180 = true), Bool.true_or]

private theorem pass10180 : (mixedCheck b10180 || distinguishes numericPairs b10180 || distinguishes (singletonReturnSignature [32]) b10180) = true := by
  rw [baseline10180, Bool.true_or]

def b10181 : Bucket := ([6662, 386, 1546], [[9, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10181 : b10181.2.all (fun w => decide (numericShortKey w = b10181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10181 : (mixedCheck b10181 || distinguishes numericPairs b10181) = true := by
  rw [show mixedCheck b10181 = true from (numericMixedCheck_eq b10181).symm.trans (by decide +kernel : numericMixedCheck b10181 = true), Bool.true_or]

private theorem pass10181 : (mixedCheck b10181 || distinguishes numericPairs b10181 || distinguishes (singletonReturnSignature [32]) b10181) = true := by
  rw [baseline10181, Bool.true_or]

def b10182 : Bucket := ([6663, 391, 1585], [[8, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10182 : b10182.2.all (fun w => decide (numericShortKey w = b10182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10182 : (mixedCheck b10182 || distinguishes numericPairs b10182) = true := by
  rw [show mixedCheck b10182 = true from (numericMixedCheck_eq b10182).symm.trans (by decide +kernel : numericMixedCheck b10182 = true), Bool.true_or]

private theorem pass10182 : (mixedCheck b10182 || distinguishes numericPairs b10182 || distinguishes (singletonReturnSignature [32]) b10182) = true := by
  rw [baseline10182, Bool.true_or]

def b10183 : Bucket := ([6664, 397, 1640], [[11, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10183 : b10183.2.all (fun w => decide (numericShortKey w = b10183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10183 : (mixedCheck b10183 || distinguishes numericPairs b10183) = true := by
  rw [show mixedCheck b10183 = true from (numericMixedCheck_eq b10183).symm.trans (by decide +kernel : numericMixedCheck b10183 = true), Bool.true_or]

private theorem pass10183 : (mixedCheck b10183 || distinguishes numericPairs b10183 || distinguishes (singletonReturnSignature [32]) b10183) = true := by
  rw [baseline10183, Bool.true_or]

def b10184 : Bucket := ([6665, 381, 1495], [[8, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10184 : b10184.2.all (fun w => decide (numericShortKey w = b10184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10184 : (mixedCheck b10184 || distinguishes numericPairs b10184) = true := by
  rw [show mixedCheck b10184 = true from (numericMixedCheck_eq b10184).symm.trans (by decide +kernel : numericMixedCheck b10184 = true), Bool.true_or]

private theorem pass10184 : (mixedCheck b10184 || distinguishes numericPairs b10184 || distinguishes (singletonReturnSignature [32]) b10184) = true := by
  rw [baseline10184, Bool.true_or]

def b10185 : Bucket := ([6665, 387, 1560], [[8, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10185 : b10185.2.all (fun w => decide (numericShortKey w = b10185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10185 : (mixedCheck b10185 || distinguishes numericPairs b10185) = true := by
  rw [show mixedCheck b10185 = true from (numericMixedCheck_eq b10185).symm.trans (by decide +kernel : numericMixedCheck b10185 = true), Bool.true_or]

private theorem pass10185 : (mixedCheck b10185 || distinguishes numericPairs b10185 || distinguishes (singletonReturnSignature [32]) b10185) = true := by
  rw [baseline10185, Bool.true_or]

def b10186 : Bucket := ([6665, 391, 1574], [[10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs10186 : b10186.2.all (fun w => decide (numericShortKey w = b10186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10186 : (mixedCheck b10186 || distinguishes numericPairs b10186) = true := by
  rw [show mixedCheck b10186 = true from (numericMixedCheck_eq b10186).symm.trans (by decide +kernel : numericMixedCheck b10186 = true), Bool.true_or]

private theorem pass10186 : (mixedCheck b10186 || distinguishes numericPairs b10186 || distinguishes (singletonReturnSignature [32]) b10186) = true := by
  rw [baseline10186, Bool.true_or]

def b10187 : Bucket := ([6666, 379, 1492], [[8, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs10187 : b10187.2.all (fun w => decide (numericShortKey w = b10187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10187 : (mixedCheck b10187 || distinguishes numericPairs b10187) = true := by
  rw [show mixedCheck b10187 = true from (numericMixedCheck_eq b10187).symm.trans (by decide +kernel : numericMixedCheck b10187 = true), Bool.true_or]

private theorem pass10187 : (mixedCheck b10187 || distinguishes numericPairs b10187 || distinguishes (singletonReturnSignature [32]) b10187) = true := by
  rw [baseline10187, Bool.true_or]

def b10188 : Bucket := ([6668, 401, 1642], [[9, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10188 : b10188.2.all (fun w => decide (numericShortKey w = b10188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10188 : (mixedCheck b10188 || distinguishes numericPairs b10188) = true := by
  rw [show mixedCheck b10188 = true from (numericMixedCheck_eq b10188).symm.trans (by decide +kernel : numericMixedCheck b10188 = true), Bool.true_or]

private theorem pass10188 : (mixedCheck b10188 || distinguishes numericPairs b10188 || distinguishes (singletonReturnSignature [32]) b10188) = true := by
  rw [baseline10188, Bool.true_or]

def b10189 : Bucket := ([6669, 376, 1461], [[8, 7, 6, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs10189 : b10189.2.all (fun w => decide (numericShortKey w = b10189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10189 : (mixedCheck b10189 || distinguishes numericPairs b10189) = true := by
  rw [show mixedCheck b10189 = true from (numericMixedCheck_eq b10189).symm.trans (by decide +kernel : numericMixedCheck b10189 = true), Bool.true_or]

private theorem pass10189 : (mixedCheck b10189 || distinguishes numericPairs b10189 || distinguishes (singletonReturnSignature [32]) b10189) = true := by
  rw [baseline10189, Bool.true_or]

def b10190 : Bucket := ([6671, 389, 1577], [[10, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10190 : b10190.2.all (fun w => decide (numericShortKey w = b10190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10190 : (mixedCheck b10190 || distinguishes numericPairs b10190) = true := by
  rw [show mixedCheck b10190 = true from (numericMixedCheck_eq b10190).symm.trans (by decide +kernel : numericMixedCheck b10190 = true), Bool.true_or]

private theorem pass10190 : (mixedCheck b10190 || distinguishes numericPairs b10190 || distinguishes (singletonReturnSignature [32]) b10190) = true := by
  rw [baseline10190, Bool.true_or]

def b10191 : Bucket := ([6674, 401, 1651], [[9, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10191 : b10191.2.all (fun w => decide (numericShortKey w = b10191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10191 : (mixedCheck b10191 || distinguishes numericPairs b10191) = true := by
  rw [show mixedCheck b10191 = true from (numericMixedCheck_eq b10191).symm.trans (by decide +kernel : numericMixedCheck b10191 = true), Bool.true_or]

private theorem pass10191 : (mixedCheck b10191 || distinguishes numericPairs b10191 || distinguishes (singletonReturnSignature [32]) b10191) = true := by
  rw [baseline10191, Bool.true_or]

def b10192 : Bucket := ([6676, 381, 1511], [[9, 8, 5, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs10192 : b10192.2.all (fun w => decide (numericShortKey w = b10192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10192 : (mixedCheck b10192 || distinguishes numericPairs b10192) = true := by
  rw [show mixedCheck b10192 = true from (numericMixedCheck_eq b10192).symm.trans (by decide +kernel : numericMixedCheck b10192 = true), Bool.true_or]

private theorem pass10192 : (mixedCheck b10192 || distinguishes numericPairs b10192 || distinguishes (singletonReturnSignature [32]) b10192) = true := by
  rw [baseline10192, Bool.true_or]

def b10193 : Bucket := ([6676, 399, 1648], [[9, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10193 : b10193.2.all (fun w => decide (numericShortKey w = b10193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10193 : (mixedCheck b10193 || distinguishes numericPairs b10193) = true := by
  rw [show mixedCheck b10193 = true from (numericMixedCheck_eq b10193).symm.trans (by decide +kernel : numericMixedCheck b10193 = true), Bool.true_or]

private theorem pass10193 : (mixedCheck b10193 || distinguishes numericPairs b10193 || distinguishes (singletonReturnSignature [32]) b10193) = true := by
  rw [baseline10193, Bool.true_or]

def b10194 : Bucket := ([6676, 403, 1664], [[10, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10194 : b10194.2.all (fun w => decide (numericShortKey w = b10194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10194 : (mixedCheck b10194 || distinguishes numericPairs b10194) = true := by
  rw [show mixedCheck b10194 = true from (numericMixedCheck_eq b10194).symm.trans (by decide +kernel : numericMixedCheck b10194 = true), Bool.true_or]

private theorem pass10194 : (mixedCheck b10194 || distinguishes numericPairs b10194 || distinguishes (singletonReturnSignature [32]) b10194) = true := by
  rw [baseline10194, Bool.true_or]

def b10195 : Bucket := ([6678, 381, 1510], [[9, 7, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs10195 : b10195.2.all (fun w => decide (numericShortKey w = b10195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10195 : (mixedCheck b10195 || distinguishes numericPairs b10195) = true := by
  rw [show mixedCheck b10195 = true from (numericMixedCheck_eq b10195).symm.trans (by decide +kernel : numericMixedCheck b10195 = true), Bool.true_or]

private theorem pass10195 : (mixedCheck b10195 || distinguishes numericPairs b10195 || distinguishes (singletonReturnSignature [32]) b10195) = true := by
  rw [baseline10195, Bool.true_or]

def b10196 : Bucket := ([6678, 391, 1580], [[8, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10196 : b10196.2.all (fun w => decide (numericShortKey w = b10196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10196 : (mixedCheck b10196 || distinguishes numericPairs b10196) = true := by
  rw [show mixedCheck b10196 = true from (numericMixedCheck_eq b10196).symm.trans (by decide +kernel : numericMixedCheck b10196 = true), Bool.true_or]

private theorem pass10196 : (mixedCheck b10196 || distinguishes numericPairs b10196 || distinguishes (singletonReturnSignature [32]) b10196) = true := by
  rw [baseline10196, Bool.true_or]

def b10197 : Bucket := ([6678, 393, 1604], [[10, 8, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10197 : b10197.2.all (fun w => decide (numericShortKey w = b10197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10197 : (mixedCheck b10197 || distinguishes numericPairs b10197) = true := by
  rw [show mixedCheck b10197 = true from (numericMixedCheck_eq b10197).symm.trans (by decide +kernel : numericMixedCheck b10197 = true), Bool.true_or]

private theorem pass10197 : (mixedCheck b10197 || distinguishes numericPairs b10197 || distinguishes (singletonReturnSignature [32]) b10197) = true := by
  rw [baseline10197, Bool.true_or]

def b10198 : Bucket := ([6679, 387, 1549], [[10, 7, 4, 3, 3, 3, 3, 2, 1, 1], [10, 8, 7, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10198 : b10198.2.all (fun w => decide (numericShortKey w = b10198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10198 : (mixedCheck b10198 || distinguishes numericPairs b10198) = true := by
  rw [show mixedCheck b10198 = true from (numericMixedCheck_eq b10198).symm.trans (by decide +kernel : numericMixedCheck b10198 = true), Bool.true_or]

private theorem pass10198 : (mixedCheck b10198 || distinguishes numericPairs b10198 || distinguishes (singletonReturnSignature [32]) b10198) = true := by
  rw [baseline10198, Bool.true_or]

def b10199 : Bucket := ([6680, 380, 1485], [[8, 8, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10199 : b10199.2.all (fun w => decide (numericShortKey w = b10199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10199 : (mixedCheck b10199 || distinguishes numericPairs b10199) = true := by
  rw [show mixedCheck b10199 = true from (numericMixedCheck_eq b10199).symm.trans (by decide +kernel : numericMixedCheck b10199 = true), Bool.true_or]

private theorem pass10199 : (mixedCheck b10199 || distinguishes numericPairs b10199 || distinguishes (singletonReturnSignature [32]) b10199) = true := by
  rw [baseline10199, Bool.true_or]

def b10200 : Bucket := ([6680, 384, 1543], [[9, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10200 : b10200.2.all (fun w => decide (numericShortKey w = b10200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10200 : (mixedCheck b10200 || distinguishes numericPairs b10200) = true := by
  rw [show mixedCheck b10200 = true from (numericMixedCheck_eq b10200).symm.trans (by decide +kernel : numericMixedCheck b10200 = true), Bool.true_or]

private theorem pass10200 : (mixedCheck b10200 || distinguishes numericPairs b10200 || distinguishes (singletonReturnSignature [32]) b10200) = true := by
  rw [baseline10200, Bool.true_or]

def b10201 : Bucket := ([6681, 374, 1449], [[9, 7, 6, 4, 3, 3, 3, 1, 1], [9, 7, 7, 4, 3, 3, 2, 1, 1]])

private theorem hs10201 : b10201.2.all (fun w => decide (numericShortKey w = b10201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10201 : (mixedCheck b10201 || distinguishes numericPairs b10201) = true := by
  rw [show mixedCheck b10201 = true from (numericMixedCheck_eq b10201).symm.trans (by decide +kernel : numericMixedCheck b10201 = true), Bool.true_or]

private theorem pass10201 : (mixedCheck b10201 || distinguishes numericPairs b10201 || distinguishes (singletonReturnSignature [32]) b10201) = true := by
  rw [baseline10201, Bool.true_or]

def b10202 : Bucket := ([6681, 393, 1609], [[10, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10202 : b10202.2.all (fun w => decide (numericShortKey w = b10202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10202 : (mixedCheck b10202 || distinguishes numericPairs b10202) = true := by
  rw [show mixedCheck b10202 = true from (numericMixedCheck_eq b10202).symm.trans (by decide +kernel : numericMixedCheck b10202 = true), Bool.true_or]

private theorem pass10202 : (mixedCheck b10202 || distinguishes numericPairs b10202 || distinguishes (singletonReturnSignature [32]) b10202) = true := by
  rw [baseline10202, Bool.true_or]

def b10203 : Bucket := ([6684, 403, 1679], [[11, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10203 : b10203.2.all (fun w => decide (numericShortKey w = b10203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10203 : (mixedCheck b10203 || distinguishes numericPairs b10203) = true := by
  rw [show mixedCheck b10203 = true from (numericMixedCheck_eq b10203).symm.trans (by decide +kernel : numericMixedCheck b10203 = true), Bool.true_or]

private theorem pass10203 : (mixedCheck b10203 || distinguishes numericPairs b10203 || distinguishes (singletonReturnSignature [32]) b10203) = true := by
  rw [baseline10203, Bool.true_or]

def b10204 : Bucket := ([6685, 379, 1497], [[8, 7, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10204 : b10204.2.all (fun w => decide (numericShortKey w = b10204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10204 : (mixedCheck b10204 || distinguishes numericPairs b10204) = true := by
  rw [show mixedCheck b10204 = true from (numericMixedCheck_eq b10204).symm.trans (by decide +kernel : numericMixedCheck b10204 = true), Bool.true_or]

private theorem pass10204 : (mixedCheck b10204 || distinguishes numericPairs b10204 || distinguishes (singletonReturnSignature [32]) b10204) = true := by
  rw [baseline10204, Bool.true_or]

def b10205 : Bucket := ([6690, 405, 1679], [[10, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10205 : b10205.2.all (fun w => decide (numericShortKey w = b10205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10205 : (mixedCheck b10205 || distinguishes numericPairs b10205) = true := by
  rw [show mixedCheck b10205 = true from (numericMixedCheck_eq b10205).symm.trans (by decide +kernel : numericMixedCheck b10205 = true), Bool.true_or]

private theorem pass10205 : (mixedCheck b10205 || distinguishes numericPairs b10205 || distinguishes (singletonReturnSignature [32]) b10205) = true := by
  rw [baseline10205, Bool.true_or]

def b10206 : Bucket := ([6691, 401, 1656], [[10, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10206 : b10206.2.all (fun w => decide (numericShortKey w = b10206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10206 : (mixedCheck b10206 || distinguishes numericPairs b10206) = true := by
  rw [show mixedCheck b10206 = true from (numericMixedCheck_eq b10206).symm.trans (by decide +kernel : numericMixedCheck b10206 = true), Bool.true_or]

private theorem pass10206 : (mixedCheck b10206 || distinguishes numericPairs b10206 || distinguishes (singletonReturnSignature [32]) b10206) = true := by
  rw [baseline10206, Bool.true_or]

def b10207 : Bucket := ([6693, 382, 1528], [[8, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10207 : b10207.2.all (fun w => decide (numericShortKey w = b10207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10207 : (mixedCheck b10207 || distinguishes numericPairs b10207) = true := by
  rw [show mixedCheck b10207 = true from (numericMixedCheck_eq b10207).symm.trans (by decide +kernel : numericMixedCheck b10207 = true), Bool.true_or]

private theorem pass10207 : (mixedCheck b10207 || distinguishes numericPairs b10207 || distinguishes (singletonReturnSignature [32]) b10207) = true := by
  rw [baseline10207, Bool.true_or]

def b10208 : Bucket := ([6694, 405, 1685], [[11, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10208 : b10208.2.all (fun w => decide (numericShortKey w = b10208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10208 : (mixedCheck b10208 || distinguishes numericPairs b10208) = true := by
  rw [show mixedCheck b10208 = true from (numericMixedCheck_eq b10208).symm.trans (by decide +kernel : numericMixedCheck b10208 = true), Bool.true_or]

private theorem pass10208 : (mixedCheck b10208 || distinguishes numericPairs b10208 || distinguishes (singletonReturnSignature [32]) b10208) = true := by
  rw [baseline10208, Bool.true_or]

def b10209 : Bucket := ([6695, 388, 1556], [[8, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10209 : b10209.2.all (fun w => decide (numericShortKey w = b10209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10209 : (mixedCheck b10209 || distinguishes numericPairs b10209) = true := by
  rw [show mixedCheck b10209 = true from (numericMixedCheck_eq b10209).symm.trans (by decide +kernel : numericMixedCheck b10209 = true), Bool.true_or]

private theorem pass10209 : (mixedCheck b10209 || distinguishes numericPairs b10209 || distinguishes (singletonReturnSignature [32]) b10209) = true := by
  rw [baseline10209, Bool.true_or]

def b10210 : Bucket := ([6696, 386, 1535], [[9, 8, 6, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs10210 : b10210.2.all (fun w => decide (numericShortKey w = b10210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10210 : (mixedCheck b10210 || distinguishes numericPairs b10210) = true := by
  rw [show mixedCheck b10210 = true from (numericMixedCheck_eq b10210).symm.trans (by decide +kernel : numericMixedCheck b10210 = true), Bool.true_or]

private theorem pass10210 : (mixedCheck b10210 || distinguishes numericPairs b10210 || distinguishes (singletonReturnSignature [32]) b10210) = true := by
  rw [baseline10210, Bool.true_or]

def b10211 : Bucket := ([6697, 389, 1556], [[8, 7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10211 : b10211.2.all (fun w => decide (numericShortKey w = b10211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10211 : (mixedCheck b10211 || distinguishes numericPairs b10211) = true := by
  rw [show mixedCheck b10211 = true from (numericMixedCheck_eq b10211).symm.trans (by decide +kernel : numericMixedCheck b10211 = true), Bool.true_or]

private theorem pass10211 : (mixedCheck b10211 || distinguishes numericPairs b10211 || distinguishes (singletonReturnSignature [32]) b10211) = true := by
  rw [baseline10211, Bool.true_or]

def b10212 : Bucket := ([6698, 389, 1568], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10212 : b10212.2.all (fun w => decide (numericShortKey w = b10212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10212 : (mixedCheck b10212 || distinguishes numericPairs b10212) = true := by
  rw [show mixedCheck b10212 = true from (numericMixedCheck_eq b10212).symm.trans (by decide +kernel : numericMixedCheck b10212 = true), Bool.true_or]

private theorem pass10212 : (mixedCheck b10212 || distinguishes numericPairs b10212 || distinguishes (singletonReturnSignature [32]) b10212) = true := by
  rw [baseline10212, Bool.true_or]

def b10213 : Bucket := ([6699, 389, 1580], [[9, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10213 : b10213.2.all (fun w => decide (numericShortKey w = b10213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10213 : (mixedCheck b10213 || distinguishes numericPairs b10213) = true := by
  rw [show mixedCheck b10213 = true from (numericMixedCheck_eq b10213).symm.trans (by decide +kernel : numericMixedCheck b10213 = true), Bool.true_or]

private theorem pass10213 : (mixedCheck b10213 || distinguishes numericPairs b10213 || distinguishes (singletonReturnSignature [32]) b10213) = true := by
  rw [baseline10213, Bool.true_or]

def b10214 : Bucket := ([6699, 400, 1649], [[10, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10214 : b10214.2.all (fun w => decide (numericShortKey w = b10214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10214 : (mixedCheck b10214 || distinguishes numericPairs b10214) = true := by
  rw [show mixedCheck b10214 = true from (numericMixedCheck_eq b10214).symm.trans (by decide +kernel : numericMixedCheck b10214 = true), Bool.true_or]

private theorem pass10214 : (mixedCheck b10214 || distinguishes numericPairs b10214 || distinguishes (singletonReturnSignature [32]) b10214) = true := by
  rw [baseline10214, Bool.true_or]

def b10215 : Bucket := ([6702, 382, 1514], [[9, 7, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs10215 : b10215.2.all (fun w => decide (numericShortKey w = b10215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10215 : (mixedCheck b10215 || distinguishes numericPairs b10215) = true := by
  rw [show mixedCheck b10215 = true from (numericMixedCheck_eq b10215).symm.trans (by decide +kernel : numericMixedCheck b10215 = true), Bool.true_or]

private theorem pass10215 : (mixedCheck b10215 || distinguishes numericPairs b10215 || distinguishes (singletonReturnSignature [32]) b10215) = true := by
  rw [baseline10215, Bool.true_or]

def b10216 : Bucket := ([6705, 392, 1568], [[10, 8, 4, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10216 : b10216.2.all (fun w => decide (numericShortKey w = b10216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10216 : (mixedCheck b10216 || distinguishes numericPairs b10216) = true := by
  rw [show mixedCheck b10216 = true from (numericMixedCheck_eq b10216).symm.trans (by decide +kernel : numericMixedCheck b10216 = true), Bool.true_or]

private theorem pass10216 : (mixedCheck b10216 || distinguishes numericPairs b10216 || distinguishes (singletonReturnSignature [32]) b10216) = true := by
  rw [baseline10216, Bool.true_or]

def b10217 : Bucket := ([6705, 396, 1626], [[10, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10217 : b10217.2.all (fun w => decide (numericShortKey w = b10217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10217 : (mixedCheck b10217 || distinguishes numericPairs b10217) = true := by
  rw [show mixedCheck b10217 = true from (numericMixedCheck_eq b10217).symm.trans (by decide +kernel : numericMixedCheck b10217 = true), Bool.true_or]

private theorem pass10217 : (mixedCheck b10217 || distinguishes numericPairs b10217 || distinguishes (singletonReturnSignature [32]) b10217) = true := by
  rw [baseline10217, Bool.true_or]

def b10218 : Bucket := ([6705, 397, 1620], [[9, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10218 : b10218.2.all (fun w => decide (numericShortKey w = b10218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10218 : (mixedCheck b10218 || distinguishes numericPairs b10218) = true := by
  rw [show mixedCheck b10218 = true from (numericMixedCheck_eq b10218).symm.trans (by decide +kernel : numericMixedCheck b10218 = true), Bool.true_or]

private theorem pass10218 : (mixedCheck b10218 || distinguishes numericPairs b10218 || distinguishes (singletonReturnSignature [32]) b10218) = true := by
  rw [baseline10218, Bool.true_or]

def b10219 : Bucket := ([6705, 400, 1629], [[10, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10219 : b10219.2.all (fun w => decide (numericShortKey w = b10219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10219 : (mixedCheck b10219 || distinguishes numericPairs b10219) = true := by
  rw [show mixedCheck b10219 = true from (numericMixedCheck_eq b10219).symm.trans (by decide +kernel : numericMixedCheck b10219 = true), Bool.true_or]

private theorem pass10219 : (mixedCheck b10219 || distinguishes numericPairs b10219 || distinguishes (singletonReturnSignature [32]) b10219) = true := by
  rw [baseline10219, Bool.true_or]

def b10220 : Bucket := ([6708, 388, 1563], [[9, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10220 : b10220.2.all (fun w => decide (numericShortKey w = b10220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10220 : (mixedCheck b10220 || distinguishes numericPairs b10220) = true := by
  rw [show mixedCheck b10220 = true from (numericMixedCheck_eq b10220).symm.trans (by decide +kernel : numericMixedCheck b10220 = true), Bool.true_or]

private theorem pass10220 : (mixedCheck b10220 || distinguishes numericPairs b10220 || distinguishes (singletonReturnSignature [32]) b10220) = true := by
  rw [baseline10220, Bool.true_or]

def b10221 : Bucket := ([6710, 392, 1604], [[9, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10221 : b10221.2.all (fun w => decide (numericShortKey w = b10221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10221 : (mixedCheck b10221 || distinguishes numericPairs b10221) = true := by
  rw [show mixedCheck b10221 = true from (numericMixedCheck_eq b10221).symm.trans (by decide +kernel : numericMixedCheck b10221 = true), Bool.true_or]

private theorem pass10221 : (mixedCheck b10221 || distinguishes numericPairs b10221 || distinguishes (singletonReturnSignature [32]) b10221) = true := by
  rw [baseline10221, Bool.true_or]

def b10222 : Bucket := ([6714, 374, 1456], [[8, 7, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs10222 : b10222.2.all (fun w => decide (numericShortKey w = b10222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10222 : (mixedCheck b10222 || distinguishes numericPairs b10222) = true := by
  rw [show mixedCheck b10222 = true from (numericMixedCheck_eq b10222).symm.trans (by decide +kernel : numericMixedCheck b10222 = true), Bool.true_or]

private theorem pass10222 : (mixedCheck b10222 || distinguishes numericPairs b10222 || distinguishes (singletonReturnSignature [32]) b10222) = true := by
  rw [baseline10222, Bool.true_or]

def b10223 : Bucket := ([6715, 397, 1632], [[9, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10223 : b10223.2.all (fun w => decide (numericShortKey w = b10223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10223 : (mixedCheck b10223 || distinguishes numericPairs b10223) = true := by
  rw [show mixedCheck b10223 = true from (numericMixedCheck_eq b10223).symm.trans (by decide +kernel : numericMixedCheck b10223 = true), Bool.true_or]

private theorem pass10223 : (mixedCheck b10223 || distinguishes numericPairs b10223 || distinguishes (singletonReturnSignature [32]) b10223) = true := by
  rw [baseline10223, Bool.true_or]

def b10224 : Bucket := ([6718, 392, 1585], [[8, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10224 : b10224.2.all (fun w => decide (numericShortKey w = b10224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10224 : (mixedCheck b10224 || distinguishes numericPairs b10224) = true := by
  rw [show mixedCheck b10224 = true from (numericMixedCheck_eq b10224).symm.trans (by decide +kernel : numericMixedCheck b10224 = true), Bool.true_or]

private theorem pass10224 : (mixedCheck b10224 || distinguishes numericPairs b10224 || distinguishes (singletonReturnSignature [32]) b10224) = true := by
  rw [baseline10224, Bool.true_or]

def b10225 : Bucket := ([6718, 397, 1627], [[9, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10225 : b10225.2.all (fun w => decide (numericShortKey w = b10225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10225 : (mixedCheck b10225 || distinguishes numericPairs b10225) = true := by
  rw [show mixedCheck b10225 = true from (numericMixedCheck_eq b10225).symm.trans (by decide +kernel : numericMixedCheck b10225 = true), Bool.true_or]

private theorem pass10225 : (mixedCheck b10225 || distinguishes numericPairs b10225 || distinguishes (singletonReturnSignature [32]) b10225) = true := by
  rw [baseline10225, Bool.true_or]

def b10226 : Bucket := ([6720, 379, 1480], [[9, 7, 5, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 2, 2, 1, 1]])

private theorem hs10226 : b10226.2.all (fun w => decide (numericShortKey w = b10226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10226 : (mixedCheck b10226 || distinguishes numericPairs b10226) = true := by
  rw [show mixedCheck b10226 = true from (numericMixedCheck_eq b10226).symm.trans (by decide +kernel : numericMixedCheck b10226 = true), Bool.true_or]

private theorem pass10226 : (mixedCheck b10226 || distinguishes numericPairs b10226 || distinguishes (singletonReturnSignature [32]) b10226) = true := by
  rw [baseline10226, Bool.true_or]

def b10227 : Bucket := ([6720, 387, 1547], [[9, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10227 : b10227.2.all (fun w => decide (numericShortKey w = b10227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10227 : (mixedCheck b10227 || distinguishes numericPairs b10227) = true := by
  rw [show mixedCheck b10227 = true from (numericMixedCheck_eq b10227).symm.trans (by decide +kernel : numericMixedCheck b10227 = true), Bool.true_or]

private theorem pass10227 : (mixedCheck b10227 || distinguishes numericPairs b10227 || distinguishes (singletonReturnSignature [32]) b10227) = true := by
  rw [baseline10227, Bool.true_or]

def b10228 : Bucket := ([6720, 399, 1645], [[11, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10228 : b10228.2.all (fun w => decide (numericShortKey w = b10228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10228 : (mixedCheck b10228 || distinguishes numericPairs b10228) = true := by
  rw [show mixedCheck b10228 = true from (numericMixedCheck_eq b10228).symm.trans (by decide +kernel : numericMixedCheck b10228 = true), Bool.true_or]

private theorem pass10228 : (mixedCheck b10228 || distinguishes numericPairs b10228 || distinguishes (singletonReturnSignature [32]) b10228) = true := by
  rw [baseline10228, Bool.true_or]

def b10229 : Bucket := ([6726, 375, 1459], [[8, 7, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs10229 : b10229.2.all (fun w => decide (numericShortKey w = b10229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10229 : (mixedCheck b10229 || distinguishes numericPairs b10229) = true := by
  rw [show mixedCheck b10229 = true from (numericMixedCheck_eq b10229).symm.trans (by decide +kernel : numericMixedCheck b10229 = true), Bool.true_or]

private theorem pass10229 : (mixedCheck b10229 || distinguishes numericPairs b10229 || distinguishes (singletonReturnSignature [32]) b10229) = true := by
  rw [baseline10229, Bool.true_or]

def b10230 : Bucket := ([6727, 403, 1679], [[11, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10230 : b10230.2.all (fun w => decide (numericShortKey w = b10230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10230 : (mixedCheck b10230 || distinguishes numericPairs b10230) = true := by
  rw [show mixedCheck b10230 = true from (numericMixedCheck_eq b10230).symm.trans (by decide +kernel : numericMixedCheck b10230 = true), Bool.true_or]

private theorem pass10230 : (mixedCheck b10230 || distinguishes numericPairs b10230 || distinguishes (singletonReturnSignature [32]) b10230) = true := by
  rw [baseline10230, Bool.true_or]

def b10231 : Bucket := ([6728, 375, 1474], [[8, 6, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10231 : b10231.2.all (fun w => decide (numericShortKey w = b10231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10231 : (mixedCheck b10231 || distinguishes numericPairs b10231) = true := by
  rw [show mixedCheck b10231 = true from (numericMixedCheck_eq b10231).symm.trans (by decide +kernel : numericMixedCheck b10231 = true), Bool.true_or]

private theorem pass10231 : (mixedCheck b10231 || distinguishes numericPairs b10231 || distinguishes (singletonReturnSignature [32]) b10231) = true := by
  rw [baseline10231, Bool.true_or]

def b10232 : Bucket := ([6730, 387, 1570], [[9, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10232 : b10232.2.all (fun w => decide (numericShortKey w = b10232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10232 : (mixedCheck b10232 || distinguishes numericPairs b10232) = true := by
  rw [show mixedCheck b10232 = true from (numericMixedCheck_eq b10232).symm.trans (by decide +kernel : numericMixedCheck b10232 = true), Bool.true_or]

private theorem pass10232 : (mixedCheck b10232 || distinguishes numericPairs b10232 || distinguishes (singletonReturnSignature [32]) b10232) = true := by
  rw [baseline10232, Bool.true_or]

def b10233 : Bucket := ([6730, 396, 1619], [[9, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10233 : b10233.2.all (fun w => decide (numericShortKey w = b10233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10233 : (mixedCheck b10233 || distinguishes numericPairs b10233) = true := by
  rw [show mixedCheck b10233 = true from (numericMixedCheck_eq b10233).symm.trans (by decide +kernel : numericMixedCheck b10233 = true), Bool.true_or]

private theorem pass10233 : (mixedCheck b10233 || distinguishes numericPairs b10233 || distinguishes (singletonReturnSignature [32]) b10233) = true := by
  rw [baseline10233, Bool.true_or]

def b10234 : Bucket := ([6734, 381, 1504], [[9, 6, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs10234 : b10234.2.all (fun w => decide (numericShortKey w = b10234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10234 : (mixedCheck b10234 || distinguishes numericPairs b10234) = true := by
  rw [show mixedCheck b10234 = true from (numericMixedCheck_eq b10234).symm.trans (by decide +kernel : numericMixedCheck b10234 = true), Bool.true_or]

private theorem pass10234 : (mixedCheck b10234 || distinguishes numericPairs b10234 || distinguishes (singletonReturnSignature [32]) b10234) = true := by
  rw [baseline10234, Bool.true_or]

def b10235 : Bucket := ([6734, 405, 1695], [[11, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10235 : b10235.2.all (fun w => decide (numericShortKey w = b10235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10235 : (mixedCheck b10235 || distinguishes numericPairs b10235) = true := by
  rw [show mixedCheck b10235 = true from (numericMixedCheck_eq b10235).symm.trans (by decide +kernel : numericMixedCheck b10235 = true), Bool.true_or]

private theorem pass10235 : (mixedCheck b10235 || distinguishes numericPairs b10235 || distinguishes (singletonReturnSignature [32]) b10235) = true := by
  rw [baseline10235, Bool.true_or]

def b10236 : Bucket := ([6737, 400, 1640], [[9, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10236 : b10236.2.all (fun w => decide (numericShortKey w = b10236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10236 : (mixedCheck b10236 || distinguishes numericPairs b10236) = true := by
  rw [show mixedCheck b10236 = true from (numericMixedCheck_eq b10236).symm.trans (by decide +kernel : numericMixedCheck b10236 = true), Bool.true_or]

private theorem pass10236 : (mixedCheck b10236 || distinguishes numericPairs b10236 || distinguishes (singletonReturnSignature [32]) b10236) = true := by
  rw [baseline10236, Bool.true_or]

def b10237 : Bucket := ([6738, 400, 1654], [[11, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10237 : b10237.2.all (fun w => decide (numericShortKey w = b10237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10237 : (mixedCheck b10237 || distinguishes numericPairs b10237) = true := by
  rw [show mixedCheck b10237 = true from (numericMixedCheck_eq b10237).symm.trans (by decide +kernel : numericMixedCheck b10237 = true), Bool.true_or]

private theorem pass10237 : (mixedCheck b10237 || distinguishes numericPairs b10237 || distinguishes (singletonReturnSignature [32]) b10237) = true := by
  rw [baseline10237, Bool.true_or]

def b10238 : Bucket := ([6741, 405, 1683], [[11, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10238 : b10238.2.all (fun w => decide (numericShortKey w = b10238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10238 : (mixedCheck b10238 || distinguishes numericPairs b10238) = true := by
  rw [show mixedCheck b10238 = true from (numericMixedCheck_eq b10238).symm.trans (by decide +kernel : numericMixedCheck b10238 = true), Bool.true_or]

private theorem pass10238 : (mixedCheck b10238 || distinguishes numericPairs b10238 || distinguishes (singletonReturnSignature [32]) b10238) = true := by
  rw [baseline10238, Bool.true_or]

def b10239 : Bucket := ([6742, 374, 1458], [[8, 7, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs10239 : b10239.2.all (fun w => decide (numericShortKey w = b10239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10239 : (mixedCheck b10239 || distinguishes numericPairs b10239) = true := by
  rw [show mixedCheck b10239 = true from (numericMixedCheck_eq b10239).symm.trans (by decide +kernel : numericMixedCheck b10239 = true), Bool.true_or]

private theorem pass10239 : (mixedCheck b10239 || distinguishes numericPairs b10239 || distinguishes (singletonReturnSignature [32]) b10239) = true := by
  rw [baseline10239, Bool.true_or]

def chunk79 : List Bucket := [b10112, b10113, b10114, b10115, b10116, b10117, b10118, b10119, b10120, b10121, b10122, b10123, b10124, b10125, b10126, b10127, b10128, b10129, b10130, b10131, b10132, b10133, b10134, b10135, b10136, b10137, b10138, b10139, b10140, b10141, b10142, b10143, b10144, b10145, b10146, b10147, b10148, b10149, b10150, b10151, b10152, b10153, b10154, b10155, b10156, b10157, b10158, b10159, b10160, b10161, b10162, b10163, b10164, b10165, b10166, b10167, b10168, b10169, b10170, b10171, b10172, b10173, b10174, b10175, b10176, b10177, b10178, b10179, b10180, b10181, b10182, b10183, b10184, b10185, b10186, b10187, b10188, b10189, b10190, b10191, b10192, b10193, b10194, b10195, b10196, b10197, b10198, b10199, b10200, b10201, b10202, b10203, b10204, b10205, b10206, b10207, b10208, b10209, b10210, b10211, b10212, b10213, b10214, b10215, b10216, b10217, b10218, b10219, b10220, b10221, b10222, b10223, b10224, b10225, b10226, b10227, b10228, b10229, b10230, b10231, b10232, b10233, b10234, b10235, b10236, b10237, b10238, b10239]

theorem chunk79_checks : chunk79.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk79, List.all_cons, List.all_nil, Bool.true_and, pass10112, pass10113, pass10114, pass10115, pass10116, pass10117, pass10118, pass10119, pass10120, pass10121, pass10122, pass10123, pass10124, pass10125, pass10126, pass10127, pass10128, pass10129, pass10130, pass10131, pass10132, pass10133, pass10134, pass10135, pass10136, pass10137, pass10138, pass10139, pass10140, pass10141, pass10142, pass10143, pass10144, pass10145, pass10146, pass10147, pass10148, pass10149, pass10150, pass10151, pass10152, pass10153, pass10154, pass10155, pass10156, pass10157, pass10158, pass10159, pass10160, pass10161, pass10162, pass10163, pass10164, pass10165, pass10166, pass10167, pass10168, pass10169, pass10170, pass10171, pass10172, pass10173, pass10174, pass10175, pass10176, pass10177, pass10178, pass10179, pass10180, pass10181, pass10182, pass10183, pass10184, pass10185, pass10186, pass10187, pass10188, pass10189, pass10190, pass10191, pass10192, pass10193, pass10194, pass10195, pass10196, pass10197, pass10198, pass10199, pass10200, pass10201, pass10202, pass10203, pass10204, pass10205, pass10206, pass10207, pass10208, pass10209, pass10210, pass10211, pass10212, pass10213, pass10214, pass10215, pass10216, pass10217, pass10218, pass10219, pass10220, pass10221, pass10222, pass10223, pass10224, pass10225, pass10226, pass10227, pass10228, pass10229, pass10230, pass10231, pass10232, pass10233, pass10234, pass10235, pass10236, pass10237, pass10238, pass10239]

theorem chunk79_keys : chunk79.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk79, List.all_cons, List.all_nil, Bool.true_and, hs10112, hs10113, hs10114, hs10115, hs10116, hs10117, hs10118, hs10119, hs10120, hs10121, hs10122, hs10123, hs10124, hs10125, hs10126, hs10127, hs10128, hs10129, hs10130, hs10131, hs10132, hs10133, hs10134, hs10135, hs10136, hs10137, hs10138, hs10139, hs10140, hs10141, hs10142, hs10143, hs10144, hs10145, hs10146, hs10147, hs10148, hs10149, hs10150, hs10151, hs10152, hs10153, hs10154, hs10155, hs10156, hs10157, hs10158, hs10159, hs10160, hs10161, hs10162, hs10163, hs10164, hs10165, hs10166, hs10167, hs10168, hs10169, hs10170, hs10171, hs10172, hs10173, hs10174, hs10175, hs10176, hs10177, hs10178, hs10179, hs10180, hs10181, hs10182, hs10183, hs10184, hs10185, hs10186, hs10187, hs10188, hs10189, hs10190, hs10191, hs10192, hs10193, hs10194, hs10195, hs10196, hs10197, hs10198, hs10199, hs10200, hs10201, hs10202, hs10203, hs10204, hs10205, hs10206, hs10207, hs10208, hs10209, hs10210, hs10211, hs10212, hs10213, hs10214, hs10215, hs10216, hs10217, hs10218, hs10219, hs10220, hs10221, hs10222, hs10223, hs10224, hs10225, hs10226, hs10227, hs10228, hs10229, hs10230, hs10231, hs10232, hs10233, hs10234, hs10235, hs10236, hs10237, hs10238, hs10239]

end AllDiagrams.NumericCompact37
