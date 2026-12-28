import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5120 : Bucket := ([3715, 351, 1252], [[9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5120 : b5120.2.all (fun w => decide (numericShortKey w = b5120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5120 : (mixedCheck b5120 || distinguishes numericPairs b5120) = true := by
  rw [show mixedCheck b5120 = true from (numericMixedCheck_eq b5120).symm.trans (by decide +kernel : numericMixedCheck b5120 = true), Bool.true_or]

private theorem pass5120 : (mixedCheck b5120 || distinguishes numericPairs b5120 || distinguishes (singletonReturnSignature [10,15]) b5120) = true := by
  rw [baseline5120, Bool.true_or]

def b5121 : Bucket := ([3715, 355, 1262], [[10, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5121 : b5121.2.all (fun w => decide (numericShortKey w = b5121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5121 : (mixedCheck b5121 || distinguishes numericPairs b5121) = true := by
  rw [show mixedCheck b5121 = true from (numericMixedCheck_eq b5121).symm.trans (by decide +kernel : numericMixedCheck b5121 = true), Bool.true_or]

private theorem pass5121 : (mixedCheck b5121 || distinguishes numericPairs b5121 || distinguishes (singletonReturnSignature [10,15]) b5121) = true := by
  rw [baseline5121, Bool.true_or]

def b5122 : Bucket := ([3716, 346, 1246], [[9, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5122 : b5122.2.all (fun w => decide (numericShortKey w = b5122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5122 : (mixedCheck b5122 || distinguishes numericPairs b5122) = true := by
  rw [show mixedCheck b5122 = true from (numericMixedCheck_eq b5122).symm.trans (by decide +kernel : numericMixedCheck b5122 = true), Bool.true_or]

private theorem pass5122 : (mixedCheck b5122 || distinguishes numericPairs b5122 || distinguishes (singletonReturnSignature [10,15]) b5122) = true := by
  rw [baseline5122, Bool.true_or]

def b5123 : Bucket := ([3716, 347, 1223], [[8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5123 : b5123.2.all (fun w => decide (numericShortKey w = b5123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5123 : (mixedCheck b5123 || distinguishes numericPairs b5123) = true := by
  rw [show mixedCheck b5123 = true from (numericMixedCheck_eq b5123).symm.trans (by decide +kernel : numericMixedCheck b5123 = true), Bool.true_or]

private theorem pass5123 : (mixedCheck b5123 || distinguishes numericPairs b5123 || distinguishes (singletonReturnSignature [10,15]) b5123) = true := by
  rw [baseline5123, Bool.true_or]

def b5124 : Bucket := ([3716, 351, 1283], [[11, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5124 : b5124.2.all (fun w => decide (numericShortKey w = b5124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5124 : (mixedCheck b5124 || distinguishes numericPairs b5124) = true := by
  rw [show mixedCheck b5124 = true from (numericMixedCheck_eq b5124).symm.trans (by decide +kernel : numericMixedCheck b5124 = true), Bool.true_or]

private theorem pass5124 : (mixedCheck b5124 || distinguishes numericPairs b5124 || distinguishes (singletonReturnSignature [10,15]) b5124) = true := by
  rw [baseline5124, Bool.true_or]

def b5125 : Bucket := ([3719, 321, 1076], [[8, 5, 5, 5, 3, 3, 2, 2, 2]])

private theorem hs5125 : b5125.2.all (fun w => decide (numericShortKey w = b5125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5125 : (mixedCheck b5125 || distinguishes numericPairs b5125) = true := by
  rw [show mixedCheck b5125 = true from (numericMixedCheck_eq b5125).symm.trans (by decide +kernel : numericMixedCheck b5125 = true), Bool.true_or]

private theorem pass5125 : (mixedCheck b5125 || distinguishes numericPairs b5125 || distinguishes (singletonReturnSignature [10,15]) b5125) = true := by
  rw [baseline5125, Bool.true_or]

def b5126 : Bucket := ([3719, 333, 1175], [[8, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5126 : b5126.2.all (fun w => decide (numericShortKey w = b5126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5126 : (mixedCheck b5126 || distinguishes numericPairs b5126) = true := by
  rw [show mixedCheck b5126 = true from (numericMixedCheck_eq b5126).symm.trans (by decide +kernel : numericMixedCheck b5126 = true), Bool.true_or]

private theorem pass5126 : (mixedCheck b5126 || distinguishes numericPairs b5126 || distinguishes (singletonReturnSignature [10,15]) b5126) = true := by
  rw [baseline5126, Bool.true_or]

def b5127 : Bucket := ([3719, 336, 1157], [[6, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5127 : b5127.2.all (fun w => decide (numericShortKey w = b5127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5127 : (mixedCheck b5127 || distinguishes numericPairs b5127) = true := by
  rw [show mixedCheck b5127 = true from (numericMixedCheck_eq b5127).symm.trans (by decide +kernel : numericMixedCheck b5127 = true), Bool.true_or]

private theorem pass5127 : (mixedCheck b5127 || distinguishes numericPairs b5127 || distinguishes (singletonReturnSignature [10,15]) b5127) = true := by
  rw [baseline5127, Bool.true_or]

def b5128 : Bucket := ([3719, 349, 1219], [[8, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5128 : b5128.2.all (fun w => decide (numericShortKey w = b5128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5128 : (mixedCheck b5128 || distinguishes numericPairs b5128) = true := by
  rw [show mixedCheck b5128 = true from (numericMixedCheck_eq b5128).symm.trans (by decide +kernel : numericMixedCheck b5128 = true), Bool.true_or]

private theorem pass5128 : (mixedCheck b5128 || distinguishes numericPairs b5128 || distinguishes (singletonReturnSignature [10,15]) b5128) = true := by
  rw [baseline5128, Bool.true_or]

def b5129 : Bucket := ([3720, 333, 1123], [[7, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5129 : b5129.2.all (fun w => decide (numericShortKey w = b5129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5129 : (mixedCheck b5129 || distinguishes numericPairs b5129) = true := by
  rw [show mixedCheck b5129 = true from (numericMixedCheck_eq b5129).symm.trans (by decide +kernel : numericMixedCheck b5129 = true), Bool.true_or]

private theorem pass5129 : (mixedCheck b5129 || distinguishes numericPairs b5129 || distinguishes (singletonReturnSignature [10,15]) b5129) = true := by
  rw [baseline5129, Bool.true_or]

def b5130 : Bucket := ([3720, 334, 1170], [[7, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5130 : b5130.2.all (fun w => decide (numericShortKey w = b5130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5130 : (mixedCheck b5130 || distinguishes numericPairs b5130) = true := by
  rw [show mixedCheck b5130 = true from (numericMixedCheck_eq b5130).symm.trans (by decide +kernel : numericMixedCheck b5130 = true), Bool.true_or]

private theorem pass5130 : (mixedCheck b5130 || distinguishes numericPairs b5130 || distinguishes (singletonReturnSignature [10,15]) b5130) = true := by
  rw [baseline5130, Bool.true_or]

def b5131 : Bucket := ([3720, 344, 1210], [[8, 6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5131 : b5131.2.all (fun w => decide (numericShortKey w = b5131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5131 : (mixedCheck b5131 || distinguishes numericPairs b5131) = true := by
  rw [show mixedCheck b5131 = true from (numericMixedCheck_eq b5131).symm.trans (by decide +kernel : numericMixedCheck b5131 = true), Bool.true_or]

private theorem pass5131 : (mixedCheck b5131 || distinguishes numericPairs b5131 || distinguishes (singletonReturnSignature [10,15]) b5131) = true := by
  rw [baseline5131, Bool.true_or]

def b5132 : Bucket := ([3720, 359, 1318], [[12, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5132 : b5132.2.all (fun w => decide (numericShortKey w = b5132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5132 : (mixedCheck b5132 || distinguishes numericPairs b5132) = true := by
  rw [show mixedCheck b5132 = true from (numericMixedCheck_eq b5132).symm.trans (by decide +kernel : numericMixedCheck b5132 = true), Bool.true_or]

private theorem pass5132 : (mixedCheck b5132 || distinguishes numericPairs b5132 || distinguishes (singletonReturnSignature [10,15]) b5132) = true := by
  rw [baseline5132, Bool.true_or]

def b5133 : Bucket := ([3721, 317, 1058], [[7, 6, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs5133 : b5133.2.all (fun w => decide (numericShortKey w = b5133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5133 : (mixedCheck b5133 || distinguishes numericPairs b5133) = true := by
  rw [show mixedCheck b5133 = true from (numericMixedCheck_eq b5133).symm.trans (by decide +kernel : numericMixedCheck b5133 = true), Bool.true_or]

private theorem pass5133 : (mixedCheck b5133 || distinguishes numericPairs b5133 || distinguishes (singletonReturnSignature [10,15]) b5133) = true := by
  rw [baseline5133, Bool.true_or]

def b5134 : Bucket := ([3721, 319, 1057], [[7, 5, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs5134 : b5134.2.all (fun w => decide (numericShortKey w = b5134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5134 : (mixedCheck b5134 || distinguishes numericPairs b5134) = true := by
  rw [show mixedCheck b5134 = true from (numericMixedCheck_eq b5134).symm.trans (by decide +kernel : numericMixedCheck b5134 = true), Bool.true_or]

private theorem pass5134 : (mixedCheck b5134 || distinguishes numericPairs b5134 || distinguishes (singletonReturnSignature [10,15]) b5134) = true := by
  rw [baseline5134, Bool.true_or]

def b5135 : Bucket := ([3721, 332, 1154], [[9, 6, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs5135 : b5135.2.all (fun w => decide (numericShortKey w = b5135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5135 : (mixedCheck b5135 || distinguishes numericPairs b5135) = true := by
  rw [show mixedCheck b5135 = true from (numericMixedCheck_eq b5135).symm.trans (by decide +kernel : numericMixedCheck b5135 = true), Bool.true_or]

private theorem pass5135 : (mixedCheck b5135 || distinguishes numericPairs b5135 || distinguishes (singletonReturnSignature [10,15]) b5135) = true := by
  rw [baseline5135, Bool.true_or]

def b5136 : Bucket := ([3721, 356, 1288], [[10, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5136 : b5136.2.all (fun w => decide (numericShortKey w = b5136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5136 : (mixedCheck b5136 || distinguishes numericPairs b5136) = true := by
  rw [show mixedCheck b5136 = true from (numericMixedCheck_eq b5136).symm.trans (by decide +kernel : numericMixedCheck b5136 = true), Bool.true_or]

private theorem pass5136 : (mixedCheck b5136 || distinguishes numericPairs b5136 || distinguishes (singletonReturnSignature [10,15]) b5136) = true := by
  rw [baseline5136, Bool.true_or]

def b5137 : Bucket := ([3722, 310, 1013], [[7, 6, 5, 5, 4, 3, 3, 1, 1]])

private theorem hs5137 : b5137.2.all (fun w => decide (numericShortKey w = b5137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5137 : (mixedCheck b5137 || distinguishes numericPairs b5137) = true := by
  rw [show mixedCheck b5137 = true from (numericMixedCheck_eq b5137).symm.trans (by decide +kernel : numericMixedCheck b5137 = true), Bool.true_or]

private theorem pass5137 : (mixedCheck b5137 || distinguishes numericPairs b5137 || distinguishes (singletonReturnSignature [10,15]) b5137) = true := by
  rw [baseline5137, Bool.true_or]

def b5138 : Bucket := ([3722, 332, 1141], [[6, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5138 : b5138.2.all (fun w => decide (numericShortKey w = b5138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5138 : (mixedCheck b5138 || distinguishes numericPairs b5138) = true := by
  rw [show mixedCheck b5138 = true from (numericMixedCheck_eq b5138).symm.trans (by decide +kernel : numericMixedCheck b5138 = true), Bool.true_or]

private theorem pass5138 : (mixedCheck b5138 || distinguishes numericPairs b5138 || distinguishes (singletonReturnSignature [10,15]) b5138) = true := by
  rw [baseline5138, Bool.true_or]

def b5139 : Bucket := ([3723, 316, 1050], [[7, 5, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs5139 : b5139.2.all (fun w => decide (numericShortKey w = b5139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5139 : (mixedCheck b5139 || distinguishes numericPairs b5139) = true := by
  rw [show mixedCheck b5139 = true from (numericMixedCheck_eq b5139).symm.trans (by decide +kernel : numericMixedCheck b5139 = true), Bool.true_or]

private theorem pass5139 : (mixedCheck b5139 || distinguishes numericPairs b5139 || distinguishes (singletonReturnSignature [10,15]) b5139) = true := by
  rw [baseline5139, Bool.true_or]

def b5140 : Bucket := ([3723, 332, 1129], [[6, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5140 : b5140.2.all (fun w => decide (numericShortKey w = b5140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5140 : (mixedCheck b5140 || distinguishes numericPairs b5140) = true := by
  rw [show mixedCheck b5140 = true from (numericMixedCheck_eq b5140).symm.trans (by decide +kernel : numericMixedCheck b5140 = true), Bool.true_or]

private theorem pass5140 : (mixedCheck b5140 || distinguishes numericPairs b5140 || distinguishes (singletonReturnSignature [10,15]) b5140) = true := by
  rw [baseline5140, Bool.true_or]

def b5141 : Bucket := ([3723, 337, 1156], [[8, 7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5141 : b5141.2.all (fun w => decide (numericShortKey w = b5141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5141 : (mixedCheck b5141 || distinguishes numericPairs b5141) = true := by
  rw [show mixedCheck b5141 = true from (numericMixedCheck_eq b5141).symm.trans (by decide +kernel : numericMixedCheck b5141 = true), Bool.true_or]

private theorem pass5141 : (mixedCheck b5141 || distinguishes numericPairs b5141 || distinguishes (singletonReturnSignature [10,15]) b5141) = true := by
  rw [baseline5141, Bool.true_or]

def b5142 : Bucket := ([3723, 338, 1156], [[8, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5142 : b5142.2.all (fun w => decide (numericShortKey w = b5142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5142 : (mixedCheck b5142 || distinguishes numericPairs b5142) = true := by
  rw [show mixedCheck b5142 = true from (numericMixedCheck_eq b5142).symm.trans (by decide +kernel : numericMixedCheck b5142 = true), Bool.true_or]

private theorem pass5142 : (mixedCheck b5142 || distinguishes numericPairs b5142 || distinguishes (singletonReturnSignature [10,15]) b5142) = true := by
  rw [baseline5142, Bool.true_or]

def b5143 : Bucket := ([3724, 337, 1158], [[7, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5143 : b5143.2.all (fun w => decide (numericShortKey w = b5143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5143 : (mixedCheck b5143 || distinguishes numericPairs b5143) = true := by
  rw [show mixedCheck b5143 = true from (numericMixedCheck_eq b5143).symm.trans (by decide +kernel : numericMixedCheck b5143 = true), Bool.true_or]

private theorem pass5143 : (mixedCheck b5143 || distinguishes numericPairs b5143 || distinguishes (singletonReturnSignature [10,15]) b5143) = true := by
  rw [baseline5143, Bool.true_or]

def b5144 : Bucket := ([3725, 316, 1044], [[8, 6, 6, 5, 4, 2, 2, 2], [8, 8, 5, 5, 4, 3, 1, 1]])

private theorem hs5144 : b5144.2.all (fun w => decide (numericShortKey w = b5144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5144 : (mixedCheck b5144 || distinguishes numericPairs b5144) = true := by
  rw [show mixedCheck b5144 = true from (numericMixedCheck_eq b5144).symm.trans (by decide +kernel : numericMixedCheck b5144 = true), Bool.true_or]

private theorem pass5144 : (mixedCheck b5144 || distinguishes numericPairs b5144 || distinguishes (singletonReturnSignature [10,15]) b5144) = true := by
  rw [baseline5144, Bool.true_or]

def b5145 : Bucket := ([3725, 327, 1115], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5145 : b5145.2.all (fun w => decide (numericShortKey w = b5145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5145 : (mixedCheck b5145 || distinguishes numericPairs b5145) = true := by
  rw [show mixedCheck b5145 = true from (numericMixedCheck_eq b5145).symm.trans (by decide +kernel : numericMixedCheck b5145 = true), Bool.true_or]

private theorem pass5145 : (mixedCheck b5145 || distinguishes numericPairs b5145 || distinguishes (singletonReturnSignature [10,15]) b5145) = true := by
  rw [baseline5145, Bool.true_or]

def b5146 : Bucket := ([3725, 343, 1233], [[9, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5146 : b5146.2.all (fun w => decide (numericShortKey w = b5146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5146 : (mixedCheck b5146 || distinguishes numericPairs b5146) = true := by
  rw [show mixedCheck b5146 = true from (numericMixedCheck_eq b5146).symm.trans (by decide +kernel : numericMixedCheck b5146 = true), Bool.true_or]

private theorem pass5146 : (mixedCheck b5146 || distinguishes numericPairs b5146 || distinguishes (singletonReturnSignature [10,15]) b5146) = true := by
  rw [baseline5146, Bool.true_or]

def b5147 : Bucket := ([3725, 344, 1223], [[10, 9, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5147 : b5147.2.all (fun w => decide (numericShortKey w = b5147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5147 : (mixedCheck b5147 || distinguishes numericPairs b5147) = true := by
  rw [show mixedCheck b5147 = true from (numericMixedCheck_eq b5147).symm.trans (by decide +kernel : numericMixedCheck b5147 = true), Bool.true_or]

private theorem pass5147 : (mixedCheck b5147 || distinguishes numericPairs b5147 || distinguishes (singletonReturnSignature [10,15]) b5147) = true := by
  rw [baseline5147, Bool.true_or]

def b5148 : Bucket := ([3725, 349, 1225], [[8, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5148 : b5148.2.all (fun w => decide (numericShortKey w = b5148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5148 : (mixedCheck b5148 || distinguishes numericPairs b5148) = true := by
  rw [show mixedCheck b5148 = true from (numericMixedCheck_eq b5148).symm.trans (by decide +kernel : numericMixedCheck b5148 = true), Bool.true_or]

private theorem pass5148 : (mixedCheck b5148 || distinguishes numericPairs b5148 || distinguishes (singletonReturnSignature [10,15]) b5148) = true := by
  rw [baseline5148, Bool.true_or]

def b5149 : Bucket := ([3725, 350, 1225], [[9, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5149 : b5149.2.all (fun w => decide (numericShortKey w = b5149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5149 : (mixedCheck b5149 || distinguishes numericPairs b5149) = true := by
  rw [show mixedCheck b5149 = true from (numericMixedCheck_eq b5149).symm.trans (by decide +kernel : numericMixedCheck b5149 = true), Bool.true_or]

private theorem pass5149 : (mixedCheck b5149 || distinguishes numericPairs b5149 || distinguishes (singletonReturnSignature [10,15]) b5149) = true := by
  rw [baseline5149, Bool.true_or]

def b5150 : Bucket := ([3727, 318, 1047], [[7, 7, 6, 4, 3, 3, 3, 1, 1]])

private theorem hs5150 : b5150.2.all (fun w => decide (numericShortKey w = b5150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5150 : (mixedCheck b5150 || distinguishes numericPairs b5150) = true := by
  rw [show mixedCheck b5150 = true from (numericMixedCheck_eq b5150).symm.trans (by decide +kernel : numericMixedCheck b5150 = true), Bool.true_or]

private theorem pass5150 : (mixedCheck b5150 || distinguishes numericPairs b5150 || distinguishes (singletonReturnSignature [10,15]) b5150) = true := by
  rw [baseline5150, Bool.true_or]

def b5151 : Bucket := ([3728, 335, 1136], [[7, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5151 : b5151.2.all (fun w => decide (numericShortKey w = b5151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5151 : (mixedCheck b5151 || distinguishes numericPairs b5151) = true := by
  rw [show mixedCheck b5151 = true from (numericMixedCheck_eq b5151).symm.trans (by decide +kernel : numericMixedCheck b5151 = true), Bool.true_or]

private theorem pass5151 : (mixedCheck b5151 || distinguishes numericPairs b5151 || distinguishes (singletonReturnSignature [10,15]) b5151) = true := by
  rw [baseline5151, Bool.true_or]

def b5152 : Bucket := ([3728, 342, 1180], [[10, 7, 4, 2, 2, 2, 2, 2, 2, 2], [10, 10, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5152 : b5152.2.all (fun w => decide (numericShortKey w = b5152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5152 : (mixedCheck b5152 || distinguishes numericPairs b5152) = true := by
  rw [show mixedCheck b5152 = true from (numericMixedCheck_eq b5152).symm.trans (by decide +kernel : numericMixedCheck b5152 = true), Bool.true_or]

private theorem pass5152 : (mixedCheck b5152 || distinguishes numericPairs b5152 || distinguishes (singletonReturnSignature [10,15]) b5152) = true := by
  rw [baseline5152, Bool.true_or]

def b5153 : Bucket := ([3729, 330, 1148], [[8, 6, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5153 : b5153.2.all (fun w => decide (numericShortKey w = b5153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5153 : (mixedCheck b5153 || distinguishes numericPairs b5153) = true := by
  rw [show mixedCheck b5153 = true from (numericMixedCheck_eq b5153).symm.trans (by decide +kernel : numericMixedCheck b5153 = true), Bool.true_or]

private theorem pass5153 : (mixedCheck b5153 || distinguishes numericPairs b5153 || distinguishes (singletonReturnSignature [10,15]) b5153) = true := by
  rw [baseline5153, Bool.true_or]

def b5154 : Bucket := ([3729, 342, 1198], [[8, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5154 : b5154.2.all (fun w => decide (numericShortKey w = b5154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5154 : (mixedCheck b5154 || distinguishes numericPairs b5154) = true := by
  rw [show mixedCheck b5154 = true from (numericMixedCheck_eq b5154).symm.trans (by decide +kernel : numericMixedCheck b5154 = true), Bool.true_or]

private theorem pass5154 : (mixedCheck b5154 || distinguishes numericPairs b5154 || distinguishes (singletonReturnSignature [10,15]) b5154) = true := by
  rw [baseline5154, Bool.true_or]

def b5155 : Bucket := ([3730, 317, 1039], [[7, 6, 5, 5, 3, 3, 2, 2, 2]])

private theorem hs5155 : b5155.2.all (fun w => decide (numericShortKey w = b5155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5155 : (mixedCheck b5155 || distinguishes numericPairs b5155) = true := by
  rw [show mixedCheck b5155 = true from (numericMixedCheck_eq b5155).symm.trans (by decide +kernel : numericMixedCheck b5155 = true), Bool.true_or]

private theorem pass5155 : (mixedCheck b5155 || distinguishes numericPairs b5155 || distinguishes (singletonReturnSignature [10,15]) b5155) = true := by
  rw [baseline5155, Bool.true_or]

def b5156 : Bucket := ([3730, 342, 1217], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5156 : b5156.2.all (fun w => decide (numericShortKey w = b5156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5156 : (mixedCheck b5156 || distinguishes numericPairs b5156) = true := by
  rw [show mixedCheck b5156 = true from (numericMixedCheck_eq b5156).symm.trans (by decide +kernel : numericMixedCheck b5156 = true), Bool.true_or]

private theorem pass5156 : (mixedCheck b5156 || distinguishes numericPairs b5156 || distinguishes (singletonReturnSignature [10,15]) b5156) = true := by
  rw [baseline5156, Bool.true_or]

def b5157 : Bucket := ([3731, 341, 1176], [[9, 9, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5157 : b5157.2.all (fun w => decide (numericShortKey w = b5157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5157 : (mixedCheck b5157 || distinguishes numericPairs b5157) = true := by
  rw [show mixedCheck b5157 = true from (numericMixedCheck_eq b5157).symm.trans (by decide +kernel : numericMixedCheck b5157 = true), Bool.true_or]

private theorem pass5157 : (mixedCheck b5157 || distinguishes numericPairs b5157 || distinguishes (singletonReturnSignature [10,15]) b5157) = true := by
  rw [baseline5157, Bool.true_or]

def b5158 : Bucket := ([3731, 345, 1175], [[8, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5158 : b5158.2.all (fun w => decide (numericShortKey w = b5158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5158 : (mixedCheck b5158 || distinguishes numericPairs b5158) = true := by
  rw [show mixedCheck b5158 = true from (numericMixedCheck_eq b5158).symm.trans (by decide +kernel : numericMixedCheck b5158 = true), Bool.true_or]

private theorem pass5158 : (mixedCheck b5158 || distinguishes numericPairs b5158 || distinguishes (singletonReturnSignature [10,15]) b5158) = true := by
  rw [baseline5158, Bool.true_or]

def b5159 : Bucket := ([3731, 353, 1254], [[10, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5159 : b5159.2.all (fun w => decide (numericShortKey w = b5159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5159 : (mixedCheck b5159 || distinguishes numericPairs b5159) = true := by
  rw [show mixedCheck b5159 = true from (numericMixedCheck_eq b5159).symm.trans (by decide +kernel : numericMixedCheck b5159 = true), Bool.true_or]

private theorem pass5159 : (mixedCheck b5159 || distinguishes numericPairs b5159 || distinguishes (singletonReturnSignature [10,15]) b5159) = true := by
  rw [baseline5159, Bool.true_or]

def b5160 : Bucket := ([3731, 359, 1303], [[12, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5160 : b5160.2.all (fun w => decide (numericShortKey w = b5160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5160 : (mixedCheck b5160 || distinguishes numericPairs b5160) = true := by
  rw [show mixedCheck b5160 = true from (numericMixedCheck_eq b5160).symm.trans (by decide +kernel : numericMixedCheck b5160 = true), Bool.true_or]

private theorem pass5160 : (mixedCheck b5160 || distinguishes numericPairs b5160 || distinguishes (singletonReturnSignature [10,15]) b5160) = true := by
  rw [baseline5160, Bool.true_or]

def b5161 : Bucket := ([3732, 362, 1306], [[13, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5161 : b5161.2.all (fun w => decide (numericShortKey w = b5161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5161 : (mixedCheck b5161 || distinguishes numericPairs b5161) = true := by
  rw [show mixedCheck b5161 = true from (numericMixedCheck_eq b5161).symm.trans (by decide +kernel : numericMixedCheck b5161 = true), Bool.true_or]

private theorem pass5161 : (mixedCheck b5161 || distinguishes numericPairs b5161 || distinguishes (singletonReturnSignature [10,15]) b5161) = true := by
  rw [baseline5161, Bool.true_or]

def b5162 : Bucket := ([3733, 313, 1041], [[7, 5, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs5162 : b5162.2.all (fun w => decide (numericShortKey w = b5162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5162 : (mixedCheck b5162 || distinguishes numericPairs b5162) = true := by
  rw [show mixedCheck b5162 = true from (numericMixedCheck_eq b5162).symm.trans (by decide +kernel : numericMixedCheck b5162 = true), Bool.true_or]

private theorem pass5162 : (mixedCheck b5162 || distinguishes numericPairs b5162 || distinguishes (singletonReturnSignature [10,15]) b5162) = true := by
  rw [baseline5162, Bool.true_or]

def b5163 : Bucket := ([3734, 349, 1255], [[9, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5163 : b5163.2.all (fun w => decide (numericShortKey w = b5163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5163 : (mixedCheck b5163 || distinguishes numericPairs b5163) = true := by
  rw [show mixedCheck b5163 = true from (numericMixedCheck_eq b5163).symm.trans (by decide +kernel : numericMixedCheck b5163 = true), Bool.true_or]

private theorem pass5163 : (mixedCheck b5163 || distinguishes numericPairs b5163 || distinguishes (singletonReturnSignature [10,15]) b5163) = true := by
  rw [baseline5163, Bool.true_or]

def b5164 : Bucket := ([3735, 344, 1243], [[9, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5164 : b5164.2.all (fun w => decide (numericShortKey w = b5164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5164 : (mixedCheck b5164 || distinguishes numericPairs b5164) = true := by
  rw [show mixedCheck b5164 = true from (numericMixedCheck_eq b5164).symm.trans (by decide +kernel : numericMixedCheck b5164 = true), Bool.true_or]

private theorem pass5164 : (mixedCheck b5164 || distinguishes numericPairs b5164 || distinguishes (singletonReturnSignature [10,15]) b5164) = true := by
  rw [baseline5164, Bool.true_or]

def b5165 : Bucket := ([3735, 345, 1213], [[8, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5165 : b5165.2.all (fun w => decide (numericShortKey w = b5165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5165 : (mixedCheck b5165 || distinguishes numericPairs b5165) = true := by
  rw [show mixedCheck b5165 = true from (numericMixedCheck_eq b5165).symm.trans (by decide +kernel : numericMixedCheck b5165 = true), Bool.true_or]

private theorem pass5165 : (mixedCheck b5165 || distinguishes numericPairs b5165 || distinguishes (singletonReturnSignature [10,15]) b5165) = true := by
  rw [baseline5165, Bool.true_or]

def b5166 : Bucket := ([3735, 355, 1295], [[12, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5166 : b5166.2.all (fun w => decide (numericShortKey w = b5166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5166 : (mixedCheck b5166 || distinguishes numericPairs b5166) = true := by
  rw [show mixedCheck b5166 = true from (numericMixedCheck_eq b5166).symm.trans (by decide +kernel : numericMixedCheck b5166 = true), Bool.true_or]

private theorem pass5166 : (mixedCheck b5166 || distinguishes numericPairs b5166 || distinguishes (singletonReturnSignature [10,15]) b5166) = true := by
  rw [baseline5166, Bool.true_or]

def b5167 : Bucket := ([3735, 362, 1307], [[13, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5167 : b5167.2.all (fun w => decide (numericShortKey w = b5167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5167 : (mixedCheck b5167 || distinguishes numericPairs b5167) = true := by
  rw [show mixedCheck b5167 = true from (numericMixedCheck_eq b5167).symm.trans (by decide +kernel : numericMixedCheck b5167 = true), Bool.true_or]

private theorem pass5167 : (mixedCheck b5167 || distinguishes numericPairs b5167 || distinguishes (singletonReturnSignature [10,15]) b5167) = true := by
  rw [baseline5167, Bool.true_or]

def b5168 : Bucket := ([3736, 355, 1268], [[10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5168 : b5168.2.all (fun w => decide (numericShortKey w = b5168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5168 : (mixedCheck b5168 || distinguishes numericPairs b5168) = true := by
  rw [show mixedCheck b5168 = true from (numericMixedCheck_eq b5168).symm.trans (by decide +kernel : numericMixedCheck b5168 = true), Bool.true_or]

private theorem pass5168 : (mixedCheck b5168 || distinguishes numericPairs b5168 || distinguishes (singletonReturnSignature [10,15]) b5168) = true := by
  rw [baseline5168, Bool.true_or]

def b5169 : Bucket := ([3737, 348, 1232], [[10, 9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5169 : b5169.2.all (fun w => decide (numericShortKey w = b5169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5169 : (mixedCheck b5169 || distinguishes numericPairs b5169) = true := by
  rw [show mixedCheck b5169 = true from (numericMixedCheck_eq b5169).symm.trans (by decide +kernel : numericMixedCheck b5169 = true), Bool.true_or]

private theorem pass5169 : (mixedCheck b5169 || distinguishes numericPairs b5169 || distinguishes (singletonReturnSignature [10,15]) b5169) = true := by
  rw [baseline5169, Bool.true_or]

def b5170 : Bucket := ([3737, 362, 1304], [[13, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5170 : b5170.2.all (fun w => decide (numericShortKey w = b5170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5170 : (mixedCheck b5170 || distinguishes numericPairs b5170) = true := by
  rw [show mixedCheck b5170 = true from (numericMixedCheck_eq b5170).symm.trans (by decide +kernel : numericMixedCheck b5170 = true), Bool.true_or]

private theorem pass5170 : (mixedCheck b5170 || distinguishes numericPairs b5170 || distinguishes (singletonReturnSignature [10,15]) b5170) = true := by
  rw [baseline5170, Bool.true_or]

def b5171 : Bucket := ([3738, 308, 1008], [[8, 6, 5, 5, 4, 4, 2, 1], [8, 7, 6, 6, 4, 2, 1, 1]])

private theorem hs5171 : b5171.2.all (fun w => decide (numericShortKey w = b5171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5171 : (mixedCheck b5171 || distinguishes numericPairs b5171) = true := by
  rw [show mixedCheck b5171 = true from (numericMixedCheck_eq b5171).symm.trans (by decide +kernel : numericMixedCheck b5171 = true), Bool.true_or]

private theorem pass5171 : (mixedCheck b5171 || distinguishes numericPairs b5171 || distinguishes (singletonReturnSignature [10,15]) b5171) = true := by
  rw [baseline5171, Bool.true_or]

def b5172 : Bucket := ([3738, 327, 1119], [[9, 5, 5, 3, 3, 3, 3, 2, 2], [9, 9, 7, 3, 3, 1, 1, 1, 1]])

private theorem hs5172 : b5172.2.all (fun w => decide (numericShortKey w = b5172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5172 : (mixedCheck b5172 || distinguishes numericPairs b5172) = true := by
  rw [show mixedCheck b5172 = true from (numericMixedCheck_eq b5172).symm.trans (by decide +kernel : numericMixedCheck b5172 = true), Bool.true_or]

private theorem pass5172 : (mixedCheck b5172 || distinguishes numericPairs b5172 || distinguishes (singletonReturnSignature [10,15]) b5172) = true := by
  rw [baseline5172, Bool.true_or]

def b5173 : Bucket := ([3738, 350, 1225], [[9, 9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5173 : b5173.2.all (fun w => decide (numericShortKey w = b5173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5173 : (mixedCheck b5173 || distinguishes numericPairs b5173) = true := by
  rw [show mixedCheck b5173 = true from (numericMixedCheck_eq b5173).symm.trans (by decide +kernel : numericMixedCheck b5173 = true), Bool.true_or]

private theorem pass5173 : (mixedCheck b5173 || distinguishes numericPairs b5173 || distinguishes (singletonReturnSignature [10,15]) b5173) = true := by
  rw [baseline5173, Bool.true_or]

def b5174 : Bucket := ([3739, 338, 1191], [[7, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5174 : b5174.2.all (fun w => decide (numericShortKey w = b5174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5174 : (mixedCheck b5174 || distinguishes numericPairs b5174) = true := by
  rw [show mixedCheck b5174 = true from (numericMixedCheck_eq b5174).symm.trans (by decide +kernel : numericMixedCheck b5174 = true), Bool.true_or]

private theorem pass5174 : (mixedCheck b5174 || distinguishes numericPairs b5174 || distinguishes (singletonReturnSignature [10,15]) b5174) = true := by
  rw [baseline5174, Bool.true_or]

def b5175 : Bucket := ([3739, 340, 1201], [[10, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5175 : b5175.2.all (fun w => decide (numericShortKey w = b5175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5175 : (mixedCheck b5175 || distinguishes numericPairs b5175) = true := by
  rw [show mixedCheck b5175 = true from (numericMixedCheck_eq b5175).symm.trans (by decide +kernel : numericMixedCheck b5175 = true), Bool.true_or]

private theorem pass5175 : (mixedCheck b5175 || distinguishes numericPairs b5175 || distinguishes (singletonReturnSignature [10,15]) b5175) = true := by
  rw [baseline5175, Bool.true_or]

def b5176 : Bucket := ([3740, 319, 1045], [[7, 6, 6, 4, 3, 3, 2, 2, 2]])

private theorem hs5176 : b5176.2.all (fun w => decide (numericShortKey w = b5176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5176 : (mixedCheck b5176 || distinguishes numericPairs b5176) = true := by
  rw [show mixedCheck b5176 = true from (numericMixedCheck_eq b5176).symm.trans (by decide +kernel : numericMixedCheck b5176 = true), Bool.true_or]

private theorem pass5176 : (mixedCheck b5176 || distinguishes numericPairs b5176 || distinguishes (singletonReturnSignature [10,15]) b5176) = true := by
  rw [baseline5176, Bool.true_or]

def b5177 : Bucket := ([3741, 324, 1093], [[8, 5, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs5177 : b5177.2.all (fun w => decide (numericShortKey w = b5177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5177 : (mixedCheck b5177 || distinguishes numericPairs b5177) = true := by
  rw [show mixedCheck b5177 = true from (numericMixedCheck_eq b5177).symm.trans (by decide +kernel : numericMixedCheck b5177 = true), Bool.true_or]

private theorem pass5177 : (mixedCheck b5177 || distinguishes numericPairs b5177 || distinguishes (singletonReturnSignature [10,15]) b5177) = true := by
  rw [baseline5177, Bool.true_or]

def b5178 : Bucket := ([3741, 343, 1206], [[10, 6, 6, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5178 : b5178.2.all (fun w => decide (numericShortKey w = b5178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5178 : (mixedCheck b5178 || distinguishes numericPairs b5178) = true := by
  rw [show mixedCheck b5178 = true from (numericMixedCheck_eq b5178).symm.trans (by decide +kernel : numericMixedCheck b5178 = true), Bool.true_or]

private theorem pass5178 : (mixedCheck b5178 || distinguishes numericPairs b5178 || distinguishes (singletonReturnSignature [10,15]) b5178) = true := by
  rw [baseline5178, Bool.true_or]

def b5179 : Bucket := ([3741, 349, 1234], [[8, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5179 : b5179.2.all (fun w => decide (numericShortKey w = b5179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5179 : (mixedCheck b5179 || distinguishes numericPairs b5179) = true := by
  rw [show mixedCheck b5179 = true from (numericMixedCheck_eq b5179).symm.trans (by decide +kernel : numericMixedCheck b5179 = true), Bool.true_or]

private theorem pass5179 : (mixedCheck b5179 || distinguishes numericPairs b5179 || distinguishes (singletonReturnSignature [10,15]) b5179) = true := by
  rw [baseline5179, Bool.true_or]

def b5180 : Bucket := ([3742, 330, 1157], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5180 : b5180.2.all (fun w => decide (numericShortKey w = b5180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5180 : (mixedCheck b5180 || distinguishes numericPairs b5180) = true := by
  rw [show mixedCheck b5180 = true from (numericMixedCheck_eq b5180).symm.trans (by decide +kernel : numericMixedCheck b5180 = true), Bool.true_or]

private theorem pass5180 : (mixedCheck b5180 || distinguishes numericPairs b5180 || distinguishes (singletonReturnSignature [10,15]) b5180) = true := by
  rw [baseline5180, Bool.true_or]

def b5181 : Bucket := ([3742, 331, 1136], [[7, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5181 : b5181.2.all (fun w => decide (numericShortKey w = b5181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5181 : (mixedCheck b5181 || distinguishes numericPairs b5181) = true := by
  rw [show mixedCheck b5181 = true from (numericMixedCheck_eq b5181).symm.trans (by decide +kernel : numericMixedCheck b5181 = true), Bool.true_or]

private theorem pass5181 : (mixedCheck b5181 || distinguishes numericPairs b5181 || distinguishes (singletonReturnSignature [10,15]) b5181) = true := by
  rw [baseline5181, Bool.true_or]

def b5182 : Bucket := ([3743, 321, 1082], [[8, 8, 7, 5, 2, 2, 1, 1, 1]])

private theorem hs5182 : b5182.2.all (fun w => decide (numericShortKey w = b5182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5182 : (mixedCheck b5182 || distinguishes numericPairs b5182) = true := by
  rw [show mixedCheck b5182 = true from (numericMixedCheck_eq b5182).symm.trans (by decide +kernel : numericMixedCheck b5182 = true), Bool.true_or]

private theorem pass5182 : (mixedCheck b5182 || distinguishes numericPairs b5182 || distinguishes (singletonReturnSignature [10,15]) b5182) = true := by
  rw [baseline5182, Bool.true_or]

def b5183 : Bucket := ([3744, 338, 1210], [[9, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5183 : b5183.2.all (fun w => decide (numericShortKey w = b5183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5183 : (mixedCheck b5183 || distinguishes numericPairs b5183) = true := by
  rw [show mixedCheck b5183 = true from (numericMixedCheck_eq b5183).symm.trans (by decide +kernel : numericMixedCheck b5183 = true), Bool.true_or]

private theorem pass5183 : (mixedCheck b5183 || distinguishes numericPairs b5183 || distinguishes (singletonReturnSignature [10,15]) b5183) = true := by
  rw [baseline5183, Bool.true_or]

def b5184 : Bucket := ([3744, 340, 1186], [[9, 6, 5, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5184 : b5184.2.all (fun w => decide (numericShortKey w = b5184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5184 : (mixedCheck b5184 || distinguishes numericPairs b5184) = true := by
  rw [show mixedCheck b5184 = true from (numericMixedCheck_eq b5184).symm.trans (by decide +kernel : numericMixedCheck b5184 = true), Bool.true_or]

private theorem pass5184 : (mixedCheck b5184 || distinguishes numericPairs b5184 || distinguishes (singletonReturnSignature [10,15]) b5184) = true := by
  rw [baseline5184, Bool.true_or]

def b5185 : Bucket := ([3744, 350, 1263], [[10, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5185 : b5185.2.all (fun w => decide (numericShortKey w = b5185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5185 : (mixedCheck b5185 || distinguishes numericPairs b5185) = true := by
  rw [show mixedCheck b5185 = true from (numericMixedCheck_eq b5185).symm.trans (by decide +kernel : numericMixedCheck b5185 = true), Bool.true_or]

private theorem pass5185 : (mixedCheck b5185 || distinguishes numericPairs b5185 || distinguishes (singletonReturnSignature [10,15]) b5185) = true := by
  rw [baseline5185, Bool.true_or]

def b5186 : Bucket := ([3744, 354, 1295], [[11, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5186 : b5186.2.all (fun w => decide (numericShortKey w = b5186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5186 : (mixedCheck b5186 || distinguishes numericPairs b5186) = true := by
  rw [show mixedCheck b5186 = true from (numericMixedCheck_eq b5186).symm.trans (by decide +kernel : numericMixedCheck b5186 = true), Bool.true_or]

private theorem pass5186 : (mixedCheck b5186 || distinguishes numericPairs b5186 || distinguishes (singletonReturnSignature [10,15]) b5186) = true := by
  rw [baseline5186, Bool.true_or]

def b5187 : Bucket := ([3745, 330, 1103], [[8, 8, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs5187 : b5187.2.all (fun w => decide (numericShortKey w = b5187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5187 : (mixedCheck b5187 || distinguishes numericPairs b5187) = true := by
  rw [show mixedCheck b5187 = true from (numericMixedCheck_eq b5187).symm.trans (by decide +kernel : numericMixedCheck b5187 = true), Bool.true_or]

private theorem pass5187 : (mixedCheck b5187 || distinguishes numericPairs b5187 || distinguishes (singletonReturnSignature [10,15]) b5187) = true := by
  rw [baseline5187, Bool.true_or]

def b5188 : Bucket := ([3745, 330, 1136], [[9, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5188 : b5188.2.all (fun w => decide (numericShortKey w = b5188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5188 : (mixedCheck b5188 || distinguishes numericPairs b5188) = true := by
  rw [show mixedCheck b5188 = true from (numericMixedCheck_eq b5188).symm.trans (by decide +kernel : numericMixedCheck b5188 = true), Bool.true_or]

private theorem pass5188 : (mixedCheck b5188 || distinguishes numericPairs b5188 || distinguishes (singletonReturnSignature [10,15]) b5188) = true := by
  rw [baseline5188, Bool.true_or]

def b5189 : Bucket := ([3746, 319, 1061], [[7, 7, 5, 5, 4, 2, 2, 2, 1]])

private theorem hs5189 : b5189.2.all (fun w => decide (numericShortKey w = b5189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5189 : (mixedCheck b5189 || distinguishes numericPairs b5189) = true := by
  rw [show mixedCheck b5189 = true from (numericMixedCheck_eq b5189).symm.trans (by decide +kernel : numericMixedCheck b5189 = true), Bool.true_or]

private theorem pass5189 : (mixedCheck b5189 || distinguishes numericPairs b5189 || distinguishes (singletonReturnSignature [10,15]) b5189) = true := by
  rw [baseline5189, Bool.true_or]

def b5190 : Bucket := ([3747, 345, 1203], [[10, 10, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5190 : b5190.2.all (fun w => decide (numericShortKey w = b5190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5190 : (mixedCheck b5190 || distinguishes numericPairs b5190) = true := by
  rw [show mixedCheck b5190 = true from (numericMixedCheck_eq b5190).symm.trans (by decide +kernel : numericMixedCheck b5190 = true), Bool.true_or]

private theorem pass5190 : (mixedCheck b5190 || distinguishes numericPairs b5190 || distinguishes (singletonReturnSignature [10,15]) b5190) = true := by
  rw [baseline5190, Bool.true_or]

def b5191 : Bucket := ([3748, 311, 1024], [[8, 7, 5, 5, 5, 2, 2, 1]])

private theorem hs5191 : b5191.2.all (fun w => decide (numericShortKey w = b5191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5191 : (mixedCheck b5191 || distinguishes numericPairs b5191) = true := by
  rw [show mixedCheck b5191 = true from (numericMixedCheck_eq b5191).symm.trans (by decide +kernel : numericMixedCheck b5191 = true), Bool.true_or]

private theorem pass5191 : (mixedCheck b5191 || distinguishes numericPairs b5191 || distinguishes (singletonReturnSignature [10,15]) b5191) = true := by
  rw [baseline5191, Bool.true_or]

def b5192 : Bucket := ([3748, 320, 1080], [[7, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs5192 : b5192.2.all (fun w => decide (numericShortKey w = b5192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5192 : (mixedCheck b5192 || distinguishes numericPairs b5192) = true := by
  rw [show mixedCheck b5192 = true from (numericMixedCheck_eq b5192).symm.trans (by decide +kernel : numericMixedCheck b5192 = true), Bool.true_or]

private theorem pass5192 : (mixedCheck b5192 || distinguishes numericPairs b5192 || distinguishes (singletonReturnSignature [10,15]) b5192) = true := by
  rw [baseline5192, Bool.true_or]

def b5193 : Bucket := ([3748, 334, 1148], [[7, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5193 : b5193.2.all (fun w => decide (numericShortKey w = b5193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5193 : (mixedCheck b5193 || distinguishes numericPairs b5193) = true := by
  rw [show mixedCheck b5193 = true from (numericMixedCheck_eq b5193).symm.trans (by decide +kernel : numericMixedCheck b5193 = true), Bool.true_or]

private theorem pass5193 : (mixedCheck b5193 || distinguishes numericPairs b5193 || distinguishes (singletonReturnSignature [10,15]) b5193) = true := by
  rw [baseline5193, Bool.true_or]

def b5194 : Bucket := ([3748, 354, 1267], [[12, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5194 : b5194.2.all (fun w => decide (numericShortKey w = b5194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5194 : (mixedCheck b5194 || distinguishes numericPairs b5194) = true := by
  rw [show mixedCheck b5194 = true from (numericMixedCheck_eq b5194).symm.trans (by decide +kernel : numericMixedCheck b5194 = true), Bool.true_or]

private theorem pass5194 : (mixedCheck b5194 || distinguishes numericPairs b5194 || distinguishes (singletonReturnSignature [10,15]) b5194) = true := by
  rw [baseline5194, Bool.true_or]

def b5195 : Bucket := ([3749, 320, 1084], [[8, 5, 5, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs5195 : b5195.2.all (fun w => decide (numericShortKey w = b5195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5195 : (mixedCheck b5195 || distinguishes numericPairs b5195) = true := by
  rw [show mixedCheck b5195 = true from (numericMixedCheck_eq b5195).symm.trans (by decide +kernel : numericMixedCheck b5195 = true), Bool.true_or]

private theorem pass5195 : (mixedCheck b5195 || distinguishes numericPairs b5195 || distinguishes (singletonReturnSignature [10,15]) b5195) = true := by
  rw [baseline5195, Bool.true_or]

def b5196 : Bucket := ([3750, 315, 1048], [[7, 6, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs5196 : b5196.2.all (fun w => decide (numericShortKey w = b5196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5196 : (mixedCheck b5196 || distinguishes numericPairs b5196) = true := by
  rw [show mixedCheck b5196 = true from (numericMixedCheck_eq b5196).symm.trans (by decide +kernel : numericMixedCheck b5196 = true), Bool.true_or]

private theorem pass5196 : (mixedCheck b5196 || distinguishes numericPairs b5196 || distinguishes (singletonReturnSignature [10,15]) b5196) = true := by
  rw [baseline5196, Bool.true_or]

def b5197 : Bucket := ([3750, 336, 1161], [[7, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5197 : b5197.2.all (fun w => decide (numericShortKey w = b5197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5197 : (mixedCheck b5197 || distinguishes numericPairs b5197) = true := by
  rw [show mixedCheck b5197 = true from (numericMixedCheck_eq b5197).symm.trans (by decide +kernel : numericMixedCheck b5197 = true), Bool.true_or]

private theorem pass5197 : (mixedCheck b5197 || distinguishes numericPairs b5197 || distinguishes (singletonReturnSignature [10,15]) b5197) = true := by
  rw [baseline5197, Bool.true_or]

def b5198 : Bucket := ([3750, 339, 1184], [[9, 8, 7, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5198 : b5198.2.all (fun w => decide (numericShortKey w = b5198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5198 : (mixedCheck b5198 || distinguishes numericPairs b5198) = true := by
  rw [show mixedCheck b5198 = true from (numericMixedCheck_eq b5198).symm.trans (by decide +kernel : numericMixedCheck b5198 = true), Bool.true_or]

private theorem pass5198 : (mixedCheck b5198 || distinguishes numericPairs b5198 || distinguishes (singletonReturnSignature [10,15]) b5198) = true := by
  rw [baseline5198, Bool.true_or]

def b5199 : Bucket := ([3750, 351, 1228], [[9, 8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5199 : b5199.2.all (fun w => decide (numericShortKey w = b5199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5199 : (mixedCheck b5199 || distinguishes numericPairs b5199) = true := by
  rw [show mixedCheck b5199 = true from (numericMixedCheck_eq b5199).symm.trans (by decide +kernel : numericMixedCheck b5199 = true), Bool.true_or]

private theorem pass5199 : (mixedCheck b5199 || distinguishes numericPairs b5199 || distinguishes (singletonReturnSignature [10,15]) b5199) = true := by
  rw [baseline5199, Bool.true_or]

def b5200 : Bucket := ([3751, 338, 1161], [[7, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5200 : b5200.2.all (fun w => decide (numericShortKey w = b5200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5200 : (mixedCheck b5200 || distinguishes numericPairs b5200) = true := by
  rw [show mixedCheck b5200 = true from (numericMixedCheck_eq b5200).symm.trans (by decide +kernel : numericMixedCheck b5200 = true), Bool.true_or]

private theorem pass5200 : (mixedCheck b5200 || distinguishes numericPairs b5200 || distinguishes (singletonReturnSignature [10,15]) b5200) = true := by
  rw [baseline5200, Bool.true_or]

def b5201 : Bucket := ([3751, 358, 1295], [[12, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5201 : b5201.2.all (fun w => decide (numericShortKey w = b5201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5201 : (mixedCheck b5201 || distinguishes numericPairs b5201) = true := by
  rw [show mixedCheck b5201 = true from (numericMixedCheck_eq b5201).symm.trans (by decide +kernel : numericMixedCheck b5201 = true), Bool.true_or]

private theorem pass5201 : (mixedCheck b5201 || distinguishes numericPairs b5201 || distinguishes (singletonReturnSignature [10,15]) b5201) = true := by
  rw [baseline5201, Bool.true_or]

def b5202 : Bucket := ([3752, 313, 1026], [[8, 6, 6, 4, 4, 3, 3, 1], [8, 7, 7, 5, 3, 3, 1, 1]])

private theorem hs5202 : b5202.2.all (fun w => decide (numericShortKey w = b5202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5202 : (mixedCheck b5202 || distinguishes numericPairs b5202) = true := by
  rw [show mixedCheck b5202 = true from (numericMixedCheck_eq b5202).symm.trans (by decide +kernel : numericMixedCheck b5202 = true), Bool.true_or]

private theorem pass5202 : (mixedCheck b5202 || distinguishes numericPairs b5202 || distinguishes (singletonReturnSignature [10,15]) b5202) = true := by
  rw [baseline5202, Bool.true_or]

def b5203 : Bucket := ([3752, 316, 1039], [[7, 6, 5, 4, 3, 3, 3, 2, 2]])

private theorem hs5203 : b5203.2.all (fun w => decide (numericShortKey w = b5203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5203 : (mixedCheck b5203 || distinguishes numericPairs b5203) = true := by
  rw [show mixedCheck b5203 = true from (numericMixedCheck_eq b5203).symm.trans (by decide +kernel : numericMixedCheck b5203 = true), Bool.true_or]

private theorem pass5203 : (mixedCheck b5203 || distinguishes numericPairs b5203 || distinguishes (singletonReturnSignature [10,15]) b5203) = true := by
  rw [baseline5203, Bool.true_or]

def b5204 : Bucket := ([3752, 319, 1087], [[9, 5, 5, 5, 5, 2, 2, 1, 1], [9, 7, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs5204 : b5204.2.all (fun w => decide (numericShortKey w = b5204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5204 : (mixedCheck b5204 || distinguishes numericPairs b5204) = true := by
  rw [show mixedCheck b5204 = true from (numericMixedCheck_eq b5204).symm.trans (by decide +kernel : numericMixedCheck b5204 = true), Bool.true_or]

private theorem pass5204 : (mixedCheck b5204 || distinguishes numericPairs b5204 || distinguishes (singletonReturnSignature [10,15]) b5204) = true := by
  rw [baseline5204, Bool.true_or]

def b5205 : Bucket := ([3752, 321, 1079], [[6, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5205 : b5205.2.all (fun w => decide (numericShortKey w = b5205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5205 : (mixedCheck b5205 || distinguishes numericPairs b5205) = true := by
  rw [show mixedCheck b5205 = true from (numericMixedCheck_eq b5205).symm.trans (by decide +kernel : numericMixedCheck b5205 = true), Bool.true_or]

private theorem pass5205 : (mixedCheck b5205 || distinguishes numericPairs b5205 || distinguishes (singletonReturnSignature [10,15]) b5205) = true := by
  rw [baseline5205, Bool.true_or]

def b5206 : Bucket := ([3753, 320, 1088], [[7, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5206 : b5206.2.all (fun w => decide (numericShortKey w = b5206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5206 : (mixedCheck b5206 || distinguishes numericPairs b5206) = true := by
  rw [show mixedCheck b5206 = true from (numericMixedCheck_eq b5206).symm.trans (by decide +kernel : numericMixedCheck b5206 = true), Bool.true_or]

private theorem pass5206 : (mixedCheck b5206 || distinguishes numericPairs b5206 || distinguishes (singletonReturnSignature [10,15]) b5206) = true := by
  rw [baseline5206, Bool.true_or]

def b5207 : Bucket := ([3753, 327, 1089], [[8, 8, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs5207 : b5207.2.all (fun w => decide (numericShortKey w = b5207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5207 : (mixedCheck b5207 || distinguishes numericPairs b5207) = true := by
  rw [show mixedCheck b5207 = true from (numericMixedCheck_eq b5207).symm.trans (by decide +kernel : numericMixedCheck b5207 = true), Bool.true_or]

private theorem pass5207 : (mixedCheck b5207 || distinguishes numericPairs b5207 || distinguishes (singletonReturnSignature [10,15]) b5207) = true := by
  rw [baseline5207, Bool.true_or]

def b5208 : Bucket := ([3753, 349, 1259], [[11, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5208 : b5208.2.all (fun w => decide (numericShortKey w = b5208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5208 : (mixedCheck b5208 || distinguishes numericPairs b5208) = true := by
  rw [show mixedCheck b5208 = true from (numericMixedCheck_eq b5208).symm.trans (by decide +kernel : numericMixedCheck b5208 = true), Bool.true_or]

private theorem pass5208 : (mixedCheck b5208 || distinguishes numericPairs b5208 || distinguishes (singletonReturnSignature [10,15]) b5208) = true := by
  rw [baseline5208, Bool.true_or]

def b5209 : Bucket := ([3753, 350, 1239], [[9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5209 : b5209.2.all (fun w => decide (numericShortKey w = b5209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5209 : (mixedCheck b5209 || distinguishes numericPairs b5209) = true := by
  rw [show mixedCheck b5209 = true from (numericMixedCheck_eq b5209).symm.trans (by decide +kernel : numericMixedCheck b5209 = true), Bool.true_or]

private theorem pass5209 : (mixedCheck b5209 || distinguishes numericPairs b5209 || distinguishes (singletonReturnSignature [10,15]) b5209) = true := by
  rw [baseline5209, Bool.true_or]

def b5210 : Bucket := ([3753, 362, 1308], [[13, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5210 : b5210.2.all (fun w => decide (numericShortKey w = b5210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5210 : (mixedCheck b5210 || distinguishes numericPairs b5210) = true := by
  rw [show mixedCheck b5210 = true from (numericMixedCheck_eq b5210).symm.trans (by decide +kernel : numericMixedCheck b5210 = true), Bool.true_or]

private theorem pass5210 : (mixedCheck b5210 || distinguishes numericPairs b5210 || distinguishes (singletonReturnSignature [10,15]) b5210) = true := by
  rw [baseline5210, Bool.true_or]

def b5211 : Bucket := ([3754, 342, 1190], [[7, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5211 : b5211.2.all (fun w => decide (numericShortKey w = b5211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5211 : (mixedCheck b5211 || distinguishes numericPairs b5211) = true := by
  rw [show mixedCheck b5211 = true from (numericMixedCheck_eq b5211).symm.trans (by decide +kernel : numericMixedCheck b5211 = true), Bool.true_or]

private theorem pass5211 : (mixedCheck b5211 || distinguishes numericPairs b5211 || distinguishes (singletonReturnSignature [10,15]) b5211) = true := by
  rw [baseline5211, Bool.true_or]

def b5212 : Bucket := ([3755, 331, 1137], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5212 : b5212.2.all (fun w => decide (numericShortKey w = b5212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5212 : (mixedCheck b5212 || distinguishes numericPairs b5212) = true := by
  rw [show mixedCheck b5212 = true from (numericMixedCheck_eq b5212).symm.trans (by decide +kernel : numericMixedCheck b5212 = true), Bool.true_or]

private theorem pass5212 : (mixedCheck b5212 || distinguishes numericPairs b5212 || distinguishes (singletonReturnSignature [10,15]) b5212) = true := by
  rw [baseline5212, Bool.true_or]

def b5213 : Bucket := ([3755, 337, 1192], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5213 : b5213.2.all (fun w => decide (numericShortKey w = b5213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5213 : (mixedCheck b5213 || distinguishes numericPairs b5213) = true := by
  rw [show mixedCheck b5213 = true from (numericMixedCheck_eq b5213).symm.trans (by decide +kernel : numericMixedCheck b5213 = true), Bool.true_or]

private theorem pass5213 : (mixedCheck b5213 || distinguishes numericPairs b5213 || distinguishes (singletonReturnSignature [10,15]) b5213) = true := by
  rw [baseline5213, Bool.true_or]

def b5214 : Bucket := ([3755, 343, 1221], [[8, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5214 : b5214.2.all (fun w => decide (numericShortKey w = b5214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5214 : (mixedCheck b5214 || distinguishes numericPairs b5214) = true := by
  rw [show mixedCheck b5214 = true from (numericMixedCheck_eq b5214).symm.trans (by decide +kernel : numericMixedCheck b5214 = true), Bool.true_or]

private theorem pass5214 : (mixedCheck b5214 || distinguishes numericPairs b5214 || distinguishes (singletonReturnSignature [10,15]) b5214) = true := by
  rw [baseline5214, Bool.true_or]

def b5215 : Bucket := ([3756, 321, 1087], [[7, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5215 : b5215.2.all (fun w => decide (numericShortKey w = b5215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5215 : (mixedCheck b5215 || distinguishes numericPairs b5215) = true := by
  rw [show mixedCheck b5215 = true from (numericMixedCheck_eq b5215).symm.trans (by decide +kernel : numericMixedCheck b5215 = true), Bool.true_or]

private theorem pass5215 : (mixedCheck b5215 || distinguishes numericPairs b5215 || distinguishes (singletonReturnSignature [10,15]) b5215) = true := by
  rw [baseline5215, Bool.true_or]

def b5216 : Bucket := ([3758, 321, 1085], [[7, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5216 : b5216.2.all (fun w => decide (numericShortKey w = b5216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5216 : (mixedCheck b5216 || distinguishes numericPairs b5216) = true := by
  rw [show mixedCheck b5216 = true from (numericMixedCheck_eq b5216).symm.trans (by decide +kernel : numericMixedCheck b5216 = true), Bool.true_or]

private theorem pass5216 : (mixedCheck b5216 || distinguishes numericPairs b5216 || distinguishes (singletonReturnSignature [10,15]) b5216) = true := by
  rw [baseline5216, Bool.true_or]

def b5217 : Bucket := ([3758, 334, 1138], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5217 : b5217.2.all (fun w => decide (numericShortKey w = b5217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5217 : (mixedCheck b5217 || distinguishes numericPairs b5217) = true := by
  rw [show mixedCheck b5217 = true from (numericMixedCheck_eq b5217).symm.trans (by decide +kernel : numericMixedCheck b5217 = true), Bool.true_or]

private theorem pass5217 : (mixedCheck b5217 || distinguishes numericPairs b5217 || distinguishes (singletonReturnSignature [10,15]) b5217) = true := by
  rw [baseline5217, Bool.true_or]

def b5218 : Bucket := ([3759, 318, 1067], [[8, 5, 5, 5, 3, 3, 3, 2, 1]])

private theorem hs5218 : b5218.2.all (fun w => decide (numericShortKey w = b5218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5218 : (mixedCheck b5218 || distinguishes numericPairs b5218) = true := by
  rw [show mixedCheck b5218 = true from (numericMixedCheck_eq b5218).symm.trans (by decide +kernel : numericMixedCheck b5218 = true), Bool.true_or]

private theorem pass5218 : (mixedCheck b5218 || distinguishes numericPairs b5218 || distinguishes (singletonReturnSignature [10,15]) b5218) = true := by
  rw [baseline5218, Bool.true_or]

def b5219 : Bucket := ([3759, 318, 1078], [[8, 5, 5, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs5219 : b5219.2.all (fun w => decide (numericShortKey w = b5219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5219 : (mixedCheck b5219 || distinguishes numericPairs b5219) = true := by
  rw [show mixedCheck b5219 = true from (numericMixedCheck_eq b5219).symm.trans (by decide +kernel : numericMixedCheck b5219 = true), Bool.true_or]

private theorem pass5219 : (mixedCheck b5219 || distinguishes numericPairs b5219 || distinguishes (singletonReturnSignature [10,15]) b5219) = true := by
  rw [baseline5219, Bool.true_or]

def b5220 : Bucket := ([3759, 326, 1103], [[9, 8, 8, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5220 : b5220.2.all (fun w => decide (numericShortKey w = b5220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5220 : (mixedCheck b5220 || distinguishes numericPairs b5220) = true := by
  rw [show mixedCheck b5220 = true from (numericMixedCheck_eq b5220).symm.trans (by decide +kernel : numericMixedCheck b5220 = true), Bool.true_or]

private theorem pass5220 : (mixedCheck b5220 || distinguishes numericPairs b5220 || distinguishes (singletonReturnSignature [10,15]) b5220) = true := by
  rw [baseline5220, Bool.true_or]

def b5221 : Bucket := ([3759, 326, 1111], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5221 : b5221.2.all (fun w => decide (numericShortKey w = b5221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5221 : (mixedCheck b5221 || distinguishes numericPairs b5221) = true := by
  rw [show mixedCheck b5221 = true from (numericMixedCheck_eq b5221).symm.trans (by decide +kernel : numericMixedCheck b5221 = true), Bool.true_or]

private theorem pass5221 : (mixedCheck b5221 || distinguishes numericPairs b5221 || distinguishes (singletonReturnSignature [10,15]) b5221) = true := by
  rw [baseline5221, Bool.true_or]

def b5222 : Bucket := ([3759, 340, 1222], [[10, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5222 : b5222.2.all (fun w => decide (numericShortKey w = b5222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5222 : (mixedCheck b5222 || distinguishes numericPairs b5222) = true := by
  rw [show mixedCheck b5222 = true from (numericMixedCheck_eq b5222).symm.trans (by decide +kernel : numericMixedCheck b5222 = true), Bool.true_or]

private theorem pass5222 : (mixedCheck b5222 || distinguishes numericPairs b5222 || distinguishes (singletonReturnSignature [10,15]) b5222) = true := by
  rw [baseline5222, Bool.true_or]

def b5223 : Bucket := ([3759, 347, 1209], [[8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5223 : b5223.2.all (fun w => decide (numericShortKey w = b5223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5223 : (mixedCheck b5223 || distinguishes numericPairs b5223) = true := by
  rw [show mixedCheck b5223 = true from (numericMixedCheck_eq b5223).symm.trans (by decide +kernel : numericMixedCheck b5223 = true), Bool.true_or]

private theorem pass5223 : (mixedCheck b5223 || distinguishes numericPairs b5223 || distinguishes (singletonReturnSignature [10,15]) b5223) = true := by
  rw [baseline5223, Bool.true_or]

def b5224 : Bucket := ([3759, 349, 1255], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5224 : b5224.2.all (fun w => decide (numericShortKey w = b5224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5224 : (mixedCheck b5224 || distinguishes numericPairs b5224) = true := by
  rw [show mixedCheck b5224 = true from (numericMixedCheck_eq b5224).symm.trans (by decide +kernel : numericMixedCheck b5224 = true), Bool.true_or]

private theorem pass5224 : (mixedCheck b5224 || distinguishes numericPairs b5224 || distinguishes (singletonReturnSignature [10,15]) b5224) = true := by
  rw [baseline5224, Bool.true_or]

def b5225 : Bucket := ([3760, 329, 1122], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5225 : b5225.2.all (fun w => decide (numericShortKey w = b5225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5225 : (mixedCheck b5225 || distinguishes numericPairs b5225) = true := by
  rw [show mixedCheck b5225 = true from (numericMixedCheck_eq b5225).symm.trans (by decide +kernel : numericMixedCheck b5225 = true), Bool.true_or]

private theorem pass5225 : (mixedCheck b5225 || distinguishes numericPairs b5225 || distinguishes (singletonReturnSignature [10,15]) b5225) = true := by
  rw [baseline5225, Bool.true_or]

def b5226 : Bucket := ([3760, 341, 1204], [[7, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5226 : b5226.2.all (fun w => decide (numericShortKey w = b5226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5226 : (mixedCheck b5226 || distinguishes numericPairs b5226) = true := by
  rw [show mixedCheck b5226 = true from (numericMixedCheck_eq b5226).symm.trans (by decide +kernel : numericMixedCheck b5226 = true), Bool.true_or]

private theorem pass5226 : (mixedCheck b5226 || distinguishes numericPairs b5226 || distinguishes (singletonReturnSignature [10,15]) b5226) = true := by
  rw [baseline5226, Bool.true_or]

def b5227 : Bucket := ([3760, 342, 1202], [[9, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1], [9, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5227 : b5227.2.all (fun w => decide (numericShortKey w = b5227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5227 : (mixedCheck b5227 || distinguishes numericPairs b5227) = true := by
  have pass : numericMixedCheck b5227 = true :=
    numericMixedCheck_of_doubleton (a := [9, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1]) (b := [9, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [9, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1] [9, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1] 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b5227, pass, Bool.true_or]

private theorem pass5227 : (mixedCheck b5227 || distinguishes numericPairs b5227 || distinguishes (singletonReturnSignature [10,15]) b5227) = true := by
  rw [baseline5227, Bool.true_or]

def b5228 : Bucket := ([3761, 322, 1075], [[7, 6, 6, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5228 : b5228.2.all (fun w => decide (numericShortKey w = b5228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5228 : (mixedCheck b5228 || distinguishes numericPairs b5228) = true := by
  rw [show mixedCheck b5228 = true from (numericMixedCheck_eq b5228).symm.trans (by decide +kernel : numericMixedCheck b5228 = true), Bool.true_or]

private theorem pass5228 : (mixedCheck b5228 || distinguishes numericPairs b5228 || distinguishes (singletonReturnSignature [10,15]) b5228) = true := by
  rw [baseline5228, Bool.true_or]

def b5229 : Bucket := ([3761, 358, 1304], [[11, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5229 : b5229.2.all (fun w => decide (numericShortKey w = b5229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5229 : (mixedCheck b5229 || distinguishes numericPairs b5229) = true := by
  rw [show mixedCheck b5229 = true from (numericMixedCheck_eq b5229).symm.trans (by decide +kernel : numericMixedCheck b5229 = true), Bool.true_or]

private theorem pass5229 : (mixedCheck b5229 || distinguishes numericPairs b5229 || distinguishes (singletonReturnSignature [10,15]) b5229) = true := by
  rw [baseline5229, Bool.true_or]

def b5230 : Bucket := ([3761, 361, 1313], [[12, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5230 : b5230.2.all (fun w => decide (numericShortKey w = b5230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5230 : (mixedCheck b5230 || distinguishes numericPairs b5230) = true := by
  rw [show mixedCheck b5230 = true from (numericMixedCheck_eq b5230).symm.trans (by decide +kernel : numericMixedCheck b5230 = true), Bool.true_or]

private theorem pass5230 : (mixedCheck b5230 || distinguishes numericPairs b5230 || distinguishes (singletonReturnSignature [10,15]) b5230) = true := by
  rw [baseline5230, Bool.true_or]

def b5231 : Bucket := ([3762, 348, 1238], [[9, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5231 : b5231.2.all (fun w => decide (numericShortKey w = b5231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5231 : (mixedCheck b5231 || distinguishes numericPairs b5231) = true := by
  rw [show mixedCheck b5231 = true from (numericMixedCheck_eq b5231).symm.trans (by decide +kernel : numericMixedCheck b5231 = true), Bool.true_or]

private theorem pass5231 : (mixedCheck b5231 || distinguishes numericPairs b5231 || distinguishes (singletonReturnSignature [10,15]) b5231) = true := by
  rw [baseline5231, Bool.true_or]

def b5232 : Bucket := ([3763, 331, 1160], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5232 : b5232.2.all (fun w => decide (numericShortKey w = b5232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5232 : (mixedCheck b5232 || distinguishes numericPairs b5232) = true := by
  rw [show mixedCheck b5232 = true from (numericMixedCheck_eq b5232).symm.trans (by decide +kernel : numericMixedCheck b5232 = true), Bool.true_or]

private theorem pass5232 : (mixedCheck b5232 || distinguishes numericPairs b5232 || distinguishes (singletonReturnSignature [10,15]) b5232) = true := by
  rw [baseline5232, Bool.true_or]

def b5233 : Bucket := ([3763, 339, 1168], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5233 : b5233.2.all (fun w => decide (numericShortKey w = b5233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5233 : (mixedCheck b5233 || distinguishes numericPairs b5233) = true := by
  rw [show mixedCheck b5233 = true from (numericMixedCheck_eq b5233).symm.trans (by decide +kernel : numericMixedCheck b5233 = true), Bool.true_or]

private theorem pass5233 : (mixedCheck b5233 || distinguishes numericPairs b5233 || distinguishes (singletonReturnSignature [10,15]) b5233) = true := by
  rw [baseline5233, Bool.true_or]

def b5234 : Bucket := ([3763, 345, 1217], [[10, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5234 : b5234.2.all (fun w => decide (numericShortKey w = b5234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5234 : (mixedCheck b5234 || distinguishes numericPairs b5234) = true := by
  rw [show mixedCheck b5234 = true from (numericMixedCheck_eq b5234).symm.trans (by decide +kernel : numericMixedCheck b5234 = true), Bool.true_or]

private theorem pass5234 : (mixedCheck b5234 || distinguishes numericPairs b5234 || distinguishes (singletonReturnSignature [10,15]) b5234) = true := by
  rw [baseline5234, Bool.true_or]

def b5235 : Bucket := ([3763, 348, 1195], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5235 : b5235.2.all (fun w => decide (numericShortKey w = b5235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5235 : (mixedCheck b5235 || distinguishes numericPairs b5235) = true := by
  rw [show mixedCheck b5235 = true from (numericMixedCheck_eq b5235).symm.trans (by decide +kernel : numericMixedCheck b5235 = true), Bool.true_or]

private theorem pass5235 : (mixedCheck b5235 || distinguishes numericPairs b5235 || distinguishes (singletonReturnSignature [10,15]) b5235) = true := by
  rw [baseline5235, Bool.true_or]

def b5236 : Bucket := ([3764, 316, 1046], [[7, 7, 5, 4, 4, 3, 3, 1, 1]])

private theorem hs5236 : b5236.2.all (fun w => decide (numericShortKey w = b5236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5236 : (mixedCheck b5236 || distinguishes numericPairs b5236) = true := by
  rw [show mixedCheck b5236 = true from (numericMixedCheck_eq b5236).symm.trans (by decide +kernel : numericMixedCheck b5236 = true), Bool.true_or]

private theorem pass5236 : (mixedCheck b5236 || distinguishes numericPairs b5236 || distinguishes (singletonReturnSignature [10,15]) b5236) = true := by
  rw [baseline5236, Bool.true_or]

def b5237 : Bucket := ([3764, 343, 1235], [[9, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5237 : b5237.2.all (fun w => decide (numericShortKey w = b5237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5237 : (mixedCheck b5237 || distinguishes numericPairs b5237) = true := by
  rw [show mixedCheck b5237 = true from (numericMixedCheck_eq b5237).symm.trans (by decide +kernel : numericMixedCheck b5237 = true), Bool.true_or]

private theorem pass5237 : (mixedCheck b5237 || distinguishes numericPairs b5237 || distinguishes (singletonReturnSignature [10,15]) b5237) = true := by
  rw [baseline5237, Bool.true_or]

def b5238 : Bucket := ([3765, 324, 1102], [[8, 7, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs5238 : b5238.2.all (fun w => decide (numericShortKey w = b5238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5238 : (mixedCheck b5238 || distinguishes numericPairs b5238) = true := by
  rw [show mixedCheck b5238 = true from (numericMixedCheck_eq b5238).symm.trans (by decide +kernel : numericMixedCheck b5238 = true), Bool.true_or]

private theorem pass5238 : (mixedCheck b5238 || distinguishes numericPairs b5238 || distinguishes (singletonReturnSignature [10,15]) b5238) = true := by
  rw [baseline5238, Bool.true_or]

def b5239 : Bucket := ([3765, 325, 1089], [[8, 7, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs5239 : b5239.2.all (fun w => decide (numericShortKey w = b5239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5239 : (mixedCheck b5239 || distinguishes numericPairs b5239) = true := by
  rw [show mixedCheck b5239 = true from (numericMixedCheck_eq b5239).symm.trans (by decide +kernel : numericMixedCheck b5239 = true), Bool.true_or]

private theorem pass5239 : (mixedCheck b5239 || distinguishes numericPairs b5239 || distinguishes (singletonReturnSignature [10,15]) b5239) = true := by
  rw [baseline5239, Bool.true_or]

def b5240 : Bucket := ([3765, 343, 1235], [[10, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5240 : b5240.2.all (fun w => decide (numericShortKey w = b5240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5240 : (mixedCheck b5240 || distinguishes numericPairs b5240) = true := by
  rw [show mixedCheck b5240 = true from (numericMixedCheck_eq b5240).symm.trans (by decide +kernel : numericMixedCheck b5240 = true), Bool.true_or]

private theorem pass5240 : (mixedCheck b5240 || distinguishes numericPairs b5240 || distinguishes (singletonReturnSignature [10,15]) b5240) = true := by
  rw [baseline5240, Bool.true_or]

def b5241 : Bucket := ([3765, 351, 1241], [[10, 9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5241 : b5241.2.all (fun w => decide (numericShortKey w = b5241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5241 : (mixedCheck b5241 || distinguishes numericPairs b5241) = true := by
  rw [show mixedCheck b5241 = true from (numericMixedCheck_eq b5241).symm.trans (by decide +kernel : numericMixedCheck b5241 = true), Bool.true_or]

private theorem pass5241 : (mixedCheck b5241 || distinguishes numericPairs b5241 || distinguishes (singletonReturnSignature [10,15]) b5241) = true := by
  rw [baseline5241, Bool.true_or]

def b5242 : Bucket := ([3766, 321, 1087], [[7, 7, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs5242 : b5242.2.all (fun w => decide (numericShortKey w = b5242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5242 : (mixedCheck b5242 || distinguishes numericPairs b5242) = true := by
  rw [show mixedCheck b5242 = true from (numericMixedCheck_eq b5242).symm.trans (by decide +kernel : numericMixedCheck b5242 = true), Bool.true_or]

private theorem pass5242 : (mixedCheck b5242 || distinguishes numericPairs b5242 || distinguishes (singletonReturnSignature [10,15]) b5242) = true := by
  rw [baseline5242, Bool.true_or]

def b5243 : Bucket := ([3766, 323, 1114], [[9, 5, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs5243 : b5243.2.all (fun w => decide (numericShortKey w = b5243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5243 : (mixedCheck b5243 || distinguishes numericPairs b5243) = true := by
  rw [show mixedCheck b5243 = true from (numericMixedCheck_eq b5243).symm.trans (by decide +kernel : numericMixedCheck b5243 = true), Bool.true_or]

private theorem pass5243 : (mixedCheck b5243 || distinguishes numericPairs b5243 || distinguishes (singletonReturnSignature [10,15]) b5243) = true := by
  rw [baseline5243, Bool.true_or]

def b5244 : Bucket := ([3766, 330, 1100], [[8, 6, 6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs5244 : b5244.2.all (fun w => decide (numericShortKey w = b5244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5244 : (mixedCheck b5244 || distinguishes numericPairs b5244) = true := by
  rw [show mixedCheck b5244 = true from (numericMixedCheck_eq b5244).symm.trans (by decide +kernel : numericMixedCheck b5244 = true), Bool.true_or]

private theorem pass5244 : (mixedCheck b5244 || distinguishes numericPairs b5244 || distinguishes (singletonReturnSignature [10,15]) b5244) = true := by
  rw [baseline5244, Bool.true_or]

def b5245 : Bucket := ([3766, 341, 1180], [[9, 8, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5245 : b5245.2.all (fun w => decide (numericShortKey w = b5245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5245 : (mixedCheck b5245 || distinguishes numericPairs b5245) = true := by
  rw [show mixedCheck b5245 = true from (numericMixedCheck_eq b5245).symm.trans (by decide +kernel : numericMixedCheck b5245 = true), Bool.true_or]

private theorem pass5245 : (mixedCheck b5245 || distinguishes numericPairs b5245 || distinguishes (singletonReturnSignature [10,15]) b5245) = true := by
  rw [baseline5245, Bool.true_or]

def b5246 : Bucket := ([3766, 352, 1234], [[9, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5246 : b5246.2.all (fun w => decide (numericShortKey w = b5246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5246 : (mixedCheck b5246 || distinguishes numericPairs b5246) = true := by
  rw [show mixedCheck b5246 = true from (numericMixedCheck_eq b5246).symm.trans (by decide +kernel : numericMixedCheck b5246 = true), Bool.true_or]

private theorem pass5246 : (mixedCheck b5246 || distinguishes numericPairs b5246 || distinguishes (singletonReturnSignature [10,15]) b5246) = true := by
  rw [baseline5246, Bool.true_or]

def b5247 : Bucket := ([3767, 328, 1112], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5247 : b5247.2.all (fun w => decide (numericShortKey w = b5247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5247 : (mixedCheck b5247 || distinguishes numericPairs b5247) = true := by
  rw [show mixedCheck b5247 = true from (numericMixedCheck_eq b5247).symm.trans (by decide +kernel : numericMixedCheck b5247 = true), Bool.true_or]

private theorem pass5247 : (mixedCheck b5247 || distinguishes numericPairs b5247 || distinguishes (singletonReturnSignature [10,15]) b5247) = true := by
  rw [baseline5247, Bool.true_or]

def chunk40 : List Bucket := [b5120, b5121, b5122, b5123, b5124, b5125, b5126, b5127, b5128, b5129, b5130, b5131, b5132, b5133, b5134, b5135, b5136, b5137, b5138, b5139, b5140, b5141, b5142, b5143, b5144, b5145, b5146, b5147, b5148, b5149, b5150, b5151, b5152, b5153, b5154, b5155, b5156, b5157, b5158, b5159, b5160, b5161, b5162, b5163, b5164, b5165, b5166, b5167, b5168, b5169, b5170, b5171, b5172, b5173, b5174, b5175, b5176, b5177, b5178, b5179, b5180, b5181, b5182, b5183, b5184, b5185, b5186, b5187, b5188, b5189, b5190, b5191, b5192, b5193, b5194, b5195, b5196, b5197, b5198, b5199, b5200, b5201, b5202, b5203, b5204, b5205, b5206, b5207, b5208, b5209, b5210, b5211, b5212, b5213, b5214, b5215, b5216, b5217, b5218, b5219, b5220, b5221, b5222, b5223, b5224, b5225, b5226, b5227, b5228, b5229, b5230, b5231, b5232, b5233, b5234, b5235, b5236, b5237, b5238, b5239, b5240, b5241, b5242, b5243, b5244, b5245, b5246, b5247]

theorem chunk40_checks : chunk40.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, Bool.true_and, pass5120, pass5121, pass5122, pass5123, pass5124, pass5125, pass5126, pass5127, pass5128, pass5129, pass5130, pass5131, pass5132, pass5133, pass5134, pass5135, pass5136, pass5137, pass5138, pass5139, pass5140, pass5141, pass5142, pass5143, pass5144, pass5145, pass5146, pass5147, pass5148, pass5149, pass5150, pass5151, pass5152, pass5153, pass5154, pass5155, pass5156, pass5157, pass5158, pass5159, pass5160, pass5161, pass5162, pass5163, pass5164, pass5165, pass5166, pass5167, pass5168, pass5169, pass5170, pass5171, pass5172, pass5173, pass5174, pass5175, pass5176, pass5177, pass5178, pass5179, pass5180, pass5181, pass5182, pass5183, pass5184, pass5185, pass5186, pass5187, pass5188, pass5189, pass5190, pass5191, pass5192, pass5193, pass5194, pass5195, pass5196, pass5197, pass5198, pass5199, pass5200, pass5201, pass5202, pass5203, pass5204, pass5205, pass5206, pass5207, pass5208, pass5209, pass5210, pass5211, pass5212, pass5213, pass5214, pass5215, pass5216, pass5217, pass5218, pass5219, pass5220, pass5221, pass5222, pass5223, pass5224, pass5225, pass5226, pass5227, pass5228, pass5229, pass5230, pass5231, pass5232, pass5233, pass5234, pass5235, pass5236, pass5237, pass5238, pass5239, pass5240, pass5241, pass5242, pass5243, pass5244, pass5245, pass5246, pass5247]

theorem chunk40_keys : chunk40.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, Bool.true_and, hs5120, hs5121, hs5122, hs5123, hs5124, hs5125, hs5126, hs5127, hs5128, hs5129, hs5130, hs5131, hs5132, hs5133, hs5134, hs5135, hs5136, hs5137, hs5138, hs5139, hs5140, hs5141, hs5142, hs5143, hs5144, hs5145, hs5146, hs5147, hs5148, hs5149, hs5150, hs5151, hs5152, hs5153, hs5154, hs5155, hs5156, hs5157, hs5158, hs5159, hs5160, hs5161, hs5162, hs5163, hs5164, hs5165, hs5166, hs5167, hs5168, hs5169, hs5170, hs5171, hs5172, hs5173, hs5174, hs5175, hs5176, hs5177, hs5178, hs5179, hs5180, hs5181, hs5182, hs5183, hs5184, hs5185, hs5186, hs5187, hs5188, hs5189, hs5190, hs5191, hs5192, hs5193, hs5194, hs5195, hs5196, hs5197, hs5198, hs5199, hs5200, hs5201, hs5202, hs5203, hs5204, hs5205, hs5206, hs5207, hs5208, hs5209, hs5210, hs5211, hs5212, hs5213, hs5214, hs5215, hs5216, hs5217, hs5218, hs5219, hs5220, hs5221, hs5222, hs5223, hs5224, hs5225, hs5226, hs5227, hs5228, hs5229, hs5230, hs5231, hs5232, hs5233, hs5234, hs5235, hs5236, hs5237, hs5238, hs5239, hs5240, hs5241, hs5242, hs5243, hs5244, hs5245, hs5246, hs5247]

end AllDiagrams.NumericCompact35
