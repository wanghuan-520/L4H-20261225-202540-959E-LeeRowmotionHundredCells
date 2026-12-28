import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10240 : Bucket := ([6743, 377, 1495], [[9, 6, 6, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs10240 : b10240.2.all (fun w => decide (numericShortKey w = b10240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10240 : (mixedCheck b10240 || distinguishes numericPairs b10240) = true := by
  rw [show mixedCheck b10240 = true from (numericMixedCheck_eq b10240).symm.trans (by decide +kernel : numericMixedCheck b10240 = true), Bool.true_or]

private theorem pass10240 : (mixedCheck b10240 || distinguishes numericPairs b10240 || distinguishes (singletonReturnSignature [32]) b10240) = true := by
  rw [baseline10240, Bool.true_or]

def b10241 : Bucket := ([6744, 398, 1638], [[10, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10241 : b10241.2.all (fun w => decide (numericShortKey w = b10241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10241 : (mixedCheck b10241 || distinguishes numericPairs b10241) = true := by
  rw [show mixedCheck b10241 = true from (numericMixedCheck_eq b10241).symm.trans (by decide +kernel : numericMixedCheck b10241 = true), Bool.true_or]

private theorem pass10241 : (mixedCheck b10241 || distinguishes numericPairs b10241 || distinguishes (singletonReturnSignature [32]) b10241) = true := by
  rw [baseline10241, Bool.true_or]

def b10242 : Bucket := ([6746, 392, 1589], [[10, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10242 : b10242.2.all (fun w => decide (numericShortKey w = b10242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10242 : (mixedCheck b10242 || distinguishes numericPairs b10242) = true := by
  rw [show mixedCheck b10242 = true from (numericMixedCheck_eq b10242).symm.trans (by decide +kernel : numericMixedCheck b10242 = true), Bool.true_or]

private theorem pass10242 : (mixedCheck b10242 || distinguishes numericPairs b10242 || distinguishes (singletonReturnSignature [32]) b10242) = true := by
  rw [baseline10242, Bool.true_or]

def b10243 : Bucket := ([6746, 394, 1618], [[10, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10243 : b10243.2.all (fun w => decide (numericShortKey w = b10243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10243 : (mixedCheck b10243 || distinguishes numericPairs b10243) = true := by
  rw [show mixedCheck b10243 = true from (numericMixedCheck_eq b10243).symm.trans (by decide +kernel : numericMixedCheck b10243 = true), Bool.true_or]

private theorem pass10243 : (mixedCheck b10243 || distinguishes numericPairs b10243 || distinguishes (singletonReturnSignature [32]) b10243) = true := by
  rw [baseline10243, Bool.true_or]

def b10244 : Bucket := ([6747, 390, 1584], [[9, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10244 : b10244.2.all (fun w => decide (numericShortKey w = b10244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10244 : (mixedCheck b10244 || distinguishes numericPairs b10244) = true := by
  rw [show mixedCheck b10244 = true from (numericMixedCheck_eq b10244).symm.trans (by decide +kernel : numericMixedCheck b10244 = true), Bool.true_or]

private theorem pass10244 : (mixedCheck b10244 || distinguishes numericPairs b10244 || distinguishes (singletonReturnSignature [32]) b10244) = true := by
  rw [baseline10244, Bool.true_or]

def b10245 : Bucket := ([6750, 386, 1556], [[9, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10245 : b10245.2.all (fun w => decide (numericShortKey w = b10245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10245 : (mixedCheck b10245 || distinguishes numericPairs b10245) = true := by
  rw [show mixedCheck b10245 = true from (numericMixedCheck_eq b10245).symm.trans (by decide +kernel : numericMixedCheck b10245 = true), Bool.true_or]

private theorem pass10245 : (mixedCheck b10245 || distinguishes numericPairs b10245 || distinguishes (singletonReturnSignature [32]) b10245) = true := by
  rw [baseline10245, Bool.true_or]

def b10246 : Bucket := ([6751, 398, 1619], [[9, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10246 : b10246.2.all (fun w => decide (numericShortKey w = b10246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10246 : (mixedCheck b10246 || distinguishes numericPairs b10246) = true := by
  rw [show mixedCheck b10246 = true from (numericMixedCheck_eq b10246).symm.trans (by decide +kernel : numericMixedCheck b10246 = true), Bool.true_or]

private theorem pass10246 : (mixedCheck b10246 || distinguishes numericPairs b10246 || distinguishes (singletonReturnSignature [32]) b10246) = true := by
  rw [baseline10246, Bool.true_or]

def b10247 : Bucket := ([6755, 383, 1518], [[9, 9, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10247 : b10247.2.all (fun w => decide (numericShortKey w = b10247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10247 : (mixedCheck b10247 || distinguishes numericPairs b10247) = true := by
  rw [show mixedCheck b10247 = true from (numericMixedCheck_eq b10247).symm.trans (by decide +kernel : numericMixedCheck b10247 = true), Bool.true_or]

private theorem pass10247 : (mixedCheck b10247 || distinguishes numericPairs b10247 || distinguishes (singletonReturnSignature [32]) b10247) = true := by
  rw [baseline10247, Bool.true_or]

def b10248 : Bucket := ([6757, 395, 1609], [[10, 9, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10248 : b10248.2.all (fun w => decide (numericShortKey w = b10248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10248 : (mixedCheck b10248 || distinguishes numericPairs b10248) = true := by
  rw [show mixedCheck b10248 = true from (numericMixedCheck_eq b10248).symm.trans (by decide +kernel : numericMixedCheck b10248 = true), Bool.true_or]

private theorem pass10248 : (mixedCheck b10248 || distinguishes numericPairs b10248 || distinguishes (singletonReturnSignature [32]) b10248) = true := by
  rw [baseline10248, Bool.true_or]

def b10249 : Bucket := ([6758, 409, 1711], [[12, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10249 : b10249.2.all (fun w => decide (numericShortKey w = b10249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10249 : (mixedCheck b10249 || distinguishes numericPairs b10249) = true := by
  rw [show mixedCheck b10249 = true from (numericMixedCheck_eq b10249).symm.trans (by decide +kernel : numericMixedCheck b10249 = true), Bool.true_or]

private theorem pass10249 : (mixedCheck b10249 || distinguishes numericPairs b10249 || distinguishes (singletonReturnSignature [32]) b10249) = true := by
  rw [baseline10249, Bool.true_or]

def b10250 : Bucket := ([6759, 376, 1470], [[8, 7, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs10250 : b10250.2.all (fun w => decide (numericShortKey w = b10250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10250 : (mixedCheck b10250 || distinguishes numericPairs b10250) = true := by
  rw [show mixedCheck b10250 = true from (numericMixedCheck_eq b10250).symm.trans (by decide +kernel : numericMixedCheck b10250 = true), Bool.true_or]

private theorem pass10250 : (mixedCheck b10250 || distinguishes numericPairs b10250 || distinguishes (singletonReturnSignature [32]) b10250) = true := by
  rw [baseline10250, Bool.true_or]

def b10251 : Bucket := ([6759, 388, 1578], [[9, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10251 : b10251.2.all (fun w => decide (numericShortKey w = b10251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10251 : (mixedCheck b10251 || distinguishes numericPairs b10251) = true := by
  rw [show mixedCheck b10251 = true from (numericMixedCheck_eq b10251).symm.trans (by decide +kernel : numericMixedCheck b10251 = true), Bool.true_or]

private theorem pass10251 : (mixedCheck b10251 || distinguishes numericPairs b10251 || distinguishes (singletonReturnSignature [32]) b10251) = true := by
  rw [baseline10251, Bool.true_or]

def b10252 : Bucket := ([6759, 396, 1605], [[8, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10252 : b10252.2.all (fun w => decide (numericShortKey w = b10252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10252 : (mixedCheck b10252 || distinguishes numericPairs b10252) = true := by
  rw [show mixedCheck b10252 = true from (numericMixedCheck_eq b10252).symm.trans (by decide +kernel : numericMixedCheck b10252 = true), Bool.true_or]

private theorem pass10252 : (mixedCheck b10252 || distinguishes numericPairs b10252 || distinguishes (singletonReturnSignature [32]) b10252) = true := by
  rw [baseline10252, Bool.true_or]

def b10253 : Bucket := ([6760, 396, 1632], [[9, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10253 : b10253.2.all (fun w => decide (numericShortKey w = b10253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10253 : (mixedCheck b10253 || distinguishes numericPairs b10253) = true := by
  rw [show mixedCheck b10253 = true from (numericMixedCheck_eq b10253).symm.trans (by decide +kernel : numericMixedCheck b10253 = true), Bool.true_or]

private theorem pass10253 : (mixedCheck b10253 || distinguishes numericPairs b10253 || distinguishes (singletonReturnSignature [32]) b10253) = true := by
  rw [baseline10253, Bool.true_or]

def b10254 : Bucket := ([6761, 396, 1642], [[10, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10254 : b10254.2.all (fun w => decide (numericShortKey w = b10254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10254 : (mixedCheck b10254 || distinguishes numericPairs b10254) = true := by
  rw [show mixedCheck b10254 = true from (numericMixedCheck_eq b10254).symm.trans (by decide +kernel : numericMixedCheck b10254 = true), Bool.true_or]

private theorem pass10254 : (mixedCheck b10254 || distinguishes numericPairs b10254 || distinguishes (singletonReturnSignature [32]) b10254) = true := by
  rw [baseline10254, Bool.true_or]

def b10255 : Bucket := ([6761, 402, 1670], [[10, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10255 : b10255.2.all (fun w => decide (numericShortKey w = b10255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10255 : (mixedCheck b10255 || distinguishes numericPairs b10255) = true := by
  rw [show mixedCheck b10255 = true from (numericMixedCheck_eq b10255).symm.trans (by decide +kernel : numericMixedCheck b10255 = true), Bool.true_or]

private theorem pass10255 : (mixedCheck b10255 || distinguishes numericPairs b10255 || distinguishes (singletonReturnSignature [32]) b10255) = true := by
  rw [baseline10255, Bool.true_or]

def b10256 : Bucket := ([6765, 396, 1622], [[10, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10256 : b10256.2.all (fun w => decide (numericShortKey w = b10256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10256 : (mixedCheck b10256 || distinguishes numericPairs b10256) = true := by
  rw [show mixedCheck b10256 = true from (numericMixedCheck_eq b10256).symm.trans (by decide +kernel : numericMixedCheck b10256 = true), Bool.true_or]

private theorem pass10256 : (mixedCheck b10256 || distinguishes numericPairs b10256 || distinguishes (singletonReturnSignature [32]) b10256) = true := by
  rw [baseline10256, Bool.true_or]

def b10257 : Bucket := ([6767, 393, 1593], [[10, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10257 : b10257.2.all (fun w => decide (numericShortKey w = b10257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10257 : (mixedCheck b10257 || distinguishes numericPairs b10257) = true := by
  rw [show mixedCheck b10257 = true from (numericMixedCheck_eq b10257).symm.trans (by decide +kernel : numericMixedCheck b10257 = true), Bool.true_or]

private theorem pass10257 : (mixedCheck b10257 || distinguishes numericPairs b10257 || distinguishes (singletonReturnSignature [32]) b10257) = true := by
  rw [baseline10257, Bool.true_or]

def b10258 : Bucket := ([6767, 395, 1620], [[11, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10258 : b10258.2.all (fun w => decide (numericShortKey w = b10258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10258 : (mixedCheck b10258 || distinguishes numericPairs b10258) = true := by
  rw [show mixedCheck b10258 = true from (numericMixedCheck_eq b10258).symm.trans (by decide +kernel : numericMixedCheck b10258 = true), Bool.true_or]

private theorem pass10258 : (mixedCheck b10258 || distinguishes numericPairs b10258 || distinguishes (singletonReturnSignature [32]) b10258) = true := by
  rw [baseline10258, Bool.true_or]

def b10259 : Bucket := ([6769, 380, 1503], [[8, 7, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10259 : b10259.2.all (fun w => decide (numericShortKey w = b10259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10259 : (mixedCheck b10259 || distinguishes numericPairs b10259) = true := by
  rw [show mixedCheck b10259 = true from (numericMixedCheck_eq b10259).symm.trans (by decide +kernel : numericMixedCheck b10259 = true), Bool.true_or]

private theorem pass10259 : (mixedCheck b10259 || distinguishes numericPairs b10259 || distinguishes (singletonReturnSignature [32]) b10259) = true := by
  rw [baseline10259, Bool.true_or]

def b10260 : Bucket := ([6769, 384, 1529], [[9, 7, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs10260 : b10260.2.all (fun w => decide (numericShortKey w = b10260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10260 : (mixedCheck b10260 || distinguishes numericPairs b10260) = true := by
  rw [show mixedCheck b10260 = true from (numericMixedCheck_eq b10260).symm.trans (by decide +kernel : numericMixedCheck b10260 = true), Bool.true_or]

private theorem pass10260 : (mixedCheck b10260 || distinguishes numericPairs b10260 || distinguishes (singletonReturnSignature [32]) b10260) = true := by
  rw [baseline10260, Bool.true_or]

def b10261 : Bucket := ([6769, 393, 1603], [[9, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10261 : b10261.2.all (fun w => decide (numericShortKey w = b10261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10261 : (mixedCheck b10261 || distinguishes numericPairs b10261) = true := by
  rw [show mixedCheck b10261 = true from (numericMixedCheck_eq b10261).symm.trans (by decide +kernel : numericMixedCheck b10261 = true), Bool.true_or]

private theorem pass10261 : (mixedCheck b10261 || distinguishes numericPairs b10261 || distinguishes (singletonReturnSignature [32]) b10261) = true := by
  rw [baseline10261, Bool.true_or]

def b10262 : Bucket := ([6771, 388, 1575], [[9, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10262 : b10262.2.all (fun w => decide (numericShortKey w = b10262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10262 : (mixedCheck b10262 || distinguishes numericPairs b10262) = true := by
  rw [show mixedCheck b10262 = true from (numericMixedCheck_eq b10262).symm.trans (by decide +kernel : numericMixedCheck b10262 = true), Bool.true_or]

private theorem pass10262 : (mixedCheck b10262 || distinguishes numericPairs b10262 || distinguishes (singletonReturnSignature [32]) b10262) = true := by
  rw [baseline10262, Bool.true_or]

def b10263 : Bucket := ([6772, 382, 1524], [[8, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10263 : b10263.2.all (fun w => decide (numericShortKey w = b10263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10263 : (mixedCheck b10263 || distinguishes numericPairs b10263) = true := by
  rw [show mixedCheck b10263 = true from (numericMixedCheck_eq b10263).symm.trans (by decide +kernel : numericMixedCheck b10263 = true), Bool.true_or]

private theorem pass10263 : (mixedCheck b10263 || distinguishes numericPairs b10263 || distinguishes (singletonReturnSignature [32]) b10263) = true := by
  rw [baseline10263, Bool.true_or]

def b10264 : Bucket := ([6772, 389, 1573], [[9, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10264 : b10264.2.all (fun w => decide (numericShortKey w = b10264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10264 : (mixedCheck b10264 || distinguishes numericPairs b10264) = true := by
  rw [show mixedCheck b10264 = true from (numericMixedCheck_eq b10264).symm.trans (by decide +kernel : numericMixedCheck b10264 = true), Bool.true_or]

private theorem pass10264 : (mixedCheck b10264 || distinguishes numericPairs b10264 || distinguishes (singletonReturnSignature [32]) b10264) = true := by
  rw [baseline10264, Bool.true_or]

def b10265 : Bucket := ([6773, 392, 1602], [[10, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10265 : b10265.2.all (fun w => decide (numericShortKey w = b10265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10265 : (mixedCheck b10265 || distinguishes numericPairs b10265) = true := by
  rw [show mixedCheck b10265 = true from (numericMixedCheck_eq b10265).symm.trans (by decide +kernel : numericMixedCheck b10265 = true), Bool.true_or]

private theorem pass10265 : (mixedCheck b10265 || distinguishes numericPairs b10265 || distinguishes (singletonReturnSignature [32]) b10265) = true := by
  rw [baseline10265, Bool.true_or]

def b10266 : Bucket := ([6773, 400, 1661], [[11, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10266 : b10266.2.all (fun w => decide (numericShortKey w = b10266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10266 : (mixedCheck b10266 || distinguishes numericPairs b10266) = true := by
  rw [show mixedCheck b10266 = true from (numericMixedCheck_eq b10266).symm.trans (by decide +kernel : numericMixedCheck b10266 = true), Bool.true_or]

private theorem pass10266 : (mixedCheck b10266 || distinguishes numericPairs b10266 || distinguishes (singletonReturnSignature [32]) b10266) = true := by
  rw [baseline10266, Bool.true_or]

def b10267 : Bucket := ([6775, 400, 1655], [[11, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10267 : b10267.2.all (fun w => decide (numericShortKey w = b10267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10267 : (mixedCheck b10267 || distinguishes numericPairs b10267) = true := by
  rw [show mixedCheck b10267 = true from (numericMixedCheck_eq b10267).symm.trans (by decide +kernel : numericMixedCheck b10267 = true), Bool.true_or]

private theorem pass10267 : (mixedCheck b10267 || distinguishes numericPairs b10267 || distinguishes (singletonReturnSignature [32]) b10267) = true := by
  rw [baseline10267, Bool.true_or]

def b10268 : Bucket := ([6776, 385, 1536], [[9, 8, 6, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10268 : b10268.2.all (fun w => decide (numericShortKey w = b10268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10268 : (mixedCheck b10268 || distinguishes numericPairs b10268) = true := by
  rw [show mixedCheck b10268 = true from (numericMixedCheck_eq b10268).symm.trans (by decide +kernel : numericMixedCheck b10268 = true), Bool.true_or]

private theorem pass10268 : (mixedCheck b10268 || distinguishes numericPairs b10268 || distinguishes (singletonReturnSignature [32]) b10268) = true := by
  rw [baseline10268, Bool.true_or]

def b10269 : Bucket := ([6776, 392, 1576], [[9, 9, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10269 : b10269.2.all (fun w => decide (numericShortKey w = b10269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10269 : (mixedCheck b10269 || distinguishes numericPairs b10269) = true := by
  rw [show mixedCheck b10269 = true from (numericMixedCheck_eq b10269).symm.trans (by decide +kernel : numericMixedCheck b10269 = true), Bool.true_or]

private theorem pass10269 : (mixedCheck b10269 || distinguishes numericPairs b10269 || distinguishes (singletonReturnSignature [32]) b10269) = true := by
  rw [baseline10269, Bool.true_or]

def b10270 : Bucket := ([6776, 393, 1590], [[9, 8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10270 : b10270.2.all (fun w => decide (numericShortKey w = b10270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10270 : (mixedCheck b10270 || distinguishes numericPairs b10270) = true := by
  rw [show mixedCheck b10270 = true from (numericMixedCheck_eq b10270).symm.trans (by decide +kernel : numericMixedCheck b10270 = true), Bool.true_or]

private theorem pass10270 : (mixedCheck b10270 || distinguishes numericPairs b10270 || distinguishes (singletonReturnSignature [32]) b10270) = true := by
  rw [baseline10270, Bool.true_or]

def b10271 : Bucket := ([6777, 385, 1545], [[8, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10271 : b10271.2.all (fun w => decide (numericShortKey w = b10271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10271 : (mixedCheck b10271 || distinguishes numericPairs b10271) = true := by
  rw [show mixedCheck b10271 = true from (numericMixedCheck_eq b10271).symm.trans (by decide +kernel : numericMixedCheck b10271 = true), Bool.true_or]

private theorem pass10271 : (mixedCheck b10271 || distinguishes numericPairs b10271 || distinguishes (singletonReturnSignature [32]) b10271) = true := by
  rw [baseline10271, Bool.true_or]

def b10272 : Bucket := ([6777, 400, 1664], [[10, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10272 : b10272.2.all (fun w => decide (numericShortKey w = b10272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10272 : (mixedCheck b10272 || distinguishes numericPairs b10272) = true := by
  rw [show mixedCheck b10272 = true from (numericMixedCheck_eq b10272).symm.trans (by decide +kernel : numericMixedCheck b10272 = true), Bool.true_or]

private theorem pass10272 : (mixedCheck b10272 || distinguishes numericPairs b10272 || distinguishes (singletonReturnSignature [32]) b10272) = true := by
  rw [baseline10272, Bool.true_or]

def b10273 : Bucket := ([6780, 393, 1614], [[9, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10273 : b10273.2.all (fun w => decide (numericShortKey w = b10273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10273 : (mixedCheck b10273 || distinguishes numericPairs b10273) = true := by
  rw [show mixedCheck b10273 = true from (numericMixedCheck_eq b10273).symm.trans (by decide +kernel : numericMixedCheck b10273 = true), Bool.true_or]

private theorem pass10273 : (mixedCheck b10273 || distinguishes numericPairs b10273 || distinguishes (singletonReturnSignature [32]) b10273) = true := by
  rw [baseline10273, Bool.true_or]

def b10274 : Bucket := ([6782, 395, 1607], [[9, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10274 : b10274.2.all (fun w => decide (numericShortKey w = b10274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10274 : (mixedCheck b10274 || distinguishes numericPairs b10274) = true := by
  rw [show mixedCheck b10274 = true from (numericMixedCheck_eq b10274).symm.trans (by decide +kernel : numericMixedCheck b10274 = true), Bool.true_or]

private theorem pass10274 : (mixedCheck b10274 || distinguishes numericPairs b10274 || distinguishes (singletonReturnSignature [32]) b10274) = true := by
  rw [baseline10274, Bool.true_or]

def b10275 : Bucket := ([6782, 407, 1707], [[11, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10275 : b10275.2.all (fun w => decide (numericShortKey w = b10275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10275 : (mixedCheck b10275 || distinguishes numericPairs b10275) = true := by
  rw [show mixedCheck b10275 = true from (numericMixedCheck_eq b10275).symm.trans (by decide +kernel : numericMixedCheck b10275 = true), Bool.true_or]

private theorem pass10275 : (mixedCheck b10275 || distinguishes numericPairs b10275 || distinguishes (singletonReturnSignature [32]) b10275) = true := by
  rw [baseline10275, Bool.true_or]

def b10276 : Bucket := ([6784, 388, 1576], [[9, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10276 : b10276.2.all (fun w => decide (numericShortKey w = b10276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10276 : (mixedCheck b10276 || distinguishes numericPairs b10276) = true := by
  rw [show mixedCheck b10276 = true from (numericMixedCheck_eq b10276).symm.trans (by decide +kernel : numericMixedCheck b10276 = true), Bool.true_or]

private theorem pass10276 : (mixedCheck b10276 || distinguishes numericPairs b10276 || distinguishes (singletonReturnSignature [32]) b10276) = true := by
  rw [baseline10276, Bool.true_or]

def b10277 : Bucket := ([6785, 390, 1590], [[9, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10277 : b10277.2.all (fun w => decide (numericShortKey w = b10277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10277 : (mixedCheck b10277 || distinguishes numericPairs b10277) = true := by
  rw [show mixedCheck b10277 = true from (numericMixedCheck_eq b10277).symm.trans (by decide +kernel : numericMixedCheck b10277 = true), Bool.true_or]

private theorem pass10277 : (mixedCheck b10277 || distinguishes numericPairs b10277 || distinguishes (singletonReturnSignature [32]) b10277) = true := by
  rw [baseline10277, Bool.true_or]

def b10278 : Bucket := ([6786, 402, 1674], [[10, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10278 : b10278.2.all (fun w => decide (numericShortKey w = b10278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10278 : (mixedCheck b10278 || distinguishes numericPairs b10278) = true := by
  rw [show mixedCheck b10278 = true from (numericMixedCheck_eq b10278).symm.trans (by decide +kernel : numericMixedCheck b10278 = true), Bool.true_or]

private theorem pass10278 : (mixedCheck b10278 || distinguishes numericPairs b10278 || distinguishes (singletonReturnSignature [32]) b10278) = true := by
  rw [baseline10278, Bool.true_or]

def b10279 : Bucket := ([6790, 400, 1664], [[11, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10279 : b10279.2.all (fun w => decide (numericShortKey w = b10279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10279 : (mixedCheck b10279 || distinguishes numericPairs b10279) = true := by
  rw [show mixedCheck b10279 = true from (numericMixedCheck_eq b10279).symm.trans (by decide +kernel : numericMixedCheck b10279 = true), Bool.true_or]

private theorem pass10279 : (mixedCheck b10279 || distinguishes numericPairs b10279 || distinguishes (singletonReturnSignature [32]) b10279) = true := by
  rw [baseline10279, Bool.true_or]

def b10280 : Bucket := ([6791, 381, 1511], [[9, 6, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs10280 : b10280.2.all (fun w => decide (numericShortKey w = b10280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10280 : (mixedCheck b10280 || distinguishes numericPairs b10280) = true := by
  rw [show mixedCheck b10280 = true from (numericMixedCheck_eq b10280).symm.trans (by decide +kernel : numericMixedCheck b10280 = true), Bool.true_or]

private theorem pass10280 : (mixedCheck b10280 || distinguishes numericPairs b10280 || distinguishes (singletonReturnSignature [32]) b10280) = true := by
  rw [baseline10280, Bool.true_or]

def b10281 : Bucket := ([6791, 382, 1526], [[9, 7, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs10281 : b10281.2.all (fun w => decide (numericShortKey w = b10281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10281 : (mixedCheck b10281 || distinguishes numericPairs b10281) = true := by
  rw [show mixedCheck b10281 = true from (numericMixedCheck_eq b10281).symm.trans (by decide +kernel : numericMixedCheck b10281 = true), Bool.true_or]

private theorem pass10281 : (mixedCheck b10281 || distinguishes numericPairs b10281 || distinguishes (singletonReturnSignature [32]) b10281) = true := by
  rw [baseline10281, Bool.true_or]

def b10282 : Bucket := ([6791, 389, 1561], [[8, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10282 : b10282.2.all (fun w => decide (numericShortKey w = b10282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10282 : (mixedCheck b10282 || distinguishes numericPairs b10282) = true := by
  rw [show mixedCheck b10282 = true from (numericMixedCheck_eq b10282).symm.trans (by decide +kernel : numericMixedCheck b10282 = true), Bool.true_or]

private theorem pass10282 : (mixedCheck b10282 || distinguishes numericPairs b10282 || distinguishes (singletonReturnSignature [32]) b10282) = true := by
  rw [baseline10282, Bool.true_or]

def b10283 : Bucket := ([6791, 391, 1590], [[10, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10283 : b10283.2.all (fun w => decide (numericShortKey w = b10283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10283 : (mixedCheck b10283 || distinguishes numericPairs b10283) = true := by
  rw [show mixedCheck b10283 = true from (numericMixedCheck_eq b10283).symm.trans (by decide +kernel : numericMixedCheck b10283 = true), Bool.true_or]

private theorem pass10283 : (mixedCheck b10283 || distinguishes numericPairs b10283 || distinguishes (singletonReturnSignature [32]) b10283) = true := by
  rw [baseline10283, Bool.true_or]

def b10284 : Bucket := ([6794, 394, 1599], [[9, 8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10284 : b10284.2.all (fun w => decide (numericShortKey w = b10284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10284 : (mixedCheck b10284 || distinguishes numericPairs b10284) = true := by
  rw [show mixedCheck b10284 = true from (numericMixedCheck_eq b10284).symm.trans (by decide +kernel : numericMixedCheck b10284 = true), Bool.true_or]

private theorem pass10284 : (mixedCheck b10284 || distinguishes numericPairs b10284 || distinguishes (singletonReturnSignature [32]) b10284) = true := by
  rw [baseline10284, Bool.true_or]

def b10285 : Bucket := ([6794, 395, 1602], [[9, 8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10285 : b10285.2.all (fun w => decide (numericShortKey w = b10285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10285 : (mixedCheck b10285 || distinguishes numericPairs b10285) = true := by
  rw [show mixedCheck b10285 = true from (numericMixedCheck_eq b10285).symm.trans (by decide +kernel : numericMixedCheck b10285 = true), Bool.true_or]

private theorem pass10285 : (mixedCheck b10285 || distinguishes numericPairs b10285 || distinguishes (singletonReturnSignature [32]) b10285) = true := by
  rw [baseline10285, Bool.true_or]

def b10286 : Bucket := ([6795, 377, 1478], [[9, 7, 6, 4, 4, 2, 2, 2, 1], [9, 8, 5, 5, 3, 3, 2, 1, 1]])

private theorem hs10286 : b10286.2.all (fun w => decide (numericShortKey w = b10286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10286 : (mixedCheck b10286 || distinguishes numericPairs b10286) = true := by
  rw [show mixedCheck b10286 = true from (numericMixedCheck_eq b10286).symm.trans (by decide +kernel : numericMixedCheck b10286 = true), Bool.true_or]

private theorem pass10286 : (mixedCheck b10286 || distinguishes numericPairs b10286 || distinguishes (singletonReturnSignature [32]) b10286) = true := by
  rw [baseline10286, Bool.true_or]

def b10287 : Bucket := ([6795, 398, 1647], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10287 : b10287.2.all (fun w => decide (numericShortKey w = b10287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10287 : (mixedCheck b10287 || distinguishes numericPairs b10287) = true := by
  rw [show mixedCheck b10287 = true from (numericMixedCheck_eq b10287).symm.trans (by decide +kernel : numericMixedCheck b10287 = true), Bool.true_or]

private theorem pass10287 : (mixedCheck b10287 || distinguishes numericPairs b10287 || distinguishes (singletonReturnSignature [32]) b10287) = true := by
  rw [baseline10287, Bool.true_or]

def b10288 : Bucket := ([6795, 398, 1649], [[10, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10288 : b10288.2.all (fun w => decide (numericShortKey w = b10288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10288 : (mixedCheck b10288 || distinguishes numericPairs b10288) = true := by
  rw [show mixedCheck b10288 = true from (numericMixedCheck_eq b10288).symm.trans (by decide +kernel : numericMixedCheck b10288 = true), Bool.true_or]

private theorem pass10288 : (mixedCheck b10288 || distinguishes numericPairs b10288 || distinguishes (singletonReturnSignature [32]) b10288) = true := by
  rw [baseline10288, Bool.true_or]

def b10289 : Bucket := ([6796, 386, 1554], [[10, 6, 5, 3, 3, 3, 3, 2, 1, 1], [10, 8, 7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10289 : b10289.2.all (fun w => decide (numericShortKey w = b10289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10289 : (mixedCheck b10289 || distinguishes numericPairs b10289) = true := by
  rw [show mixedCheck b10289 = true from (numericMixedCheck_eq b10289).symm.trans (by decide +kernel : numericMixedCheck b10289 = true), Bool.true_or]

private theorem pass10289 : (mixedCheck b10289 || distinguishes numericPairs b10289 || distinguishes (singletonReturnSignature [32]) b10289) = true := by
  rw [baseline10289, Bool.true_or]

def b10290 : Bucket := ([6797, 386, 1540], [[9, 8, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10290 : b10290.2.all (fun w => decide (numericShortKey w = b10290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10290 : (mixedCheck b10290 || distinguishes numericPairs b10290) = true := by
  rw [show mixedCheck b10290 = true from (numericMixedCheck_eq b10290).symm.trans (by decide +kernel : numericMixedCheck b10290 = true), Bool.true_or]

private theorem pass10290 : (mixedCheck b10290 || distinguishes numericPairs b10290 || distinguishes (singletonReturnSignature [32]) b10290) = true := by
  rw [baseline10290, Bool.true_or]

def b10291 : Bucket := ([6797, 391, 1575], [[9, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10291 : b10291.2.all (fun w => decide (numericShortKey w = b10291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10291 : (mixedCheck b10291 || distinguishes numericPairs b10291) = true := by
  rw [show mixedCheck b10291 = true from (numericMixedCheck_eq b10291).symm.trans (by decide +kernel : numericMixedCheck b10291 = true), Bool.true_or]

private theorem pass10291 : (mixedCheck b10291 || distinguishes numericPairs b10291 || distinguishes (singletonReturnSignature [32]) b10291) = true := by
  rw [baseline10291, Bool.true_or]

def b10292 : Bucket := ([6797, 392, 1602], [[10, 8, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10292 : b10292.2.all (fun w => decide (numericShortKey w = b10292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10292 : (mixedCheck b10292 || distinguishes numericPairs b10292) = true := by
  rw [show mixedCheck b10292 = true from (numericMixedCheck_eq b10292).symm.trans (by decide +kernel : numericMixedCheck b10292 = true), Bool.true_or]

private theorem pass10292 : (mixedCheck b10292 || distinguishes numericPairs b10292 || distinguishes (singletonReturnSignature [32]) b10292) = true := by
  rw [baseline10292, Bool.true_or]

def b10293 : Bucket := ([6797, 396, 1609], [[9, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10293 : b10293.2.all (fun w => decide (numericShortKey w = b10293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10293 : (mixedCheck b10293 || distinguishes numericPairs b10293) = true := by
  rw [show mixedCheck b10293 = true from (numericMixedCheck_eq b10293).symm.trans (by decide +kernel : numericMixedCheck b10293 = true), Bool.true_or]

private theorem pass10293 : (mixedCheck b10293 || distinguishes numericPairs b10293 || distinguishes (singletonReturnSignature [32]) b10293) = true := by
  rw [baseline10293, Bool.true_or]

def b10294 : Bucket := ([6800, 378, 1476], [[8, 7, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs10294 : b10294.2.all (fun w => decide (numericShortKey w = b10294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10294 : (mixedCheck b10294 || distinguishes numericPairs b10294) = true := by
  rw [show mixedCheck b10294 = true from (numericMixedCheck_eq b10294).symm.trans (by decide +kernel : numericMixedCheck b10294 = true), Bool.true_or]

private theorem pass10294 : (mixedCheck b10294 || distinguishes numericPairs b10294 || distinguishes (singletonReturnSignature [32]) b10294) = true := by
  rw [baseline10294, Bool.true_or]

def b10295 : Bucket := ([6801, 390, 1584], [[10, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10295 : b10295.2.all (fun w => decide (numericShortKey w = b10295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10295 : (mixedCheck b10295 || distinguishes numericPairs b10295) = true := by
  rw [show mixedCheck b10295 = true from (numericMixedCheck_eq b10295).symm.trans (by decide +kernel : numericMixedCheck b10295 = true), Bool.true_or]

private theorem pass10295 : (mixedCheck b10295 || distinguishes numericPairs b10295 || distinguishes (singletonReturnSignature [32]) b10295) = true := by
  rw [baseline10295, Bool.true_or]

def b10296 : Bucket := ([6801, 401, 1662], [[10, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10296 : b10296.2.all (fun w => decide (numericShortKey w = b10296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10296 : (mixedCheck b10296 || distinguishes numericPairs b10296) = true := by
  rw [show mixedCheck b10296 = true from (numericMixedCheck_eq b10296).symm.trans (by decide +kernel : numericMixedCheck b10296 = true), Bool.true_or]

private theorem pass10296 : (mixedCheck b10296 || distinguishes numericPairs b10296 || distinguishes (singletonReturnSignature [32]) b10296) = true := by
  rw [baseline10296, Bool.true_or]

def b10297 : Bucket := ([6802, 376, 1466], [[9, 7, 5, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 3, 2, 2, 1, 1]])

private theorem hs10297 : b10297.2.all (fun w => decide (numericShortKey w = b10297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10297 : (mixedCheck b10297 || distinguishes numericPairs b10297) = true := by
  rw [show mixedCheck b10297 = true from (numericMixedCheck_eq b10297).symm.trans (by decide +kernel : numericMixedCheck b10297 = true), Bool.true_or]

private theorem pass10297 : (mixedCheck b10297 || distinguishes numericPairs b10297 || distinguishes (singletonReturnSignature [32]) b10297) = true := by
  rw [baseline10297, Bool.true_or]

def b10298 : Bucket := ([6802, 398, 1652], [[10, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10298 : b10298.2.all (fun w => decide (numericShortKey w = b10298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10298 : (mixedCheck b10298 || distinguishes numericPairs b10298) = true := by
  rw [show mixedCheck b10298 = true from (numericMixedCheck_eq b10298).symm.trans (by decide +kernel : numericMixedCheck b10298 = true), Bool.true_or]

private theorem pass10298 : (mixedCheck b10298 || distinguishes numericPairs b10298 || distinguishes (singletonReturnSignature [32]) b10298) = true := by
  rw [baseline10298, Bool.true_or]

def b10299 : Bucket := ([6802, 400, 1634], [[9, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10299 : b10299.2.all (fun w => decide (numericShortKey w = b10299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10299 : (mixedCheck b10299 || distinguishes numericPairs b10299) = true := by
  rw [show mixedCheck b10299 = true from (numericMixedCheck_eq b10299).symm.trans (by decide +kernel : numericMixedCheck b10299 = true), Bool.true_or]

private theorem pass10299 : (mixedCheck b10299 || distinguishes numericPairs b10299 || distinguishes (singletonReturnSignature [32]) b10299) = true := by
  rw [baseline10299, Bool.true_or]

def b10300 : Bucket := ([6804, 396, 1623], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10300 : b10300.2.all (fun w => decide (numericShortKey w = b10300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10300 : (mixedCheck b10300 || distinguishes numericPairs b10300) = true := by
  rw [show mixedCheck b10300 = true from (numericMixedCheck_eq b10300).symm.trans (by decide +kernel : numericMixedCheck b10300 = true), Bool.true_or]

private theorem pass10300 : (mixedCheck b10300 || distinguishes numericPairs b10300 || distinguishes (singletonReturnSignature [32]) b10300) = true := by
  rw [baseline10300, Bool.true_or]

def b10301 : Bucket := ([6806, 392, 1598], [[10, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10301 : b10301.2.all (fun w => decide (numericShortKey w = b10301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10301 : (mixedCheck b10301 || distinguishes numericPairs b10301) = true := by
  rw [show mixedCheck b10301 = true from (numericMixedCheck_eq b10301).symm.trans (by decide +kernel : numericMixedCheck b10301 = true), Bool.true_or]

private theorem pass10301 : (mixedCheck b10301 || distinguishes numericPairs b10301 || distinguishes (singletonReturnSignature [32]) b10301) = true := by
  rw [baseline10301, Bool.true_or]

def b10302 : Bucket := ([6809, 390, 1571], [[10, 7, 4, 3, 3, 3, 2, 2, 2, 1], [10, 9, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10302 : b10302.2.all (fun w => decide (numericShortKey w = b10302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10302 : (mixedCheck b10302 || distinguishes numericPairs b10302) = true := by
  rw [show mixedCheck b10302 = true from (numericMixedCheck_eq b10302).symm.trans (by decide +kernel : numericMixedCheck b10302 = true), Bool.true_or]

private theorem pass10302 : (mixedCheck b10302 || distinguishes numericPairs b10302 || distinguishes (singletonReturnSignature [32]) b10302) = true := by
  rw [baseline10302, Bool.true_or]

def b10303 : Bucket := ([6810, 387, 1561], [[9, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10303 : b10303.2.all (fun w => decide (numericShortKey w = b10303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10303 : (mixedCheck b10303 || distinguishes numericPairs b10303) = true := by
  rw [show mixedCheck b10303 = true from (numericMixedCheck_eq b10303).symm.trans (by decide +kernel : numericMixedCheck b10303 = true), Bool.true_or]

private theorem pass10303 : (mixedCheck b10303 || distinguishes numericPairs b10303 || distinguishes (singletonReturnSignature [32]) b10303) = true := by
  rw [baseline10303, Bool.true_or]

def b10304 : Bucket := ([6810, 406, 1704], [[12, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10304 : b10304.2.all (fun w => decide (numericShortKey w = b10304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10304 : (mixedCheck b10304 || distinguishes numericPairs b10304) = true := by
  rw [show mixedCheck b10304 = true from (numericMixedCheck_eq b10304).symm.trans (by decide +kernel : numericMixedCheck b10304 = true), Bool.true_or]

private theorem pass10304 : (mixedCheck b10304 || distinguishes numericPairs b10304 || distinguishes (singletonReturnSignature [32]) b10304) = true := by
  rw [baseline10304, Bool.true_or]

def b10305 : Bucket := ([6813, 376, 1488], [[9, 6, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs10305 : b10305.2.all (fun w => decide (numericShortKey w = b10305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10305 : (mixedCheck b10305 || distinguishes numericPairs b10305) = true := by
  rw [show mixedCheck b10305 = true from (numericMixedCheck_eq b10305).symm.trans (by decide +kernel : numericMixedCheck b10305 = true), Bool.true_or]

private theorem pass10305 : (mixedCheck b10305 || distinguishes numericPairs b10305 || distinguishes (singletonReturnSignature [32]) b10305) = true := by
  rw [baseline10305, Bool.true_or]

def b10306 : Bucket := ([6815, 407, 1717], [[12, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10306 : b10306.2.all (fun w => decide (numericShortKey w = b10306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10306 : (mixedCheck b10306 || distinguishes numericPairs b10306) = true := by
  rw [show mixedCheck b10306 = true from (numericMixedCheck_eq b10306).symm.trans (by decide +kernel : numericMixedCheck b10306 = true), Bool.true_or]

private theorem pass10306 : (mixedCheck b10306 || distinguishes numericPairs b10306 || distinguishes (singletonReturnSignature [32]) b10306) = true := by
  rw [baseline10306, Bool.true_or]

def b10307 : Bucket := ([6816, 379, 1508], [[9, 7, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs10307 : b10307.2.all (fun w => decide (numericShortKey w = b10307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10307 : (mixedCheck b10307 || distinguishes numericPairs b10307) = true := by
  rw [show mixedCheck b10307 = true from (numericMixedCheck_eq b10307).symm.trans (by decide +kernel : numericMixedCheck b10307 = true), Bool.true_or]

private theorem pass10307 : (mixedCheck b10307 || distinguishes numericPairs b10307 || distinguishes (singletonReturnSignature [32]) b10307) = true := by
  rw [baseline10307, Bool.true_or]

def b10308 : Bucket := ([6820, 406, 1712], [[11, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10308 : b10308.2.all (fun w => decide (numericShortKey w = b10308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10308 : (mixedCheck b10308 || distinguishes numericPairs b10308) = true := by
  rw [show mixedCheck b10308 = true from (numericMixedCheck_eq b10308).symm.trans (by decide +kernel : numericMixedCheck b10308 = true), Bool.true_or]

private theorem pass10308 : (mixedCheck b10308 || distinguishes numericPairs b10308 || distinguishes (singletonReturnSignature [32]) b10308) = true := by
  rw [baseline10308, Bool.true_or]

def b10309 : Bucket := ([6820, 412, 1732], [[12, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10309 : b10309.2.all (fun w => decide (numericShortKey w = b10309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10309 : (mixedCheck b10309 || distinguishes numericPairs b10309) = true := by
  rw [show mixedCheck b10309 = true from (numericMixedCheck_eq b10309).symm.trans (by decide +kernel : numericMixedCheck b10309 = true), Bool.true_or]

private theorem pass10309 : (mixedCheck b10309 || distinguishes numericPairs b10309 || distinguishes (singletonReturnSignature [32]) b10309) = true := by
  rw [baseline10309, Bool.true_or]

def b10310 : Bucket := ([6821, 385, 1531], [[8, 8, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10310 : b10310.2.all (fun w => decide (numericShortKey w = b10310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10310 : (mixedCheck b10310 || distinguishes numericPairs b10310) = true := by
  rw [show mixedCheck b10310 = true from (numericMixedCheck_eq b10310).symm.trans (by decide +kernel : numericMixedCheck b10310 = true), Bool.true_or]

private theorem pass10310 : (mixedCheck b10310 || distinguishes numericPairs b10310 || distinguishes (singletonReturnSignature [32]) b10310) = true := by
  rw [baseline10310, Bool.true_or]

def b10311 : Bucket := ([6821, 393, 1612], [[10, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10311 : b10311.2.all (fun w => decide (numericShortKey w = b10311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10311 : (mixedCheck b10311 || distinguishes numericPairs b10311) = true := by
  rw [show mixedCheck b10311 = true from (numericMixedCheck_eq b10311).symm.trans (by decide +kernel : numericMixedCheck b10311 = true), Bool.true_or]

private theorem pass10311 : (mixedCheck b10311 || distinguishes numericPairs b10311 || distinguishes (singletonReturnSignature [32]) b10311) = true := by
  rw [baseline10311, Bool.true_or]

def b10312 : Bucket := ([6823, 385, 1534], [[9, 7, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs10312 : b10312.2.all (fun w => decide (numericShortKey w = b10312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10312 : (mixedCheck b10312 || distinguishes numericPairs b10312) = true := by
  rw [show mixedCheck b10312 = true from (numericMixedCheck_eq b10312).symm.trans (by decide +kernel : numericMixedCheck b10312 = true), Bool.true_or]

private theorem pass10312 : (mixedCheck b10312 || distinguishes numericPairs b10312 || distinguishes (singletonReturnSignature [32]) b10312) = true := by
  rw [baseline10312, Bool.true_or]

def b10313 : Bucket := ([6823, 387, 1562], [[9, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10313 : b10313.2.all (fun w => decide (numericShortKey w = b10313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10313 : (mixedCheck b10313 || distinguishes numericPairs b10313) = true := by
  rw [show mixedCheck b10313 = true from (numericMixedCheck_eq b10313).symm.trans (by decide +kernel : numericMixedCheck b10313 = true), Bool.true_or]

private theorem pass10313 : (mixedCheck b10313 || distinguishes numericPairs b10313 || distinguishes (singletonReturnSignature [32]) b10313) = true := by
  rw [baseline10313, Bool.true_or]

def b10314 : Bucket := ([6823, 401, 1653], [[9, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10314 : b10314.2.all (fun w => decide (numericShortKey w = b10314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10314 : (mixedCheck b10314 || distinguishes numericPairs b10314) = true := by
  rw [show mixedCheck b10314 = true from (numericMixedCheck_eq b10314).symm.trans (by decide +kernel : numericMixedCheck b10314 = true), Bool.true_or]

private theorem pass10314 : (mixedCheck b10314 || distinguishes numericPairs b10314 || distinguishes (singletonReturnSignature [32]) b10314) = true := by
  rw [baseline10314, Bool.true_or]

def b10315 : Bucket := ([6823, 403, 1663], [[11, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10315 : b10315.2.all (fun w => decide (numericShortKey w = b10315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10315 : (mixedCheck b10315 || distinguishes numericPairs b10315) = true := by
  rw [show mixedCheck b10315 = true from (numericMixedCheck_eq b10315).symm.trans (by decide +kernel : numericMixedCheck b10315 = true), Bool.true_or]

private theorem pass10315 : (mixedCheck b10315 || distinguishes numericPairs b10315 || distinguishes (singletonReturnSignature [32]) b10315) = true := by
  rw [baseline10315, Bool.true_or]

def b10316 : Bucket := ([6825, 410, 1731], [[12, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10316 : b10316.2.all (fun w => decide (numericShortKey w = b10316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10316 : (mixedCheck b10316 || distinguishes numericPairs b10316) = true := by
  rw [show mixedCheck b10316 = true from (numericMixedCheck_eq b10316).symm.trans (by decide +kernel : numericMixedCheck b10316 = true), Bool.true_or]

private theorem pass10316 : (mixedCheck b10316 || distinguishes numericPairs b10316 || distinguishes (singletonReturnSignature [32]) b10316) = true := by
  rw [baseline10316, Bool.true_or]

def b10317 : Bucket := ([6827, 383, 1518], [[9, 6, 6, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs10317 : b10317.2.all (fun w => decide (numericShortKey w = b10317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10317 : (mixedCheck b10317 || distinguishes numericPairs b10317) = true := by
  rw [show mixedCheck b10317 = true from (numericMixedCheck_eq b10317).symm.trans (by decide +kernel : numericMixedCheck b10317 = true), Bool.true_or]

private theorem pass10317 : (mixedCheck b10317 || distinguishes numericPairs b10317 || distinguishes (singletonReturnSignature [32]) b10317) = true := by
  rw [baseline10317, Bool.true_or]

def b10318 : Bucket := ([6830, 395, 1628], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10318 : b10318.2.all (fun w => decide (numericShortKey w = b10318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10318 : (mixedCheck b10318 || distinguishes numericPairs b10318) = true := by
  rw [show mixedCheck b10318 = true from (numericMixedCheck_eq b10318).symm.trans (by decide +kernel : numericMixedCheck b10318 = true), Bool.true_or]

private theorem pass10318 : (mixedCheck b10318 || distinguishes numericPairs b10318 || distinguishes (singletonReturnSignature [32]) b10318) = true := by
  rw [baseline10318, Bool.true_or]

def b10319 : Bucket := ([6830, 399, 1650], [[9, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10319 : b10319.2.all (fun w => decide (numericShortKey w = b10319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10319 : (mixedCheck b10319 || distinguishes numericPairs b10319) = true := by
  rw [show mixedCheck b10319 = true from (numericMixedCheck_eq b10319).symm.trans (by decide +kernel : numericMixedCheck b10319 = true), Bool.true_or]

private theorem pass10319 : (mixedCheck b10319 || distinguishes numericPairs b10319 || distinguishes (singletonReturnSignature [32]) b10319) = true := by
  rw [baseline10319, Bool.true_or]

def b10320 : Bucket := ([6831, 401, 1671], [[10, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10320 : b10320.2.all (fun w => decide (numericShortKey w = b10320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10320 : (mixedCheck b10320 || distinguishes numericPairs b10320) = true := by
  rw [show mixedCheck b10320 = true from (numericMixedCheck_eq b10320).symm.trans (by decide +kernel : numericMixedCheck b10320 = true), Bool.true_or]

private theorem pass10320 : (mixedCheck b10320 || distinguishes numericPairs b10320 || distinguishes (singletonReturnSignature [32]) b10320) = true := by
  rw [baseline10320, Bool.true_or]

def b10321 : Bucket := ([6832, 381, 1511], [[8, 7, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10321 : b10321.2.all (fun w => decide (numericShortKey w = b10321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10321 : (mixedCheck b10321 || distinguishes numericPairs b10321) = true := by
  rw [show mixedCheck b10321 = true from (numericMixedCheck_eq b10321).symm.trans (by decide +kernel : numericMixedCheck b10321 = true), Bool.true_or]

private theorem pass10321 : (mixedCheck b10321 || distinguishes numericPairs b10321 || distinguishes (singletonReturnSignature [32]) b10321) = true := by
  rw [baseline10321, Bool.true_or]

def b10322 : Bucket := ([6833, 380, 1503], [[9, 8, 7, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10322 : b10322.2.all (fun w => decide (numericShortKey w = b10322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10322 : (mixedCheck b10322 || distinguishes numericPairs b10322) = true := by
  rw [show mixedCheck b10322 = true from (numericMixedCheck_eq b10322).symm.trans (by decide +kernel : numericMixedCheck b10322 = true), Bool.true_or]

private theorem pass10322 : (mixedCheck b10322 || distinguishes numericPairs b10322 || distinguishes (singletonReturnSignature [32]) b10322) = true := by
  rw [baseline10322, Bool.true_or]

def b10323 : Bucket := ([6834, 406, 1692], [[10, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10323 : b10323.2.all (fun w => decide (numericShortKey w = b10323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10323 : (mixedCheck b10323 || distinguishes numericPairs b10323) = true := by
  rw [show mixedCheck b10323 = true from (numericMixedCheck_eq b10323).symm.trans (by decide +kernel : numericMixedCheck b10323 = true), Bool.true_or]

private theorem pass10323 : (mixedCheck b10323 || distinguishes numericPairs b10323 || distinguishes (singletonReturnSignature [32]) b10323) = true := by
  rw [baseline10323, Bool.true_or]

def b10324 : Bucket := ([6837, 390, 1579], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10324 : b10324.2.all (fun w => decide (numericShortKey w = b10324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10324 : (mixedCheck b10324 || distinguishes numericPairs b10324) = true := by
  rw [show mixedCheck b10324 = true from (numericMixedCheck_eq b10324).symm.trans (by decide +kernel : numericMixedCheck b10324 = true), Bool.true_or]

private theorem pass10324 : (mixedCheck b10324 || distinguishes numericPairs b10324 || distinguishes (singletonReturnSignature [32]) b10324) = true := by
  rw [baseline10324, Bool.true_or]

def b10325 : Bucket := ([6839, 392, 1602], [[9, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10325 : b10325.2.all (fun w => decide (numericShortKey w = b10325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10325 : (mixedCheck b10325 || distinguishes numericPairs b10325) = true := by
  rw [show mixedCheck b10325 = true from (numericMixedCheck_eq b10325).symm.trans (by decide +kernel : numericMixedCheck b10325 = true), Bool.true_or]

private theorem pass10325 : (mixedCheck b10325 || distinguishes numericPairs b10325 || distinguishes (singletonReturnSignature [32]) b10325) = true := by
  rw [baseline10325, Bool.true_or]

def b10326 : Bucket := ([6842, 393, 1597], [[9, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10326 : b10326.2.all (fun w => decide (numericShortKey w = b10326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10326 : (mixedCheck b10326 || distinguishes numericPairs b10326) = true := by
  rw [show mixedCheck b10326 = true from (numericMixedCheck_eq b10326).symm.trans (by decide +kernel : numericMixedCheck b10326 = true), Bool.true_or]

private theorem pass10326 : (mixedCheck b10326 || distinguishes numericPairs b10326 || distinguishes (singletonReturnSignature [32]) b10326) = true := by
  rw [baseline10326, Bool.true_or]

def b10327 : Bucket := ([6845, 389, 1577], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10327 : b10327.2.all (fun w => decide (numericShortKey w = b10327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10327 : (mixedCheck b10327 || distinguishes numericPairs b10327) = true := by
  rw [show mixedCheck b10327 = true from (numericMixedCheck_eq b10327).symm.trans (by decide +kernel : numericMixedCheck b10327 = true), Bool.true_or]

private theorem pass10327 : (mixedCheck b10327 || distinguishes numericPairs b10327 || distinguishes (singletonReturnSignature [32]) b10327) = true := by
  rw [baseline10327, Bool.true_or]

def b10328 : Bucket := ([6849, 388, 1556], [[8, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10328 : b10328.2.all (fun w => decide (numericShortKey w = b10328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10328 : (mixedCheck b10328 || distinguishes numericPairs b10328) = true := by
  rw [show mixedCheck b10328 = true from (numericMixedCheck_eq b10328).symm.trans (by decide +kernel : numericMixedCheck b10328 = true), Bool.true_or]

private theorem pass10328 : (mixedCheck b10328 || distinguishes numericPairs b10328 || distinguishes (singletonReturnSignature [32]) b10328) = true := by
  rw [baseline10328, Bool.true_or]

def b10329 : Bucket := ([6849, 398, 1654], [[10, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10329 : b10329.2.all (fun w => decide (numericShortKey w = b10329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10329 : (mixedCheck b10329 || distinguishes numericPairs b10329) = true := by
  rw [show mixedCheck b10329 = true from (numericMixedCheck_eq b10329).symm.trans (by decide +kernel : numericMixedCheck b10329 = true), Bool.true_or]

private theorem pass10329 : (mixedCheck b10329 || distinguishes numericPairs b10329 || distinguishes (singletonReturnSignature [32]) b10329) = true := by
  rw [baseline10329, Bool.true_or]

def b10330 : Bucket := ([6851, 389, 1579], [[10, 6, 6, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10330 : b10330.2.all (fun w => decide (numericShortKey w = b10330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10330 : (mixedCheck b10330 || distinguishes numericPairs b10330) = true := by
  rw [show mixedCheck b10330 = true from (numericMixedCheck_eq b10330).symm.trans (by decide +kernel : numericMixedCheck b10330 = true), Bool.true_or]

private theorem pass10330 : (mixedCheck b10330 || distinguishes numericPairs b10330 || distinguishes (singletonReturnSignature [32]) b10330) = true := by
  rw [baseline10330, Bool.true_or]

def b10331 : Bucket := ([6851, 395, 1625], [[10, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10331 : b10331.2.all (fun w => decide (numericShortKey w = b10331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10331 : (mixedCheck b10331 || distinguishes numericPairs b10331) = true := by
  rw [show mixedCheck b10331 = true from (numericMixedCheck_eq b10331).symm.trans (by decide +kernel : numericMixedCheck b10331 = true), Bool.true_or]

private theorem pass10331 : (mixedCheck b10331 || distinguishes numericPairs b10331 || distinguishes (singletonReturnSignature [32]) b10331) = true := by
  rw [baseline10331, Bool.true_or]

def b10332 : Bucket := ([6852, 397, 1621], [[9, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10332 : b10332.2.all (fun w => decide (numericShortKey w = b10332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10332 : (mixedCheck b10332 || distinguishes numericPairs b10332) = true := by
  rw [show mixedCheck b10332 = true from (numericMixedCheck_eq b10332).symm.trans (by decide +kernel : numericMixedCheck b10332 = true), Bool.true_or]

private theorem pass10332 : (mixedCheck b10332 || distinguishes numericPairs b10332 || distinguishes (singletonReturnSignature [32]) b10332) = true := by
  rw [baseline10332, Bool.true_or]

def b10333 : Bucket := ([6854, 393, 1601], [[9, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10333 : b10333.2.all (fun w => decide (numericShortKey w = b10333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10333 : (mixedCheck b10333 || distinguishes numericPairs b10333) = true := by
  rw [show mixedCheck b10333 = true from (numericMixedCheck_eq b10333).symm.trans (by decide +kernel : numericMixedCheck b10333 = true), Bool.true_or]

private theorem pass10333 : (mixedCheck b10333 || distinguishes numericPairs b10333 || distinguishes (singletonReturnSignature [32]) b10333) = true := by
  rw [baseline10333, Bool.true_or]

def b10334 : Bucket := ([6855, 409, 1722], [[12, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10334 : b10334.2.all (fun w => decide (numericShortKey w = b10334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10334 : (mixedCheck b10334 || distinguishes numericPairs b10334) = true := by
  rw [show mixedCheck b10334 = true from (numericMixedCheck_eq b10334).symm.trans (by decide +kernel : numericMixedCheck b10334 = true), Bool.true_or]

private theorem pass10334 : (mixedCheck b10334 || distinguishes numericPairs b10334 || distinguishes (singletonReturnSignature [32]) b10334) = true := by
  rw [baseline10334, Bool.true_or]

def b10335 : Bucket := ([6857, 399, 1631], [[10, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10335 : b10335.2.all (fun w => decide (numericShortKey w = b10335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10335 : (mixedCheck b10335 || distinguishes numericPairs b10335) = true := by
  rw [show mixedCheck b10335 = true from (numericMixedCheck_eq b10335).symm.trans (by decide +kernel : numericMixedCheck b10335 = true), Bool.true_or]

private theorem pass10335 : (mixedCheck b10335 || distinguishes numericPairs b10335 || distinguishes (singletonReturnSignature [32]) b10335) = true := by
  rw [baseline10335, Bool.true_or]

def b10336 : Bucket := ([6859, 381, 1520], [[9, 6, 6, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs10336 : b10336.2.all (fun w => decide (numericShortKey w = b10336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10336 : (mixedCheck b10336 || distinguishes numericPairs b10336) = true := by
  rw [show mixedCheck b10336 = true from (numericMixedCheck_eq b10336).symm.trans (by decide +kernel : numericMixedCheck b10336 = true), Bool.true_or]

private theorem pass10336 : (mixedCheck b10336 || distinguishes numericPairs b10336 || distinguishes (singletonReturnSignature [32]) b10336) = true := by
  rw [baseline10336, Bool.true_or]

def b10337 : Bucket := ([6860, 379, 1508], [[9, 6, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs10337 : b10337.2.all (fun w => decide (numericShortKey w = b10337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10337 : (mixedCheck b10337 || distinguishes numericPairs b10337) = true := by
  rw [show mixedCheck b10337 = true from (numericMixedCheck_eq b10337).symm.trans (by decide +kernel : numericMixedCheck b10337 = true), Bool.true_or]

private theorem pass10337 : (mixedCheck b10337 || distinguishes numericPairs b10337 || distinguishes (singletonReturnSignature [32]) b10337) = true := by
  rw [baseline10337, Bool.true_or]

def b10338 : Bucket := ([6860, 385, 1554], [[9, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10338 : b10338.2.all (fun w => decide (numericShortKey w = b10338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10338 : (mixedCheck b10338 || distinguishes numericPairs b10338) = true := by
  rw [show mixedCheck b10338 = true from (numericMixedCheck_eq b10338).symm.trans (by decide +kernel : numericMixedCheck b10338 = true), Bool.true_or]

private theorem pass10338 : (mixedCheck b10338 || distinguishes numericPairs b10338 || distinguishes (singletonReturnSignature [32]) b10338) = true := by
  rw [baseline10338, Bool.true_or]

def b10339 : Bucket := ([6860, 390, 1567], [[9, 9, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10339 : b10339.2.all (fun w => decide (numericShortKey w = b10339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10339 : (mixedCheck b10339 || distinguishes numericPairs b10339) = true := by
  rw [show mixedCheck b10339 = true from (numericMixedCheck_eq b10339).symm.trans (by decide +kernel : numericMixedCheck b10339 = true), Bool.true_or]

private theorem pass10339 : (mixedCheck b10339 || distinguishes numericPairs b10339 || distinguishes (singletonReturnSignature [32]) b10339) = true := by
  rw [baseline10339, Bool.true_or]

def b10340 : Bucket := ([6860, 397, 1643], [[10, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10340 : b10340.2.all (fun w => decide (numericShortKey w = b10340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10340 : (mixedCheck b10340 || distinguishes numericPairs b10340) = true := by
  rw [show mixedCheck b10340 = true from (numericMixedCheck_eq b10340).symm.trans (by decide +kernel : numericMixedCheck b10340 = true), Bool.true_or]

private theorem pass10340 : (mixedCheck b10340 || distinguishes numericPairs b10340 || distinguishes (singletonReturnSignature [32]) b10340) = true := by
  rw [baseline10340, Bool.true_or]

def b10341 : Bucket := ([6861, 401, 1679], [[10, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10341 : b10341.2.all (fun w => decide (numericShortKey w = b10341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10341 : (mixedCheck b10341 || distinguishes numericPairs b10341) = true := by
  rw [show mixedCheck b10341 = true from (numericMixedCheck_eq b10341).symm.trans (by decide +kernel : numericMixedCheck b10341 = true), Bool.true_or]

private theorem pass10341 : (mixedCheck b10341 || distinguishes numericPairs b10341 || distinguishes (singletonReturnSignature [32]) b10341) = true := by
  rw [baseline10341, Bool.true_or]

def b10342 : Bucket := ([6864, 385, 1534], [[8, 8, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10342 : b10342.2.all (fun w => decide (numericShortKey w = b10342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10342 : (mixedCheck b10342 || distinguishes numericPairs b10342) = true := by
  rw [show mixedCheck b10342 = true from (numericMixedCheck_eq b10342).symm.trans (by decide +kernel : numericMixedCheck b10342 = true), Bool.true_or]

private theorem pass10342 : (mixedCheck b10342 || distinguishes numericPairs b10342 || distinguishes (singletonReturnSignature [32]) b10342) = true := by
  rw [baseline10342, Bool.true_or]

def b10343 : Bucket := ([6865, 402, 1680], [[10, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10343 : b10343.2.all (fun w => decide (numericShortKey w = b10343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10343 : (mixedCheck b10343 || distinguishes numericPairs b10343) = true := by
  rw [show mixedCheck b10343 = true from (numericMixedCheck_eq b10343).symm.trans (by decide +kernel : numericMixedCheck b10343 = true), Bool.true_or]

private theorem pass10343 : (mixedCheck b10343 || distinguishes numericPairs b10343 || distinguishes (singletonReturnSignature [32]) b10343) = true := by
  rw [baseline10343, Bool.true_or]

def b10344 : Bucket := ([6866, 402, 1670], [[10, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10344 : b10344.2.all (fun w => decide (numericShortKey w = b10344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10344 : (mixedCheck b10344 || distinguishes numericPairs b10344) = true := by
  rw [show mixedCheck b10344 = true from (numericMixedCheck_eq b10344).symm.trans (by decide +kernel : numericMixedCheck b10344 = true), Bool.true_or]

private theorem pass10344 : (mixedCheck b10344 || distinguishes numericPairs b10344 || distinguishes (singletonReturnSignature [32]) b10344) = true := by
  rw [baseline10344, Bool.true_or]

def b10345 : Bucket := ([6867, 385, 1551], [[10, 6, 4, 4, 3, 3, 3, 2, 1, 1], [10, 8, 7, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10345 : b10345.2.all (fun w => decide (numericShortKey w = b10345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10345 : (mixedCheck b10345 || distinguishes numericPairs b10345) = true := by
  rw [show mixedCheck b10345 = true from (numericMixedCheck_eq b10345).symm.trans (by decide +kernel : numericMixedCheck b10345 = true), Bool.true_or]

private theorem pass10345 : (mixedCheck b10345 || distinguishes numericPairs b10345 || distinguishes (singletonReturnSignature [32]) b10345) = true := by
  rw [baseline10345, Bool.true_or]

def b10346 : Bucket := ([6869, 394, 1619], [[9, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10346 : b10346.2.all (fun w => decide (numericShortKey w = b10346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10346 : (mixedCheck b10346 || distinguishes numericPairs b10346) = true := by
  rw [show mixedCheck b10346 = true from (numericMixedCheck_eq b10346).symm.trans (by decide +kernel : numericMixedCheck b10346 = true), Bool.true_or]

private theorem pass10346 : (mixedCheck b10346 || distinguishes numericPairs b10346 || distinguishes (singletonReturnSignature [32]) b10346) = true := by
  rw [baseline10346, Bool.true_or]

def b10347 : Bucket := ([6870, 379, 1509], [[9, 7, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs10347 : b10347.2.all (fun w => decide (numericShortKey w = b10347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10347 : (mixedCheck b10347 || distinguishes numericPairs b10347) = true := by
  rw [show mixedCheck b10347 = true from (numericMixedCheck_eq b10347).symm.trans (by decide +kernel : numericMixedCheck b10347 = true), Bool.true_or]

private theorem pass10347 : (mixedCheck b10347 || distinguishes numericPairs b10347 || distinguishes (singletonReturnSignature [32]) b10347) = true := by
  rw [baseline10347, Bool.true_or]

def b10348 : Bucket := ([6870, 388, 1572], [[9, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10348 : b10348.2.all (fun w => decide (numericShortKey w = b10348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10348 : (mixedCheck b10348 || distinguishes numericPairs b10348) = true := by
  rw [show mixedCheck b10348 = true from (numericMixedCheck_eq b10348).symm.trans (by decide +kernel : numericMixedCheck b10348 = true), Bool.true_or]

private theorem pass10348 : (mixedCheck b10348 || distinguishes numericPairs b10348 || distinguishes (singletonReturnSignature [32]) b10348) = true := by
  rw [baseline10348, Bool.true_or]

def b10349 : Bucket := ([6870, 399, 1632], [[9, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10349 : b10349.2.all (fun w => decide (numericShortKey w = b10349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10349 : (mixedCheck b10349 || distinguishes numericPairs b10349) = true := by
  rw [show mixedCheck b10349 = true from (numericMixedCheck_eq b10349).symm.trans (by decide +kernel : numericMixedCheck b10349 = true), Bool.true_or]

private theorem pass10349 : (mixedCheck b10349 || distinguishes numericPairs b10349 || distinguishes (singletonReturnSignature [32]) b10349) = true := by
  rw [baseline10349, Bool.true_or]

def b10350 : Bucket := ([6873, 400, 1664], [[11, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10350 : b10350.2.all (fun w => decide (numericShortKey w = b10350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10350 : (mixedCheck b10350 || distinguishes numericPairs b10350) = true := by
  rw [show mixedCheck b10350 = true from (numericMixedCheck_eq b10350).symm.trans (by decide +kernel : numericMixedCheck b10350 = true), Bool.true_or]

private theorem pass10350 : (mixedCheck b10350 || distinguishes numericPairs b10350 || distinguishes (singletonReturnSignature [32]) b10350) = true := by
  rw [baseline10350, Bool.true_or]

def b10351 : Bucket := ([6875, 392, 1612], [[9, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10351 : b10351.2.all (fun w => decide (numericShortKey w = b10351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10351 : (mixedCheck b10351 || distinguishes numericPairs b10351) = true := by
  rw [show mixedCheck b10351 = true from (numericMixedCheck_eq b10351).symm.trans (by decide +kernel : numericMixedCheck b10351 = true), Bool.true_or]

private theorem pass10351 : (mixedCheck b10351 || distinguishes numericPairs b10351 || distinguishes (singletonReturnSignature [32]) b10351) = true := by
  rw [baseline10351, Bool.true_or]

def b10352 : Bucket := ([6881, 387, 1546], [[9, 8, 6, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10352 : b10352.2.all (fun w => decide (numericShortKey w = b10352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10352 : (mixedCheck b10352 || distinguishes numericPairs b10352) = true := by
  rw [show mixedCheck b10352 = true from (numericMixedCheck_eq b10352).symm.trans (by decide +kernel : numericMixedCheck b10352 = true), Bool.true_or]

private theorem pass10352 : (mixedCheck b10352 || distinguishes numericPairs b10352 || distinguishes (singletonReturnSignature [32]) b10352) = true := by
  rw [baseline10352, Bool.true_or]

def b10353 : Bucket := ([6881, 399, 1651], [[10, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10353 : b10353.2.all (fun w => decide (numericShortKey w = b10353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10353 : (mixedCheck b10353 || distinguishes numericPairs b10353) = true := by
  rw [show mixedCheck b10353 = true from (numericMixedCheck_eq b10353).symm.trans (by decide +kernel : numericMixedCheck b10353 = true), Bool.true_or]

private theorem pass10353 : (mixedCheck b10353 || distinguishes numericPairs b10353 || distinguishes (singletonReturnSignature [32]) b10353) = true := by
  rw [baseline10353, Bool.true_or]

def b10354 : Bucket := ([6882, 387, 1565], [[10, 7, 4, 4, 3, 3, 3, 1, 1, 1], [10, 7, 7, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10354 : b10354.2.all (fun w => decide (numericShortKey w = b10354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10354 : (mixedCheck b10354 || distinguishes numericPairs b10354) = true := by
  rw [show mixedCheck b10354 = true from (numericMixedCheck_eq b10354).symm.trans (by decide +kernel : numericMixedCheck b10354 = true), Bool.true_or]

private theorem pass10354 : (mixedCheck b10354 || distinguishes numericPairs b10354 || distinguishes (singletonReturnSignature [32]) b10354) = true := by
  rw [baseline10354, Bool.true_or]

def b10355 : Bucket := ([6883, 400, 1668], [[11, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10355 : b10355.2.all (fun w => decide (numericShortKey w = b10355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10355 : (mixedCheck b10355 || distinguishes numericPairs b10355) = true := by
  rw [show mixedCheck b10355 = true from (numericMixedCheck_eq b10355).symm.trans (by decide +kernel : numericMixedCheck b10355 = true), Bool.true_or]

private theorem pass10355 : (mixedCheck b10355 || distinguishes numericPairs b10355 || distinguishes (singletonReturnSignature [32]) b10355) = true := by
  rw [baseline10355, Bool.true_or]

def b10356 : Bucket := ([6883, 402, 1671], [[11, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10356 : b10356.2.all (fun w => decide (numericShortKey w = b10356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10356 : (mixedCheck b10356 || distinguishes numericPairs b10356) = true := by
  rw [show mixedCheck b10356 = true from (numericMixedCheck_eq b10356).symm.trans (by decide +kernel : numericMixedCheck b10356 = true), Bool.true_or]

private theorem pass10356 : (mixedCheck b10356 || distinguishes numericPairs b10356 || distinguishes (singletonReturnSignature [32]) b10356) = true := by
  rw [baseline10356, Bool.true_or]

def b10357 : Bucket := ([6884, 383, 1531], [[8, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10357 : b10357.2.all (fun w => decide (numericShortKey w = b10357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10357 : (mixedCheck b10357 || distinguishes numericPairs b10357) = true := by
  rw [show mixedCheck b10357 = true from (numericMixedCheck_eq b10357).symm.trans (by decide +kernel : numericMixedCheck b10357 = true), Bool.true_or]

private theorem pass10357 : (mixedCheck b10357 || distinguishes numericPairs b10357 || distinguishes (singletonReturnSignature [32]) b10357) = true := by
  rw [baseline10357, Bool.true_or]

def b10358 : Bucket := ([6886, 381, 1517], [[9, 8, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs10358 : b10358.2.all (fun w => decide (numericShortKey w = b10358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10358 : (mixedCheck b10358 || distinguishes numericPairs b10358) = true := by
  rw [show mixedCheck b10358 = true from (numericMixedCheck_eq b10358).symm.trans (by decide +kernel : numericMixedCheck b10358 = true), Bool.true_or]

private theorem pass10358 : (mixedCheck b10358 || distinguishes numericPairs b10358 || distinguishes (singletonReturnSignature [32]) b10358) = true := by
  rw [baseline10358, Bool.true_or]

def b10359 : Bucket := ([6886, 390, 1590], [[10, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10359 : b10359.2.all (fun w => decide (numericShortKey w = b10359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10359 : (mixedCheck b10359 || distinguishes numericPairs b10359) = true := by
  rw [show mixedCheck b10359 = true from (numericMixedCheck_eq b10359).symm.trans (by decide +kernel : numericMixedCheck b10359 = true), Bool.true_or]

private theorem pass10359 : (mixedCheck b10359 || distinguishes numericPairs b10359 || distinguishes (singletonReturnSignature [32]) b10359) = true := by
  rw [baseline10359, Bool.true_or]

def b10360 : Bucket := ([6889, 384, 1545], [[8, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10360 : b10360.2.all (fun w => decide (numericShortKey w = b10360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10360 : (mixedCheck b10360 || distinguishes numericPairs b10360) = true := by
  rw [show mixedCheck b10360 = true from (numericMixedCheck_eq b10360).symm.trans (by decide +kernel : numericMixedCheck b10360 = true), Bool.true_or]

private theorem pass10360 : (mixedCheck b10360 || distinguishes numericPairs b10360 || distinguishes (singletonReturnSignature [32]) b10360) = true := by
  rw [baseline10360, Bool.true_or]

def b10361 : Bucket := ([6890, 389, 1571], [[9, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10361 : b10361.2.all (fun w => decide (numericShortKey w = b10361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10361 : (mixedCheck b10361 || distinguishes numericPairs b10361) = true := by
  rw [show mixedCheck b10361 = true from (numericMixedCheck_eq b10361).symm.trans (by decide +kernel : numericMixedCheck b10361 = true), Bool.true_or]

private theorem pass10361 : (mixedCheck b10361 || distinguishes numericPairs b10361 || distinguishes (singletonReturnSignature [32]) b10361) = true := by
  rw [baseline10361, Bool.true_or]

def b10362 : Bucket := ([6891, 393, 1604], [[8, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10362 : b10362.2.all (fun w => decide (numericShortKey w = b10362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10362 : (mixedCheck b10362 || distinguishes numericPairs b10362) = true := by
  rw [show mixedCheck b10362 = true from (numericMixedCheck_eq b10362).symm.trans (by decide +kernel : numericMixedCheck b10362 = true), Bool.true_or]

private theorem pass10362 : (mixedCheck b10362 || distinguishes numericPairs b10362 || distinguishes (singletonReturnSignature [32]) b10362) = true := by
  rw [baseline10362, Bool.true_or]

def b10363 : Bucket := ([6893, 377, 1482], [[9, 7, 5, 5, 3, 3, 2, 2, 1], [9, 8, 6, 4, 4, 2, 2, 1, 1]])

private theorem hs10363 : b10363.2.all (fun w => decide (numericShortKey w = b10363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10363 : (mixedCheck b10363 || distinguishes numericPairs b10363) = true := by
  rw [show mixedCheck b10363 = true from (numericMixedCheck_eq b10363).symm.trans (by decide +kernel : numericMixedCheck b10363 = true), Bool.true_or]

private theorem pass10363 : (mixedCheck b10363 || distinguishes numericPairs b10363 || distinguishes (singletonReturnSignature [32]) b10363) = true := by
  rw [baseline10363, Bool.true_or]

def b10364 : Bucket := ([6893, 393, 1607], [[9, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10364 : b10364.2.all (fun w => decide (numericShortKey w = b10364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10364 : (mixedCheck b10364 || distinguishes numericPairs b10364) = true := by
  rw [show mixedCheck b10364 = true from (numericMixedCheck_eq b10364).symm.trans (by decide +kernel : numericMixedCheck b10364 = true), Bool.true_or]

private theorem pass10364 : (mixedCheck b10364 || distinguishes numericPairs b10364 || distinguishes (singletonReturnSignature [32]) b10364) = true := by
  rw [baseline10364, Bool.true_or]

def b10365 : Bucket := ([6895, 394, 1607], [[8, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10365 : b10365.2.all (fun w => decide (numericShortKey w = b10365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10365 : (mixedCheck b10365 || distinguishes numericPairs b10365) = true := by
  rw [show mixedCheck b10365 = true from (numericMixedCheck_eq b10365).symm.trans (by decide +kernel : numericMixedCheck b10365 = true), Bool.true_or]

private theorem pass10365 : (mixedCheck b10365 || distinguishes numericPairs b10365 || distinguishes (singletonReturnSignature [32]) b10365) = true := by
  rw [baseline10365, Bool.true_or]

def b10366 : Bucket := ([6895, 413, 1744], [[13, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10366 : b10366.2.all (fun w => decide (numericShortKey w = b10366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10366 : (mixedCheck b10366 || distinguishes numericPairs b10366) = true := by
  rw [show mixedCheck b10366 = true from (numericMixedCheck_eq b10366).symm.trans (by decide +kernel : numericMixedCheck b10366 = true), Bool.true_or]

private theorem pass10366 : (mixedCheck b10366 || distinguishes numericPairs b10366 || distinguishes (singletonReturnSignature [32]) b10366) = true := by
  rw [baseline10366, Bool.true_or]

def b10367 : Bucket := ([6896, 377, 1496], [[9, 7, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs10367 : b10367.2.all (fun w => decide (numericShortKey w = b10367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10367 : (mixedCheck b10367 || distinguishes numericPairs b10367) = true := by
  rw [show mixedCheck b10367 = true from (numericMixedCheck_eq b10367).symm.trans (by decide +kernel : numericMixedCheck b10367 = true), Bool.true_or]

private theorem pass10367 : (mixedCheck b10367 || distinguishes numericPairs b10367 || distinguishes (singletonReturnSignature [32]) b10367) = true := by
  rw [baseline10367, Bool.true_or]

def chunk80 : List Bucket := [b10240, b10241, b10242, b10243, b10244, b10245, b10246, b10247, b10248, b10249, b10250, b10251, b10252, b10253, b10254, b10255, b10256, b10257, b10258, b10259, b10260, b10261, b10262, b10263, b10264, b10265, b10266, b10267, b10268, b10269, b10270, b10271, b10272, b10273, b10274, b10275, b10276, b10277, b10278, b10279, b10280, b10281, b10282, b10283, b10284, b10285, b10286, b10287, b10288, b10289, b10290, b10291, b10292, b10293, b10294, b10295, b10296, b10297, b10298, b10299, b10300, b10301, b10302, b10303, b10304, b10305, b10306, b10307, b10308, b10309, b10310, b10311, b10312, b10313, b10314, b10315, b10316, b10317, b10318, b10319, b10320, b10321, b10322, b10323, b10324, b10325, b10326, b10327, b10328, b10329, b10330, b10331, b10332, b10333, b10334, b10335, b10336, b10337, b10338, b10339, b10340, b10341, b10342, b10343, b10344, b10345, b10346, b10347, b10348, b10349, b10350, b10351, b10352, b10353, b10354, b10355, b10356, b10357, b10358, b10359, b10360, b10361, b10362, b10363, b10364, b10365, b10366, b10367]

theorem chunk80_checks : chunk80.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk80, List.all_cons, List.all_nil, Bool.true_and, pass10240, pass10241, pass10242, pass10243, pass10244, pass10245, pass10246, pass10247, pass10248, pass10249, pass10250, pass10251, pass10252, pass10253, pass10254, pass10255, pass10256, pass10257, pass10258, pass10259, pass10260, pass10261, pass10262, pass10263, pass10264, pass10265, pass10266, pass10267, pass10268, pass10269, pass10270, pass10271, pass10272, pass10273, pass10274, pass10275, pass10276, pass10277, pass10278, pass10279, pass10280, pass10281, pass10282, pass10283, pass10284, pass10285, pass10286, pass10287, pass10288, pass10289, pass10290, pass10291, pass10292, pass10293, pass10294, pass10295, pass10296, pass10297, pass10298, pass10299, pass10300, pass10301, pass10302, pass10303, pass10304, pass10305, pass10306, pass10307, pass10308, pass10309, pass10310, pass10311, pass10312, pass10313, pass10314, pass10315, pass10316, pass10317, pass10318, pass10319, pass10320, pass10321, pass10322, pass10323, pass10324, pass10325, pass10326, pass10327, pass10328, pass10329, pass10330, pass10331, pass10332, pass10333, pass10334, pass10335, pass10336, pass10337, pass10338, pass10339, pass10340, pass10341, pass10342, pass10343, pass10344, pass10345, pass10346, pass10347, pass10348, pass10349, pass10350, pass10351, pass10352, pass10353, pass10354, pass10355, pass10356, pass10357, pass10358, pass10359, pass10360, pass10361, pass10362, pass10363, pass10364, pass10365, pass10366, pass10367]

theorem chunk80_keys : chunk80.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk80, List.all_cons, List.all_nil, Bool.true_and, hs10240, hs10241, hs10242, hs10243, hs10244, hs10245, hs10246, hs10247, hs10248, hs10249, hs10250, hs10251, hs10252, hs10253, hs10254, hs10255, hs10256, hs10257, hs10258, hs10259, hs10260, hs10261, hs10262, hs10263, hs10264, hs10265, hs10266, hs10267, hs10268, hs10269, hs10270, hs10271, hs10272, hs10273, hs10274, hs10275, hs10276, hs10277, hs10278, hs10279, hs10280, hs10281, hs10282, hs10283, hs10284, hs10285, hs10286, hs10287, hs10288, hs10289, hs10290, hs10291, hs10292, hs10293, hs10294, hs10295, hs10296, hs10297, hs10298, hs10299, hs10300, hs10301, hs10302, hs10303, hs10304, hs10305, hs10306, hs10307, hs10308, hs10309, hs10310, hs10311, hs10312, hs10313, hs10314, hs10315, hs10316, hs10317, hs10318, hs10319, hs10320, hs10321, hs10322, hs10323, hs10324, hs10325, hs10326, hs10327, hs10328, hs10329, hs10330, hs10331, hs10332, hs10333, hs10334, hs10335, hs10336, hs10337, hs10338, hs10339, hs10340, hs10341, hs10342, hs10343, hs10344, hs10345, hs10346, hs10347, hs10348, hs10349, hs10350, hs10351, hs10352, hs10353, hs10354, hs10355, hs10356, hs10357, hs10358, hs10359, hs10360, hs10361, hs10362, hs10363, hs10364, hs10365, hs10366, hs10367]

end AllDiagrams.NumericCompact37
