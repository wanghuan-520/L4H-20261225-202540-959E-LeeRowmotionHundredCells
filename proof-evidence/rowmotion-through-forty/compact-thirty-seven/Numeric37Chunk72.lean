import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9216 : Bucket := ([5909, 380, 1470], [[7, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9216 : b9216.2.all (fun w => decide (numericShortKey w = b9216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9216 : (mixedCheck b9216 || distinguishes numericPairs b9216) = true := by
  rw [show mixedCheck b9216 = true from (numericMixedCheck_eq b9216).symm.trans (by decide +kernel : numericMixedCheck b9216 = true), Bool.true_or]

private theorem pass9216 : (mixedCheck b9216 || distinguishes numericPairs b9216 || distinguishes (singletonReturnSignature [32]) b9216) = true := by
  rw [baseline9216, Bool.true_or]

def b9217 : Bucket := ([5909, 386, 1504], [[9, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9217 : b9217.2.all (fun w => decide (numericShortKey w = b9217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9217 : (mixedCheck b9217 || distinguishes numericPairs b9217) = true := by
  rw [show mixedCheck b9217 = true from (numericMixedCheck_eq b9217).symm.trans (by decide +kernel : numericMixedCheck b9217 = true), Bool.true_or]

private theorem pass9217 : (mixedCheck b9217 || distinguishes numericPairs b9217 || distinguishes (singletonReturnSignature [32]) b9217) = true := by
  rw [baseline9217, Bool.true_or]

def b9218 : Bucket := ([5909, 387, 1531], [[10, 8, 7, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9218 : b9218.2.all (fun w => decide (numericShortKey w = b9218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9218 : (mixedCheck b9218 || distinguishes numericPairs b9218) = true := by
  rw [show mixedCheck b9218 = true from (numericMixedCheck_eq b9218).symm.trans (by decide +kernel : numericMixedCheck b9218 = true), Bool.true_or]

private theorem pass9218 : (mixedCheck b9218 || distinguishes numericPairs b9218 || distinguishes (singletonReturnSignature [32]) b9218) = true := by
  rw [baseline9218, Bool.true_or]

def b9219 : Bucket := ([5910, 405, 1655], [[11, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9219 : b9219.2.all (fun w => decide (numericShortKey w = b9219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9219 : (mixedCheck b9219 || distinguishes numericPairs b9219) = true := by
  rw [show mixedCheck b9219 = true from (numericMixedCheck_eq b9219).symm.trans (by decide +kernel : numericMixedCheck b9219 = true), Bool.true_or]

private theorem pass9219 : (mixedCheck b9219 || distinguishes numericPairs b9219 || distinguishes (singletonReturnSignature [32]) b9219) = true := by
  rw [baseline9219, Bool.true_or]

def b9220 : Bucket := ([5911, 381, 1459], [[9, 8, 7, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9220 : b9220.2.all (fun w => decide (numericShortKey w = b9220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9220 : (mixedCheck b9220 || distinguishes numericPairs b9220) = true := by
  rw [show mixedCheck b9220 = true from (numericMixedCheck_eq b9220).symm.trans (by decide +kernel : numericMixedCheck b9220 = true), Bool.true_or]

private theorem pass9220 : (mixedCheck b9220 || distinguishes numericPairs b9220 || distinguishes (singletonReturnSignature [32]) b9220) = true := by
  rw [baseline9220, Bool.true_or]

def b9221 : Bucket := ([5911, 386, 1505], [[7, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9221 : b9221.2.all (fun w => decide (numericShortKey w = b9221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9221 : (mixedCheck b9221 || distinguishes numericPairs b9221) = true := by
  rw [show mixedCheck b9221 = true from (numericMixedCheck_eq b9221).symm.trans (by decide +kernel : numericMixedCheck b9221 = true), Bool.true_or]

private theorem pass9221 : (mixedCheck b9221 || distinguishes numericPairs b9221 || distinguishes (singletonReturnSignature [32]) b9221) = true := by
  rw [baseline9221, Bool.true_or]

def b9222 : Bucket := ([5911, 395, 1585], [[10, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9222 : b9222.2.all (fun w => decide (numericShortKey w = b9222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9222 : (mixedCheck b9222 || distinguishes numericPairs b9222) = true := by
  rw [show mixedCheck b9222 = true from (numericMixedCheck_eq b9222).symm.trans (by decide +kernel : numericMixedCheck b9222 = true), Bool.true_or]

private theorem pass9222 : (mixedCheck b9222 || distinguishes numericPairs b9222 || distinguishes (singletonReturnSignature [32]) b9222) = true := by
  rw [baseline9222, Bool.true_or]

def b9223 : Bucket := ([5912, 373, 1439], [[9, 6, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs9223 : b9223.2.all (fun w => decide (numericShortKey w = b9223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9223 : (mixedCheck b9223 || distinguishes numericPairs b9223) = true := by
  rw [show mixedCheck b9223 = true from (numericMixedCheck_eq b9223).symm.trans (by decide +kernel : numericMixedCheck b9223 = true), Bool.true_or]

private theorem pass9223 : (mixedCheck b9223 || distinguishes numericPairs b9223 || distinguishes (singletonReturnSignature [32]) b9223) = true := by
  rw [baseline9223, Bool.true_or]

def b9224 : Bucket := ([5913, 377, 1449], [[8, 7, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9224 : b9224.2.all (fun w => decide (numericShortKey w = b9224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9224 : (mixedCheck b9224 || distinguishes numericPairs b9224) = true := by
  rw [show mixedCheck b9224 = true from (numericMixedCheck_eq b9224).symm.trans (by decide +kernel : numericMixedCheck b9224 = true), Bool.true_or]

private theorem pass9224 : (mixedCheck b9224 || distinguishes numericPairs b9224 || distinguishes (singletonReturnSignature [32]) b9224) = true := by
  rw [baseline9224, Bool.true_or]

def b9225 : Bucket := ([5913, 382, 1509], [[10, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9225 : b9225.2.all (fun w => decide (numericShortKey w = b9225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9225 : (mixedCheck b9225 || distinguishes numericPairs b9225) = true := by
  rw [show mixedCheck b9225 = true from (numericMixedCheck_eq b9225).symm.trans (by decide +kernel : numericMixedCheck b9225 = true), Bool.true_or]

private theorem pass9225 : (mixedCheck b9225 || distinguishes numericPairs b9225 || distinguishes (singletonReturnSignature [32]) b9225) = true := by
  rw [baseline9225, Bool.true_or]

def b9226 : Bucket := ([5913, 401, 1626], [[11, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9226 : b9226.2.all (fun w => decide (numericShortKey w = b9226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9226 : (mixedCheck b9226 || distinguishes numericPairs b9226) = true := by
  rw [show mixedCheck b9226 = true from (numericMixedCheck_eq b9226).symm.trans (by decide +kernel : numericMixedCheck b9226 = true), Bool.true_or]

private theorem pass9226 : (mixedCheck b9226 || distinguishes numericPairs b9226 || distinguishes (singletonReturnSignature [32]) b9226) = true := by
  rw [baseline9226, Bool.true_or]

def b9227 : Bucket := ([5914, 371, 1407], [[8, 6, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9227 : b9227.2.all (fun w => decide (numericShortKey w = b9227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9227 : (mixedCheck b9227 || distinguishes numericPairs b9227) = true := by
  rw [show mixedCheck b9227 = true from (numericMixedCheck_eq b9227).symm.trans (by decide +kernel : numericMixedCheck b9227 = true), Bool.true_or]

private theorem pass9227 : (mixedCheck b9227 || distinguishes numericPairs b9227 || distinguishes (singletonReturnSignature [32]) b9227) = true := by
  rw [baseline9227, Bool.true_or]

def b9228 : Bucket := ([5914, 376, 1446], [[8, 6, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9228 : b9228.2.all (fun w => decide (numericShortKey w = b9228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9228 : (mixedCheck b9228 || distinguishes numericPairs b9228) = true := by
  rw [show mixedCheck b9228 = true from (numericMixedCheck_eq b9228).symm.trans (by decide +kernel : numericMixedCheck b9228 = true), Bool.true_or]

private theorem pass9228 : (mixedCheck b9228 || distinguishes numericPairs b9228 || distinguishes (singletonReturnSignature [32]) b9228) = true := by
  rw [baseline9228, Bool.true_or]

def b9229 : Bucket := ([5914, 410, 1684], [[12, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9229 : b9229.2.all (fun w => decide (numericShortKey w = b9229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9229 : (mixedCheck b9229 || distinguishes numericPairs b9229) = true := by
  rw [show mixedCheck b9229 = true from (numericMixedCheck_eq b9229).symm.trans (by decide +kernel : numericMixedCheck b9229 = true), Bool.true_or]

private theorem pass9229 : (mixedCheck b9229 || distinguishes numericPairs b9229 || distinguishes (singletonReturnSignature [32]) b9229) = true := by
  rw [baseline9229, Bool.true_or]

def b9230 : Bucket := ([5915, 384, 1472], [[9, 9, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9230 : b9230.2.all (fun w => decide (numericShortKey w = b9230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9230 : (mixedCheck b9230 || distinguishes numericPairs b9230) = true := by
  rw [show mixedCheck b9230 = true from (numericMixedCheck_eq b9230).symm.trans (by decide +kernel : numericMixedCheck b9230 = true), Bool.true_or]

private theorem pass9230 : (mixedCheck b9230 || distinguishes numericPairs b9230 || distinguishes (singletonReturnSignature [32]) b9230) = true := by
  rw [baseline9230, Bool.true_or]

def b9231 : Bucket := ([5915, 386, 1515], [[8, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9231 : b9231.2.all (fun w => decide (numericShortKey w = b9231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9231 : (mixedCheck b9231 || distinguishes numericPairs b9231) = true := by
  rw [show mixedCheck b9231 = true from (numericMixedCheck_eq b9231).symm.trans (by decide +kernel : numericMixedCheck b9231 = true), Bool.true_or]

private theorem pass9231 : (mixedCheck b9231 || distinguishes numericPairs b9231 || distinguishes (singletonReturnSignature [32]) b9231) = true := by
  rw [baseline9231, Bool.true_or]

def b9232 : Bucket := ([5917, 376, 1437], [[9, 8, 4, 4, 4, 3, 2, 2, 1], [9, 8, 6, 5, 2, 2, 2, 2, 1]])

private theorem hs9232 : b9232.2.all (fun w => decide (numericShortKey w = b9232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9232 : (mixedCheck b9232 || distinguishes numericPairs b9232) = true := by
  rw [show mixedCheck b9232 = true from (numericMixedCheck_eq b9232).symm.trans (by decide +kernel : numericMixedCheck b9232 = true), Bool.true_or]

private theorem pass9232 : (mixedCheck b9232 || distinguishes numericPairs b9232 || distinguishes (singletonReturnSignature [32]) b9232) = true := by
  rw [baseline9232, Bool.true_or]

def b9233 : Bucket := ([5918, 379, 1471], [[8, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9233 : b9233.2.all (fun w => decide (numericShortKey w = b9233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9233 : (mixedCheck b9233 || distinguishes numericPairs b9233) = true := by
  rw [show mixedCheck b9233 = true from (numericMixedCheck_eq b9233).symm.trans (by decide +kernel : numericMixedCheck b9233 = true), Bool.true_or]

private theorem pass9233 : (mixedCheck b9233 || distinguishes numericPairs b9233 || distinguishes (singletonReturnSignature [32]) b9233) = true := by
  rw [baseline9233, Bool.true_or]

def b9234 : Bucket := ([5920, 380, 1482], [[10, 5, 4, 4, 4, 3, 2, 2, 2, 1], [10, 9, 6, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs9234 : b9234.2.all (fun w => decide (numericShortKey w = b9234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9234 : (mixedCheck b9234 || distinguishes numericPairs b9234) = true := by
  rw [show mixedCheck b9234 = true from (numericMixedCheck_eq b9234).symm.trans (by decide +kernel : numericMixedCheck b9234 = true), Bool.true_or]

private theorem pass9234 : (mixedCheck b9234 || distinguishes numericPairs b9234 || distinguishes (singletonReturnSignature [32]) b9234) = true := by
  rw [baseline9234, Bool.true_or]

def b9235 : Bucket := ([5921, 378, 1479], [[8, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9235 : b9235.2.all (fun w => decide (numericShortKey w = b9235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9235 : (mixedCheck b9235 || distinguishes numericPairs b9235) = true := by
  rw [show mixedCheck b9235 = true from (numericMixedCheck_eq b9235).symm.trans (by decide +kernel : numericMixedCheck b9235 = true), Bool.true_or]

private theorem pass9235 : (mixedCheck b9235 || distinguishes numericPairs b9235 || distinguishes (singletonReturnSignature [32]) b9235) = true := by
  rw [baseline9235, Bool.true_or]

def b9236 : Bucket := ([5922, 362, 1362], [[8, 6, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs9236 : b9236.2.all (fun w => decide (numericShortKey w = b9236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9236 : (mixedCheck b9236 || distinguishes numericPairs b9236) = true := by
  rw [show mixedCheck b9236 = true from (numericMixedCheck_eq b9236).symm.trans (by decide +kernel : numericMixedCheck b9236 = true), Bool.true_or]

private theorem pass9236 : (mixedCheck b9236 || distinguishes numericPairs b9236 || distinguishes (singletonReturnSignature [32]) b9236) = true := by
  rw [baseline9236, Bool.true_or]

def b9237 : Bucket := ([5922, 370, 1420], [[8, 6, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs9237 : b9237.2.all (fun w => decide (numericShortKey w = b9237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9237 : (mixedCheck b9237 || distinguishes numericPairs b9237) = true := by
  rw [show mixedCheck b9237 = true from (numericMixedCheck_eq b9237).symm.trans (by decide +kernel : numericMixedCheck b9237 = true), Bool.true_or]

private theorem pass9237 : (mixedCheck b9237 || distinguishes numericPairs b9237 || distinguishes (singletonReturnSignature [32]) b9237) = true := by
  rw [baseline9237, Bool.true_or]

def b9238 : Bucket := ([5923, 370, 1388], [[8, 8, 5, 4, 4, 3, 2, 2, 1]])

private theorem hs9238 : b9238.2.all (fun w => decide (numericShortKey w = b9238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9238 : (mixedCheck b9238 || distinguishes numericPairs b9238) = true := by
  rw [show mixedCheck b9238 = true from (numericMixedCheck_eq b9238).symm.trans (by decide +kernel : numericMixedCheck b9238 = true), Bool.true_or]

private theorem pass9238 : (mixedCheck b9238 || distinguishes numericPairs b9238 || distinguishes (singletonReturnSignature [32]) b9238) = true := by
  rw [baseline9238, Bool.true_or]

def b9239 : Bucket := ([5923, 378, 1448], [[7, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9239 : b9239.2.all (fun w => decide (numericShortKey w = b9239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9239 : (mixedCheck b9239 || distinguishes numericPairs b9239) = true := by
  rw [show mixedCheck b9239 = true from (numericMixedCheck_eq b9239).symm.trans (by decide +kernel : numericMixedCheck b9239 = true), Bool.true_or]

private theorem pass9239 : (mixedCheck b9239 || distinguishes numericPairs b9239 || distinguishes (singletonReturnSignature [32]) b9239) = true := by
  rw [baseline9239, Bool.true_or]

def b9240 : Bucket := ([5924, 402, 1636], [[10, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9240 : b9240.2.all (fun w => decide (numericShortKey w = b9240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9240 : (mixedCheck b9240 || distinguishes numericPairs b9240) = true := by
  rw [show mixedCheck b9240 = true from (numericMixedCheck_eq b9240).symm.trans (by decide +kernel : numericMixedCheck b9240 = true), Bool.true_or]

private theorem pass9240 : (mixedCheck b9240 || distinguishes numericPairs b9240 || distinguishes (singletonReturnSignature [32]) b9240) = true := by
  rw [baseline9240, Bool.true_or]

def b9241 : Bucket := ([5925, 374, 1443], [[9, 5, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs9241 : b9241.2.all (fun w => decide (numericShortKey w = b9241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9241 : (mixedCheck b9241 || distinguishes numericPairs b9241) = true := by
  rw [show mixedCheck b9241 = true from (numericMixedCheck_eq b9241).symm.trans (by decide +kernel : numericMixedCheck b9241 = true), Bool.true_or]

private theorem pass9241 : (mixedCheck b9241 || distinguishes numericPairs b9241 || distinguishes (singletonReturnSignature [32]) b9241) = true := by
  rw [baseline9241, Bool.true_or]

def b9242 : Bucket := ([5925, 395, 1552], [[8, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9242 : b9242.2.all (fun w => decide (numericShortKey w = b9242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9242 : (mixedCheck b9242 || distinguishes numericPairs b9242) = true := by
  rw [show mixedCheck b9242 = true from (numericMixedCheck_eq b9242).symm.trans (by decide +kernel : numericMixedCheck b9242 = true), Bool.true_or]

private theorem pass9242 : (mixedCheck b9242 || distinguishes numericPairs b9242 || distinguishes (singletonReturnSignature [32]) b9242) = true := by
  rw [baseline9242, Bool.true_or]

def b9243 : Bucket := ([5925, 396, 1590], [[9, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9243 : b9243.2.all (fun w => decide (numericShortKey w = b9243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9243 : (mixedCheck b9243 || distinguishes numericPairs b9243) = true := by
  rw [show mixedCheck b9243 = true from (numericMixedCheck_eq b9243).symm.trans (by decide +kernel : numericMixedCheck b9243 = true), Bool.true_or]

private theorem pass9243 : (mixedCheck b9243 || distinguishes numericPairs b9243 || distinguishes (singletonReturnSignature [32]) b9243) = true := by
  rw [baseline9243, Bool.true_or]

def b9244 : Bucket := ([5925, 403, 1643], [[11, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9244 : b9244.2.all (fun w => decide (numericShortKey w = b9244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9244 : (mixedCheck b9244 || distinguishes numericPairs b9244) = true := by
  rw [show mixedCheck b9244 = true from (numericMixedCheck_eq b9244).symm.trans (by decide +kernel : numericMixedCheck b9244 = true), Bool.true_or]

private theorem pass9244 : (mixedCheck b9244 || distinguishes numericPairs b9244 || distinguishes (singletonReturnSignature [32]) b9244) = true := by
  rw [baseline9244, Bool.true_or]

def b9245 : Bucket := ([5926, 381, 1501], [[10, 5, 5, 5, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs9245 : b9245.2.all (fun w => decide (numericShortKey w = b9245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9245 : (mixedCheck b9245 || distinguishes numericPairs b9245) = true := by
  rw [show mixedCheck b9245 = true from (numericMixedCheck_eq b9245).symm.trans (by decide +kernel : numericMixedCheck b9245 = true), Bool.true_or]

private theorem pass9245 : (mixedCheck b9245 || distinguishes numericPairs b9245 || distinguishes (singletonReturnSignature [32]) b9245) = true := by
  rw [baseline9245, Bool.true_or]

def b9246 : Bucket := ([5926, 394, 1547], [[8, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9246 : b9246.2.all (fun w => decide (numericShortKey w = b9246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9246 : (mixedCheck b9246 || distinguishes numericPairs b9246) = true := by
  rw [show mixedCheck b9246 = true from (numericMixedCheck_eq b9246).symm.trans (by decide +kernel : numericMixedCheck b9246 = true), Bool.true_or]

private theorem pass9246 : (mixedCheck b9246 || distinguishes numericPairs b9246 || distinguishes (singletonReturnSignature [32]) b9246) = true := by
  rw [baseline9246, Bool.true_or]

def b9247 : Bucket := ([5928, 405, 1670], [[11, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9247 : b9247.2.all (fun w => decide (numericShortKey w = b9247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9247 : (mixedCheck b9247 || distinguishes numericPairs b9247) = true := by
  rw [show mixedCheck b9247 = true from (numericMixedCheck_eq b9247).symm.trans (by decide +kernel : numericMixedCheck b9247 = true), Bool.true_or]

private theorem pass9247 : (mixedCheck b9247 || distinguishes numericPairs b9247 || distinguishes (singletonReturnSignature [32]) b9247) = true := by
  rw [baseline9247, Bool.true_or]

def b9248 : Bucket := ([5929, 377, 1434], [[7, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9248 : b9248.2.all (fun w => decide (numericShortKey w = b9248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9248 : (mixedCheck b9248 || distinguishes numericPairs b9248) = true := by
  rw [show mixedCheck b9248 = true from (numericMixedCheck_eq b9248).symm.trans (by decide +kernel : numericMixedCheck b9248 = true), Bool.true_or]

private theorem pass9248 : (mixedCheck b9248 || distinguishes numericPairs b9248 || distinguishes (singletonReturnSignature [32]) b9248) = true := by
  rw [baseline9248, Bool.true_or]

def b9249 : Bucket := ([5931, 384, 1495], [[7, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9249 : b9249.2.all (fun w => decide (numericShortKey w = b9249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9249 : (mixedCheck b9249 || distinguishes numericPairs b9249) = true := by
  rw [show mixedCheck b9249 = true from (numericMixedCheck_eq b9249).symm.trans (by decide +kernel : numericMixedCheck b9249 = true), Bool.true_or]

private theorem pass9249 : (mixedCheck b9249 || distinguishes numericPairs b9249 || distinguishes (singletonReturnSignature [32]) b9249) = true := by
  rw [baseline9249, Bool.true_or]

def b9250 : Bucket := ([5931, 403, 1645], [[10, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9250 : b9250.2.all (fun w => decide (numericShortKey w = b9250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9250 : (mixedCheck b9250 || distinguishes numericPairs b9250) = true := by
  rw [show mixedCheck b9250 = true from (numericMixedCheck_eq b9250).symm.trans (by decide +kernel : numericMixedCheck b9250 = true), Bool.true_or]

private theorem pass9250 : (mixedCheck b9250 || distinguishes numericPairs b9250 || distinguishes (singletonReturnSignature [32]) b9250) = true := by
  rw [baseline9250, Bool.true_or]

def b9251 : Bucket := ([5932, 389, 1523], [[8, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9251 : b9251.2.all (fun w => decide (numericShortKey w = b9251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9251 : (mixedCheck b9251 || distinguishes numericPairs b9251) = true := by
  rw [show mixedCheck b9251 = true from (numericMixedCheck_eq b9251).symm.trans (by decide +kernel : numericMixedCheck b9251 = true), Bool.true_or]

private theorem pass9251 : (mixedCheck b9251 || distinguishes numericPairs b9251 || distinguishes (singletonReturnSignature [32]) b9251) = true := by
  rw [baseline9251, Bool.true_or]

def b9252 : Bucket := ([5933, 374, 1424], [[8, 7, 7, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9252 : b9252.2.all (fun w => decide (numericShortKey w = b9252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9252 : (mixedCheck b9252 || distinguishes numericPairs b9252) = true := by
  rw [show mixedCheck b9252 = true from (numericMixedCheck_eq b9252).symm.trans (by decide +kernel : numericMixedCheck b9252 = true), Bool.true_or]

private theorem pass9252 : (mixedCheck b9252 || distinguishes numericPairs b9252 || distinguishes (singletonReturnSignature [32]) b9252) = true := by
  rw [baseline9252, Bool.true_or]

def b9253 : Bucket := ([5934, 385, 1516], [[8, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9253 : b9253.2.all (fun w => decide (numericShortKey w = b9253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9253 : (mixedCheck b9253 || distinguishes numericPairs b9253) = true := by
  rw [show mixedCheck b9253 = true from (numericMixedCheck_eq b9253).symm.trans (by decide +kernel : numericMixedCheck b9253 = true), Bool.true_or]

private theorem pass9253 : (mixedCheck b9253 || distinguishes numericPairs b9253 || distinguishes (singletonReturnSignature [32]) b9253) = true := by
  rw [baseline9253, Bool.true_or]

def b9254 : Bucket := ([5935, 372, 1409], [[8, 6, 6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs9254 : b9254.2.all (fun w => decide (numericShortKey w = b9254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9254 : (mixedCheck b9254 || distinguishes numericPairs b9254) = true := by
  rw [show mixedCheck b9254 = true from (numericMixedCheck_eq b9254).symm.trans (by decide +kernel : numericMixedCheck b9254 = true), Bool.true_or]

private theorem pass9254 : (mixedCheck b9254 || distinguishes numericPairs b9254 || distinguishes (singletonReturnSignature [32]) b9254) = true := by
  rw [baseline9254, Bool.true_or]

def b9255 : Bucket := ([5936, 365, 1380], [[9, 6, 6, 4, 4, 4, 2, 1, 1], [9, 7, 6, 6, 3, 3, 1, 1, 1]])

private theorem hs9255 : b9255.2.all (fun w => decide (numericShortKey w = b9255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9255 : (mixedCheck b9255 || distinguishes numericPairs b9255) = true := by
  rw [show mixedCheck b9255 = true from (numericMixedCheck_eq b9255).symm.trans (by decide +kernel : numericMixedCheck b9255 = true), Bool.true_or]

private theorem pass9255 : (mixedCheck b9255 || distinguishes numericPairs b9255 || distinguishes (singletonReturnSignature [32]) b9255) = true := by
  rw [baseline9255, Bool.true_or]

def b9256 : Bucket := ([5936, 382, 1464], [[9, 7, 5, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs9256 : b9256.2.all (fun w => decide (numericShortKey w = b9256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9256 : (mixedCheck b9256 || distinguishes numericPairs b9256) = true := by
  rw [show mixedCheck b9256 = true from (numericMixedCheck_eq b9256).symm.trans (by decide +kernel : numericMixedCheck b9256 = true), Bool.true_or]

private theorem pass9256 : (mixedCheck b9256 || distinguishes numericPairs b9256 || distinguishes (singletonReturnSignature [32]) b9256) = true := by
  rw [baseline9256, Bool.true_or]

def b9257 : Bucket := ([5936, 396, 1559], [[9, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9257 : b9257.2.all (fun w => decide (numericShortKey w = b9257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9257 : (mixedCheck b9257 || distinguishes numericPairs b9257) = true := by
  rw [show mixedCheck b9257 = true from (numericMixedCheck_eq b9257).symm.trans (by decide +kernel : numericMixedCheck b9257 = true), Bool.true_or]

private theorem pass9257 : (mixedCheck b9257 || distinguishes numericPairs b9257 || distinguishes (singletonReturnSignature [32]) b9257) = true := by
  rw [baseline9257, Bool.true_or]

def b9258 : Bucket := ([5937, 408, 1671], [[12, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9258 : b9258.2.all (fun w => decide (numericShortKey w = b9258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9258 : (mixedCheck b9258 || distinguishes numericPairs b9258) = true := by
  rw [show mixedCheck b9258 = true from (numericMixedCheck_eq b9258).symm.trans (by decide +kernel : numericMixedCheck b9258 = true), Bool.true_or]

private theorem pass9258 : (mixedCheck b9258 || distinguishes numericPairs b9258 || distinguishes (singletonReturnSignature [32]) b9258) = true := by
  rw [baseline9258, Bool.true_or]

def b9259 : Bucket := ([5937, 409, 1665], [[12, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9259 : b9259.2.all (fun w => decide (numericShortKey w = b9259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9259 : (mixedCheck b9259 || distinguishes numericPairs b9259) = true := by
  rw [show mixedCheck b9259 = true from (numericMixedCheck_eq b9259).symm.trans (by decide +kernel : numericMixedCheck b9259 = true), Bool.true_or]

private theorem pass9259 : (mixedCheck b9259 || distinguishes numericPairs b9259 || distinguishes (singletonReturnSignature [32]) b9259) = true := by
  rw [baseline9259, Bool.true_or]

def b9260 : Bucket := ([5938, 385, 1502], [[8, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9260 : b9260.2.all (fun w => decide (numericShortKey w = b9260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9260 : (mixedCheck b9260 || distinguishes numericPairs b9260) = true := by
  rw [show mixedCheck b9260 = true from (numericMixedCheck_eq b9260).symm.trans (by decide +kernel : numericMixedCheck b9260 = true), Bool.true_or]

private theorem pass9260 : (mixedCheck b9260 || distinguishes numericPairs b9260 || distinguishes (singletonReturnSignature [32]) b9260) = true := by
  rw [baseline9260, Bool.true_or]

def b9261 : Bucket := ([5939, 379, 1463], [[7, 7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9261 : b9261.2.all (fun w => decide (numericShortKey w = b9261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9261 : (mixedCheck b9261 || distinguishes numericPairs b9261) = true := by
  rw [show mixedCheck b9261 = true from (numericMixedCheck_eq b9261).symm.trans (by decide +kernel : numericMixedCheck b9261 = true), Bool.true_or]

private theorem pass9261 : (mixedCheck b9261 || distinguishes numericPairs b9261 || distinguishes (singletonReturnSignature [32]) b9261) = true := by
  rw [baseline9261, Bool.true_or]

def b9262 : Bucket := ([5940, 376, 1449], [[7, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9262 : b9262.2.all (fun w => decide (numericShortKey w = b9262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9262 : (mixedCheck b9262 || distinguishes numericPairs b9262) = true := by
  rw [show mixedCheck b9262 = true from (numericMixedCheck_eq b9262).symm.trans (by decide +kernel : numericMixedCheck b9262 = true), Bool.true_or]

private theorem pass9262 : (mixedCheck b9262 || distinguishes numericPairs b9262 || distinguishes (singletonReturnSignature [32]) b9262) = true := by
  rw [baseline9262, Bool.true_or]

def b9263 : Bucket := ([5940, 380, 1458], [[7, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9263 : b9263.2.all (fun w => decide (numericShortKey w = b9263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9263 : (mixedCheck b9263 || distinguishes numericPairs b9263) = true := by
  rw [show mixedCheck b9263 = true from (numericMixedCheck_eq b9263).symm.trans (by decide +kernel : numericMixedCheck b9263 = true), Bool.true_or]

private theorem pass9263 : (mixedCheck b9263 || distinguishes numericPairs b9263 || distinguishes (singletonReturnSignature [32]) b9263) = true := by
  rw [baseline9263, Bool.true_or]

def b9264 : Bucket := ([5941, 386, 1495], [[8, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9264 : b9264.2.all (fun w => decide (numericShortKey w = b9264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9264 : (mixedCheck b9264 || distinguishes numericPairs b9264) = true := by
  rw [show mixedCheck b9264 = true from (numericMixedCheck_eq b9264).symm.trans (by decide +kernel : numericMixedCheck b9264 = true), Bool.true_or]

private theorem pass9264 : (mixedCheck b9264 || distinguishes numericPairs b9264 || distinguishes (singletonReturnSignature [32]) b9264) = true := by
  rw [baseline9264, Bool.true_or]

def b9265 : Bucket := ([5941, 395, 1575], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9265 : b9265.2.all (fun w => decide (numericShortKey w = b9265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9265 : (mixedCheck b9265 || distinguishes numericPairs b9265) = true := by
  rw [show mixedCheck b9265 = true from (numericMixedCheck_eq b9265).symm.trans (by decide +kernel : numericMixedCheck b9265 = true), Bool.true_or]

private theorem pass9265 : (mixedCheck b9265 || distinguishes numericPairs b9265 || distinguishes (singletonReturnSignature [32]) b9265) = true := by
  rw [baseline9265, Bool.true_or]

def b9266 : Bucket := ([5942, 400, 1628], [[11, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9266 : b9266.2.all (fun w => decide (numericShortKey w = b9266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9266 : (mixedCheck b9266 || distinguishes numericPairs b9266) = true := by
  rw [show mixedCheck b9266 = true from (numericMixedCheck_eq b9266).symm.trans (by decide +kernel : numericMixedCheck b9266 = true), Bool.true_or]

private theorem pass9266 : (mixedCheck b9266 || distinguishes numericPairs b9266 || distinguishes (singletonReturnSignature [32]) b9266) = true := by
  rw [baseline9266, Bool.true_or]

def b9267 : Bucket := ([5942, 406, 1637], [[11, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9267 : b9267.2.all (fun w => decide (numericShortKey w = b9267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9267 : (mixedCheck b9267 || distinguishes numericPairs b9267) = true := by
  rw [show mixedCheck b9267 = true from (numericMixedCheck_eq b9267).symm.trans (by decide +kernel : numericMixedCheck b9267 = true), Bool.true_or]

private theorem pass9267 : (mixedCheck b9267 || distinguishes numericPairs b9267 || distinguishes (singletonReturnSignature [32]) b9267) = true := by
  rw [baseline9267, Bool.true_or]

def b9268 : Bucket := ([5943, 362, 1364], [[9, 6, 5, 5, 5, 3, 2, 1, 1], [9, 7, 6, 5, 5, 2, 1, 1, 1]])

private theorem hs9268 : b9268.2.all (fun w => decide (numericShortKey w = b9268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9268 : (mixedCheck b9268 || distinguishes numericPairs b9268) = true := by
  rw [show mixedCheck b9268 = true from (numericMixedCheck_eq b9268).symm.trans (by decide +kernel : numericMixedCheck b9268 = true), Bool.true_or]

private theorem pass9268 : (mixedCheck b9268 || distinguishes numericPairs b9268 || distinguishes (singletonReturnSignature [32]) b9268) = true := by
  rw [baseline9268, Bool.true_or]

def b9269 : Bucket := ([5943, 391, 1535], [[8, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9269 : b9269.2.all (fun w => decide (numericShortKey w = b9269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9269 : (mixedCheck b9269 || distinguishes numericPairs b9269) = true := by
  rw [show mixedCheck b9269 = true from (numericMixedCheck_eq b9269).symm.trans (by decide +kernel : numericMixedCheck b9269 = true), Bool.true_or]

private theorem pass9269 : (mixedCheck b9269 || distinguishes numericPairs b9269 || distinguishes (singletonReturnSignature [32]) b9269) = true := by
  rw [baseline9269, Bool.true_or]

def b9270 : Bucket := ([5945, 382, 1484], [[9, 9, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs9270 : b9270.2.all (fun w => decide (numericShortKey w = b9270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9270 : (mixedCheck b9270 || distinguishes numericPairs b9270) = true := by
  rw [show mixedCheck b9270 = true from (numericMixedCheck_eq b9270).symm.trans (by decide +kernel : numericMixedCheck b9270 = true), Bool.true_or]

private theorem pass9270 : (mixedCheck b9270 || distinguishes numericPairs b9270 || distinguishes (singletonReturnSignature [32]) b9270) = true := by
  rw [baseline9270, Bool.true_or]

def b9271 : Bucket := ([5945, 398, 1613], [[10, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9271 : b9271.2.all (fun w => decide (numericShortKey w = b9271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9271 : (mixedCheck b9271 || distinguishes numericPairs b9271) = true := by
  rw [show mixedCheck b9271 = true from (numericMixedCheck_eq b9271).symm.trans (by decide +kernel : numericMixedCheck b9271 = true), Bool.true_or]

private theorem pass9271 : (mixedCheck b9271 || distinguishes numericPairs b9271 || distinguishes (singletonReturnSignature [32]) b9271) = true := by
  rw [baseline9271, Bool.true_or]

def b9272 : Bucket := ([5945, 402, 1630], [[10, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9272 : b9272.2.all (fun w => decide (numericShortKey w = b9272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9272 : (mixedCheck b9272 || distinguishes numericPairs b9272) = true := by
  rw [show mixedCheck b9272 = true from (numericMixedCheck_eq b9272).symm.trans (by decide +kernel : numericMixedCheck b9272 = true), Bool.true_or]

private theorem pass9272 : (mixedCheck b9272 || distinguishes numericPairs b9272 || distinguishes (singletonReturnSignature [32]) b9272) = true := by
  rw [baseline9272, Bool.true_or]

def b9273 : Bucket := ([5945, 402, 1633], [[10, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9273 : b9273.2.all (fun w => decide (numericShortKey w = b9273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9273 : (mixedCheck b9273 || distinguishes numericPairs b9273) = true := by
  rw [show mixedCheck b9273 = true from (numericMixedCheck_eq b9273).symm.trans (by decide +kernel : numericMixedCheck b9273 = true), Bool.true_or]

private theorem pass9273 : (mixedCheck b9273 || distinguishes numericPairs b9273 || distinguishes (singletonReturnSignature [32]) b9273) = true := by
  rw [baseline9273, Bool.true_or]

def b9274 : Bucket := ([5945, 411, 1700], [[13, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9274 : b9274.2.all (fun w => decide (numericShortKey w = b9274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9274 : (mixedCheck b9274 || distinguishes numericPairs b9274) = true := by
  rw [show mixedCheck b9274 = true from (numericMixedCheck_eq b9274).symm.trans (by decide +kernel : numericMixedCheck b9274 = true), Bool.true_or]

private theorem pass9274 : (mixedCheck b9274 || distinguishes numericPairs b9274 || distinguishes (singletonReturnSignature [32]) b9274) = true := by
  rw [baseline9274, Bool.true_or]

def b9275 : Bucket := ([5948, 377, 1451], [[7, 7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9275 : b9275.2.all (fun w => decide (numericShortKey w = b9275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9275 : (mixedCheck b9275 || distinguishes numericPairs b9275) = true := by
  rw [show mixedCheck b9275 = true from (numericMixedCheck_eq b9275).symm.trans (by decide +kernel : numericMixedCheck b9275 = true), Bool.true_or]

private theorem pass9275 : (mixedCheck b9275 || distinguishes numericPairs b9275 || distinguishes (singletonReturnSignature [32]) b9275) = true := by
  rw [baseline9275, Bool.true_or]

def b9276 : Bucket := ([5948, 382, 1481], [[8, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9276 : b9276.2.all (fun w => decide (numericShortKey w = b9276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9276 : (mixedCheck b9276 || distinguishes numericPairs b9276) = true := by
  rw [show mixedCheck b9276 = true from (numericMixedCheck_eq b9276).symm.trans (by decide +kernel : numericMixedCheck b9276 = true), Bool.true_or]

private theorem pass9276 : (mixedCheck b9276 || distinguishes numericPairs b9276 || distinguishes (singletonReturnSignature [32]) b9276) = true := by
  rw [baseline9276, Bool.true_or]

def b9277 : Bucket := ([5948, 404, 1650], [[10, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9277 : b9277.2.all (fun w => decide (numericShortKey w = b9277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9277 : (mixedCheck b9277 || distinguishes numericPairs b9277) = true := by
  rw [show mixedCheck b9277 = true from (numericMixedCheck_eq b9277).symm.trans (by decide +kernel : numericMixedCheck b9277 = true), Bool.true_or]

private theorem pass9277 : (mixedCheck b9277 || distinguishes numericPairs b9277 || distinguishes (singletonReturnSignature [32]) b9277) = true := by
  rw [baseline9277, Bool.true_or]

def b9278 : Bucket := ([5948, 407, 1667], [[11, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9278 : b9278.2.all (fun w => decide (numericShortKey w = b9278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9278 : (mixedCheck b9278 || distinguishes numericPairs b9278) = true := by
  rw [show mixedCheck b9278 = true from (numericMixedCheck_eq b9278).symm.trans (by decide +kernel : numericMixedCheck b9278 = true), Bool.true_or]

private theorem pass9278 : (mixedCheck b9278 || distinguishes numericPairs b9278 || distinguishes (singletonReturnSignature [32]) b9278) = true := by
  rw [baseline9278, Bool.true_or]

def b9279 : Bucket := ([5949, 391, 1538], [[8, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9279 : b9279.2.all (fun w => decide (numericShortKey w = b9279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9279 : (mixedCheck b9279 || distinguishes numericPairs b9279) = true := by
  rw [show mixedCheck b9279 = true from (numericMixedCheck_eq b9279).symm.trans (by decide +kernel : numericMixedCheck b9279 = true), Bool.true_or]

private theorem pass9279 : (mixedCheck b9279 || distinguishes numericPairs b9279 || distinguishes (singletonReturnSignature [32]) b9279) = true := by
  rw [baseline9279, Bool.true_or]

def b9280 : Bucket := ([5949, 393, 1557], [[8, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9280 : b9280.2.all (fun w => decide (numericShortKey w = b9280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9280 : (mixedCheck b9280 || distinguishes numericPairs b9280) = true := by
  rw [show mixedCheck b9280 = true from (numericMixedCheck_eq b9280).symm.trans (by decide +kernel : numericMixedCheck b9280 = true), Bool.true_or]

private theorem pass9280 : (mixedCheck b9280 || distinguishes numericPairs b9280 || distinguishes (singletonReturnSignature [32]) b9280) = true := by
  rw [baseline9280, Bool.true_or]

def b9281 : Bucket := ([5949, 400, 1578], [[9, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9281 : b9281.2.all (fun w => decide (numericShortKey w = b9281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9281 : (mixedCheck b9281 || distinguishes numericPairs b9281) = true := by
  rw [show mixedCheck b9281 = true from (numericMixedCheck_eq b9281).symm.trans (by decide +kernel : numericMixedCheck b9281 = true), Bool.true_or]

private theorem pass9281 : (mixedCheck b9281 || distinguishes numericPairs b9281 || distinguishes (singletonReturnSignature [32]) b9281) = true := by
  rw [baseline9281, Bool.true_or]

def b9282 : Bucket := ([5950, 377, 1461], [[8, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9282 : b9282.2.all (fun w => decide (numericShortKey w = b9282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9282 : (mixedCheck b9282 || distinguishes numericPairs b9282) = true := by
  rw [show mixedCheck b9282 = true from (numericMixedCheck_eq b9282).symm.trans (by decide +kernel : numericMixedCheck b9282 = true), Bool.true_or]

private theorem pass9282 : (mixedCheck b9282 || distinguishes numericPairs b9282 || distinguishes (singletonReturnSignature [32]) b9282) = true := by
  rw [baseline9282, Bool.true_or]

def b9283 : Bucket := ([5950, 406, 1676], [[12, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9283 : b9283.2.all (fun w => decide (numericShortKey w = b9283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9283 : (mixedCheck b9283 || distinguishes numericPairs b9283) = true := by
  rw [show mixedCheck b9283 = true from (numericMixedCheck_eq b9283).symm.trans (by decide +kernel : numericMixedCheck b9283 = true), Bool.true_or]

private theorem pass9283 : (mixedCheck b9283 || distinguishes numericPairs b9283 || distinguishes (singletonReturnSignature [32]) b9283) = true := by
  rw [baseline9283, Bool.true_or]

def b9284 : Bucket := ([5950, 408, 1684], [[12, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9284 : b9284.2.all (fun w => decide (numericShortKey w = b9284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9284 : (mixedCheck b9284 || distinguishes numericPairs b9284) = true := by
  rw [show mixedCheck b9284 = true from (numericMixedCheck_eq b9284).symm.trans (by decide +kernel : numericMixedCheck b9284 = true), Bool.true_or]

private theorem pass9284 : (mixedCheck b9284 || distinguishes numericPairs b9284 || distinguishes (singletonReturnSignature [32]) b9284) = true := by
  rw [baseline9284, Bool.true_or]

def b9285 : Bucket := ([5951, 375, 1425], [[7, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9285 : b9285.2.all (fun w => decide (numericShortKey w = b9285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9285 : (mixedCheck b9285 || distinguishes numericPairs b9285) = true := by
  rw [show mixedCheck b9285 = true from (numericMixedCheck_eq b9285).symm.trans (by decide +kernel : numericMixedCheck b9285 = true), Bool.true_or]

private theorem pass9285 : (mixedCheck b9285 || distinguishes numericPairs b9285 || distinguishes (singletonReturnSignature [32]) b9285) = true := by
  rw [baseline9285, Bool.true_or]

def b9286 : Bucket := ([5951, 383, 1509], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9286 : b9286.2.all (fun w => decide (numericShortKey w = b9286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9286 : (mixedCheck b9286 || distinguishes numericPairs b9286) = true := by
  rw [show mixedCheck b9286 = true from (numericMixedCheck_eq b9286).symm.trans (by decide +kernel : numericMixedCheck b9286 = true), Bool.true_or]

private theorem pass9286 : (mixedCheck b9286 || distinguishes numericPairs b9286 || distinguishes (singletonReturnSignature [32]) b9286) = true := by
  rw [baseline9286, Bool.true_or]

def b9287 : Bucket := ([5951, 402, 1631], [[10, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9287 : b9287.2.all (fun w => decide (numericShortKey w = b9287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9287 : (mixedCheck b9287 || distinguishes numericPairs b9287) = true := by
  rw [show mixedCheck b9287 = true from (numericMixedCheck_eq b9287).symm.trans (by decide +kernel : numericMixedCheck b9287 = true), Bool.true_or]

private theorem pass9287 : (mixedCheck b9287 || distinguishes numericPairs b9287 || distinguishes (singletonReturnSignature [32]) b9287) = true := by
  rw [baseline9287, Bool.true_or]

def b9288 : Bucket := ([5951, 409, 1679], [[12, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9288 : b9288.2.all (fun w => decide (numericShortKey w = b9288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9288 : (mixedCheck b9288 || distinguishes numericPairs b9288) = true := by
  rw [show mixedCheck b9288 = true from (numericMixedCheck_eq b9288).symm.trans (by decide +kernel : numericMixedCheck b9288 = true), Bool.true_or]

private theorem pass9288 : (mixedCheck b9288 || distinguishes numericPairs b9288 || distinguishes (singletonReturnSignature [32]) b9288) = true := by
  rw [baseline9288, Bool.true_or]

def b9289 : Bucket := ([5952, 371, 1420], [[9, 6, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs9289 : b9289.2.all (fun w => decide (numericShortKey w = b9289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9289 : (mixedCheck b9289 || distinguishes numericPairs b9289) = true := by
  rw [show mixedCheck b9289 = true from (numericMixedCheck_eq b9289).symm.trans (by decide +kernel : numericMixedCheck b9289 = true), Bool.true_or]

private theorem pass9289 : (mixedCheck b9289 || distinguishes numericPairs b9289 || distinguishes (singletonReturnSignature [32]) b9289) = true := by
  rw [baseline9289, Bool.true_or]

def b9290 : Bucket := ([5953, 378, 1482], [[10, 5, 5, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs9290 : b9290.2.all (fun w => decide (numericShortKey w = b9290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9290 : (mixedCheck b9290 || distinguishes numericPairs b9290) = true := by
  rw [show mixedCheck b9290 = true from (numericMixedCheck_eq b9290).symm.trans (by decide +kernel : numericMixedCheck b9290 = true), Bool.true_or]

private theorem pass9290 : (mixedCheck b9290 || distinguishes numericPairs b9290 || distinguishes (singletonReturnSignature [32]) b9290) = true := by
  rw [baseline9290, Bool.true_or]

def b9291 : Bucket := ([5957, 368, 1382], [[8, 8, 6, 4, 4, 3, 2, 1, 1]])

private theorem hs9291 : b9291.2.all (fun w => decide (numericShortKey w = b9291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9291 : (mixedCheck b9291 || distinguishes numericPairs b9291) = true := by
  rw [show mixedCheck b9291 = true from (numericMixedCheck_eq b9291).symm.trans (by decide +kernel : numericMixedCheck b9291 = true), Bool.true_or]

private theorem pass9291 : (mixedCheck b9291 || distinguishes numericPairs b9291 || distinguishes (singletonReturnSignature [32]) b9291) = true := by
  rw [baseline9291, Bool.true_or]

def b9292 : Bucket := ([5957, 370, 1400], [[8, 6, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs9292 : b9292.2.all (fun w => decide (numericShortKey w = b9292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9292 : (mixedCheck b9292 || distinguishes numericPairs b9292) = true := by
  rw [show mixedCheck b9292 = true from (numericMixedCheck_eq b9292).symm.trans (by decide +kernel : numericMixedCheck b9292 = true), Bool.true_or]

private theorem pass9292 : (mixedCheck b9292 || distinguishes numericPairs b9292 || distinguishes (singletonReturnSignature [32]) b9292) = true := by
  rw [baseline9292, Bool.true_or]

def b9293 : Bucket := ([5957, 398, 1624], [[11, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9293 : b9293.2.all (fun w => decide (numericShortKey w = b9293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9293 : (mixedCheck b9293 || distinguishes numericPairs b9293) = true := by
  rw [show mixedCheck b9293 = true from (numericMixedCheck_eq b9293).symm.trans (by decide +kernel : numericMixedCheck b9293 = true), Bool.true_or]

private theorem pass9293 : (mixedCheck b9293 || distinguishes numericPairs b9293 || distinguishes (singletonReturnSignature [32]) b9293) = true := by
  rw [baseline9293, Bool.true_or]

def b9294 : Bucket := ([5957, 399, 1618], [[11, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9294 : b9294.2.all (fun w => decide (numericShortKey w = b9294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9294 : (mixedCheck b9294 || distinguishes numericPairs b9294) = true := by
  rw [show mixedCheck b9294 = true from (numericMixedCheck_eq b9294).symm.trans (by decide +kernel : numericMixedCheck b9294 = true), Bool.true_or]

private theorem pass9294 : (mixedCheck b9294 || distinguishes numericPairs b9294 || distinguishes (singletonReturnSignature [32]) b9294) = true := by
  rw [baseline9294, Bool.true_or]

def b9295 : Bucket := ([5959, 400, 1618], [[10, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9295 : b9295.2.all (fun w => decide (numericShortKey w = b9295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9295 : (mixedCheck b9295 || distinguishes numericPairs b9295) = true := by
  rw [show mixedCheck b9295 = true from (numericMixedCheck_eq b9295).symm.trans (by decide +kernel : numericMixedCheck b9295 = true), Bool.true_or]

private theorem pass9295 : (mixedCheck b9295 || distinguishes numericPairs b9295 || distinguishes (singletonReturnSignature [32]) b9295) = true := by
  rw [baseline9295, Bool.true_or]

def b9296 : Bucket := ([5960, 368, 1383], [[8, 8, 6, 5, 3, 3, 2, 1, 1]])

private theorem hs9296 : b9296.2.all (fun w => decide (numericShortKey w = b9296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9296 : (mixedCheck b9296 || distinguishes numericPairs b9296) = true := by
  rw [show mixedCheck b9296 = true from (numericMixedCheck_eq b9296).symm.trans (by decide +kernel : numericMixedCheck b9296 = true), Bool.true_or]

private theorem pass9296 : (mixedCheck b9296 || distinguishes numericPairs b9296 || distinguishes (singletonReturnSignature [32]) b9296) = true := by
  rw [baseline9296, Bool.true_or]

def b9297 : Bucket := ([5960, 373, 1445], [[9, 5, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs9297 : b9297.2.all (fun w => decide (numericShortKey w = b9297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9297 : (mixedCheck b9297 || distinguishes numericPairs b9297) = true := by
  rw [show mixedCheck b9297 = true from (numericMixedCheck_eq b9297).symm.trans (by decide +kernel : numericMixedCheck b9297 = true), Bool.true_or]

private theorem pass9297 : (mixedCheck b9297 || distinguishes numericPairs b9297 || distinguishes (singletonReturnSignature [32]) b9297) = true := by
  rw [baseline9297, Bool.true_or]

def b9298 : Bucket := ([5960, 396, 1581], [[9, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9298 : b9298.2.all (fun w => decide (numericShortKey w = b9298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9298 : (mixedCheck b9298 || distinguishes numericPairs b9298) = true := by
  rw [show mixedCheck b9298 = true from (numericMixedCheck_eq b9298).symm.trans (by decide +kernel : numericMixedCheck b9298 = true), Bool.true_or]

private theorem pass9298 : (mixedCheck b9298 || distinguishes numericPairs b9298 || distinguishes (singletonReturnSignature [32]) b9298) = true := by
  rw [baseline9298, Bool.true_or]

def b9299 : Bucket := ([5961, 379, 1484], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9299 : b9299.2.all (fun w => decide (numericShortKey w = b9299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9299 : (mixedCheck b9299 || distinguishes numericPairs b9299) = true := by
  rw [show mixedCheck b9299 = true from (numericMixedCheck_eq b9299).symm.trans (by decide +kernel : numericMixedCheck b9299 = true), Bool.true_or]

private theorem pass9299 : (mixedCheck b9299 || distinguishes numericPairs b9299 || distinguishes (singletonReturnSignature [32]) b9299) = true := by
  rw [baseline9299, Bool.true_or]

def b9300 : Bucket := ([5961, 390, 1546], [[8, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9300 : b9300.2.all (fun w => decide (numericShortKey w = b9300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9300 : (mixedCheck b9300 || distinguishes numericPairs b9300) = true := by
  rw [show mixedCheck b9300 = true from (numericMixedCheck_eq b9300).symm.trans (by decide +kernel : numericMixedCheck b9300 = true), Bool.true_or]

private theorem pass9300 : (mixedCheck b9300 || distinguishes numericPairs b9300 || distinguishes (singletonReturnSignature [32]) b9300) = true := by
  rw [baseline9300, Bool.true_or]

def b9301 : Bucket := ([5962, 366, 1370], [[8, 7, 6, 5, 4, 2, 2, 2, 1]])

private theorem hs9301 : b9301.2.all (fun w => decide (numericShortKey w = b9301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9301 : (mixedCheck b9301 || distinguishes numericPairs b9301) = true := by
  rw [show mixedCheck b9301 = true from (numericMixedCheck_eq b9301).symm.trans (by decide +kernel : numericMixedCheck b9301 = true), Bool.true_or]

private theorem pass9301 : (mixedCheck b9301 || distinguishes numericPairs b9301 || distinguishes (singletonReturnSignature [32]) b9301) = true := by
  rw [baseline9301, Bool.true_or]

def b9302 : Bucket := ([5962, 367, 1367], [[8, 7, 6, 4, 3, 3, 3, 2, 1]])

private theorem hs9302 : b9302.2.all (fun w => decide (numericShortKey w = b9302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9302 : (mixedCheck b9302 || distinguishes numericPairs b9302) = true := by
  rw [show mixedCheck b9302 = true from (numericMixedCheck_eq b9302).symm.trans (by decide +kernel : numericMixedCheck b9302 = true), Bool.true_or]

private theorem pass9302 : (mixedCheck b9302 || distinguishes numericPairs b9302 || distinguishes (singletonReturnSignature [32]) b9302) = true := by
  rw [baseline9302, Bool.true_or]

def b9303 : Bucket := ([5962, 368, 1395], [[9, 6, 6, 5, 3, 3, 3, 1, 1], [9, 7, 7, 4, 4, 3, 1, 1, 1]])

private theorem hs9303 : b9303.2.all (fun w => decide (numericShortKey w = b9303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9303 : (mixedCheck b9303 || distinguishes numericPairs b9303) = true := by
  rw [show mixedCheck b9303 = true from (numericMixedCheck_eq b9303).symm.trans (by decide +kernel : numericMixedCheck b9303 = true), Bool.true_or]

private theorem pass9303 : (mixedCheck b9303 || distinguishes numericPairs b9303 || distinguishes (singletonReturnSignature [32]) b9303) = true := by
  rw [baseline9303, Bool.true_or]

def b9304 : Bucket := ([5962, 380, 1454], [[8, 7, 7, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9304 : b9304.2.all (fun w => decide (numericShortKey w = b9304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9304 : (mixedCheck b9304 || distinguishes numericPairs b9304) = true := by
  rw [show mixedCheck b9304 = true from (numericMixedCheck_eq b9304).symm.trans (by decide +kernel : numericMixedCheck b9304 = true), Bool.true_or]

private theorem pass9304 : (mixedCheck b9304 || distinguishes numericPairs b9304 || distinguishes (singletonReturnSignature [32]) b9304) = true := by
  rw [baseline9304, Bool.true_or]

def b9305 : Bucket := ([5962, 382, 1496], [[9, 8, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9305 : b9305.2.all (fun w => decide (numericShortKey w = b9305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9305 : (mixedCheck b9305 || distinguishes numericPairs b9305) = true := by
  rw [show mixedCheck b9305 = true from (numericMixedCheck_eq b9305).symm.trans (by decide +kernel : numericMixedCheck b9305 = true), Bool.true_or]

private theorem pass9305 : (mixedCheck b9305 || distinguishes numericPairs b9305 || distinguishes (singletonReturnSignature [32]) b9305) = true := by
  rw [baseline9305, Bool.true_or]

def b9306 : Bucket := ([5962, 388, 1530], [[8, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9306 : b9306.2.all (fun w => decide (numericShortKey w = b9306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9306 : (mixedCheck b9306 || distinguishes numericPairs b9306) = true := by
  rw [show mixedCheck b9306 = true from (numericMixedCheck_eq b9306).symm.trans (by decide +kernel : numericMixedCheck b9306 = true), Bool.true_or]

private theorem pass9306 : (mixedCheck b9306 || distinguishes numericPairs b9306 || distinguishes (singletonReturnSignature [32]) b9306) = true := by
  rw [baseline9306, Bool.true_or]

def b9307 : Bucket := ([5962, 398, 1610], [[11, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9307 : b9307.2.all (fun w => decide (numericShortKey w = b9307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9307 : (mixedCheck b9307 || distinguishes numericPairs b9307) = true := by
  rw [show mixedCheck b9307 = true from (numericMixedCheck_eq b9307).symm.trans (by decide +kernel : numericMixedCheck b9307 = true), Bool.true_or]

private theorem pass9307 : (mixedCheck b9307 || distinguishes numericPairs b9307 || distinguishes (singletonReturnSignature [32]) b9307) = true := by
  rw [baseline9307, Bool.true_or]

def b9308 : Bucket := ([5963, 390, 1572], [[10, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9308 : b9308.2.all (fun w => decide (numericShortKey w = b9308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9308 : (mixedCheck b9308 || distinguishes numericPairs b9308) = true := by
  rw [show mixedCheck b9308 = true from (numericMixedCheck_eq b9308).symm.trans (by decide +kernel : numericMixedCheck b9308 = true), Bool.true_or]

private theorem pass9308 : (mixedCheck b9308 || distinguishes numericPairs b9308 || distinguishes (singletonReturnSignature [32]) b9308) = true := by
  rw [baseline9308, Bool.true_or]

def b9309 : Bucket := ([5964, 403, 1661], [[11, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9309 : b9309.2.all (fun w => decide (numericShortKey w = b9309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9309 : (mixedCheck b9309 || distinguishes numericPairs b9309) = true := by
  rw [show mixedCheck b9309 = true from (numericMixedCheck_eq b9309).symm.trans (by decide +kernel : numericMixedCheck b9309 = true), Bool.true_or]

private theorem pass9309 : (mixedCheck b9309 || distinguishes numericPairs b9309 || distinguishes (singletonReturnSignature [32]) b9309) = true := by
  rw [baseline9309, Bool.true_or]

def b9310 : Bucket := ([5965, 372, 1404], [[8, 6, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs9310 : b9310.2.all (fun w => decide (numericShortKey w = b9310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9310 : (mixedCheck b9310 || distinguishes numericPairs b9310) = true := by
  rw [show mixedCheck b9310 = true from (numericMixedCheck_eq b9310).symm.trans (by decide +kernel : numericMixedCheck b9310 = true), Bool.true_or]

private theorem pass9310 : (mixedCheck b9310 || distinguishes numericPairs b9310 || distinguishes (singletonReturnSignature [32]) b9310) = true := by
  rw [baseline9310, Bool.true_or]

def b9311 : Bucket := ([5965, 396, 1599], [[9, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9311 : b9311.2.all (fun w => decide (numericShortKey w = b9311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9311 : (mixedCheck b9311 || distinguishes numericPairs b9311) = true := by
  rw [show mixedCheck b9311 = true from (numericMixedCheck_eq b9311).symm.trans (by decide +kernel : numericMixedCheck b9311 = true), Bool.true_or]

private theorem pass9311 : (mixedCheck b9311 || distinguishes numericPairs b9311 || distinguishes (singletonReturnSignature [32]) b9311) = true := by
  rw [baseline9311, Bool.true_or]

def b9312 : Bucket := ([5966, 392, 1533], [[8, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9312 : b9312.2.all (fun w => decide (numericShortKey w = b9312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9312 : (mixedCheck b9312 || distinguishes numericPairs b9312) = true := by
  rw [show mixedCheck b9312 = true from (numericMixedCheck_eq b9312).symm.trans (by decide +kernel : numericMixedCheck b9312 = true), Bool.true_or]

private theorem pass9312 : (mixedCheck b9312 || distinguishes numericPairs b9312 || distinguishes (singletonReturnSignature [32]) b9312) = true := by
  rw [baseline9312, Bool.true_or]

def b9313 : Bucket := ([5967, 405, 1651], [[12, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9313 : b9313.2.all (fun w => decide (numericShortKey w = b9313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9313 : (mixedCheck b9313 || distinguishes numericPairs b9313) = true := by
  rw [show mixedCheck b9313 = true from (numericMixedCheck_eq b9313).symm.trans (by decide +kernel : numericMixedCheck b9313 = true), Bool.true_or]

private theorem pass9313 : (mixedCheck b9313 || distinguishes numericPairs b9313 || distinguishes (singletonReturnSignature [32]) b9313) = true := by
  rw [baseline9313, Bool.true_or]

def b9314 : Bucket := ([5968, 409, 1679], [[13, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9314 : b9314.2.all (fun w => decide (numericShortKey w = b9314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9314 : (mixedCheck b9314 || distinguishes numericPairs b9314) = true := by
  rw [show mixedCheck b9314 = true from (numericMixedCheck_eq b9314).symm.trans (by decide +kernel : numericMixedCheck b9314 = true), Bool.true_or]

private theorem pass9314 : (mixedCheck b9314 || distinguishes numericPairs b9314 || distinguishes (singletonReturnSignature [32]) b9314) = true := by
  rw [baseline9314, Bool.true_or]

def b9315 : Bucket := ([5970, 383, 1497], [[9, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9315 : b9315.2.all (fun w => decide (numericShortKey w = b9315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9315 : (mixedCheck b9315 || distinguishes numericPairs b9315) = true := by
  rw [show mixedCheck b9315 = true from (numericMixedCheck_eq b9315).symm.trans (by decide +kernel : numericMixedCheck b9315 = true), Bool.true_or]

private theorem pass9315 : (mixedCheck b9315 || distinguishes numericPairs b9315 || distinguishes (singletonReturnSignature [32]) b9315) = true := by
  rw [baseline9315, Bool.true_or]

def b9316 : Bucket := ([5970, 385, 1519], [[9, 8, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9316 : b9316.2.all (fun w => decide (numericShortKey w = b9316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9316 : (mixedCheck b9316 || distinguishes numericPairs b9316) = true := by
  rw [show mixedCheck b9316 = true from (numericMixedCheck_eq b9316).symm.trans (by decide +kernel : numericMixedCheck b9316 = true), Bool.true_or]

private theorem pass9316 : (mixedCheck b9316 || distinguishes numericPairs b9316 || distinguishes (singletonReturnSignature [32]) b9316) = true := by
  rw [baseline9316, Bool.true_or]

def b9317 : Bucket := ([5970, 393, 1584], [[9, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9317 : b9317.2.all (fun w => decide (numericShortKey w = b9317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9317 : (mixedCheck b9317 || distinguishes numericPairs b9317) = true := by
  rw [show mixedCheck b9317 = true from (numericMixedCheck_eq b9317).symm.trans (by decide +kernel : numericMixedCheck b9317 = true), Bool.true_or]

private theorem pass9317 : (mixedCheck b9317 || distinguishes numericPairs b9317 || distinguishes (singletonReturnSignature [32]) b9317) = true := by
  rw [baseline9317, Bool.true_or]

def b9318 : Bucket := ([5970, 399, 1608], [[11, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9318 : b9318.2.all (fun w => decide (numericShortKey w = b9318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9318 : (mixedCheck b9318 || distinguishes numericPairs b9318) = true := by
  rw [show mixedCheck b9318 = true from (numericMixedCheck_eq b9318).symm.trans (by decide +kernel : numericMixedCheck b9318 = true), Bool.true_or]

private theorem pass9318 : (mixedCheck b9318 || distinguishes numericPairs b9318 || distinguishes (singletonReturnSignature [32]) b9318) = true := by
  rw [baseline9318, Bool.true_or]

def b9319 : Bucket := ([5971, 384, 1474], [[9, 8, 6, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9319 : b9319.2.all (fun w => decide (numericShortKey w = b9319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9319 : (mixedCheck b9319 || distinguishes numericPairs b9319) = true := by
  rw [show mixedCheck b9319 = true from (numericMixedCheck_eq b9319).symm.trans (by decide +kernel : numericMixedCheck b9319 = true), Bool.true_or]

private theorem pass9319 : (mixedCheck b9319 || distinguishes numericPairs b9319 || distinguishes (singletonReturnSignature [32]) b9319) = true := by
  rw [baseline9319, Bool.true_or]

def b9320 : Bucket := ([5971, 388, 1535], [[10, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9320 : b9320.2.all (fun w => decide (numericShortKey w = b9320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9320 : (mixedCheck b9320 || distinguishes numericPairs b9320) = true := by
  rw [show mixedCheck b9320 = true from (numericMixedCheck_eq b9320).symm.trans (by decide +kernel : numericMixedCheck b9320 = true), Bool.true_or]

private theorem pass9320 : (mixedCheck b9320 || distinguishes numericPairs b9320 || distinguishes (singletonReturnSignature [32]) b9320) = true := by
  rw [baseline9320, Bool.true_or]

def b9321 : Bucket := ([5971, 399, 1617], [[10, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9321 : b9321.2.all (fun w => decide (numericShortKey w = b9321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9321 : (mixedCheck b9321 || distinguishes numericPairs b9321) = true := by
  rw [show mixedCheck b9321 = true from (numericMixedCheck_eq b9321).symm.trans (by decide +kernel : numericMixedCheck b9321 = true), Bool.true_or]

private theorem pass9321 : (mixedCheck b9321 || distinguishes numericPairs b9321 || distinguishes (singletonReturnSignature [32]) b9321) = true := by
  rw [baseline9321, Bool.true_or]

def b9322 : Bucket := ([5972, 367, 1390], [[8, 6, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs9322 : b9322.2.all (fun w => decide (numericShortKey w = b9322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9322 : (mixedCheck b9322 || distinguishes numericPairs b9322) = true := by
  rw [show mixedCheck b9322 = true from (numericMixedCheck_eq b9322).symm.trans (by decide +kernel : numericMixedCheck b9322 = true), Bool.true_or]

private theorem pass9322 : (mixedCheck b9322 || distinguishes numericPairs b9322 || distinguishes (singletonReturnSignature [32]) b9322) = true := by
  rw [baseline9322, Bool.true_or]

def b9323 : Bucket := ([5973, 370, 1424], [[8, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9323 : b9323.2.all (fun w => decide (numericShortKey w = b9323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9323 : (mixedCheck b9323 || distinguishes numericPairs b9323) = true := by
  rw [show mixedCheck b9323 = true from (numericMixedCheck_eq b9323).symm.trans (by decide +kernel : numericMixedCheck b9323 = true), Bool.true_or]

private theorem pass9323 : (mixedCheck b9323 || distinguishes numericPairs b9323 || distinguishes (singletonReturnSignature [32]) b9323) = true := by
  rw [baseline9323, Bool.true_or]

def b9324 : Bucket := ([5973, 376, 1458], [[9, 6, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs9324 : b9324.2.all (fun w => decide (numericShortKey w = b9324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9324 : (mixedCheck b9324 || distinguishes numericPairs b9324) = true := by
  rw [show mixedCheck b9324 = true from (numericMixedCheck_eq b9324).symm.trans (by decide +kernel : numericMixedCheck b9324 = true), Bool.true_or]

private theorem pass9324 : (mixedCheck b9324 || distinguishes numericPairs b9324 || distinguishes (singletonReturnSignature [32]) b9324) = true := by
  rw [baseline9324, Bool.true_or]

def b9325 : Bucket := ([5973, 390, 1543], [[10, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9325 : b9325.2.all (fun w => decide (numericShortKey w = b9325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9325 : (mixedCheck b9325 || distinguishes numericPairs b9325) = true := by
  rw [show mixedCheck b9325 = true from (numericMixedCheck_eq b9325).symm.trans (by decide +kernel : numericMixedCheck b9325 = true), Bool.true_or]

private theorem pass9325 : (mixedCheck b9325 || distinguishes numericPairs b9325 || distinguishes (singletonReturnSignature [32]) b9325) = true := by
  rw [baseline9325, Bool.true_or]

def b9326 : Bucket := ([5974, 383, 1507], [[10, 5, 5, 4, 4, 2, 2, 2, 2, 1], [10, 9, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs9326 : b9326.2.all (fun w => decide (numericShortKey w = b9326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9326 : (mixedCheck b9326 || distinguishes numericPairs b9326) = true := by
  rw [show mixedCheck b9326 = true from (numericMixedCheck_eq b9326).symm.trans (by decide +kernel : numericMixedCheck b9326 = true), Bool.true_or]

private theorem pass9326 : (mixedCheck b9326 || distinguishes numericPairs b9326 || distinguishes (singletonReturnSignature [32]) b9326) = true := by
  rw [baseline9326, Bool.true_or]

def b9327 : Bucket := ([5975, 375, 1435], [[7, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9327 : b9327.2.all (fun w => decide (numericShortKey w = b9327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9327 : (mixedCheck b9327 || distinguishes numericPairs b9327) = true := by
  rw [show mixedCheck b9327 = true from (numericMixedCheck_eq b9327).symm.trans (by decide +kernel : numericMixedCheck b9327 = true), Bool.true_or]

private theorem pass9327 : (mixedCheck b9327 || distinguishes numericPairs b9327 || distinguishes (singletonReturnSignature [32]) b9327) = true := by
  rw [baseline9327, Bool.true_or]

def b9328 : Bucket := ([5975, 382, 1481], [[8, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9328 : b9328.2.all (fun w => decide (numericShortKey w = b9328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9328 : (mixedCheck b9328 || distinguishes numericPairs b9328) = true := by
  rw [show mixedCheck b9328 = true from (numericMixedCheck_eq b9328).symm.trans (by decide +kernel : numericMixedCheck b9328 = true), Bool.true_or]

private theorem pass9328 : (mixedCheck b9328 || distinguishes numericPairs b9328 || distinguishes (singletonReturnSignature [32]) b9328) = true := by
  rw [baseline9328, Bool.true_or]

def b9329 : Bucket := ([5975, 384, 1495], [[8, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9329 : b9329.2.all (fun w => decide (numericShortKey w = b9329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9329 : (mixedCheck b9329 || distinguishes numericPairs b9329) = true := by
  rw [show mixedCheck b9329 = true from (numericMixedCheck_eq b9329).symm.trans (by decide +kernel : numericMixedCheck b9329 = true), Bool.true_or]

private theorem pass9329 : (mixedCheck b9329 || distinguishes numericPairs b9329 || distinguishes (singletonReturnSignature [32]) b9329) = true := by
  rw [baseline9329, Bool.true_or]

def b9330 : Bucket := ([5975, 390, 1541], [[9, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9330 : b9330.2.all (fun w => decide (numericShortKey w = b9330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9330 : (mixedCheck b9330 || distinguishes numericPairs b9330) = true := by
  rw [show mixedCheck b9330 = true from (numericMixedCheck_eq b9330).symm.trans (by decide +kernel : numericMixedCheck b9330 = true), Bool.true_or]

private theorem pass9330 : (mixedCheck b9330 || distinguishes numericPairs b9330 || distinguishes (singletonReturnSignature [32]) b9330) = true := by
  rw [baseline9330, Bool.true_or]

def b9331 : Bucket := ([5976, 404, 1664], [[12, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9331 : b9331.2.all (fun w => decide (numericShortKey w = b9331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9331 : (mixedCheck b9331 || distinguishes numericPairs b9331) = true := by
  rw [show mixedCheck b9331 = true from (numericMixedCheck_eq b9331).symm.trans (by decide +kernel : numericMixedCheck b9331 = true), Bool.true_or]

private theorem pass9331 : (mixedCheck b9331 || distinguishes numericPairs b9331 || distinguishes (singletonReturnSignature [32]) b9331) = true := by
  rw [baseline9331, Bool.true_or]

def b9332 : Bucket := ([5977, 384, 1493], [[8, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9332 : b9332.2.all (fun w => decide (numericShortKey w = b9332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9332 : (mixedCheck b9332 || distinguishes numericPairs b9332) = true := by
  rw [show mixedCheck b9332 = true from (numericMixedCheck_eq b9332).symm.trans (by decide +kernel : numericMixedCheck b9332 = true), Bool.true_or]

private theorem pass9332 : (mixedCheck b9332 || distinguishes numericPairs b9332 || distinguishes (singletonReturnSignature [32]) b9332) = true := by
  rw [baseline9332, Bool.true_or]

def b9333 : Bucket := ([5979, 384, 1492], [[8, 8, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9333 : b9333.2.all (fun w => decide (numericShortKey w = b9333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9333 : (mixedCheck b9333 || distinguishes numericPairs b9333) = true := by
  rw [show mixedCheck b9333 = true from (numericMixedCheck_eq b9333).symm.trans (by decide +kernel : numericMixedCheck b9333 = true), Bool.true_or]

private theorem pass9333 : (mixedCheck b9333 || distinguishes numericPairs b9333 || distinguishes (singletonReturnSignature [32]) b9333) = true := by
  rw [baseline9333, Bool.true_or]

def b9334 : Bucket := ([5979, 384, 1499], [[7, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9334 : b9334.2.all (fun w => decide (numericShortKey w = b9334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9334 : (mixedCheck b9334 || distinguishes numericPairs b9334) = true := by
  rw [show mixedCheck b9334 = true from (numericMixedCheck_eq b9334).symm.trans (by decide +kernel : numericMixedCheck b9334 = true), Bool.true_or]

private theorem pass9334 : (mixedCheck b9334 || distinguishes numericPairs b9334 || distinguishes (singletonReturnSignature [32]) b9334) = true := by
  rw [baseline9334, Bool.true_or]

def b9335 : Bucket := ([5979, 394, 1587], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9335 : b9335.2.all (fun w => decide (numericShortKey w = b9335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9335 : (mixedCheck b9335 || distinguishes numericPairs b9335) = true := by
  rw [show mixedCheck b9335 = true from (numericMixedCheck_eq b9335).symm.trans (by decide +kernel : numericMixedCheck b9335 = true), Bool.true_or]

private theorem pass9335 : (mixedCheck b9335 || distinguishes numericPairs b9335 || distinguishes (singletonReturnSignature [32]) b9335) = true := by
  rw [baseline9335, Bool.true_or]

def b9336 : Bucket := ([5980, 383, 1495], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9336 : b9336.2.all (fun w => decide (numericShortKey w = b9336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9336 : (mixedCheck b9336 || distinguishes numericPairs b9336) = true := by
  rw [show mixedCheck b9336 = true from (numericMixedCheck_eq b9336).symm.trans (by decide +kernel : numericMixedCheck b9336 = true), Bool.true_or]

private theorem pass9336 : (mixedCheck b9336 || distinguishes numericPairs b9336 || distinguishes (singletonReturnSignature [32]) b9336) = true := by
  rw [baseline9336, Bool.true_or]

def b9337 : Bucket := ([5980, 397, 1603], [[9, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9337 : b9337.2.all (fun w => decide (numericShortKey w = b9337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9337 : (mixedCheck b9337 || distinguishes numericPairs b9337) = true := by
  rw [show mixedCheck b9337 = true from (numericMixedCheck_eq b9337).symm.trans (by decide +kernel : numericMixedCheck b9337 = true), Bool.true_or]

private theorem pass9337 : (mixedCheck b9337 || distinguishes numericPairs b9337 || distinguishes (singletonReturnSignature [32]) b9337) = true := by
  rw [baseline9337, Bool.true_or]

def b9338 : Bucket := ([5982, 403, 1642], [[11, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9338 : b9338.2.all (fun w => decide (numericShortKey w = b9338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9338 : (mixedCheck b9338 || distinguishes numericPairs b9338) = true := by
  rw [show mixedCheck b9338 = true from (numericMixedCheck_eq b9338).symm.trans (by decide +kernel : numericMixedCheck b9338 = true), Bool.true_or]

private theorem pass9338 : (mixedCheck b9338 || distinguishes numericPairs b9338 || distinguishes (singletonReturnSignature [32]) b9338) = true := by
  rw [baseline9338, Bool.true_or]

def b9339 : Bucket := ([5984, 375, 1430], [[7, 7, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9339 : b9339.2.all (fun w => decide (numericShortKey w = b9339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9339 : (mixedCheck b9339 || distinguishes numericPairs b9339) = true := by
  rw [show mixedCheck b9339 = true from (numericMixedCheck_eq b9339).symm.trans (by decide +kernel : numericMixedCheck b9339 = true), Bool.true_or]

private theorem pass9339 : (mixedCheck b9339 || distinguishes numericPairs b9339 || distinguishes (singletonReturnSignature [32]) b9339) = true := by
  rw [baseline9339, Bool.true_or]

def b9340 : Bucket := ([5984, 375, 1447], [[9, 8, 7, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs9340 : b9340.2.all (fun w => decide (numericShortKey w = b9340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9340 : (mixedCheck b9340 || distinguishes numericPairs b9340) = true := by
  rw [show mixedCheck b9340 = true from (numericMixedCheck_eq b9340).symm.trans (by decide +kernel : numericMixedCheck b9340 = true), Bool.true_or]

private theorem pass9340 : (mixedCheck b9340 || distinguishes numericPairs b9340 || distinguishes (singletonReturnSignature [32]) b9340) = true := by
  rw [baseline9340, Bool.true_or]

def b9341 : Bucket := ([5984, 380, 1470], [[8, 7, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9341 : b9341.2.all (fun w => decide (numericShortKey w = b9341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9341 : (mixedCheck b9341 || distinguishes numericPairs b9341) = true := by
  rw [show mixedCheck b9341 = true from (numericMixedCheck_eq b9341).symm.trans (by decide +kernel : numericMixedCheck b9341 = true), Bool.true_or]

private theorem pass9341 : (mixedCheck b9341 || distinguishes numericPairs b9341 || distinguishes (singletonReturnSignature [32]) b9341) = true := by
  rw [baseline9341, Bool.true_or]

def b9342 : Bucket := ([5984, 402, 1652], [[11, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9342 : b9342.2.all (fun w => decide (numericShortKey w = b9342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9342 : (mixedCheck b9342 || distinguishes numericPairs b9342) = true := by
  rw [show mixedCheck b9342 = true from (numericMixedCheck_eq b9342).symm.trans (by decide +kernel : numericMixedCheck b9342 = true), Bool.true_or]

private theorem pass9342 : (mixedCheck b9342 || distinguishes numericPairs b9342 || distinguishes (singletonReturnSignature [32]) b9342) = true := by
  rw [baseline9342, Bool.true_or]

def b9343 : Bucket := ([5985, 400, 1625], [[12, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9343 : b9343.2.all (fun w => decide (numericShortKey w = b9343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9343 : (mixedCheck b9343 || distinguishes numericPairs b9343) = true := by
  rw [show mixedCheck b9343 = true from (numericMixedCheck_eq b9343).symm.trans (by decide +kernel : numericMixedCheck b9343 = true), Bool.true_or]

private theorem pass9343 : (mixedCheck b9343 || distinguishes numericPairs b9343 || distinguishes (singletonReturnSignature [32]) b9343) = true := by
  rw [baseline9343, Bool.true_or]

def chunk72 : List Bucket := [b9216, b9217, b9218, b9219, b9220, b9221, b9222, b9223, b9224, b9225, b9226, b9227, b9228, b9229, b9230, b9231, b9232, b9233, b9234, b9235, b9236, b9237, b9238, b9239, b9240, b9241, b9242, b9243, b9244, b9245, b9246, b9247, b9248, b9249, b9250, b9251, b9252, b9253, b9254, b9255, b9256, b9257, b9258, b9259, b9260, b9261, b9262, b9263, b9264, b9265, b9266, b9267, b9268, b9269, b9270, b9271, b9272, b9273, b9274, b9275, b9276, b9277, b9278, b9279, b9280, b9281, b9282, b9283, b9284, b9285, b9286, b9287, b9288, b9289, b9290, b9291, b9292, b9293, b9294, b9295, b9296, b9297, b9298, b9299, b9300, b9301, b9302, b9303, b9304, b9305, b9306, b9307, b9308, b9309, b9310, b9311, b9312, b9313, b9314, b9315, b9316, b9317, b9318, b9319, b9320, b9321, b9322, b9323, b9324, b9325, b9326, b9327, b9328, b9329, b9330, b9331, b9332, b9333, b9334, b9335, b9336, b9337, b9338, b9339, b9340, b9341, b9342, b9343]

theorem chunk72_checks : chunk72.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk72, List.all_cons, List.all_nil, Bool.true_and, pass9216, pass9217, pass9218, pass9219, pass9220, pass9221, pass9222, pass9223, pass9224, pass9225, pass9226, pass9227, pass9228, pass9229, pass9230, pass9231, pass9232, pass9233, pass9234, pass9235, pass9236, pass9237, pass9238, pass9239, pass9240, pass9241, pass9242, pass9243, pass9244, pass9245, pass9246, pass9247, pass9248, pass9249, pass9250, pass9251, pass9252, pass9253, pass9254, pass9255, pass9256, pass9257, pass9258, pass9259, pass9260, pass9261, pass9262, pass9263, pass9264, pass9265, pass9266, pass9267, pass9268, pass9269, pass9270, pass9271, pass9272, pass9273, pass9274, pass9275, pass9276, pass9277, pass9278, pass9279, pass9280, pass9281, pass9282, pass9283, pass9284, pass9285, pass9286, pass9287, pass9288, pass9289, pass9290, pass9291, pass9292, pass9293, pass9294, pass9295, pass9296, pass9297, pass9298, pass9299, pass9300, pass9301, pass9302, pass9303, pass9304, pass9305, pass9306, pass9307, pass9308, pass9309, pass9310, pass9311, pass9312, pass9313, pass9314, pass9315, pass9316, pass9317, pass9318, pass9319, pass9320, pass9321, pass9322, pass9323, pass9324, pass9325, pass9326, pass9327, pass9328, pass9329, pass9330, pass9331, pass9332, pass9333, pass9334, pass9335, pass9336, pass9337, pass9338, pass9339, pass9340, pass9341, pass9342, pass9343]

theorem chunk72_keys : chunk72.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk72, List.all_cons, List.all_nil, Bool.true_and, hs9216, hs9217, hs9218, hs9219, hs9220, hs9221, hs9222, hs9223, hs9224, hs9225, hs9226, hs9227, hs9228, hs9229, hs9230, hs9231, hs9232, hs9233, hs9234, hs9235, hs9236, hs9237, hs9238, hs9239, hs9240, hs9241, hs9242, hs9243, hs9244, hs9245, hs9246, hs9247, hs9248, hs9249, hs9250, hs9251, hs9252, hs9253, hs9254, hs9255, hs9256, hs9257, hs9258, hs9259, hs9260, hs9261, hs9262, hs9263, hs9264, hs9265, hs9266, hs9267, hs9268, hs9269, hs9270, hs9271, hs9272, hs9273, hs9274, hs9275, hs9276, hs9277, hs9278, hs9279, hs9280, hs9281, hs9282, hs9283, hs9284, hs9285, hs9286, hs9287, hs9288, hs9289, hs9290, hs9291, hs9292, hs9293, hs9294, hs9295, hs9296, hs9297, hs9298, hs9299, hs9300, hs9301, hs9302, hs9303, hs9304, hs9305, hs9306, hs9307, hs9308, hs9309, hs9310, hs9311, hs9312, hs9313, hs9314, hs9315, hs9316, hs9317, hs9318, hs9319, hs9320, hs9321, hs9322, hs9323, hs9324, hs9325, hs9326, hs9327, hs9328, hs9329, hs9330, hs9331, hs9332, hs9333, hs9334, hs9335, hs9336, hs9337, hs9338, hs9339, hs9340, hs9341, hs9342, hs9343]

end AllDiagrams.NumericCompact37
