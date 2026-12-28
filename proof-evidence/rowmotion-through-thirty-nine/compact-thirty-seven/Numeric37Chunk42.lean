import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5376 : Bucket := ([4115, 351, 1207], [[6, 5, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5376 : b5376.2.all (fun w => decide (numericShortKey w = b5376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5376 : (mixedCheck b5376 || distinguishes numericPairs b5376) = true := by
  rw [show mixedCheck b5376 = true from (numericMixedCheck_eq b5376).symm.trans (by decide +kernel : numericMixedCheck b5376 = true), Bool.true_or]

private theorem pass5376 : (mixedCheck b5376 || distinguishes numericPairs b5376 || distinguishes (singletonReturnSignature [32]) b5376) = true := by
  rw [baseline5376, Bool.true_or]

def b5377 : Bucket := ([4116, 361, 1259], [[8, 8, 7, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5377 : b5377.2.all (fun w => decide (numericShortKey w = b5377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5377 : (mixedCheck b5377 || distinguishes numericPairs b5377) = true := by
  rw [show mixedCheck b5377 = true from (numericMixedCheck_eq b5377).symm.trans (by decide +kernel : numericMixedCheck b5377 = true), Bool.true_or]

private theorem pass5377 : (mixedCheck b5377 || distinguishes numericPairs b5377 || distinguishes (singletonReturnSignature [32]) b5377) = true := by
  rw [baseline5377, Bool.true_or]

def b5378 : Bucket := ([4116, 379, 1384], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5378 : b5378.2.all (fun w => decide (numericShortKey w = b5378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5378 : (mixedCheck b5378 || distinguishes numericPairs b5378) = true := by
  rw [show mixedCheck b5378 = true from (numericMixedCheck_eq b5378).symm.trans (by decide +kernel : numericMixedCheck b5378 = true), Bool.true_or]

private theorem pass5378 : (mixedCheck b5378 || distinguishes numericPairs b5378 || distinguishes (singletonReturnSignature [32]) b5378) = true := by
  rw [baseline5378, Bool.true_or]

def b5379 : Bucket := ([4117, 352, 1219], [[6, 6, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5379 : b5379.2.all (fun w => decide (numericShortKey w = b5379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5379 : (mixedCheck b5379 || distinguishes numericPairs b5379) = true := by
  rw [show mixedCheck b5379 = true from (numericMixedCheck_eq b5379).symm.trans (by decide +kernel : numericMixedCheck b5379 = true), Bool.true_or]

private theorem pass5379 : (mixedCheck b5379 || distinguishes numericPairs b5379 || distinguishes (singletonReturnSignature [32]) b5379) = true := by
  rw [baseline5379, Bool.true_or]

def b5380 : Bucket := ([4117, 358, 1241], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5380 : b5380.2.all (fun w => decide (numericShortKey w = b5380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5380 : (mixedCheck b5380 || distinguishes numericPairs b5380) = true := by
  rw [show mixedCheck b5380 = true from (numericMixedCheck_eq b5380).symm.trans (by decide +kernel : numericMixedCheck b5380 = true), Bool.true_or]

private theorem pass5380 : (mixedCheck b5380 || distinguishes numericPairs b5380 || distinguishes (singletonReturnSignature [32]) b5380) = true := by
  rw [baseline5380, Bool.true_or]

def b5381 : Bucket := ([4117, 384, 1415], [[9, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5381 : b5381.2.all (fun w => decide (numericShortKey w = b5381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5381 : (mixedCheck b5381 || distinguishes numericPairs b5381) = true := by
  rw [show mixedCheck b5381 = true from (numericMixedCheck_eq b5381).symm.trans (by decide +kernel : numericMixedCheck b5381 = true), Bool.true_or]

private theorem pass5381 : (mixedCheck b5381 || distinguishes numericPairs b5381 || distinguishes (singletonReturnSignature [32]) b5381) = true := by
  rw [baseline5381, Bool.true_or]

def b5382 : Bucket := ([4118, 373, 1307], [[6, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5382 : b5382.2.all (fun w => decide (numericShortKey w = b5382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5382 : (mixedCheck b5382 || distinguishes numericPairs b5382) = true := by
  rw [show mixedCheck b5382 = true from (numericMixedCheck_eq b5382).symm.trans (by decide +kernel : numericMixedCheck b5382 = true), Bool.true_or]

private theorem pass5382 : (mixedCheck b5382 || distinguishes numericPairs b5382 || distinguishes (singletonReturnSignature [32]) b5382) = true := by
  rw [baseline5382, Bool.true_or]

def b5383 : Bucket := ([4118, 392, 1432], [[9, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5383 : b5383.2.all (fun w => decide (numericShortKey w = b5383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5383 : (mixedCheck b5383 || distinguishes numericPairs b5383) = true := by
  rw [show mixedCheck b5383 = true from (numericMixedCheck_eq b5383).symm.trans (by decide +kernel : numericMixedCheck b5383 = true), Bool.true_or]

private theorem pass5383 : (mixedCheck b5383 || distinguishes numericPairs b5383 || distinguishes (singletonReturnSignature [32]) b5383) = true := by
  rw [baseline5383, Bool.true_or]

def b5384 : Bucket := ([4119, 364, 1299], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5384 : b5384.2.all (fun w => decide (numericShortKey w = b5384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5384 : (mixedCheck b5384 || distinguishes numericPairs b5384) = true := by
  rw [show mixedCheck b5384 = true from (numericMixedCheck_eq b5384).symm.trans (by decide +kernel : numericMixedCheck b5384 = true), Bool.true_or]

private theorem pass5384 : (mixedCheck b5384 || distinguishes numericPairs b5384 || distinguishes (singletonReturnSignature [32]) b5384) = true := by
  rw [baseline5384, Bool.true_or]

def b5385 : Bucket := ([4119, 367, 1278], [[6, 6, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5385 : b5385.2.all (fun w => decide (numericShortKey w = b5385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5385 : (mixedCheck b5385 || distinguishes numericPairs b5385) = true := by
  rw [show mixedCheck b5385 = true from (numericMixedCheck_eq b5385).symm.trans (by decide +kernel : numericMixedCheck b5385 = true), Bool.true_or]

private theorem pass5385 : (mixedCheck b5385 || distinguishes numericPairs b5385 || distinguishes (singletonReturnSignature [32]) b5385) = true := by
  rw [baseline5385, Bool.true_or]

def b5386 : Bucket := ([4119, 369, 1331], [[10, 4, 4, 4, 3, 3, 3, 2, 2, 2], [10, 10, 7, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs5386 : b5386.2.all (fun w => decide (numericShortKey w = b5386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5386 : (mixedCheck b5386 || distinguishes numericPairs b5386) = true := by
  rw [show mixedCheck b5386 = true from (numericMixedCheck_eq b5386).symm.trans (by decide +kernel : numericMixedCheck b5386 = true), Bool.true_or]

private theorem pass5386 : (mixedCheck b5386 || distinguishes numericPairs b5386 || distinguishes (singletonReturnSignature [32]) b5386) = true := by
  rw [baseline5386, Bool.true_or]

def b5387 : Bucket := ([4119, 383, 1411], [[9, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5387 : b5387.2.all (fun w => decide (numericShortKey w = b5387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5387 : (mixedCheck b5387 || distinguishes numericPairs b5387) = true := by
  rw [show mixedCheck b5387 = true from (numericMixedCheck_eq b5387).symm.trans (by decide +kernel : numericMixedCheck b5387 = true), Bool.true_or]

private theorem pass5387 : (mixedCheck b5387 || distinguishes numericPairs b5387 || distinguishes (singletonReturnSignature [32]) b5387) = true := by
  rw [baseline5387, Bool.true_or]

def b5388 : Bucket := ([4120, 359, 1289], [[8, 4, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5388 : b5388.2.all (fun w => decide (numericShortKey w = b5388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5388 : (mixedCheck b5388 || distinguishes numericPairs b5388) = true := by
  rw [show mixedCheck b5388 = true from (numericMixedCheck_eq b5388).symm.trans (by decide +kernel : numericMixedCheck b5388 = true), Bool.true_or]

private theorem pass5388 : (mixedCheck b5388 || distinguishes numericPairs b5388 || distinguishes (singletonReturnSignature [32]) b5388) = true := by
  rw [baseline5388, Bool.true_or]

def b5389 : Bucket := ([4121, 359, 1269], [[8, 6, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs5389 : b5389.2.all (fun w => decide (numericShortKey w = b5389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5389 : (mixedCheck b5389 || distinguishes numericPairs b5389) = true := by
  rw [show mixedCheck b5389 = true from (numericMixedCheck_eq b5389).symm.trans (by decide +kernel : numericMixedCheck b5389 = true), Bool.true_or]

private theorem pass5389 : (mixedCheck b5389 || distinguishes numericPairs b5389 || distinguishes (singletonReturnSignature [32]) b5389) = true := by
  rw [baseline5389, Bool.true_or]

def b5390 : Bucket := ([4121, 391, 1413], [[9, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5390 : b5390.2.all (fun w => decide (numericShortKey w = b5390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5390 : (mixedCheck b5390 || distinguishes numericPairs b5390) = true := by
  rw [show mixedCheck b5390 = true from (numericMixedCheck_eq b5390).symm.trans (by decide +kernel : numericMixedCheck b5390 = true), Bool.true_or]

private theorem pass5390 : (mixedCheck b5390 || distinguishes numericPairs b5390 || distinguishes (singletonReturnSignature [32]) b5390) = true := by
  rw [baseline5390, Bool.true_or]

def b5391 : Bucket := ([4122, 365, 1286], [[6, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5391 : b5391.2.all (fun w => decide (numericShortKey w = b5391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5391 : (mixedCheck b5391 || distinguishes numericPairs b5391) = true := by
  rw [show mixedCheck b5391 = true from (numericMixedCheck_eq b5391).symm.trans (by decide +kernel : numericMixedCheck b5391 = true), Bool.true_or]

private theorem pass5391 : (mixedCheck b5391 || distinguishes numericPairs b5391 || distinguishes (singletonReturnSignature [32]) b5391) = true := by
  rw [baseline5391, Bool.true_or]

def b5392 : Bucket := ([4123, 401, 1521], [[12, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5392 : b5392.2.all (fun w => decide (numericShortKey w = b5392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5392 : (mixedCheck b5392 || distinguishes numericPairs b5392) = true := by
  rw [show mixedCheck b5392 = true from (numericMixedCheck_eq b5392).symm.trans (by decide +kernel : numericMixedCheck b5392 = true), Bool.true_or]

private theorem pass5392 : (mixedCheck b5392 || distinguishes numericPairs b5392 || distinguishes (singletonReturnSignature [32]) b5392) = true := by
  rw [baseline5392, Bool.true_or]

def b5393 : Bucket := ([4124, 349, 1191], [[8, 5, 5, 5, 3, 3, 3, 3, 2]])

private theorem hs5393 : b5393.2.all (fun w => decide (numericShortKey w = b5393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5393 : (mixedCheck b5393 || distinguishes numericPairs b5393) = true := by
  rw [show mixedCheck b5393 = true from (numericMixedCheck_eq b5393).symm.trans (by decide +kernel : numericMixedCheck b5393 = true), Bool.true_or]

private theorem pass5393 : (mixedCheck b5393 || distinguishes numericPairs b5393 || distinguishes (singletonReturnSignature [32]) b5393) = true := by
  rw [baseline5393, Bool.true_or]

def b5394 : Bucket := ([4124, 366, 1286], [[6, 6, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5394 : b5394.2.all (fun w => decide (numericShortKey w = b5394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5394 : (mixedCheck b5394 || distinguishes numericPairs b5394) = true := by
  rw [show mixedCheck b5394 = true from (numericMixedCheck_eq b5394).symm.trans (by decide +kernel : numericMixedCheck b5394 = true), Bool.true_or]

private theorem pass5394 : (mixedCheck b5394 || distinguishes numericPairs b5394 || distinguishes (singletonReturnSignature [32]) b5394) = true := by
  rw [baseline5394, Bool.true_or]

def b5395 : Bucket := ([4124, 370, 1304], [[9, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5395 : b5395.2.all (fun w => decide (numericShortKey w = b5395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5395 : (mixedCheck b5395 || distinguishes numericPairs b5395) = true := by
  rw [show mixedCheck b5395 = true from (numericMixedCheck_eq b5395).symm.trans (by decide +kernel : numericMixedCheck b5395 = true), Bool.true_or]

private theorem pass5395 : (mixedCheck b5395 || distinguishes numericPairs b5395 || distinguishes (singletonReturnSignature [32]) b5395) = true := by
  rw [baseline5395, Bool.true_or]

def b5396 : Bucket := ([4124, 382, 1392], [[11, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5396 : b5396.2.all (fun w => decide (numericShortKey w = b5396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5396 : (mixedCheck b5396 || distinguishes numericPairs b5396) = true := by
  rw [show mixedCheck b5396 = true from (numericMixedCheck_eq b5396).symm.trans (by decide +kernel : numericMixedCheck b5396 = true), Bool.true_or]

private theorem pass5396 : (mixedCheck b5396 || distinguishes numericPairs b5396 || distinguishes (singletonReturnSignature [32]) b5396) = true := by
  rw [baseline5396, Bool.true_or]

def b5397 : Bucket := ([4125, 346, 1152], [[8, 6, 6, 5, 3, 3, 3, 3], [8, 8, 8, 4, 4, 3, 1, 1]])

private theorem hs5397 : b5397.2.all (fun w => decide (numericShortKey w = b5397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5397 : (mixedCheck b5397 || distinguishes numericPairs b5397) = true := by
  rw [show mixedCheck b5397 = true from (numericMixedCheck_eq b5397).symm.trans (by decide +kernel : numericMixedCheck b5397 = true), Bool.true_or]

private theorem pass5397 : (mixedCheck b5397 || distinguishes numericPairs b5397 || distinguishes (singletonReturnSignature [32]) b5397) = true := by
  rw [baseline5397, Bool.true_or]

def b5398 : Bucket := ([4125, 376, 1346], [[10, 8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5398 : b5398.2.all (fun w => decide (numericShortKey w = b5398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5398 : (mixedCheck b5398 || distinguishes numericPairs b5398) = true := by
  rw [show mixedCheck b5398 = true from (numericMixedCheck_eq b5398).symm.trans (by decide +kernel : numericMixedCheck b5398 = true), Bool.true_or]

private theorem pass5398 : (mixedCheck b5398 || distinguishes numericPairs b5398 || distinguishes (singletonReturnSignature [32]) b5398) = true := by
  rw [baseline5398, Bool.true_or]

def b5399 : Bucket := ([4126, 362, 1293], [[7, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5399 : b5399.2.all (fun w => decide (numericShortKey w = b5399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5399 : (mixedCheck b5399 || distinguishes numericPairs b5399) = true := by
  rw [show mixedCheck b5399 = true from (numericMixedCheck_eq b5399).symm.trans (by decide +kernel : numericMixedCheck b5399 = true), Bool.true_or]

private theorem pass5399 : (mixedCheck b5399 || distinguishes numericPairs b5399 || distinguishes (singletonReturnSignature [32]) b5399) = true := by
  rw [baseline5399, Bool.true_or]

def b5400 : Bucket := ([4126, 386, 1362], [[9, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5400 : b5400.2.all (fun w => decide (numericShortKey w = b5400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5400 : (mixedCheck b5400 || distinguishes numericPairs b5400) = true := by
  rw [show mixedCheck b5400 = true from (numericMixedCheck_eq b5400).symm.trans (by decide +kernel : numericMixedCheck b5400 = true), Bool.true_or]

private theorem pass5400 : (mixedCheck b5400 || distinguishes numericPairs b5400 || distinguishes (singletonReturnSignature [32]) b5400) = true := by
  rw [baseline5400, Bool.true_or]

def b5401 : Bucket := ([4127, 354, 1199], [[6, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5401 : b5401.2.all (fun w => decide (numericShortKey w = b5401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5401 : (mixedCheck b5401 || distinguishes numericPairs b5401) = true := by
  rw [show mixedCheck b5401 = true from (numericMixedCheck_eq b5401).symm.trans (by decide +kernel : numericMixedCheck b5401 = true), Bool.true_or]

private theorem pass5401 : (mixedCheck b5401 || distinguishes numericPairs b5401 || distinguishes (singletonReturnSignature [32]) b5401) = true := by
  rw [baseline5401, Bool.true_or]

def b5402 : Bucket := ([4128, 342, 1170], [[7, 5, 5, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs5402 : b5402.2.all (fun w => decide (numericShortKey w = b5402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5402 : (mixedCheck b5402 || distinguishes numericPairs b5402) = true := by
  rw [show mixedCheck b5402 = true from (numericMixedCheck_eq b5402).symm.trans (by decide +kernel : numericMixedCheck b5402 = true), Bool.true_or]

private theorem pass5402 : (mixedCheck b5402 || distinguishes numericPairs b5402 || distinguishes (singletonReturnSignature [32]) b5402) = true := by
  rw [baseline5402, Bool.true_or]

def b5403 : Bucket := ([4128, 391, 1396], [[10, 10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5403 : b5403.2.all (fun w => decide (numericShortKey w = b5403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5403 : (mixedCheck b5403 || distinguishes numericPairs b5403) = true := by
  rw [show mixedCheck b5403 = true from (numericMixedCheck_eq b5403).symm.trans (by decide +kernel : numericMixedCheck b5403 = true), Bool.true_or]

private theorem pass5403 : (mixedCheck b5403 || distinguishes numericPairs b5403 || distinguishes (singletonReturnSignature [32]) b5403) = true := by
  rw [baseline5403, Bool.true_or]

def b5404 : Bucket := ([4128, 397, 1477], [[11, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5404 : b5404.2.all (fun w => decide (numericShortKey w = b5404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5404 : (mixedCheck b5404 || distinguishes numericPairs b5404) = true := by
  rw [show mixedCheck b5404 = true from (numericMixedCheck_eq b5404).symm.trans (by decide +kernel : numericMixedCheck b5404 = true), Bool.true_or]

private theorem pass5404 : (mixedCheck b5404 || distinguishes numericPairs b5404 || distinguishes (singletonReturnSignature [32]) b5404) = true := by
  rw [baseline5404, Bool.true_or]

def b5405 : Bucket := ([4129, 335, 1113], [[8, 6, 5, 5, 5, 4, 3, 1], [8, 7, 7, 6, 5, 2, 1, 1]])

private theorem hs5405 : b5405.2.all (fun w => decide (numericShortKey w = b5405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5405 : (mixedCheck b5405 || distinguishes numericPairs b5405) = true := by
  rw [show mixedCheck b5405 = true from (numericMixedCheck_eq b5405).symm.trans (by decide +kernel : numericMixedCheck b5405 = true), Bool.true_or]

private theorem pass5405 : (mixedCheck b5405 || distinguishes numericPairs b5405 || distinguishes (singletonReturnSignature [32]) b5405) = true := by
  rw [baseline5405, Bool.true_or]

def b5406 : Bucket := ([4129, 377, 1377], [[8, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5406 : b5406.2.all (fun w => decide (numericShortKey w = b5406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5406 : (mixedCheck b5406 || distinguishes numericPairs b5406) = true := by
  rw [show mixedCheck b5406 = true from (numericMixedCheck_eq b5406).symm.trans (by decide +kernel : numericMixedCheck b5406 = true), Bool.true_or]

private theorem pass5406 : (mixedCheck b5406 || distinguishes numericPairs b5406 || distinguishes (singletonReturnSignature [32]) b5406) = true := by
  rw [baseline5406, Bool.true_or]

def b5407 : Bucket := ([4129, 389, 1437], [[10, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5407 : b5407.2.all (fun w => decide (numericShortKey w = b5407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5407 : (mixedCheck b5407 || distinguishes numericPairs b5407) = true := by
  rw [show mixedCheck b5407 = true from (numericMixedCheck_eq b5407).symm.trans (by decide +kernel : numericMixedCheck b5407 = true), Bool.true_or]

private theorem pass5407 : (mixedCheck b5407 || distinguishes numericPairs b5407 || distinguishes (singletonReturnSignature [32]) b5407) = true := by
  rw [baseline5407, Bool.true_or]

def b5408 : Bucket := ([4130, 360, 1219], [[7, 6, 5, 5, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5408 : b5408.2.all (fun w => decide (numericShortKey w = b5408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5408 : (mixedCheck b5408 || distinguishes numericPairs b5408) = true := by
  rw [show mixedCheck b5408 = true from (numericMixedCheck_eq b5408).symm.trans (by decide +kernel : numericMixedCheck b5408 = true), Bool.true_or]

private theorem pass5408 : (mixedCheck b5408 || distinguishes numericPairs b5408 || distinguishes (singletonReturnSignature [32]) b5408) = true := by
  rw [baseline5408, Bool.true_or]

def b5409 : Bucket := ([4130, 377, 1375], [[10, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5409 : b5409.2.all (fun w => decide (numericShortKey w = b5409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5409 : (mixedCheck b5409 || distinguishes numericPairs b5409) = true := by
  rw [show mixedCheck b5409 = true from (numericMixedCheck_eq b5409).symm.trans (by decide +kernel : numericMixedCheck b5409 = true), Bool.true_or]

private theorem pass5409 : (mixedCheck b5409 || distinguishes numericPairs b5409 || distinguishes (singletonReturnSignature [32]) b5409) = true := by
  rw [baseline5409, Bool.true_or]

def b5410 : Bucket := ([4130, 393, 1444], [[10, 9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5410 : b5410.2.all (fun w => decide (numericShortKey w = b5410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5410 : (mixedCheck b5410 || distinguishes numericPairs b5410) = true := by
  rw [show mixedCheck b5410 = true from (numericMixedCheck_eq b5410).symm.trans (by decide +kernel : numericMixedCheck b5410 = true), Bool.true_or]

private theorem pass5410 : (mixedCheck b5410 || distinguishes numericPairs b5410 || distinguishes (singletonReturnSignature [32]) b5410) = true := by
  rw [baseline5410, Bool.true_or]

def b5411 : Bucket := ([4131, 378, 1359], [[7, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5411 : b5411.2.all (fun w => decide (numericShortKey w = b5411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5411 : (mixedCheck b5411 || distinguishes numericPairs b5411) = true := by
  rw [show mixedCheck b5411 = true from (numericMixedCheck_eq b5411).symm.trans (by decide +kernel : numericMixedCheck b5411 = true), Bool.true_or]

private theorem pass5411 : (mixedCheck b5411 || distinguishes numericPairs b5411 || distinguishes (singletonReturnSignature [32]) b5411) = true := by
  rw [baseline5411, Bool.true_or]

def b5412 : Bucket := ([4131, 379, 1308], [[7, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5412 : b5412.2.all (fun w => decide (numericShortKey w = b5412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5412 : (mixedCheck b5412 || distinguishes numericPairs b5412) = true := by
  rw [show mixedCheck b5412 = true from (numericMixedCheck_eq b5412).symm.trans (by decide +kernel : numericMixedCheck b5412 = true), Bool.true_or]

private theorem pass5412 : (mixedCheck b5412 || distinguishes numericPairs b5412 || distinguishes (singletonReturnSignature [32]) b5412) = true := by
  rw [baseline5412, Bool.true_or]

def b5413 : Bucket := ([4132, 386, 1438], [[10, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5413 : b5413.2.all (fun w => decide (numericShortKey w = b5413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5413 : (mixedCheck b5413 || distinguishes numericPairs b5413) = true := by
  rw [show mixedCheck b5413 = true from (numericMixedCheck_eq b5413).symm.trans (by decide +kernel : numericMixedCheck b5413 = true), Bool.true_or]

private theorem pass5413 : (mixedCheck b5413 || distinguishes numericPairs b5413 || distinguishes (singletonReturnSignature [32]) b5413) = true := by
  rw [baseline5413, Bool.true_or]

def b5414 : Bucket := ([4133, 346, 1177], [[6, 5, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5414 : b5414.2.all (fun w => decide (numericShortKey w = b5414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5414 : (mixedCheck b5414 || distinguishes numericPairs b5414) = true := by
  rw [show mixedCheck b5414 = true from (numericMixedCheck_eq b5414).symm.trans (by decide +kernel : numericMixedCheck b5414 = true), Bool.true_or]

private theorem pass5414 : (mixedCheck b5414 || distinguishes numericPairs b5414 || distinguishes (singletonReturnSignature [32]) b5414) = true := by
  rw [baseline5414, Bool.true_or]

def b5415 : Bucket := ([4133, 348, 1183], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5415 : b5415.2.all (fun w => decide (numericShortKey w = b5415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5415 : (mixedCheck b5415 || distinguishes numericPairs b5415) = true := by
  rw [show mixedCheck b5415 = true from (numericMixedCheck_eq b5415).symm.trans (by decide +kernel : numericMixedCheck b5415 = true), Bool.true_or]

private theorem pass5415 : (mixedCheck b5415 || distinguishes numericPairs b5415 || distinguishes (singletonReturnSignature [32]) b5415) = true := by
  rw [baseline5415, Bool.true_or]

def b5416 : Bucket := ([4134, 352, 1235], [[8, 5, 5, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs5416 : b5416.2.all (fun w => decide (numericShortKey w = b5416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5416 : (mixedCheck b5416 || distinguishes numericPairs b5416) = true := by
  rw [show mixedCheck b5416 = true from (numericMixedCheck_eq b5416).symm.trans (by decide +kernel : numericMixedCheck b5416 = true), Bool.true_or]

private theorem pass5416 : (mixedCheck b5416 || distinguishes numericPairs b5416 || distinguishes (singletonReturnSignature [32]) b5416) = true := by
  rw [baseline5416, Bool.true_or]

def b5417 : Bucket := ([4134, 387, 1387], [[9, 9, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5417 : b5417.2.all (fun w => decide (numericShortKey w = b5417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5417 : (mixedCheck b5417 || distinguishes numericPairs b5417) = true := by
  rw [show mixedCheck b5417 = true from (numericMixedCheck_eq b5417).symm.trans (by decide +kernel : numericMixedCheck b5417 = true), Bool.true_or]

private theorem pass5417 : (mixedCheck b5417 || distinguishes numericPairs b5417 || distinguishes (singletonReturnSignature [32]) b5417) = true := by
  rw [baseline5417, Bool.true_or]

def b5418 : Bucket := ([4135, 356, 1263], [[7, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5418 : b5418.2.all (fun w => decide (numericShortKey w = b5418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5418 : (mixedCheck b5418 || distinguishes numericPairs b5418) = true := by
  rw [show mixedCheck b5418 = true from (numericMixedCheck_eq b5418).symm.trans (by decide +kernel : numericMixedCheck b5418 = true), Bool.true_or]

private theorem pass5418 : (mixedCheck b5418 || distinguishes numericPairs b5418 || distinguishes (singletonReturnSignature [32]) b5418) = true := by
  rw [baseline5418, Bool.true_or]

def b5419 : Bucket := ([4135, 359, 1288], [[8, 4, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5419 : b5419.2.all (fun w => decide (numericShortKey w = b5419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5419 : (mixedCheck b5419 || distinguishes numericPairs b5419) = true := by
  rw [show mixedCheck b5419 = true from (numericMixedCheck_eq b5419).symm.trans (by decide +kernel : numericMixedCheck b5419 = true), Bool.true_or]

private theorem pass5419 : (mixedCheck b5419 || distinguishes numericPairs b5419 || distinguishes (singletonReturnSignature [32]) b5419) = true := by
  rw [baseline5419, Bool.true_or]

def b5420 : Bucket := ([4136, 380, 1325], [[7, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5420 : b5420.2.all (fun w => decide (numericShortKey w = b5420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5420 : (mixedCheck b5420 || distinguishes numericPairs b5420) = true := by
  rw [show mixedCheck b5420 = true from (numericMixedCheck_eq b5420).symm.trans (by decide +kernel : numericMixedCheck b5420 = true), Bool.true_or]

private theorem pass5420 : (mixedCheck b5420 || distinguishes numericPairs b5420 || distinguishes (singletonReturnSignature [32]) b5420) = true := by
  rw [baseline5420, Bool.true_or]

def b5421 : Bucket := ([4137, 352, 1221], [[8, 7, 7, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs5421 : b5421.2.all (fun w => decide (numericShortKey w = b5421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5421 : (mixedCheck b5421 || distinguishes numericPairs b5421) = true := by
  rw [show mixedCheck b5421 = true from (numericMixedCheck_eq b5421).symm.trans (by decide +kernel : numericMixedCheck b5421 = true), Bool.true_or]

private theorem pass5421 : (mixedCheck b5421 || distinguishes numericPairs b5421 || distinguishes (singletonReturnSignature [32]) b5421) = true := by
  rw [baseline5421, Bool.true_or]

def b5422 : Bucket := ([4137, 375, 1315], [[7, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5422 : b5422.2.all (fun w => decide (numericShortKey w = b5422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5422 : (mixedCheck b5422 || distinguishes numericPairs b5422) = true := by
  rw [show mixedCheck b5422 = true from (numericMixedCheck_eq b5422).symm.trans (by decide +kernel : numericMixedCheck b5422 = true), Bool.true_or]

private theorem pass5422 : (mixedCheck b5422 || distinguishes numericPairs b5422 || distinguishes (singletonReturnSignature [32]) b5422) = true := by
  rw [baseline5422, Bool.true_or]

def b5423 : Bucket := ([4137, 375, 1335], [[6, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5423 : b5423.2.all (fun w => decide (numericShortKey w = b5423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5423 : (mixedCheck b5423 || distinguishes numericPairs b5423) = true := by
  rw [show mixedCheck b5423 = true from (numericMixedCheck_eq b5423).symm.trans (by decide +kernel : numericMixedCheck b5423 = true), Bool.true_or]

private theorem pass5423 : (mixedCheck b5423 || distinguishes numericPairs b5423 || distinguishes (singletonReturnSignature [32]) b5423) = true := by
  rw [baseline5423, Bool.true_or]

def b5424 : Bucket := ([4138, 359, 1250], [[6, 6, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5424 : b5424.2.all (fun w => decide (numericShortKey w = b5424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5424 : (mixedCheck b5424 || distinguishes numericPairs b5424) = true := by
  rw [show mixedCheck b5424 = true from (numericMixedCheck_eq b5424).symm.trans (by decide +kernel : numericMixedCheck b5424 = true), Bool.true_or]

private theorem pass5424 : (mixedCheck b5424 || distinguishes numericPairs b5424 || distinguishes (singletonReturnSignature [32]) b5424) = true := by
  rw [baseline5424, Bool.true_or]

def b5425 : Bucket := ([4138, 385, 1375], [[11, 11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5425 : b5425.2.all (fun w => decide (numericShortKey w = b5425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5425 : (mixedCheck b5425 || distinguishes numericPairs b5425) = true := by
  rw [show mixedCheck b5425 = true from (numericMixedCheck_eq b5425).symm.trans (by decide +kernel : numericMixedCheck b5425 = true), Bool.true_or]

private theorem pass5425 : (mixedCheck b5425 || distinguishes numericPairs b5425 || distinguishes (singletonReturnSignature [32]) b5425) = true := by
  rw [baseline5425, Bool.true_or]

def b5426 : Bucket := ([4139, 351, 1210], [[6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5426 : b5426.2.all (fun w => decide (numericShortKey w = b5426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5426 : (mixedCheck b5426 || distinguishes numericPairs b5426) = true := by
  rw [show mixedCheck b5426 = true from (numericMixedCheck_eq b5426).symm.trans (by decide +kernel : numericMixedCheck b5426 = true), Bool.true_or]

private theorem pass5426 : (mixedCheck b5426 || distinguishes numericPairs b5426 || distinguishes (singletonReturnSignature [32]) b5426) = true := by
  rw [baseline5426, Bool.true_or]

def b5427 : Bucket := ([4140, 355, 1191], [[7, 7, 7, 5, 3, 2, 2, 2, 2]])

private theorem hs5427 : b5427.2.all (fun w => decide (numericShortKey w = b5427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5427 : (mixedCheck b5427 || distinguishes numericPairs b5427) = true := by
  rw [show mixedCheck b5427 = true from (numericMixedCheck_eq b5427).symm.trans (by decide +kernel : numericMixedCheck b5427 = true), Bool.true_or]

private theorem pass5427 : (mixedCheck b5427 || distinguishes numericPairs b5427 || distinguishes (singletonReturnSignature [32]) b5427) = true := by
  rw [baseline5427, Bool.true_or]

def b5428 : Bucket := ([4140, 364, 1298], [[9, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs5428 : b5428.2.all (fun w => decide (numericShortKey w = b5428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5428 : (mixedCheck b5428 || distinguishes numericPairs b5428) = true := by
  rw [show mixedCheck b5428 = true from (numericMixedCheck_eq b5428).symm.trans (by decide +kernel : numericMixedCheck b5428 = true), Bool.true_or]

private theorem pass5428 : (mixedCheck b5428 || distinguishes numericPairs b5428 || distinguishes (singletonReturnSignature [32]) b5428) = true := by
  rw [baseline5428, Bool.true_or]

def b5429 : Bucket := ([4140, 376, 1310], [[9, 8, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5429 : b5429.2.all (fun w => decide (numericShortKey w = b5429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5429 : (mixedCheck b5429 || distinguishes numericPairs b5429) = true := by
  rw [show mixedCheck b5429 = true from (numericMixedCheck_eq b5429).symm.trans (by decide +kernel : numericMixedCheck b5429 = true), Bool.true_or]

private theorem pass5429 : (mixedCheck b5429 || distinguishes numericPairs b5429 || distinguishes (singletonReturnSignature [32]) b5429) = true := by
  rw [baseline5429, Bool.true_or]

def b5430 : Bucket := ([4140, 379, 1358], [[8, 8, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5430 : b5430.2.all (fun w => decide (numericShortKey w = b5430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5430 : (mixedCheck b5430 || distinguishes numericPairs b5430) = true := by
  rw [show mixedCheck b5430 = true from (numericMixedCheck_eq b5430).symm.trans (by decide +kernel : numericMixedCheck b5430 = true), Bool.true_or]

private theorem pass5430 : (mixedCheck b5430 || distinguishes numericPairs b5430 || distinguishes (singletonReturnSignature [32]) b5430) = true := by
  rw [baseline5430, Bool.true_or]

def b5431 : Bucket := ([4141, 351, 1204], [[6, 5, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5431 : b5431.2.all (fun w => decide (numericShortKey w = b5431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5431 : (mixedCheck b5431 || distinguishes numericPairs b5431) = true := by
  rw [show mixedCheck b5431 = true from (numericMixedCheck_eq b5431).symm.trans (by decide +kernel : numericMixedCheck b5431 = true), Bool.true_or]

private theorem pass5431 : (mixedCheck b5431 || distinguishes numericPairs b5431 || distinguishes (singletonReturnSignature [32]) b5431) = true := by
  rw [baseline5431, Bool.true_or]

def b5432 : Bucket := ([4141, 394, 1444], [[11, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5432 : b5432.2.all (fun w => decide (numericShortKey w = b5432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5432 : (mixedCheck b5432 || distinguishes numericPairs b5432) = true := by
  rw [show mixedCheck b5432 = true from (numericMixedCheck_eq b5432).symm.trans (by decide +kernel : numericMixedCheck b5432 = true), Bool.true_or]

private theorem pass5432 : (mixedCheck b5432 || distinguishes numericPairs b5432 || distinguishes (singletonReturnSignature [32]) b5432) = true := by
  rw [baseline5432, Bool.true_or]

def b5433 : Bucket := ([4142, 365, 1273], [[6, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5433 : b5433.2.all (fun w => decide (numericShortKey w = b5433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5433 : (mixedCheck b5433 || distinguishes numericPairs b5433) = true := by
  rw [show mixedCheck b5433 = true from (numericMixedCheck_eq b5433).symm.trans (by decide +kernel : numericMixedCheck b5433 = true), Bool.true_or]

private theorem pass5433 : (mixedCheck b5433 || distinguishes numericPairs b5433 || distinguishes (singletonReturnSignature [32]) b5433) = true := by
  rw [baseline5433, Bool.true_or]

def b5434 : Bucket := ([4142, 386, 1372], [[8, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5434 : b5434.2.all (fun w => decide (numericShortKey w = b5434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5434 : (mixedCheck b5434 || distinguishes numericPairs b5434) = true := by
  rw [show mixedCheck b5434 = true from (numericMixedCheck_eq b5434).symm.trans (by decide +kernel : numericMixedCheck b5434 = true), Bool.true_or]

private theorem pass5434 : (mixedCheck b5434 || distinguishes numericPairs b5434 || distinguishes (singletonReturnSignature [32]) b5434) = true := by
  rw [baseline5434, Bool.true_or]

def b5435 : Bucket := ([4143, 357, 1273], [[8, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5435 : b5435.2.all (fun w => decide (numericShortKey w = b5435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5435 : (mixedCheck b5435 || distinguishes numericPairs b5435) = true := by
  rw [show mixedCheck b5435 = true from (numericMixedCheck_eq b5435).symm.trans (by decide +kernel : numericMixedCheck b5435 = true), Bool.true_or]

private theorem pass5435 : (mixedCheck b5435 || distinguishes numericPairs b5435 || distinguishes (singletonReturnSignature [32]) b5435) = true := by
  rw [baseline5435, Bool.true_or]

def b5436 : Bucket := ([4144, 389, 1379], [[9, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5436 : b5436.2.all (fun w => decide (numericShortKey w = b5436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5436 : (mixedCheck b5436 || distinguishes numericPairs b5436) = true := by
  rw [show mixedCheck b5436 = true from (numericMixedCheck_eq b5436).symm.trans (by decide +kernel : numericMixedCheck b5436 = true), Bool.true_or]

private theorem pass5436 : (mixedCheck b5436 || distinguishes numericPairs b5436 || distinguishes (singletonReturnSignature [32]) b5436) = true := by
  rw [baseline5436, Bool.true_or]

def b5437 : Bucket := ([4144, 393, 1451], [[10, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5437 : b5437.2.all (fun w => decide (numericShortKey w = b5437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5437 : (mixedCheck b5437 || distinguishes numericPairs b5437) = true := by
  rw [show mixedCheck b5437 = true from (numericMixedCheck_eq b5437).symm.trans (by decide +kernel : numericMixedCheck b5437 = true), Bool.true_or]

private theorem pass5437 : (mixedCheck b5437 || distinguishes numericPairs b5437 || distinguishes (singletonReturnSignature [32]) b5437) = true := by
  rw [baseline5437, Bool.true_or]

def b5438 : Bucket := ([4145, 373, 1337], [[7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5438 : b5438.2.all (fun w => decide (numericShortKey w = b5438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5438 : (mixedCheck b5438 || distinguishes numericPairs b5438) = true := by
  rw [show mixedCheck b5438 = true from (numericMixedCheck_eq b5438).symm.trans (by decide +kernel : numericMixedCheck b5438 = true), Bool.true_or]

private theorem pass5438 : (mixedCheck b5438 || distinguishes numericPairs b5438 || distinguishes (singletonReturnSignature [32]) b5438) = true := by
  rw [baseline5438, Bool.true_or]

def b5439 : Bucket := ([4145, 378, 1386], [[10, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5439 : b5439.2.all (fun w => decide (numericShortKey w = b5439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5439 : (mixedCheck b5439 || distinguishes numericPairs b5439) = true := by
  rw [show mixedCheck b5439 = true from (numericMixedCheck_eq b5439).symm.trans (by decide +kernel : numericMixedCheck b5439 = true), Bool.true_or]

private theorem pass5439 : (mixedCheck b5439 || distinguishes numericPairs b5439 || distinguishes (singletonReturnSignature [32]) b5439) = true := by
  rw [baseline5439, Bool.true_or]

def b5440 : Bucket := ([4145, 381, 1382], [[7, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5440 : b5440.2.all (fun w => decide (numericShortKey w = b5440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5440 : (mixedCheck b5440 || distinguishes numericPairs b5440) = true := by
  rw [show mixedCheck b5440 = true from (numericMixedCheck_eq b5440).symm.trans (by decide +kernel : numericMixedCheck b5440 = true), Bool.true_or]

private theorem pass5440 : (mixedCheck b5440 || distinguishes numericPairs b5440 || distinguishes (singletonReturnSignature [32]) b5440) = true := by
  rw [baseline5440, Bool.true_or]

def b5441 : Bucket := ([4146, 354, 1222], [[6, 6, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5441 : b5441.2.all (fun w => decide (numericShortKey w = b5441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5441 : (mixedCheck b5441 || distinguishes numericPairs b5441) = true := by
  rw [show mixedCheck b5441 = true from (numericMixedCheck_eq b5441).symm.trans (by decide +kernel : numericMixedCheck b5441 = true), Bool.true_or]

private theorem pass5441 : (mixedCheck b5441 || distinguishes numericPairs b5441 || distinguishes (singletonReturnSignature [32]) b5441) = true := by
  rw [baseline5441, Bool.true_or]

def b5442 : Bucket := ([4147, 359, 1279], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5442 : b5442.2.all (fun w => decide (numericShortKey w = b5442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5442 : (mixedCheck b5442 || distinguishes numericPairs b5442) = true := by
  rw [show mixedCheck b5442 = true from (numericMixedCheck_eq b5442).symm.trans (by decide +kernel : numericMixedCheck b5442 = true), Bool.true_or]

private theorem pass5442 : (mixedCheck b5442 || distinguishes numericPairs b5442 || distinguishes (singletonReturnSignature [32]) b5442) = true := by
  rw [baseline5442, Bool.true_or]

def b5443 : Bucket := ([4147, 384, 1397], [[11, 10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5443 : b5443.2.all (fun w => decide (numericShortKey w = b5443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5443 : (mixedCheck b5443 || distinguishes numericPairs b5443) = true := by
  rw [show mixedCheck b5443 = true from (numericMixedCheck_eq b5443).symm.trans (by decide +kernel : numericMixedCheck b5443 = true), Bool.true_or]

private theorem pass5443 : (mixedCheck b5443 || distinguishes numericPairs b5443 || distinguishes (singletonReturnSignature [32]) b5443) = true := by
  rw [baseline5443, Bool.true_or]

def b5444 : Bucket := ([4149, 379, 1359], [[7, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5444 : b5444.2.all (fun w => decide (numericShortKey w = b5444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5444 : (mixedCheck b5444 || distinguishes numericPairs b5444) = true := by
  rw [show mixedCheck b5444 = true from (numericMixedCheck_eq b5444).symm.trans (by decide +kernel : numericMixedCheck b5444 = true), Bool.true_or]

private theorem pass5444 : (mixedCheck b5444 || distinguishes numericPairs b5444 || distinguishes (singletonReturnSignature [32]) b5444) = true := by
  rw [baseline5444, Bool.true_or]

def b5445 : Bucket := ([4149, 380, 1381], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5445 : b5445.2.all (fun w => decide (numericShortKey w = b5445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5445 : (mixedCheck b5445 || distinguishes numericPairs b5445) = true := by
  rw [show mixedCheck b5445 = true from (numericMixedCheck_eq b5445).symm.trans (by decide +kernel : numericMixedCheck b5445 = true), Bool.true_or]

private theorem pass5445 : (mixedCheck b5445 || distinguishes numericPairs b5445 || distinguishes (singletonReturnSignature [32]) b5445) = true := by
  rw [baseline5445, Bool.true_or]

def b5446 : Bucket := ([4149, 382, 1400], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5446 : b5446.2.all (fun w => decide (numericShortKey w = b5446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5446 : (mixedCheck b5446 || distinguishes numericPairs b5446) = true := by
  rw [show mixedCheck b5446 = true from (numericMixedCheck_eq b5446).symm.trans (by decide +kernel : numericMixedCheck b5446 = true), Bool.true_or]

private theorem pass5446 : (mixedCheck b5446 || distinguishes numericPairs b5446 || distinguishes (singletonReturnSignature [32]) b5446) = true := by
  rw [baseline5446, Bool.true_or]

def b5447 : Bucket := ([4150, 341, 1153], [[7, 5, 5, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs5447 : b5447.2.all (fun w => decide (numericShortKey w = b5447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5447 : (mixedCheck b5447 || distinguishes numericPairs b5447) = true := by
  rw [show mixedCheck b5447 = true from (numericMixedCheck_eq b5447).symm.trans (by decide +kernel : numericMixedCheck b5447 = true), Bool.true_or]

private theorem pass5447 : (mixedCheck b5447 || distinguishes numericPairs b5447 || distinguishes (singletonReturnSignature [32]) b5447) = true := by
  rw [baseline5447, Bool.true_or]

def b5448 : Bucket := ([4150, 392, 1450], [[12, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5448 : b5448.2.all (fun w => decide (numericShortKey w = b5448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5448 : (mixedCheck b5448 || distinguishes numericPairs b5448) = true := by
  rw [show mixedCheck b5448 = true from (numericMixedCheck_eq b5448).symm.trans (by decide +kernel : numericMixedCheck b5448 = true), Bool.true_or]

private theorem pass5448 : (mixedCheck b5448 || distinguishes numericPairs b5448 || distinguishes (singletonReturnSignature [32]) b5448) = true := by
  rw [baseline5448, Bool.true_or]

def b5449 : Bucket := ([4150, 399, 1507], [[13, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [13, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5449 : b5449.2.all (fun w => decide (numericShortKey w = b5449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5449 : (mixedCheck b5449 || distinguishes numericPairs b5449) = true := by
  rw [show mixedCheck b5449 = true from (numericMixedCheck_eq b5449).symm.trans (by decide +kernel : numericMixedCheck b5449 = true), Bool.true_or]

private theorem pass5449 : (mixedCheck b5449 || distinguishes numericPairs b5449 || distinguishes (singletonReturnSignature [32]) b5449) = true := by
  rw [baseline5449, Bool.true_or]

def b5450 : Bucket := ([4151, 386, 1414], [[9, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5450 : b5450.2.all (fun w => decide (numericShortKey w = b5450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5450 : (mixedCheck b5450 || distinguishes numericPairs b5450) = true := by
  rw [show mixedCheck b5450 = true from (numericMixedCheck_eq b5450).symm.trans (by decide +kernel : numericMixedCheck b5450 = true), Bool.true_or]

private theorem pass5450 : (mixedCheck b5450 || distinguishes numericPairs b5450 || distinguishes (singletonReturnSignature [32]) b5450) = true := by
  rw [baseline5450, Bool.true_or]

def b5451 : Bucket := ([4152, 389, 1410], [[11, 10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5451 : b5451.2.all (fun w => decide (numericShortKey w = b5451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5451 : (mixedCheck b5451 || distinguishes numericPairs b5451) = true := by
  rw [show mixedCheck b5451 = true from (numericMixedCheck_eq b5451).symm.trans (by decide +kernel : numericMixedCheck b5451 = true), Bool.true_or]

private theorem pass5451 : (mixedCheck b5451 || distinguishes numericPairs b5451 || distinguishes (singletonReturnSignature [32]) b5451) = true := by
  rw [baseline5451, Bool.true_or]

def b5452 : Bucket := ([4153, 345, 1152], [[7, 6, 5, 5, 3, 3, 3, 3, 2]])

private theorem hs5452 : b5452.2.all (fun w => decide (numericShortKey w = b5452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5452 : (mixedCheck b5452 || distinguishes numericPairs b5452) = true := by
  rw [show mixedCheck b5452 = true from (numericMixedCheck_eq b5452).symm.trans (by decide +kernel : numericMixedCheck b5452 = true), Bool.true_or]

private theorem pass5452 : (mixedCheck b5452 || distinguishes numericPairs b5452 || distinguishes (singletonReturnSignature [32]) b5452) = true := by
  rw [baseline5452, Bool.true_or]

def b5453 : Bucket := ([4153, 346, 1181], [[6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5453 : b5453.2.all (fun w => decide (numericShortKey w = b5453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5453 : (mixedCheck b5453 || distinguishes numericPairs b5453) = true := by
  rw [show mixedCheck b5453 = true from (numericMixedCheck_eq b5453).symm.trans (by decide +kernel : numericMixedCheck b5453 = true), Bool.true_or]

private theorem pass5453 : (mixedCheck b5453 || distinguishes numericPairs b5453 || distinguishes (singletonReturnSignature [32]) b5453) = true := by
  rw [baseline5453, Bool.true_or]

def b5454 : Bucket := ([4153, 385, 1407], [[8, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5454 : b5454.2.all (fun w => decide (numericShortKey w = b5454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5454 : (mixedCheck b5454 || distinguishes numericPairs b5454) = true := by
  rw [show mixedCheck b5454 = true from (numericMixedCheck_eq b5454).symm.trans (by decide +kernel : numericMixedCheck b5454 = true), Bool.true_or]

private theorem pass5454 : (mixedCheck b5454 || distinguishes numericPairs b5454 || distinguishes (singletonReturnSignature [32]) b5454) = true := by
  rw [baseline5454, Bool.true_or]

def b5455 : Bucket := ([4154, 347, 1156], [[7, 6, 6, 4, 3, 3, 3, 3, 2]])

private theorem hs5455 : b5455.2.all (fun w => decide (numericShortKey w = b5455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5455 : (mixedCheck b5455 || distinguishes numericPairs b5455) = true := by
  rw [show mixedCheck b5455 = true from (numericMixedCheck_eq b5455).symm.trans (by decide +kernel : numericMixedCheck b5455 = true), Bool.true_or]

private theorem pass5455 : (mixedCheck b5455 || distinguishes numericPairs b5455 || distinguishes (singletonReturnSignature [32]) b5455) = true := by
  rw [baseline5455, Bool.true_or]

def b5456 : Bucket := ([4154, 348, 1155], [[7, 6, 6, 6, 3, 3, 2, 2, 2]])

private theorem hs5456 : b5456.2.all (fun w => decide (numericShortKey w = b5456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5456 : (mixedCheck b5456 || distinguishes numericPairs b5456) = true := by
  rw [show mixedCheck b5456 = true from (numericMixedCheck_eq b5456).symm.trans (by decide +kernel : numericMixedCheck b5456 = true), Bool.true_or]

private theorem pass5456 : (mixedCheck b5456 || distinguishes numericPairs b5456 || distinguishes (singletonReturnSignature [32]) b5456) = true := by
  rw [baseline5456, Bool.true_or]

def b5457 : Bucket := ([4155, 337, 1119], [[7, 6, 6, 6, 5, 3, 2, 1, 1]])

private theorem hs5457 : b5457.2.all (fun w => decide (numericShortKey w = b5457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5457 : (mixedCheck b5457 || distinguishes numericPairs b5457) = true := by
  rw [show mixedCheck b5457 = true from (numericMixedCheck_eq b5457).symm.trans (by decide +kernel : numericMixedCheck b5457 = true), Bool.true_or]

private theorem pass5457 : (mixedCheck b5457 || distinguishes numericPairs b5457 || distinguishes (singletonReturnSignature [32]) b5457) = true := by
  rw [baseline5457, Bool.true_or]

def b5458 : Bucket := ([4155, 346, 1158], [[8, 6, 6, 6, 3, 3, 3, 2], [8, 8, 7, 4, 4, 4, 1, 1]])

private theorem hs5458 : b5458.2.all (fun w => decide (numericShortKey w = b5458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5458 : (mixedCheck b5458 || distinguishes numericPairs b5458) = true := by
  rw [show mixedCheck b5458 = true from (numericMixedCheck_eq b5458).symm.trans (by decide +kernel : numericMixedCheck b5458 = true), Bool.true_or]

private theorem pass5458 : (mixedCheck b5458 || distinguishes numericPairs b5458 || distinguishes (singletonReturnSignature [32]) b5458) = true := by
  rw [baseline5458, Bool.true_or]

def b5459 : Bucket := ([4155, 357, 1251], [[6, 6, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5459 : b5459.2.all (fun w => decide (numericShortKey w = b5459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5459 : (mixedCheck b5459 || distinguishes numericPairs b5459) = true := by
  rw [show mixedCheck b5459 = true from (numericMixedCheck_eq b5459).symm.trans (by decide +kernel : numericMixedCheck b5459 = true), Bool.true_or]

private theorem pass5459 : (mixedCheck b5459 || distinguishes numericPairs b5459 || distinguishes (singletonReturnSignature [32]) b5459) = true := by
  rw [baseline5459, Bool.true_or]

def b5460 : Bucket := ([4155, 370, 1279], [[6, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5460 : b5460.2.all (fun w => decide (numericShortKey w = b5460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5460 : (mixedCheck b5460 || distinguishes numericPairs b5460) = true := by
  rw [show mixedCheck b5460 = true from (numericMixedCheck_eq b5460).symm.trans (by decide +kernel : numericMixedCheck b5460 = true), Bool.true_or]

private theorem pass5460 : (mixedCheck b5460 || distinguishes numericPairs b5460 || distinguishes (singletonReturnSignature [32]) b5460) = true := by
  rw [baseline5460, Bool.true_or]

def b5461 : Bucket := ([4155, 373, 1360], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5461 : b5461.2.all (fun w => decide (numericShortKey w = b5461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5461 : (mixedCheck b5461 || distinguishes numericPairs b5461) = true := by
  rw [show mixedCheck b5461 = true from (numericMixedCheck_eq b5461).symm.trans (by decide +kernel : numericMixedCheck b5461 = true), Bool.true_or]

private theorem pass5461 : (mixedCheck b5461 || distinguishes numericPairs b5461 || distinguishes (singletonReturnSignature [32]) b5461) = true := by
  rw [baseline5461, Bool.true_or]

def b5462 : Bucket := ([4155, 391, 1402], [[10, 10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5462 : b5462.2.all (fun w => decide (numericShortKey w = b5462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5462 : (mixedCheck b5462 || distinguishes numericPairs b5462) = true := by
  rw [show mixedCheck b5462 = true from (numericMixedCheck_eq b5462).symm.trans (by decide +kernel : numericMixedCheck b5462 = true), Bool.true_or]

private theorem pass5462 : (mixedCheck b5462 || distinguishes numericPairs b5462 || distinguishes (singletonReturnSignature [32]) b5462) = true := by
  rw [baseline5462, Bool.true_or]

def b5463 : Bucket := ([4156, 404, 1498], [[14, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5463 : b5463.2.all (fun w => decide (numericShortKey w = b5463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5463 : (mixedCheck b5463 || distinguishes numericPairs b5463) = true := by
  rw [show mixedCheck b5463 = true from (numericMixedCheck_eq b5463).symm.trans (by decide +kernel : numericMixedCheck b5463 = true), Bool.true_or]

private theorem pass5463 : (mixedCheck b5463 || distinguishes numericPairs b5463 || distinguishes (singletonReturnSignature [32]) b5463) = true := by
  rw [baseline5463, Bool.true_or]

def b5464 : Bucket := ([4157, 367, 1268], [[6, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5464 : b5464.2.all (fun w => decide (numericShortKey w = b5464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5464 : (mixedCheck b5464 || distinguishes numericPairs b5464) = true := by
  rw [show mixedCheck b5464 = true from (numericMixedCheck_eq b5464).symm.trans (by decide +kernel : numericMixedCheck b5464 = true), Bool.true_or]

private theorem pass5464 : (mixedCheck b5464 || distinguishes numericPairs b5464 || distinguishes (singletonReturnSignature [32]) b5464) = true := by
  rw [baseline5464, Bool.true_or]

def b5465 : Bucket := ([4158, 373, 1292], [[8, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5465 : b5465.2.all (fun w => decide (numericShortKey w = b5465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5465 : (mixedCheck b5465 || distinguishes numericPairs b5465) = true := by
  rw [show mixedCheck b5465 = true from (numericMixedCheck_eq b5465).symm.trans (by decide +kernel : numericMixedCheck b5465 = true), Bool.true_or]

private theorem pass5465 : (mixedCheck b5465 || distinguishes numericPairs b5465 || distinguishes (singletonReturnSignature [32]) b5465) = true := by
  rw [baseline5465, Bool.true_or]

def b5466 : Bucket := ([4158, 374, 1301], [[7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5466 : b5466.2.all (fun w => decide (numericShortKey w = b5466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5466 : (mixedCheck b5466 || distinguishes numericPairs b5466) = true := by
  rw [show mixedCheck b5466 = true from (numericMixedCheck_eq b5466).symm.trans (by decide +kernel : numericMixedCheck b5466 = true), Bool.true_or]

private theorem pass5466 : (mixedCheck b5466 || distinguishes numericPairs b5466 || distinguishes (singletonReturnSignature [32]) b5466) = true := by
  rw [baseline5466, Bool.true_or]

def b5467 : Bucket := ([4158, 391, 1385], [[9, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5467 : b5467.2.all (fun w => decide (numericShortKey w = b5467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5467 : (mixedCheck b5467 || distinguishes numericPairs b5467) = true := by
  rw [show mixedCheck b5467 = true from (numericMixedCheck_eq b5467).symm.trans (by decide +kernel : numericMixedCheck b5467 = true), Bool.true_or]

private theorem pass5467 : (mixedCheck b5467 || distinguishes numericPairs b5467 || distinguishes (singletonReturnSignature [32]) b5467) = true := by
  rw [baseline5467, Bool.true_or]

def b5468 : Bucket := ([4159, 338, 1122], [[7, 6, 6, 6, 4, 4, 2, 1, 1]])

private theorem hs5468 : b5468.2.all (fun w => decide (numericShortKey w = b5468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5468 : (mixedCheck b5468 || distinguishes numericPairs b5468) = true := by
  rw [show mixedCheck b5468 = true from (numericMixedCheck_eq b5468).symm.trans (by decide +kernel : numericMixedCheck b5468 = true), Bool.true_or]

private theorem pass5468 : (mixedCheck b5468 || distinguishes numericPairs b5468 || distinguishes (singletonReturnSignature [32]) b5468) = true := by
  rw [baseline5468, Bool.true_or]

def b5469 : Bucket := ([4160, 370, 1313], [[6, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5469 : b5469.2.all (fun w => decide (numericShortKey w = b5469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5469 : (mixedCheck b5469 || distinguishes numericPairs b5469) = true := by
  rw [show mixedCheck b5469 = true from (numericMixedCheck_eq b5469).symm.trans (by decide +kernel : numericMixedCheck b5469 = true), Bool.true_or]

private theorem pass5469 : (mixedCheck b5469 || distinguishes numericPairs b5469 || distinguishes (singletonReturnSignature [32]) b5469) = true := by
  rw [baseline5469, Bool.true_or]

def b5470 : Bucket := ([4160, 392, 1414], [[9, 9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5470 : b5470.2.all (fun w => decide (numericShortKey w = b5470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5470 : (mixedCheck b5470 || distinguishes numericPairs b5470) = true := by
  rw [show mixedCheck b5470 = true from (numericMixedCheck_eq b5470).symm.trans (by decide +kernel : numericMixedCheck b5470 = true), Bool.true_or]

private theorem pass5470 : (mixedCheck b5470 || distinguishes numericPairs b5470 || distinguishes (singletonReturnSignature [32]) b5470) = true := by
  rw [baseline5470, Bool.true_or]

def b5471 : Bucket := ([4160, 402, 1496], [[13, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5471 : b5471.2.all (fun w => decide (numericShortKey w = b5471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5471 : (mixedCheck b5471 || distinguishes numericPairs b5471) = true := by
  rw [show mixedCheck b5471 = true from (numericMixedCheck_eq b5471).symm.trans (by decide +kernel : numericMixedCheck b5471 = true), Bool.true_or]

private theorem pass5471 : (mixedCheck b5471 || distinguishes numericPairs b5471 || distinguishes (singletonReturnSignature [32]) b5471) = true := by
  rw [baseline5471, Bool.true_or]

def b5472 : Bucket := ([4161, 379, 1393], [[10, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5472 : b5472.2.all (fun w => decide (numericShortKey w = b5472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5472 : (mixedCheck b5472 || distinguishes numericPairs b5472) = true := by
  rw [show mixedCheck b5472 = true from (numericMixedCheck_eq b5472).symm.trans (by decide +kernel : numericMixedCheck b5472 = true), Bool.true_or]

private theorem pass5472 : (mixedCheck b5472 || distinguishes numericPairs b5472 || distinguishes (singletonReturnSignature [32]) b5472) = true := by
  rw [baseline5472, Bool.true_or]

def b5473 : Bucket := ([4161, 389, 1409], [[9, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5473 : b5473.2.all (fun w => decide (numericShortKey w = b5473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5473 : (mixedCheck b5473 || distinguishes numericPairs b5473) = true := by
  rw [show mixedCheck b5473 = true from (numericMixedCheck_eq b5473).symm.trans (by decide +kernel : numericMixedCheck b5473 = true), Bool.true_or]

private theorem pass5473 : (mixedCheck b5473 || distinguishes numericPairs b5473 || distinguishes (singletonReturnSignature [32]) b5473) = true := by
  rw [baseline5473, Bool.true_or]

def b5474 : Bucket := ([4161, 394, 1425], [[10, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5474 : b5474.2.all (fun w => decide (numericShortKey w = b5474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5474 : (mixedCheck b5474 || distinguishes numericPairs b5474) = true := by
  rw [show mixedCheck b5474 = true from (numericMixedCheck_eq b5474).symm.trans (by decide +kernel : numericMixedCheck b5474 = true), Bool.true_or]

private theorem pass5474 : (mixedCheck b5474 || distinguishes numericPairs b5474 || distinguishes (singletonReturnSignature [32]) b5474) = true := by
  rw [baseline5474, Bool.true_or]

def b5475 : Bucket := ([4162, 347, 1172], [[6, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1], [6, 5, 5, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs5475 : b5475.2.all (fun w => decide (numericShortKey w = b5475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5475 : (mixedCheck b5475 || distinguishes numericPairs b5475) = true := by
  have hleft := numericPairs_eq_prefix [6, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1] 280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [6, 5, 5, 5, 4, 3, 3, 2, 2, 1, 1] 280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [6, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1] ≠ numericPairs [6, 5, 5, 5, 4, 3, 3, 2, 2, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b5475 = true :=
    distinguishes_of_doubleton (a := [6, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1]) (b := [6, 5, 5, 5, 4, 3, 3, 2, 2, 1, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass5475 : (mixedCheck b5475 || distinguishes numericPairs b5475 || distinguishes (singletonReturnSignature [32]) b5475) = true := by
  rw [baseline5475, Bool.true_or]

def b5476 : Bucket := ([4162, 395, 1435], [[10, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5476 : b5476.2.all (fun w => decide (numericShortKey w = b5476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5476 : (mixedCheck b5476 || distinguishes numericPairs b5476) = true := by
  rw [show mixedCheck b5476 = true from (numericMixedCheck_eq b5476).symm.trans (by decide +kernel : numericMixedCheck b5476 = true), Bool.true_or]

private theorem pass5476 : (mixedCheck b5476 || distinguishes numericPairs b5476 || distinguishes (singletonReturnSignature [32]) b5476) = true := by
  rw [baseline5476, Bool.true_or]

def b5477 : Bucket := ([4163, 363, 1297], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5477 : b5477.2.all (fun w => decide (numericShortKey w = b5477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5477 : (mixedCheck b5477 || distinguishes numericPairs b5477) = true := by
  rw [show mixedCheck b5477 = true from (numericMixedCheck_eq b5477).symm.trans (by decide +kernel : numericMixedCheck b5477 = true), Bool.true_or]

private theorem pass5477 : (mixedCheck b5477 || distinguishes numericPairs b5477 || distinguishes (singletonReturnSignature [32]) b5477) = true := by
  rw [baseline5477, Bool.true_or]

def b5478 : Bucket := ([4163, 370, 1349], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5478 : b5478.2.all (fun w => decide (numericShortKey w = b5478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5478 : (mixedCheck b5478 || distinguishes numericPairs b5478) = true := by
  rw [show mixedCheck b5478 = true from (numericMixedCheck_eq b5478).symm.trans (by decide +kernel : numericMixedCheck b5478 = true), Bool.true_or]

private theorem pass5478 : (mixedCheck b5478 || distinguishes numericPairs b5478 || distinguishes (singletonReturnSignature [32]) b5478) = true := by
  rw [baseline5478, Bool.true_or]

def b5479 : Bucket := ([4163, 371, 1357], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5479 : b5479.2.all (fun w => decide (numericShortKey w = b5479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5479 : (mixedCheck b5479 || distinguishes numericPairs b5479) = true := by
  rw [show mixedCheck b5479 = true from (numericMixedCheck_eq b5479).symm.trans (by decide +kernel : numericMixedCheck b5479 = true), Bool.true_or]

private theorem pass5479 : (mixedCheck b5479 || distinguishes numericPairs b5479 || distinguishes (singletonReturnSignature [32]) b5479) = true := by
  rw [baseline5479, Bool.true_or]

def b5480 : Bucket := ([4163, 383, 1397], [[11, 9, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5480 : b5480.2.all (fun w => decide (numericShortKey w = b5480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5480 : (mixedCheck b5480 || distinguishes numericPairs b5480) = true := by
  rw [show mixedCheck b5480 = true from (numericMixedCheck_eq b5480).symm.trans (by decide +kernel : numericMixedCheck b5480 = true), Bool.true_or]

private theorem pass5480 : (mixedCheck b5480 || distinguishes numericPairs b5480 || distinguishes (singletonReturnSignature [32]) b5480) = true := by
  rw [baseline5480, Bool.true_or]

def b5481 : Bucket := ([4164, 346, 1182], [[6, 5, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5481 : b5481.2.all (fun w => decide (numericShortKey w = b5481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5481 : (mixedCheck b5481 || distinguishes numericPairs b5481) = true := by
  rw [show mixedCheck b5481 = true from (numericMixedCheck_eq b5481).symm.trans (by decide +kernel : numericMixedCheck b5481 = true), Bool.true_or]

private theorem pass5481 : (mixedCheck b5481 || distinguishes numericPairs b5481 || distinguishes (singletonReturnSignature [32]) b5481) = true := by
  rw [baseline5481, Bool.true_or]

def b5482 : Bucket := ([4165, 345, 1165], [[8, 6, 4, 4, 3, 3, 3, 3, 3]])

private theorem hs5482 : b5482.2.all (fun w => decide (numericShortKey w = b5482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5482 : (mixedCheck b5482 || distinguishes numericPairs b5482) = true := by
  rw [show mixedCheck b5482 = true from (numericMixedCheck_eq b5482).symm.trans (by decide +kernel : numericMixedCheck b5482 = true), Bool.true_or]

private theorem pass5482 : (mixedCheck b5482 || distinguishes numericPairs b5482 || distinguishes (singletonReturnSignature [32]) b5482) = true := by
  rw [baseline5482, Bool.true_or]

def b5483 : Bucket := ([4165, 396, 1462], [[10, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5483 : b5483.2.all (fun w => decide (numericShortKey w = b5483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5483 : (mixedCheck b5483 || distinguishes numericPairs b5483) = true := by
  rw [show mixedCheck b5483 = true from (numericMixedCheck_eq b5483).symm.trans (by decide +kernel : numericMixedCheck b5483 = true), Bool.true_or]

private theorem pass5483 : (mixedCheck b5483 || distinguishes numericPairs b5483 || distinguishes (singletonReturnSignature [32]) b5483) = true := by
  rw [baseline5483, Bool.true_or]

def b5484 : Bucket := ([4165, 405, 1539], [[14, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [14, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5484 : b5484.2.all (fun w => decide (numericShortKey w = b5484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5484 : (mixedCheck b5484 || distinguishes numericPairs b5484) = true := by
  rw [show mixedCheck b5484 = true from (numericMixedCheck_eq b5484).symm.trans (by decide +kernel : numericMixedCheck b5484 = true), Bool.true_or]

private theorem pass5484 : (mixedCheck b5484 || distinguishes numericPairs b5484 || distinguishes (singletonReturnSignature [32]) b5484) = true := by
  rw [baseline5484, Bool.true_or]

def b5485 : Bucket := ([4166, 355, 1221], [[6, 6, 6, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5485 : b5485.2.all (fun w => decide (numericShortKey w = b5485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5485 : (mixedCheck b5485 || distinguishes numericPairs b5485) = true := by
  rw [show mixedCheck b5485 = true from (numericMixedCheck_eq b5485).symm.trans (by decide +kernel : numericMixedCheck b5485 = true), Bool.true_or]

private theorem pass5485 : (mixedCheck b5485 || distinguishes numericPairs b5485 || distinguishes (singletonReturnSignature [32]) b5485) = true := by
  rw [baseline5485, Bool.true_or]

def b5486 : Bucket := ([4166, 385, 1373], [[8, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5486 : b5486.2.all (fun w => decide (numericShortKey w = b5486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5486 : (mixedCheck b5486 || distinguishes numericPairs b5486) = true := by
  rw [show mixedCheck b5486 = true from (numericMixedCheck_eq b5486).symm.trans (by decide +kernel : numericMixedCheck b5486 = true), Bool.true_or]

private theorem pass5486 : (mixedCheck b5486 || distinguishes numericPairs b5486 || distinguishes (singletonReturnSignature [32]) b5486) = true := by
  rw [baseline5486, Bool.true_or]

def b5487 : Bucket := ([4166, 391, 1421], [[9, 8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5487 : b5487.2.all (fun w => decide (numericShortKey w = b5487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5487 : (mixedCheck b5487 || distinguishes numericPairs b5487) = true := by
  rw [show mixedCheck b5487 = true from (numericMixedCheck_eq b5487).symm.trans (by decide +kernel : numericMixedCheck b5487 = true), Bool.true_or]

private theorem pass5487 : (mixedCheck b5487 || distinguishes numericPairs b5487 || distinguishes (singletonReturnSignature [32]) b5487) = true := by
  rw [baseline5487, Bool.true_or]

def b5488 : Bucket := ([4167, 337, 1139], [[7, 5, 5, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs5488 : b5488.2.all (fun w => decide (numericShortKey w = b5488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5488 : (mixedCheck b5488 || distinguishes numericPairs b5488) = true := by
  rw [show mixedCheck b5488 = true from (numericMixedCheck_eq b5488).symm.trans (by decide +kernel : numericMixedCheck b5488 = true), Bool.true_or]

private theorem pass5488 : (mixedCheck b5488 || distinguishes numericPairs b5488 || distinguishes (singletonReturnSignature [32]) b5488) = true := by
  rw [baseline5488, Bool.true_or]

def b5489 : Bucket := ([4167, 377, 1337], [[8, 7, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5489 : b5489.2.all (fun w => decide (numericShortKey w = b5489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5489 : (mixedCheck b5489 || distinguishes numericPairs b5489) = true := by
  rw [show mixedCheck b5489 = true from (numericMixedCheck_eq b5489).symm.trans (by decide +kernel : numericMixedCheck b5489 = true), Bool.true_or]

private theorem pass5489 : (mixedCheck b5489 || distinguishes numericPairs b5489 || distinguishes (singletonReturnSignature [32]) b5489) = true := by
  rw [baseline5489, Bool.true_or]

def b5490 : Bucket := ([4168, 369, 1324], [[7, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5490 : b5490.2.all (fun w => decide (numericShortKey w = b5490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5490 : (mixedCheck b5490 || distinguishes numericPairs b5490) = true := by
  rw [show mixedCheck b5490 = true from (numericMixedCheck_eq b5490).symm.trans (by decide +kernel : numericMixedCheck b5490 = true), Bool.true_or]

private theorem pass5490 : (mixedCheck b5490 || distinguishes numericPairs b5490 || distinguishes (singletonReturnSignature [32]) b5490) = true := by
  rw [baseline5490, Bool.true_or]

def b5491 : Bucket := ([4168, 379, 1363], [[9, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5491 : b5491.2.all (fun w => decide (numericShortKey w = b5491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5491 : (mixedCheck b5491 || distinguishes numericPairs b5491) = true := by
  rw [show mixedCheck b5491 = true from (numericMixedCheck_eq b5491).symm.trans (by decide +kernel : numericMixedCheck b5491 = true), Bool.true_or]

private theorem pass5491 : (mixedCheck b5491 || distinguishes numericPairs b5491 || distinguishes (singletonReturnSignature [32]) b5491) = true := by
  rw [baseline5491, Bool.true_or]

def b5492 : Bucket := ([4169, 357, 1237], [[6, 5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5492 : b5492.2.all (fun w => decide (numericShortKey w = b5492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5492 : (mixedCheck b5492 || distinguishes numericPairs b5492) = true := by
  rw [show mixedCheck b5492 = true from (numericMixedCheck_eq b5492).symm.trans (by decide +kernel : numericMixedCheck b5492 = true), Bool.true_or]

private theorem pass5492 : (mixedCheck b5492 || distinguishes numericPairs b5492 || distinguishes (singletonReturnSignature [32]) b5492) = true := by
  rw [baseline5492, Bool.true_or]

def b5493 : Bucket := ([4169, 385, 1421], [[9, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5493 : b5493.2.all (fun w => decide (numericShortKey w = b5493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5493 : (mixedCheck b5493 || distinguishes numericPairs b5493) = true := by
  rw [show mixedCheck b5493 = true from (numericMixedCheck_eq b5493).symm.trans (by decide +kernel : numericMixedCheck b5493 = true), Bool.true_or]

private theorem pass5493 : (mixedCheck b5493 || distinguishes numericPairs b5493 || distinguishes (singletonReturnSignature [32]) b5493) = true := by
  rw [baseline5493, Bool.true_or]

def b5494 : Bucket := ([4170, 362, 1310], [[9, 4, 4, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs5494 : b5494.2.all (fun w => decide (numericShortKey w = b5494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5494 : (mixedCheck b5494 || distinguishes numericPairs b5494) = true := by
  rw [show mixedCheck b5494 = true from (numericMixedCheck_eq b5494).symm.trans (by decide +kernel : numericMixedCheck b5494 = true), Bool.true_or]

private theorem pass5494 : (mixedCheck b5494 || distinguishes numericPairs b5494 || distinguishes (singletonReturnSignature [32]) b5494) = true := by
  rw [baseline5494, Bool.true_or]

def b5495 : Bucket := ([4170, 386, 1380], [[8, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5495 : b5495.2.all (fun w => decide (numericShortKey w = b5495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5495 : (mixedCheck b5495 || distinguishes numericPairs b5495) = true := by
  rw [show mixedCheck b5495 = true from (numericMixedCheck_eq b5495).symm.trans (by decide +kernel : numericMixedCheck b5495 = true), Bool.true_or]

private theorem pass5495 : (mixedCheck b5495 || distinguishes numericPairs b5495 || distinguishes (singletonReturnSignature [32]) b5495) = true := by
  rw [baseline5495, Bool.true_or]

def b5496 : Bucket := ([4170, 393, 1466], [[10, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5496 : b5496.2.all (fun w => decide (numericShortKey w = b5496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5496 : (mixedCheck b5496 || distinguishes numericPairs b5496) = true := by
  rw [show mixedCheck b5496 = true from (numericMixedCheck_eq b5496).symm.trans (by decide +kernel : numericMixedCheck b5496 = true), Bool.true_or]

private theorem pass5496 : (mixedCheck b5496 || distinguishes numericPairs b5496 || distinguishes (singletonReturnSignature [32]) b5496) = true := by
  rw [baseline5496, Bool.true_or]

def b5497 : Bucket := ([4170, 397, 1514], [[11, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5497 : b5497.2.all (fun w => decide (numericShortKey w = b5497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5497 : (mixedCheck b5497 || distinguishes numericPairs b5497) = true := by
  rw [show mixedCheck b5497 = true from (numericMixedCheck_eq b5497).symm.trans (by decide +kernel : numericMixedCheck b5497 = true), Bool.true_or]

private theorem pass5497 : (mixedCheck b5497 || distinguishes numericPairs b5497 || distinguishes (singletonReturnSignature [32]) b5497) = true := by
  rw [baseline5497, Bool.true_or]

def b5498 : Bucket := ([4170, 399, 1490], [[11, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5498 : b5498.2.all (fun w => decide (numericShortKey w = b5498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5498 : (mixedCheck b5498 || distinguishes numericPairs b5498) = true := by
  rw [show mixedCheck b5498 = true from (numericMixedCheck_eq b5498).symm.trans (by decide +kernel : numericMixedCheck b5498 = true), Bool.true_or]

private theorem pass5498 : (mixedCheck b5498 || distinguishes numericPairs b5498 || distinguishes (singletonReturnSignature [32]) b5498) = true := by
  rw [baseline5498, Bool.true_or]

def b5499 : Bucket := ([4171, 361, 1259], [[6, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5499 : b5499.2.all (fun w => decide (numericShortKey w = b5499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5499 : (mixedCheck b5499 || distinguishes numericPairs b5499) = true := by
  rw [show mixedCheck b5499 = true from (numericMixedCheck_eq b5499).symm.trans (by decide +kernel : numericMixedCheck b5499 = true), Bool.true_or]

private theorem pass5499 : (mixedCheck b5499 || distinguishes numericPairs b5499 || distinguishes (singletonReturnSignature [32]) b5499) = true := by
  rw [baseline5499, Bool.true_or]

def b5500 : Bucket := ([4171, 396, 1451], [[11, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5500 : b5500.2.all (fun w => decide (numericShortKey w = b5500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5500 : (mixedCheck b5500 || distinguishes numericPairs b5500) = true := by
  rw [show mixedCheck b5500 = true from (numericMixedCheck_eq b5500).symm.trans (by decide +kernel : numericMixedCheck b5500 = true), Bool.true_or]

private theorem pass5500 : (mixedCheck b5500 || distinguishes numericPairs b5500 || distinguishes (singletonReturnSignature [32]) b5500) = true := by
  rw [baseline5500, Bool.true_or]

def b5501 : Bucket := ([4172, 366, 1297], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5501 : b5501.2.all (fun w => decide (numericShortKey w = b5501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5501 : (mixedCheck b5501 || distinguishes numericPairs b5501) = true := by
  rw [show mixedCheck b5501 = true from (numericMixedCheck_eq b5501).symm.trans (by decide +kernel : numericMixedCheck b5501 = true), Bool.true_or]

private theorem pass5501 : (mixedCheck b5501 || distinguishes numericPairs b5501 || distinguishes (singletonReturnSignature [32]) b5501) = true := by
  rw [baseline5501, Bool.true_or]

def b5502 : Bucket := ([4172, 383, 1367], [[11, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5502 : b5502.2.all (fun w => decide (numericShortKey w = b5502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5502 : (mixedCheck b5502 || distinguishes numericPairs b5502) = true := by
  rw [show mixedCheck b5502 = true from (numericMixedCheck_eq b5502).symm.trans (by decide +kernel : numericMixedCheck b5502 = true), Bool.true_or]

private theorem pass5502 : (mixedCheck b5502 || distinguishes numericPairs b5502 || distinguishes (singletonReturnSignature [32]) b5502) = true := by
  rw [baseline5502, Bool.true_or]

def b5503 : Bucket := ([4173, 381, 1329], [[8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5503 : b5503.2.all (fun w => decide (numericShortKey w = b5503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5503 : (mixedCheck b5503 || distinguishes numericPairs b5503) = true := by
  rw [show mixedCheck b5503 = true from (numericMixedCheck_eq b5503).symm.trans (by decide +kernel : numericMixedCheck b5503 = true), Bool.true_or]

private theorem pass5503 : (mixedCheck b5503 || distinguishes numericPairs b5503 || distinguishes (singletonReturnSignature [32]) b5503) = true := by
  rw [baseline5503, Bool.true_or]

def chunk42 : List Bucket := [b5376, b5377, b5378, b5379, b5380, b5381, b5382, b5383, b5384, b5385, b5386, b5387, b5388, b5389, b5390, b5391, b5392, b5393, b5394, b5395, b5396, b5397, b5398, b5399, b5400, b5401, b5402, b5403, b5404, b5405, b5406, b5407, b5408, b5409, b5410, b5411, b5412, b5413, b5414, b5415, b5416, b5417, b5418, b5419, b5420, b5421, b5422, b5423, b5424, b5425, b5426, b5427, b5428, b5429, b5430, b5431, b5432, b5433, b5434, b5435, b5436, b5437, b5438, b5439, b5440, b5441, b5442, b5443, b5444, b5445, b5446, b5447, b5448, b5449, b5450, b5451, b5452, b5453, b5454, b5455, b5456, b5457, b5458, b5459, b5460, b5461, b5462, b5463, b5464, b5465, b5466, b5467, b5468, b5469, b5470, b5471, b5472, b5473, b5474, b5475, b5476, b5477, b5478, b5479, b5480, b5481, b5482, b5483, b5484, b5485, b5486, b5487, b5488, b5489, b5490, b5491, b5492, b5493, b5494, b5495, b5496, b5497, b5498, b5499, b5500, b5501, b5502, b5503]

theorem chunk42_checks : chunk42.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk42, List.all_cons, List.all_nil, Bool.true_and, pass5376, pass5377, pass5378, pass5379, pass5380, pass5381, pass5382, pass5383, pass5384, pass5385, pass5386, pass5387, pass5388, pass5389, pass5390, pass5391, pass5392, pass5393, pass5394, pass5395, pass5396, pass5397, pass5398, pass5399, pass5400, pass5401, pass5402, pass5403, pass5404, pass5405, pass5406, pass5407, pass5408, pass5409, pass5410, pass5411, pass5412, pass5413, pass5414, pass5415, pass5416, pass5417, pass5418, pass5419, pass5420, pass5421, pass5422, pass5423, pass5424, pass5425, pass5426, pass5427, pass5428, pass5429, pass5430, pass5431, pass5432, pass5433, pass5434, pass5435, pass5436, pass5437, pass5438, pass5439, pass5440, pass5441, pass5442, pass5443, pass5444, pass5445, pass5446, pass5447, pass5448, pass5449, pass5450, pass5451, pass5452, pass5453, pass5454, pass5455, pass5456, pass5457, pass5458, pass5459, pass5460, pass5461, pass5462, pass5463, pass5464, pass5465, pass5466, pass5467, pass5468, pass5469, pass5470, pass5471, pass5472, pass5473, pass5474, pass5475, pass5476, pass5477, pass5478, pass5479, pass5480, pass5481, pass5482, pass5483, pass5484, pass5485, pass5486, pass5487, pass5488, pass5489, pass5490, pass5491, pass5492, pass5493, pass5494, pass5495, pass5496, pass5497, pass5498, pass5499, pass5500, pass5501, pass5502, pass5503]

theorem chunk42_keys : chunk42.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk42, List.all_cons, List.all_nil, Bool.true_and, hs5376, hs5377, hs5378, hs5379, hs5380, hs5381, hs5382, hs5383, hs5384, hs5385, hs5386, hs5387, hs5388, hs5389, hs5390, hs5391, hs5392, hs5393, hs5394, hs5395, hs5396, hs5397, hs5398, hs5399, hs5400, hs5401, hs5402, hs5403, hs5404, hs5405, hs5406, hs5407, hs5408, hs5409, hs5410, hs5411, hs5412, hs5413, hs5414, hs5415, hs5416, hs5417, hs5418, hs5419, hs5420, hs5421, hs5422, hs5423, hs5424, hs5425, hs5426, hs5427, hs5428, hs5429, hs5430, hs5431, hs5432, hs5433, hs5434, hs5435, hs5436, hs5437, hs5438, hs5439, hs5440, hs5441, hs5442, hs5443, hs5444, hs5445, hs5446, hs5447, hs5448, hs5449, hs5450, hs5451, hs5452, hs5453, hs5454, hs5455, hs5456, hs5457, hs5458, hs5459, hs5460, hs5461, hs5462, hs5463, hs5464, hs5465, hs5466, hs5467, hs5468, hs5469, hs5470, hs5471, hs5472, hs5473, hs5474, hs5475, hs5476, hs5477, hs5478, hs5479, hs5480, hs5481, hs5482, hs5483, hs5484, hs5485, hs5486, hs5487, hs5488, hs5489, hs5490, hs5491, hs5492, hs5493, hs5494, hs5495, hs5496, hs5497, hs5498, hs5499, hs5500, hs5501, hs5502, hs5503]

end AllDiagrams.NumericCompact37
