import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10368 : Bucket := ([6896, 404, 1679], [[10, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10368 : b10368.2.all (fun w => decide (numericShortKey w = b10368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10368 : (mixedCheck b10368 || distinguishes numericPairs b10368) = true := by
  rw [show mixedCheck b10368 = true from (numericMixedCheck_eq b10368).symm.trans (by decide +kernel : numericMixedCheck b10368 = true), Bool.true_or]

private theorem pass10368 : (mixedCheck b10368 || distinguishes numericPairs b10368 || distinguishes (singletonReturnSignature [32]) b10368) = true := by
  rw [baseline10368, Bool.true_or]

def b10369 : Bucket := ([6897, 398, 1628], [[9, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10369 : b10369.2.all (fun w => decide (numericShortKey w = b10369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10369 : (mixedCheck b10369 || distinguishes numericPairs b10369) = true := by
  rw [show mixedCheck b10369 = true from (numericMixedCheck_eq b10369).symm.trans (by decide +kernel : numericMixedCheck b10369 = true), Bool.true_or]

private theorem pass10369 : (mixedCheck b10369 || distinguishes numericPairs b10369 || distinguishes (singletonReturnSignature [32]) b10369) = true := by
  rw [baseline10369, Bool.true_or]

def b10370 : Bucket := ([6899, 388, 1563], [[8, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10370 : b10370.2.all (fun w => decide (numericShortKey w = b10370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10370 : (mixedCheck b10370 || distinguishes numericPairs b10370) = true := by
  rw [show mixedCheck b10370 = true from (numericMixedCheck_eq b10370).symm.trans (by decide +kernel : numericMixedCheck b10370 = true), Bool.true_or]

private theorem pass10370 : (mixedCheck b10370 || distinguishes numericPairs b10370 || distinguishes (singletonReturnSignature [32]) b10370) = true := by
  rw [baseline10370, Bool.true_or]

def b10371 : Bucket := ([6900, 393, 1601], [[8, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10371 : b10371.2.all (fun w => decide (numericShortKey w = b10371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10371 : (mixedCheck b10371 || distinguishes numericPairs b10371) = true := by
  rw [show mixedCheck b10371 = true from (numericMixedCheck_eq b10371).symm.trans (by decide +kernel : numericMixedCheck b10371 = true), Bool.true_or]

private theorem pass10371 : (mixedCheck b10371 || distinguishes numericPairs b10371 || distinguishes (singletonReturnSignature [32]) b10371) = true := by
  rw [baseline10371, Bool.true_or]

def b10372 : Bucket := ([6901, 398, 1645], [[9, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10372 : b10372.2.all (fun w => decide (numericShortKey w = b10372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10372 : (mixedCheck b10372 || distinguishes numericPairs b10372) = true := by
  rw [show mixedCheck b10372 = true from (numericMixedCheck_eq b10372).symm.trans (by decide +kernel : numericMixedCheck b10372 = true), Bool.true_or]

private theorem pass10372 : (mixedCheck b10372 || distinguishes numericPairs b10372 || distinguishes (singletonReturnSignature [32]) b10372) = true := by
  rw [baseline10372, Bool.true_or]

def b10373 : Bucket := ([6902, 393, 1607], [[9, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10373 : b10373.2.all (fun w => decide (numericShortKey w = b10373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10373 : (mixedCheck b10373 || distinguishes numericPairs b10373) = true := by
  rw [show mixedCheck b10373 = true from (numericMixedCheck_eq b10373).symm.trans (by decide +kernel : numericMixedCheck b10373 = true), Bool.true_or]

private theorem pass10373 : (mixedCheck b10373 || distinguishes numericPairs b10373 || distinguishes (singletonReturnSignature [32]) b10373) = true := by
  rw [baseline10373, Bool.true_or]

def b10374 : Bucket := ([6902, 405, 1699], [[10, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10374 : b10374.2.all (fun w => decide (numericShortKey w = b10374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10374 : (mixedCheck b10374 || distinguishes numericPairs b10374) = true := by
  rw [show mixedCheck b10374 = true from (numericMixedCheck_eq b10374).symm.trans (by decide +kernel : numericMixedCheck b10374 = true), Bool.true_or]

private theorem pass10374 : (mixedCheck b10374 || distinguishes numericPairs b10374 || distinguishes (singletonReturnSignature [32]) b10374) = true := by
  rw [baseline10374, Bool.true_or]

def b10375 : Bucket := ([6905, 401, 1658], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10375 : b10375.2.all (fun w => decide (numericShortKey w = b10375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10375 : (mixedCheck b10375 || distinguishes numericPairs b10375) = true := by
  rw [show mixedCheck b10375 = true from (numericMixedCheck_eq b10375).symm.trans (by decide +kernel : numericMixedCheck b10375 = true), Bool.true_or]

private theorem pass10375 : (mixedCheck b10375 || distinguishes numericPairs b10375 || distinguishes (singletonReturnSignature [32]) b10375) = true := by
  rw [baseline10375, Bool.true_or]

def b10376 : Bucket := ([6911, 388, 1583], [[10, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10376 : b10376.2.all (fun w => decide (numericShortKey w = b10376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10376 : (mixedCheck b10376 || distinguishes numericPairs b10376) = true := by
  rw [show mixedCheck b10376 = true from (numericMixedCheck_eq b10376).symm.trans (by decide +kernel : numericMixedCheck b10376 = true), Bool.true_or]

private theorem pass10376 : (mixedCheck b10376 || distinguishes numericPairs b10376 || distinguishes (singletonReturnSignature [32]) b10376) = true := by
  rw [baseline10376, Bool.true_or]

def b10377 : Bucket := ([6911, 391, 1602], [[10, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10377 : b10377.2.all (fun w => decide (numericShortKey w = b10377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10377 : (mixedCheck b10377 || distinguishes numericPairs b10377) = true := by
  rw [show mixedCheck b10377 = true from (numericMixedCheck_eq b10377).symm.trans (by decide +kernel : numericMixedCheck b10377 = true), Bool.true_or]

private theorem pass10377 : (mixedCheck b10377 || distinguishes numericPairs b10377 || distinguishes (singletonReturnSignature [32]) b10377) = true := by
  rw [baseline10377, Bool.true_or]

def b10378 : Bucket := ([6912, 400, 1661], [[11, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10378 : b10378.2.all (fun w => decide (numericShortKey w = b10378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10378 : (mixedCheck b10378 || distinguishes numericPairs b10378) = true := by
  rw [show mixedCheck b10378 = true from (numericMixedCheck_eq b10378).symm.trans (by decide +kernel : numericMixedCheck b10378 = true), Bool.true_or]

private theorem pass10378 : (mixedCheck b10378 || distinguishes numericPairs b10378 || distinguishes (singletonReturnSignature [32]) b10378) = true := by
  rw [baseline10378, Bool.true_or]

def b10379 : Bucket := ([6913, 403, 1694], [[11, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10379 : b10379.2.all (fun w => decide (numericShortKey w = b10379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10379 : (mixedCheck b10379 || distinguishes numericPairs b10379) = true := by
  rw [show mixedCheck b10379 = true from (numericMixedCheck_eq b10379).symm.trans (by decide +kernel : numericMixedCheck b10379 = true), Bool.true_or]

private theorem pass10379 : (mixedCheck b10379 || distinguishes numericPairs b10379 || distinguishes (singletonReturnSignature [32]) b10379) = true := by
  rw [baseline10379, Bool.true_or]

def b10380 : Bucket := ([6914, 381, 1518], [[9, 6, 6, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs10380 : b10380.2.all (fun w => decide (numericShortKey w = b10380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10380 : (mixedCheck b10380 || distinguishes numericPairs b10380) = true := by
  rw [show mixedCheck b10380 = true from (numericMixedCheck_eq b10380).symm.trans (by decide +kernel : numericMixedCheck b10380 = true), Bool.true_or]

private theorem pass10380 : (mixedCheck b10380 || distinguishes numericPairs b10380 || distinguishes (singletonReturnSignature [32]) b10380) = true := by
  rw [baseline10380, Bool.true_or]

def b10381 : Bucket := ([6914, 384, 1547], [[9, 7, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10381 : b10381.2.all (fun w => decide (numericShortKey w = b10381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10381 : (mixedCheck b10381 || distinguishes numericPairs b10381) = true := by
  rw [show mixedCheck b10381 = true from (numericMixedCheck_eq b10381).symm.trans (by decide +kernel : numericMixedCheck b10381 = true), Bool.true_or]

private theorem pass10381 : (mixedCheck b10381 || distinguishes numericPairs b10381 || distinguishes (singletonReturnSignature [32]) b10381) = true := by
  rw [baseline10381, Bool.true_or]

def b10382 : Bucket := ([6917, 395, 1610], [[9, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10382 : b10382.2.all (fun w => decide (numericShortKey w = b10382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10382 : (mixedCheck b10382 || distinguishes numericPairs b10382) = true := by
  rw [show mixedCheck b10382 = true from (numericMixedCheck_eq b10382).symm.trans (by decide +kernel : numericMixedCheck b10382 = true), Bool.true_or]

private theorem pass10382 : (mixedCheck b10382 || distinguishes numericPairs b10382 || distinguishes (singletonReturnSignature [32]) b10382) = true := by
  rw [baseline10382, Bool.true_or]

def b10383 : Bucket := ([6919, 400, 1655], [[9, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10383 : b10383.2.all (fun w => decide (numericShortKey w = b10383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10383 : (mixedCheck b10383 || distinguishes numericPairs b10383) = true := by
  rw [show mixedCheck b10383 = true from (numericMixedCheck_eq b10383).symm.trans (by decide +kernel : numericMixedCheck b10383 = true), Bool.true_or]

private theorem pass10383 : (mixedCheck b10383 || distinguishes numericPairs b10383 || distinguishes (singletonReturnSignature [32]) b10383) = true := by
  rw [baseline10383, Bool.true_or]

def b10384 : Bucket := ([6921, 389, 1575], [[10, 6, 5, 3, 3, 3, 2, 2, 2, 1], [10, 9, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10384 : b10384.2.all (fun w => decide (numericShortKey w = b10384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10384 : (mixedCheck b10384 || distinguishes numericPairs b10384) = true := by
  rw [show mixedCheck b10384 = true from (numericMixedCheck_eq b10384).symm.trans (by decide +kernel : numericMixedCheck b10384 = true), Bool.true_or]

private theorem pass10384 : (mixedCheck b10384 || distinguishes numericPairs b10384 || distinguishes (singletonReturnSignature [32]) b10384) = true := by
  rw [baseline10384, Bool.true_or]

def b10385 : Bucket := ([6921, 398, 1642], [[10, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10385 : b10385.2.all (fun w => decide (numericShortKey w = b10385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10385 : (mixedCheck b10385 || distinguishes numericPairs b10385) = true := by
  rw [show mixedCheck b10385 = true from (numericMixedCheck_eq b10385).symm.trans (by decide +kernel : numericMixedCheck b10385 = true), Bool.true_or]

private theorem pass10385 : (mixedCheck b10385 || distinguishes numericPairs b10385 || distinguishes (singletonReturnSignature [32]) b10385) = true := by
  rw [baseline10385, Bool.true_or]

def b10386 : Bucket := ([6923, 377, 1479], [[9, 7, 6, 5, 3, 2, 2, 2, 1], [9, 8, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs10386 : b10386.2.all (fun w => decide (numericShortKey w = b10386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10386 : (mixedCheck b10386 || distinguishes numericPairs b10386) = true := by
  rw [show mixedCheck b10386 = true from (numericMixedCheck_eq b10386).symm.trans (by decide +kernel : numericMixedCheck b10386 = true), Bool.true_or]

private theorem pass10386 : (mixedCheck b10386 || distinguishes numericPairs b10386 || distinguishes (singletonReturnSignature [32]) b10386) = true := by
  rw [baseline10386, Bool.true_or]

def b10387 : Bucket := ([6925, 390, 1588], [[10, 7, 5, 5, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs10387 : b10387.2.all (fun w => decide (numericShortKey w = b10387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10387 : (mixedCheck b10387 || distinguishes numericPairs b10387) = true := by
  rw [show mixedCheck b10387 = true from (numericMixedCheck_eq b10387).symm.trans (by decide +kernel : numericMixedCheck b10387 = true), Bool.true_or]

private theorem pass10387 : (mixedCheck b10387 || distinguishes numericPairs b10387 || distinguishes (singletonReturnSignature [32]) b10387) = true := by
  rw [baseline10387, Bool.true_or]

def b10388 : Bucket := ([6926, 390, 1570], [[8, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10388 : b10388.2.all (fun w => decide (numericShortKey w = b10388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10388 : (mixedCheck b10388 || distinguishes numericPairs b10388) = true := by
  rw [show mixedCheck b10388 = true from (numericMixedCheck_eq b10388).symm.trans (by decide +kernel : numericMixedCheck b10388 = true), Bool.true_or]

private theorem pass10388 : (mixedCheck b10388 || distinguishes numericPairs b10388 || distinguishes (singletonReturnSignature [32]) b10388) = true := by
  rw [baseline10388, Bool.true_or]

def b10389 : Bucket := ([6927, 396, 1636], [[11, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10389 : b10389.2.all (fun w => decide (numericShortKey w = b10389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10389 : (mixedCheck b10389 || distinguishes numericPairs b10389) = true := by
  rw [show mixedCheck b10389 = true from (numericMixedCheck_eq b10389).symm.trans (by decide +kernel : numericMixedCheck b10389 = true), Bool.true_or]

private theorem pass10389 : (mixedCheck b10389 || distinguishes numericPairs b10389 || distinguishes (singletonReturnSignature [32]) b10389) = true := by
  rw [baseline10389, Bool.true_or]

def b10390 : Bucket := ([6929, 387, 1549], [[9, 8, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs10390 : b10390.2.all (fun w => decide (numericShortKey w = b10390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10390 : (mixedCheck b10390 || distinguishes numericPairs b10390) = true := by
  rw [show mixedCheck b10390 = true from (numericMixedCheck_eq b10390).symm.trans (by decide +kernel : numericMixedCheck b10390 = true), Bool.true_or]

private theorem pass10390 : (mixedCheck b10390 || distinguishes numericPairs b10390 || distinguishes (singletonReturnSignature [32]) b10390) = true := by
  rw [baseline10390, Bool.true_or]

def b10391 : Bucket := ([6929, 395, 1610], [[9, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10391 : b10391.2.all (fun w => decide (numericShortKey w = b10391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10391 : (mixedCheck b10391 || distinguishes numericPairs b10391) = true := by
  rw [show mixedCheck b10391 = true from (numericMixedCheck_eq b10391).symm.trans (by decide +kernel : numericMixedCheck b10391 = true), Bool.true_or]

private theorem pass10391 : (mixedCheck b10391 || distinguishes numericPairs b10391 || distinguishes (singletonReturnSignature [32]) b10391) = true := by
  rw [baseline10391, Bool.true_or]

def b10392 : Bucket := ([6931, 388, 1570], [[8, 7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10392 : b10392.2.all (fun w => decide (numericShortKey w = b10392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10392 : (mixedCheck b10392 || distinguishes numericPairs b10392) = true := by
  rw [show mixedCheck b10392 = true from (numericMixedCheck_eq b10392).symm.trans (by decide +kernel : numericMixedCheck b10392 = true), Bool.true_or]

private theorem pass10392 : (mixedCheck b10392 || distinguishes numericPairs b10392 || distinguishes (singletonReturnSignature [32]) b10392) = true := by
  rw [baseline10392, Bool.true_or]

def b10393 : Bucket := ([6931, 391, 1583], [[9, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10393 : b10393.2.all (fun w => decide (numericShortKey w = b10393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10393 : (mixedCheck b10393 || distinguishes numericPairs b10393) = true := by
  rw [show mixedCheck b10393 = true from (numericMixedCheck_eq b10393).symm.trans (by decide +kernel : numericMixedCheck b10393 = true), Bool.true_or]

private theorem pass10393 : (mixedCheck b10393 || distinguishes numericPairs b10393 || distinguishes (singletonReturnSignature [32]) b10393) = true := by
  rw [baseline10393, Bool.true_or]

def b10394 : Bucket := ([6932, 400, 1640], [[9, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10394 : b10394.2.all (fun w => decide (numericShortKey w = b10394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10394 : (mixedCheck b10394 || distinguishes numericPairs b10394) = true := by
  rw [show mixedCheck b10394 = true from (numericMixedCheck_eq b10394).symm.trans (by decide +kernel : numericMixedCheck b10394 = true), Bool.true_or]

private theorem pass10394 : (mixedCheck b10394 || distinguishes numericPairs b10394 || distinguishes (singletonReturnSignature [32]) b10394) = true := by
  rw [baseline10394, Bool.true_or]

def b10395 : Bucket := ([6933, 373, 1463], [[9, 7, 5, 5, 4, 3, 2, 1, 1], [9, 7, 6, 5, 4, 2, 2, 1, 1]])

private theorem hs10395 : b10395.2.all (fun w => decide (numericShortKey w = b10395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10395 : (mixedCheck b10395 || distinguishes numericPairs b10395) = true := by
  rw [show mixedCheck b10395 = true from (numericMixedCheck_eq b10395).symm.trans (by decide +kernel : numericMixedCheck b10395 = true), Bool.true_or]

private theorem pass10395 : (mixedCheck b10395 || distinguishes numericPairs b10395 || distinguishes (singletonReturnSignature [32]) b10395) = true := by
  rw [baseline10395, Bool.true_or]

def b10396 : Bucket := ([6933, 385, 1542], [[9, 7, 6, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs10396 : b10396.2.all (fun w => decide (numericShortKey w = b10396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10396 : (mixedCheck b10396 || distinguishes numericPairs b10396) = true := by
  rw [show mixedCheck b10396 = true from (numericMixedCheck_eq b10396).symm.trans (by decide +kernel : numericMixedCheck b10396 = true), Bool.true_or]

private theorem pass10396 : (mixedCheck b10396 || distinguishes numericPairs b10396 || distinguishes (singletonReturnSignature [32]) b10396) = true := by
  rw [baseline10396, Bool.true_or]

def b10397 : Bucket := ([6934, 381, 1517], [[8, 7, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10397 : b10397.2.all (fun w => decide (numericShortKey w = b10397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10397 : (mixedCheck b10397 || distinguishes numericPairs b10397) = true := by
  rw [show mixedCheck b10397 = true from (numericMixedCheck_eq b10397).symm.trans (by decide +kernel : numericMixedCheck b10397 = true), Bool.true_or]

private theorem pass10397 : (mixedCheck b10397 || distinguishes numericPairs b10397 || distinguishes (singletonReturnSignature [32]) b10397) = true := by
  rw [baseline10397, Bool.true_or]

def b10398 : Bucket := ([6934, 390, 1587], [[8, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10398 : b10398.2.all (fun w => decide (numericShortKey w = b10398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10398 : (mixedCheck b10398 || distinguishes numericPairs b10398) = true := by
  rw [show mixedCheck b10398 = true from (numericMixedCheck_eq b10398).symm.trans (by decide +kernel : numericMixedCheck b10398 = true), Bool.true_or]

private theorem pass10398 : (mixedCheck b10398 || distinguishes numericPairs b10398 || distinguishes (singletonReturnSignature [32]) b10398) = true := by
  rw [baseline10398, Bool.true_or]

def b10399 : Bucket := ([6937, 406, 1702], [[12, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10399 : b10399.2.all (fun w => decide (numericShortKey w = b10399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10399 : (mixedCheck b10399 || distinguishes numericPairs b10399) = true := by
  rw [show mixedCheck b10399 = true from (numericMixedCheck_eq b10399).symm.trans (by decide +kernel : numericMixedCheck b10399 = true), Bool.true_or]

private theorem pass10399 : (mixedCheck b10399 || distinguishes numericPairs b10399 || distinguishes (singletonReturnSignature [32]) b10399) = true := by
  rw [baseline10399, Bool.true_or]

def b10400 : Bucket := ([6940, 385, 1542], [[9, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10400 : b10400.2.all (fun w => decide (numericShortKey w = b10400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10400 : (mixedCheck b10400 || distinguishes numericPairs b10400) = true := by
  rw [show mixedCheck b10400 = true from (numericMixedCheck_eq b10400).symm.trans (by decide +kernel : numericMixedCheck b10400 = true), Bool.true_or]

private theorem pass10400 : (mixedCheck b10400 || distinguishes numericPairs b10400 || distinguishes (singletonReturnSignature [32]) b10400) = true := by
  rw [baseline10400, Bool.true_or]

def b10401 : Bucket := ([6940, 385, 1543], [[8, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10401 : b10401.2.all (fun w => decide (numericShortKey w = b10401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10401 : (mixedCheck b10401 || distinguishes numericPairs b10401) = true := by
  rw [show mixedCheck b10401 = true from (numericMixedCheck_eq b10401).symm.trans (by decide +kernel : numericMixedCheck b10401 = true), Bool.true_or]

private theorem pass10401 : (mixedCheck b10401 || distinguishes numericPairs b10401 || distinguishes (singletonReturnSignature [32]) b10401) = true := by
  rw [baseline10401, Bool.true_or]

def b10402 : Bucket := ([6941, 389, 1574], [[8, 7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10402 : b10402.2.all (fun w => decide (numericShortKey w = b10402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10402 : (mixedCheck b10402 || distinguishes numericPairs b10402) = true := by
  rw [show mixedCheck b10402 = true from (numericMixedCheck_eq b10402).symm.trans (by decide +kernel : numericMixedCheck b10402 = true), Bool.true_or]

private theorem pass10402 : (mixedCheck b10402 || distinguishes numericPairs b10402 || distinguishes (singletonReturnSignature [32]) b10402) = true := by
  rw [baseline10402, Bool.true_or]

def b10403 : Bucket := ([6944, 381, 1511], [[8, 7, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10403 : b10403.2.all (fun w => decide (numericShortKey w = b10403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10403 : (mixedCheck b10403 || distinguishes numericPairs b10403) = true := by
  rw [show mixedCheck b10403 = true from (numericMixedCheck_eq b10403).symm.trans (by decide +kernel : numericMixedCheck b10403 = true), Bool.true_or]

private theorem pass10403 : (mixedCheck b10403 || distinguishes numericPairs b10403 || distinguishes (singletonReturnSignature [32]) b10403) = true := by
  rw [baseline10403, Bool.true_or]

def b10404 : Bucket := ([6946, 390, 1598], [[10, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10404 : b10404.2.all (fun w => decide (numericShortKey w = b10404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10404 : (mixedCheck b10404 || distinguishes numericPairs b10404) = true := by
  rw [show mixedCheck b10404 = true from (numericMixedCheck_eq b10404).symm.trans (by decide +kernel : numericMixedCheck b10404 = true), Bool.true_or]

private theorem pass10404 : (mixedCheck b10404 || distinguishes numericPairs b10404 || distinguishes (singletonReturnSignature [32]) b10404) = true := by
  rw [baseline10404, Bool.true_or]

def b10405 : Bucket := ([6947, 379, 1512], [[9, 6, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs10405 : b10405.2.all (fun w => decide (numericShortKey w = b10405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10405 : (mixedCheck b10405 || distinguishes numericPairs b10405) = true := by
  rw [show mixedCheck b10405 = true from (numericMixedCheck_eq b10405).symm.trans (by decide +kernel : numericMixedCheck b10405 = true), Bool.true_or]

private theorem pass10405 : (mixedCheck b10405 || distinguishes numericPairs b10405 || distinguishes (singletonReturnSignature [32]) b10405) = true := by
  rw [baseline10405, Bool.true_or]

def b10406 : Bucket := ([6947, 387, 1546], [[8, 8, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10406 : b10406.2.all (fun w => decide (numericShortKey w = b10406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10406 : (mixedCheck b10406 || distinguishes numericPairs b10406) = true := by
  rw [show mixedCheck b10406 = true from (numericMixedCheck_eq b10406).symm.trans (by decide +kernel : numericMixedCheck b10406 = true), Bool.true_or]

private theorem pass10406 : (mixedCheck b10406 || distinguishes numericPairs b10406 || distinguishes (singletonReturnSignature [32]) b10406) = true := by
  rw [baseline10406, Bool.true_or]

def b10407 : Bucket := ([6947, 401, 1650], [[9, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10407 : b10407.2.all (fun w => decide (numericShortKey w = b10407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10407 : (mixedCheck b10407 || distinguishes numericPairs b10407) = true := by
  rw [show mixedCheck b10407 = true from (numericMixedCheck_eq b10407).symm.trans (by decide +kernel : numericMixedCheck b10407 = true), Bool.true_or]

private theorem pass10407 : (mixedCheck b10407 || distinguishes numericPairs b10407 || distinguishes (singletonReturnSignature [32]) b10407) = true := by
  rw [baseline10407, Bool.true_or]

def b10408 : Bucket := ([6948, 393, 1613], [[10, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10408 : b10408.2.all (fun w => decide (numericShortKey w = b10408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10408 : (mixedCheck b10408 || distinguishes numericPairs b10408) = true := by
  rw [show mixedCheck b10408 = true from (numericMixedCheck_eq b10408).symm.trans (by decide +kernel : numericMixedCheck b10408 = true), Bool.true_or]

private theorem pass10408 : (mixedCheck b10408 || distinguishes numericPairs b10408 || distinguishes (singletonReturnSignature [32]) b10408) = true := by
  rw [baseline10408, Bool.true_or]

def b10409 : Bucket := ([6949, 390, 1599], [[10, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10409 : b10409.2.all (fun w => decide (numericShortKey w = b10409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10409 : (mixedCheck b10409 || distinguishes numericPairs b10409) = true := by
  rw [show mixedCheck b10409 = true from (numericMixedCheck_eq b10409).symm.trans (by decide +kernel : numericMixedCheck b10409 = true), Bool.true_or]

private theorem pass10409 : (mixedCheck b10409 || distinguishes numericPairs b10409 || distinguishes (singletonReturnSignature [32]) b10409) = true := by
  rw [baseline10409, Bool.true_or]

def b10410 : Bucket := ([6949, 397, 1621], [[9, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10410 : b10410.2.all (fun w => decide (numericShortKey w = b10410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10410 : (mixedCheck b10410 || distinguishes numericPairs b10410) = true := by
  rw [show mixedCheck b10410 = true from (numericMixedCheck_eq b10410).symm.trans (by decide +kernel : numericMixedCheck b10410 = true), Bool.true_or]

private theorem pass10410 : (mixedCheck b10410 || distinguishes numericPairs b10410 || distinguishes (singletonReturnSignature [32]) b10410) = true := by
  rw [baseline10410, Bool.true_or]

def b10411 : Bucket := ([6950, 386, 1564], [[9, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10411 : b10411.2.all (fun w => decide (numericShortKey w = b10411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10411 : (mixedCheck b10411 || distinguishes numericPairs b10411) = true := by
  rw [show mixedCheck b10411 = true from (numericMixedCheck_eq b10411).symm.trans (by decide +kernel : numericMixedCheck b10411 = true), Bool.true_or]

private theorem pass10411 : (mixedCheck b10411 || distinguishes numericPairs b10411 || distinguishes (singletonReturnSignature [32]) b10411) = true := by
  rw [baseline10411, Bool.true_or]

def b10412 : Bucket := ([6950, 395, 1614], [[9, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10412 : b10412.2.all (fun w => decide (numericShortKey w = b10412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10412 : (mixedCheck b10412 || distinguishes numericPairs b10412) = true := by
  rw [show mixedCheck b10412 = true from (numericMixedCheck_eq b10412).symm.trans (by decide +kernel : numericMixedCheck b10412 = true), Bool.true_or]

private theorem pass10412 : (mixedCheck b10412 || distinguishes numericPairs b10412 || distinguishes (singletonReturnSignature [32]) b10412) = true := by
  rw [baseline10412, Bool.true_or]

def b10413 : Bucket := ([6952, 404, 1687], [[10, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10413 : b10413.2.all (fun w => decide (numericShortKey w = b10413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10413 : (mixedCheck b10413 || distinguishes numericPairs b10413) = true := by
  rw [show mixedCheck b10413 = true from (numericMixedCheck_eq b10413).symm.trans (by decide +kernel : numericMixedCheck b10413 = true), Bool.true_or]

private theorem pass10413 : (mixedCheck b10413 || distinguishes numericPairs b10413 || distinguishes (singletonReturnSignature [32]) b10413) = true := by
  rw [baseline10413, Bool.true_or]

def b10414 : Bucket := ([6953, 402, 1684], [[11, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10414 : b10414.2.all (fun w => decide (numericShortKey w = b10414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10414 : (mixedCheck b10414 || distinguishes numericPairs b10414) = true := by
  rw [show mixedCheck b10414 = true from (numericMixedCheck_eq b10414).symm.trans (by decide +kernel : numericMixedCheck b10414 = true), Bool.true_or]

private theorem pass10414 : (mixedCheck b10414 || distinguishes numericPairs b10414 || distinguishes (singletonReturnSignature [32]) b10414) = true := by
  rw [baseline10414, Bool.true_or]

def b10415 : Bucket := ([6954, 376, 1477], [[8, 7, 5, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs10415 : b10415.2.all (fun w => decide (numericShortKey w = b10415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10415 : (mixedCheck b10415 || distinguishes numericPairs b10415) = true := by
  rw [show mixedCheck b10415 = true from (numericMixedCheck_eq b10415).symm.trans (by decide +kernel : numericMixedCheck b10415 = true), Bool.true_or]

private theorem pass10415 : (mixedCheck b10415 || distinguishes numericPairs b10415 || distinguishes (singletonReturnSignature [32]) b10415) = true := by
  rw [baseline10415, Bool.true_or]

def b10416 : Bucket := ([6954, 400, 1644], [[9, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10416 : b10416.2.all (fun w => decide (numericShortKey w = b10416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10416 : (mixedCheck b10416 || distinguishes numericPairs b10416) = true := by
  rw [show mixedCheck b10416 = true from (numericMixedCheck_eq b10416).symm.trans (by decide +kernel : numericMixedCheck b10416 = true), Bool.true_or]

private theorem pass10416 : (mixedCheck b10416 || distinguishes numericPairs b10416 || distinguishes (singletonReturnSignature [32]) b10416) = true := by
  rw [baseline10416, Bool.true_or]

def b10417 : Bucket := ([6954, 406, 1708], [[12, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10417 : b10417.2.all (fun w => decide (numericShortKey w = b10417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10417 : (mixedCheck b10417 || distinguishes numericPairs b10417) = true := by
  rw [show mixedCheck b10417 = true from (numericMixedCheck_eq b10417).symm.trans (by decide +kernel : numericMixedCheck b10417 = true), Bool.true_or]

private theorem pass10417 : (mixedCheck b10417 || distinguishes numericPairs b10417 || distinguishes (singletonReturnSignature [32]) b10417) = true := by
  rw [baseline10417, Bool.true_or]

def b10418 : Bucket := ([6955, 401, 1669], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10418 : b10418.2.all (fun w => decide (numericShortKey w = b10418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10418 : (mixedCheck b10418 || distinguishes numericPairs b10418) = true := by
  rw [show mixedCheck b10418 = true from (numericMixedCheck_eq b10418).symm.trans (by decide +kernel : numericMixedCheck b10418 = true), Bool.true_or]

private theorem pass10418 : (mixedCheck b10418 || distinguishes numericPairs b10418 || distinguishes (singletonReturnSignature [32]) b10418) = true := by
  rw [baseline10418, Bool.true_or]

def b10419 : Bucket := ([6956, 397, 1647], [[10, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10419 : b10419.2.all (fun w => decide (numericShortKey w = b10419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10419 : (mixedCheck b10419 || distinguishes numericPairs b10419) = true := by
  rw [show mixedCheck b10419 = true from (numericMixedCheck_eq b10419).symm.trans (by decide +kernel : numericMixedCheck b10419 = true), Bool.true_or]

private theorem pass10419 : (mixedCheck b10419 || distinguishes numericPairs b10419 || distinguishes (singletonReturnSignature [32]) b10419) = true := by
  rw [baseline10419, Bool.true_or]

def b10420 : Bucket := ([6957, 389, 1592], [[9, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10420 : b10420.2.all (fun w => decide (numericShortKey w = b10420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10420 : (mixedCheck b10420 || distinguishes numericPairs b10420) = true := by
  rw [show mixedCheck b10420 = true from (numericMixedCheck_eq b10420).symm.trans (by decide +kernel : numericMixedCheck b10420 = true), Bool.true_or]

private theorem pass10420 : (mixedCheck b10420 || distinguishes numericPairs b10420 || distinguishes (singletonReturnSignature [32]) b10420) = true := by
  rw [baseline10420, Bool.true_or]

def b10421 : Bucket := ([6961, 390, 1601], [[10, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10421 : b10421.2.all (fun w => decide (numericShortKey w = b10421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10421 : (mixedCheck b10421 || distinguishes numericPairs b10421) = true := by
  rw [show mixedCheck b10421 = true from (numericMixedCheck_eq b10421).symm.trans (by decide +kernel : numericMixedCheck b10421 = true), Bool.true_or]

private theorem pass10421 : (mixedCheck b10421 || distinguishes numericPairs b10421 || distinguishes (singletonReturnSignature [32]) b10421) = true := by
  rw [baseline10421, Bool.true_or]

def b10422 : Bucket := ([6962, 389, 1585], [[9, 7, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10422 : b10422.2.all (fun w => decide (numericShortKey w = b10422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10422 : (mixedCheck b10422 || distinguishes numericPairs b10422) = true := by
  rw [show mixedCheck b10422 = true from (numericMixedCheck_eq b10422).symm.trans (by decide +kernel : numericMixedCheck b10422 = true), Bool.true_or]

private theorem pass10422 : (mixedCheck b10422 || distinguishes numericPairs b10422 || distinguishes (singletonReturnSignature [32]) b10422) = true := by
  rw [baseline10422, Bool.true_or]

def b10423 : Bucket := ([6963, 388, 1571], [[10, 6, 4, 4, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10423 : b10423.2.all (fun w => decide (numericShortKey w = b10423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10423 : (mixedCheck b10423 || distinguishes numericPairs b10423) = true := by
  rw [show mixedCheck b10423 = true from (numericMixedCheck_eq b10423).symm.trans (by decide +kernel : numericMixedCheck b10423 = true), Bool.true_or]

private theorem pass10423 : (mixedCheck b10423 || distinguishes numericPairs b10423 || distinguishes (singletonReturnSignature [32]) b10423) = true := by
  rw [baseline10423, Bool.true_or]

def b10424 : Bucket := ([6963, 409, 1718], [[11, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10424 : b10424.2.all (fun w => decide (numericShortKey w = b10424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10424 : (mixedCheck b10424 || distinguishes numericPairs b10424) = true := by
  rw [show mixedCheck b10424 = true from (numericMixedCheck_eq b10424).symm.trans (by decide +kernel : numericMixedCheck b10424 = true), Bool.true_or]

private theorem pass10424 : (mixedCheck b10424 || distinguishes numericPairs b10424 || distinguishes (singletonReturnSignature [32]) b10424) = true := by
  rw [baseline10424, Bool.true_or]

def b10425 : Bucket := ([6965, 384, 1553], [[9, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10425 : b10425.2.all (fun w => decide (numericShortKey w = b10425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10425 : (mixedCheck b10425 || distinguishes numericPairs b10425) = true := by
  rw [show mixedCheck b10425 = true from (numericMixedCheck_eq b10425).symm.trans (by decide +kernel : numericMixedCheck b10425 = true), Bool.true_or]

private theorem pass10425 : (mixedCheck b10425 || distinguishes numericPairs b10425 || distinguishes (singletonReturnSignature [32]) b10425) = true := by
  rw [baseline10425, Bool.true_or]

def b10426 : Bucket := ([6967, 387, 1574], [[9, 7, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10426 : b10426.2.all (fun w => decide (numericShortKey w = b10426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10426 : (mixedCheck b10426 || distinguishes numericPairs b10426) = true := by
  rw [show mixedCheck b10426 = true from (numericMixedCheck_eq b10426).symm.trans (by decide +kernel : numericMixedCheck b10426 = true), Bool.true_or]

private theorem pass10426 : (mixedCheck b10426 || distinguishes numericPairs b10426 || distinguishes (singletonReturnSignature [32]) b10426) = true := by
  rw [baseline10426, Bool.true_or]

def b10427 : Bucket := ([6969, 392, 1588], [[10, 8, 4, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10427 : b10427.2.all (fun w => decide (numericShortKey w = b10427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10427 : (mixedCheck b10427 || distinguishes numericPairs b10427) = true := by
  rw [show mixedCheck b10427 = true from (numericMixedCheck_eq b10427).symm.trans (by decide +kernel : numericMixedCheck b10427 = true), Bool.true_or]

private theorem pass10427 : (mixedCheck b10427 || distinguishes numericPairs b10427 || distinguishes (singletonReturnSignature [32]) b10427) = true := by
  rw [baseline10427, Bool.true_or]

def b10428 : Bucket := ([6969, 405, 1705], [[11, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10428 : b10428.2.all (fun w => decide (numericShortKey w = b10428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10428 : (mixedCheck b10428 || distinguishes numericPairs b10428) = true := by
  rw [show mixedCheck b10428 = true from (numericMixedCheck_eq b10428).symm.trans (by decide +kernel : numericMixedCheck b10428 = true), Bool.true_or]

private theorem pass10428 : (mixedCheck b10428 || distinguishes numericPairs b10428 || distinguishes (singletonReturnSignature [32]) b10428) = true := by
  rw [baseline10428, Bool.true_or]

def b10429 : Bucket := ([6970, 392, 1590], [[10, 7, 5, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10429 : b10429.2.all (fun w => decide (numericShortKey w = b10429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10429 : (mixedCheck b10429 || distinguishes numericPairs b10429) = true := by
  rw [show mixedCheck b10429 = true from (numericMixedCheck_eq b10429).symm.trans (by decide +kernel : numericMixedCheck b10429 = true), Bool.true_or]

private theorem pass10429 : (mixedCheck b10429 || distinguishes numericPairs b10429 || distinguishes (singletonReturnSignature [32]) b10429) = true := by
  rw [baseline10429, Bool.true_or]

def b10430 : Bucket := ([6973, 386, 1566], [[10, 6, 4, 4, 4, 3, 2, 2, 1, 1], [10, 8, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs10430 : b10430.2.all (fun w => decide (numericShortKey w = b10430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10430 : (mixedCheck b10430 || distinguishes numericPairs b10430) = true := by
  rw [show mixedCheck b10430 = true from (numericMixedCheck_eq b10430).symm.trans (by decide +kernel : numericMixedCheck b10430 = true), Bool.true_or]

private theorem pass10430 : (mixedCheck b10430 || distinguishes numericPairs b10430 || distinguishes (singletonReturnSignature [32]) b10430) = true := by
  rw [baseline10430, Bool.true_or]

def b10431 : Bucket := ([6977, 400, 1655], [[9, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10431 : b10431.2.all (fun w => decide (numericShortKey w = b10431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10431 : (mixedCheck b10431 || distinguishes numericPairs b10431) = true := by
  rw [show mixedCheck b10431 = true from (numericMixedCheck_eq b10431).symm.trans (by decide +kernel : numericMixedCheck b10431 = true), Bool.true_or]

private theorem pass10431 : (mixedCheck b10431 || distinguishes numericPairs b10431 || distinguishes (singletonReturnSignature [32]) b10431) = true := by
  rw [baseline10431, Bool.true_or]

def b10432 : Bucket := ([6978, 379, 1505], [[8, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10432 : b10432.2.all (fun w => decide (numericShortKey w = b10432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10432 : (mixedCheck b10432 || distinguishes numericPairs b10432) = true := by
  rw [show mixedCheck b10432 = true from (numericMixedCheck_eq b10432).symm.trans (by decide +kernel : numericMixedCheck b10432 = true), Bool.true_or]

private theorem pass10432 : (mixedCheck b10432 || distinguishes numericPairs b10432 || distinguishes (singletonReturnSignature [32]) b10432) = true := by
  rw [baseline10432, Bool.true_or]

def b10433 : Bucket := ([6978, 383, 1532], [[9, 8, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs10433 : b10433.2.all (fun w => decide (numericShortKey w = b10433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10433 : (mixedCheck b10433 || distinguishes numericPairs b10433) = true := by
  rw [show mixedCheck b10433 = true from (numericMixedCheck_eq b10433).symm.trans (by decide +kernel : numericMixedCheck b10433 = true), Bool.true_or]

private theorem pass10433 : (mixedCheck b10433 || distinguishes numericPairs b10433 || distinguishes (singletonReturnSignature [32]) b10433) = true := by
  rw [baseline10433, Bool.true_or]

def b10434 : Bucket := ([6978, 397, 1635], [[9, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10434 : b10434.2.all (fun w => decide (numericShortKey w = b10434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10434 : (mixedCheck b10434 || distinguishes numericPairs b10434) = true := by
  rw [show mixedCheck b10434 = true from (numericMixedCheck_eq b10434).symm.trans (by decide +kernel : numericMixedCheck b10434 = true), Bool.true_or]

private theorem pass10434 : (mixedCheck b10434 || distinguishes numericPairs b10434 || distinguishes (singletonReturnSignature [32]) b10434) = true := by
  rw [baseline10434, Bool.true_or]

def b10435 : Bucket := ([6979, 378, 1484], [[8, 7, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10435 : b10435.2.all (fun w => decide (numericShortKey w = b10435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10435 : (mixedCheck b10435 || distinguishes numericPairs b10435) = true := by
  rw [show mixedCheck b10435 = true from (numericMixedCheck_eq b10435).symm.trans (by decide +kernel : numericMixedCheck b10435 = true), Bool.true_or]

private theorem pass10435 : (mixedCheck b10435 || distinguishes numericPairs b10435 || distinguishes (singletonReturnSignature [32]) b10435) = true := by
  rw [baseline10435, Bool.true_or]

def b10436 : Bucket := ([6979, 402, 1689], [[11, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10436 : b10436.2.all (fun w => decide (numericShortKey w = b10436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10436 : (mixedCheck b10436 || distinguishes numericPairs b10436) = true := by
  rw [show mixedCheck b10436 = true from (numericMixedCheck_eq b10436).symm.trans (by decide +kernel : numericMixedCheck b10436 = true), Bool.true_or]

private theorem pass10436 : (mixedCheck b10436 || distinguishes numericPairs b10436 || distinguishes (singletonReturnSignature [32]) b10436) = true := by
  rw [baseline10436, Bool.true_or]

def b10437 : Bucket := ([6982, 388, 1572], [[10, 7, 5, 3, 3, 3, 3, 1, 1, 1], [10, 7, 7, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10437 : b10437.2.all (fun w => decide (numericShortKey w = b10437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10437 : (mixedCheck b10437 || distinguishes numericPairs b10437) = true := by
  rw [show mixedCheck b10437 = true from (numericMixedCheck_eq b10437).symm.trans (by decide +kernel : numericMixedCheck b10437 = true), Bool.true_or]

private theorem pass10437 : (mixedCheck b10437 || distinguishes numericPairs b10437 || distinguishes (singletonReturnSignature [32]) b10437) = true := by
  rw [baseline10437, Bool.true_or]

def b10438 : Bucket := ([6986, 391, 1578], [[8, 8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10438 : b10438.2.all (fun w => decide (numericShortKey w = b10438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10438 : (mixedCheck b10438 || distinguishes numericPairs b10438) = true := by
  rw [show mixedCheck b10438 = true from (numericMixedCheck_eq b10438).symm.trans (by decide +kernel : numericMixedCheck b10438 = true), Bool.true_or]

private theorem pass10438 : (mixedCheck b10438 || distinguishes numericPairs b10438 || distinguishes (singletonReturnSignature [32]) b10438) = true := by
  rw [baseline10438, Bool.true_or]

def b10439 : Bucket := ([6986, 395, 1631], [[10, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10439 : b10439.2.all (fun w => decide (numericShortKey w = b10439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10439 : (mixedCheck b10439 || distinguishes numericPairs b10439) = true := by
  rw [show mixedCheck b10439 = true from (numericMixedCheck_eq b10439).symm.trans (by decide +kernel : numericMixedCheck b10439 = true), Bool.true_or]

private theorem pass10439 : (mixedCheck b10439 || distinguishes numericPairs b10439 || distinguishes (singletonReturnSignature [32]) b10439) = true := by
  rw [baseline10439, Bool.true_or]

def b10440 : Bucket := ([6987, 404, 1679], [[10, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10440 : b10440.2.all (fun w => decide (numericShortKey w = b10440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10440 : (mixedCheck b10440 || distinguishes numericPairs b10440) = true := by
  rw [show mixedCheck b10440 = true from (numericMixedCheck_eq b10440).symm.trans (by decide +kernel : numericMixedCheck b10440 = true), Bool.true_or]

private theorem pass10440 : (mixedCheck b10440 || distinguishes numericPairs b10440 || distinguishes (singletonReturnSignature [32]) b10440) = true := by
  rw [baseline10440, Bool.true_or]

def b10441 : Bucket := ([6989, 383, 1527], [[8, 7, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10441 : b10441.2.all (fun w => decide (numericShortKey w = b10441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10441 : (mixedCheck b10441 || distinguishes numericPairs b10441) = true := by
  rw [show mixedCheck b10441 = true from (numericMixedCheck_eq b10441).symm.trans (by decide +kernel : numericMixedCheck b10441 = true), Bool.true_or]

private theorem pass10441 : (mixedCheck b10441 || distinguishes numericPairs b10441 || distinguishes (singletonReturnSignature [32]) b10441) = true := by
  rw [baseline10441, Bool.true_or]

def b10442 : Bucket := ([6989, 397, 1622], [[10, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10442 : b10442.2.all (fun w => decide (numericShortKey w = b10442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10442 : (mixedCheck b10442 || distinguishes numericPairs b10442) = true := by
  rw [show mixedCheck b10442 = true from (numericMixedCheck_eq b10442).symm.trans (by decide +kernel : numericMixedCheck b10442 = true), Bool.true_or]

private theorem pass10442 : (mixedCheck b10442 || distinguishes numericPairs b10442 || distinguishes (singletonReturnSignature [32]) b10442) = true := by
  rw [baseline10442, Bool.true_or]

def b10443 : Bucket := ([6990, 395, 1635], [[9, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10443 : b10443.2.all (fun w => decide (numericShortKey w = b10443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10443 : (mixedCheck b10443 || distinguishes numericPairs b10443) = true := by
  rw [show mixedCheck b10443 = true from (numericMixedCheck_eq b10443).symm.trans (by decide +kernel : numericMixedCheck b10443 = true), Bool.true_or]

private theorem pass10443 : (mixedCheck b10443 || distinguishes numericPairs b10443 || distinguishes (singletonReturnSignature [32]) b10443) = true := by
  rw [baseline10443, Bool.true_or]

def b10444 : Bucket := ([6991, 394, 1626], [[10, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10444 : b10444.2.all (fun w => decide (numericShortKey w = b10444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10444 : (mixedCheck b10444 || distinguishes numericPairs b10444) = true := by
  rw [show mixedCheck b10444 = true from (numericMixedCheck_eq b10444).symm.trans (by decide +kernel : numericMixedCheck b10444 = true), Bool.true_or]

private theorem pass10444 : (mixedCheck b10444 || distinguishes numericPairs b10444 || distinguishes (singletonReturnSignature [32]) b10444) = true := by
  rw [baseline10444, Bool.true_or]

def b10445 : Bucket := ([6996, 409, 1724], [[11, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10445 : b10445.2.all (fun w => decide (numericShortKey w = b10445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10445 : (mixedCheck b10445 || distinguishes numericPairs b10445) = true := by
  rw [show mixedCheck b10445 = true from (numericMixedCheck_eq b10445).symm.trans (by decide +kernel : numericMixedCheck b10445 = true), Bool.true_or]

private theorem pass10445 : (mixedCheck b10445 || distinguishes numericPairs b10445 || distinguishes (singletonReturnSignature [32]) b10445) = true := by
  rw [baseline10445, Bool.true_or]

def b10446 : Bucket := ([7001, 393, 1616], [[9, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10446 : b10446.2.all (fun w => decide (numericShortKey w = b10446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10446 : (mixedCheck b10446 || distinguishes numericPairs b10446) = true := by
  rw [show mixedCheck b10446 = true from (numericMixedCheck_eq b10446).symm.trans (by decide +kernel : numericMixedCheck b10446 = true), Bool.true_or]

private theorem pass10446 : (mixedCheck b10446 || distinguishes numericPairs b10446 || distinguishes (singletonReturnSignature [32]) b10446) = true := by
  rw [baseline10446, Bool.true_or]

def b10447 : Bucket := ([7002, 388, 1569], [[9, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10447 : b10447.2.all (fun w => decide (numericShortKey w = b10447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10447 : (mixedCheck b10447 || distinguishes numericPairs b10447) = true := by
  rw [show mixedCheck b10447 = true from (numericMixedCheck_eq b10447).symm.trans (by decide +kernel : numericMixedCheck b10447 = true), Bool.true_or]

private theorem pass10447 : (mixedCheck b10447 || distinguishes numericPairs b10447 || distinguishes (singletonReturnSignature [32]) b10447) = true := by
  rw [baseline10447, Bool.true_or]

def b10448 : Bucket := ([7002, 397, 1654], [[11, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10448 : b10448.2.all (fun w => decide (numericShortKey w = b10448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10448 : (mixedCheck b10448 || distinguishes numericPairs b10448) = true := by
  rw [show mixedCheck b10448 = true from (numericMixedCheck_eq b10448).symm.trans (by decide +kernel : numericMixedCheck b10448 = true), Bool.true_or]

private theorem pass10448 : (mixedCheck b10448 || distinguishes numericPairs b10448 || distinguishes (singletonReturnSignature [32]) b10448) = true := by
  rw [baseline10448, Bool.true_or]

def b10449 : Bucket := ([7002, 400, 1655], [[11, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10449 : b10449.2.all (fun w => decide (numericShortKey w = b10449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10449 : (mixedCheck b10449 || distinguishes numericPairs b10449) = true := by
  rw [show mixedCheck b10449 = true from (numericMixedCheck_eq b10449).symm.trans (by decide +kernel : numericMixedCheck b10449 = true), Bool.true_or]

private theorem pass10449 : (mixedCheck b10449 || distinguishes numericPairs b10449 || distinguishes (singletonReturnSignature [32]) b10449) = true := by
  rw [baseline10449, Bool.true_or]

def b10450 : Bucket := ([7005, 385, 1545], [[8, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10450 : b10450.2.all (fun w => decide (numericShortKey w = b10450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10450 : (mixedCheck b10450 || distinguishes numericPairs b10450) = true := by
  rw [show mixedCheck b10450 = true from (numericMixedCheck_eq b10450).symm.trans (by decide +kernel : numericMixedCheck b10450 = true), Bool.true_or]

private theorem pass10450 : (mixedCheck b10450 || distinguishes numericPairs b10450 || distinguishes (singletonReturnSignature [32]) b10450) = true := by
  rw [baseline10450, Bool.true_or]

def b10451 : Bucket := ([7005, 391, 1591], [[9, 8, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10451 : b10451.2.all (fun w => decide (numericShortKey w = b10451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10451 : (mixedCheck b10451 || distinguishes numericPairs b10451) = true := by
  rw [show mixedCheck b10451 = true from (numericMixedCheck_eq b10451).symm.trans (by decide +kernel : numericMixedCheck b10451 = true), Bool.true_or]

private theorem pass10451 : (mixedCheck b10451 || distinguishes numericPairs b10451 || distinguishes (singletonReturnSignature [32]) b10451) = true := by
  rw [baseline10451, Bool.true_or]

def b10452 : Bucket := ([7005, 405, 1705], [[11, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10452 : b10452.2.all (fun w => decide (numericShortKey w = b10452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10452 : (mixedCheck b10452 || distinguishes numericPairs b10452) = true := by
  rw [show mixedCheck b10452 = true from (numericMixedCheck_eq b10452).symm.trans (by decide +kernel : numericMixedCheck b10452 = true), Bool.true_or]

private theorem pass10452 : (mixedCheck b10452 || distinguishes numericPairs b10452 || distinguishes (singletonReturnSignature [32]) b10452) = true := by
  rw [baseline10452, Bool.true_or]

def b10453 : Bucket := ([7006, 395, 1626], [[9, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10453 : b10453.2.all (fun w => decide (numericShortKey w = b10453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10453 : (mixedCheck b10453 || distinguishes numericPairs b10453) = true := by
  rw [show mixedCheck b10453 = true from (numericMixedCheck_eq b10453).symm.trans (by decide +kernel : numericMixedCheck b10453 = true), Bool.true_or]

private theorem pass10453 : (mixedCheck b10453 || distinguishes numericPairs b10453 || distinguishes (singletonReturnSignature [32]) b10453) = true := by
  rw [baseline10453, Bool.true_or]

def b10454 : Bucket := ([7009, 394, 1607], [[8, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10454 : b10454.2.all (fun w => decide (numericShortKey w = b10454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10454 : (mixedCheck b10454 || distinguishes numericPairs b10454) = true := by
  rw [show mixedCheck b10454 = true from (numericMixedCheck_eq b10454).symm.trans (by decide +kernel : numericMixedCheck b10454 = true), Bool.true_or]

private theorem pass10454 : (mixedCheck b10454 || distinguishes numericPairs b10454 || distinguishes (singletonReturnSignature [32]) b10454) = true := by
  rw [baseline10454, Bool.true_or]

def b10455 : Bucket := ([7010, 397, 1643], [[10, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10455 : b10455.2.all (fun w => decide (numericShortKey w = b10455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10455 : (mixedCheck b10455 || distinguishes numericPairs b10455) = true := by
  rw [show mixedCheck b10455 = true from (numericMixedCheck_eq b10455).symm.trans (by decide +kernel : numericMixedCheck b10455 = true), Bool.true_or]

private theorem pass10455 : (mixedCheck b10455 || distinguishes numericPairs b10455 || distinguishes (singletonReturnSignature [32]) b10455) = true := by
  rw [baseline10455, Bool.true_or]

def b10456 : Bucket := ([7013, 378, 1501], [[8, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10456 : b10456.2.all (fun w => decide (numericShortKey w = b10456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10456 : (mixedCheck b10456 || distinguishes numericPairs b10456) = true := by
  rw [show mixedCheck b10456 = true from (numericMixedCheck_eq b10456).symm.trans (by decide +kernel : numericMixedCheck b10456 = true), Bool.true_or]

private theorem pass10456 : (mixedCheck b10456 || distinguishes numericPairs b10456 || distinguishes (singletonReturnSignature [32]) b10456) = true := by
  rw [baseline10456, Bool.true_or]

def b10457 : Bucket := ([7013, 395, 1625], [[10, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10457 : b10457.2.all (fun w => decide (numericShortKey w = b10457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10457 : (mixedCheck b10457 || distinguishes numericPairs b10457) = true := by
  rw [show mixedCheck b10457 = true from (numericMixedCheck_eq b10457).symm.trans (by decide +kernel : numericMixedCheck b10457 = true), Bool.true_or]

private theorem pass10457 : (mixedCheck b10457 || distinguishes numericPairs b10457 || distinguishes (singletonReturnSignature [32]) b10457) = true := by
  rw [baseline10457, Bool.true_or]

def b10458 : Bucket := ([7016, 391, 1607], [[9, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10458 : b10458.2.all (fun w => decide (numericShortKey w = b10458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10458 : (mixedCheck b10458 || distinguishes numericPairs b10458) = true := by
  rw [show mixedCheck b10458 = true from (numericMixedCheck_eq b10458).symm.trans (by decide +kernel : numericMixedCheck b10458 = true), Bool.true_or]

private theorem pass10458 : (mixedCheck b10458 || distinguishes numericPairs b10458 || distinguishes (singletonReturnSignature [32]) b10458) = true := by
  rw [baseline10458, Bool.true_or]

def b10459 : Bucket := ([7017, 391, 1604], [[10, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10459 : b10459.2.all (fun w => decide (numericShortKey w = b10459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10459 : (mixedCheck b10459 || distinguishes numericPairs b10459) = true := by
  rw [show mixedCheck b10459 = true from (numericMixedCheck_eq b10459).symm.trans (by decide +kernel : numericMixedCheck b10459 = true), Bool.true_or]

private theorem pass10459 : (mixedCheck b10459 || distinguishes numericPairs b10459 || distinguishes (singletonReturnSignature [32]) b10459) = true := by
  rw [baseline10459, Bool.true_or]

def b10460 : Bucket := ([7018, 406, 1697], [[10, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10460 : b10460.2.all (fun w => decide (numericShortKey w = b10460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10460 : (mixedCheck b10460 || distinguishes numericPairs b10460) = true := by
  rw [show mixedCheck b10460 = true from (numericMixedCheck_eq b10460).symm.trans (by decide +kernel : numericMixedCheck b10460 = true), Bool.true_or]

private theorem pass10460 : (mixedCheck b10460 || distinguishes numericPairs b10460 || distinguishes (singletonReturnSignature [32]) b10460) = true := by
  rw [baseline10460, Bool.true_or]

def b10461 : Bucket := ([7019, 387, 1557], [[8, 7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10461 : b10461.2.all (fun w => decide (numericShortKey w = b10461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10461 : (mixedCheck b10461 || distinguishes numericPairs b10461) = true := by
  rw [show mixedCheck b10461 = true from (numericMixedCheck_eq b10461).symm.trans (by decide +kernel : numericMixedCheck b10461 = true), Bool.true_or]

private theorem pass10461 : (mixedCheck b10461 || distinguishes numericPairs b10461 || distinguishes (singletonReturnSignature [32]) b10461) = true := by
  rw [baseline10461, Bool.true_or]

def b10462 : Bucket := ([7021, 379, 1515], [[9, 6, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs10462 : b10462.2.all (fun w => decide (numericShortKey w = b10462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10462 : (mixedCheck b10462 || distinguishes numericPairs b10462) = true := by
  rw [show mixedCheck b10462 = true from (numericMixedCheck_eq b10462).symm.trans (by decide +kernel : numericMixedCheck b10462 = true), Bool.true_or]

private theorem pass10462 : (mixedCheck b10462 || distinguishes numericPairs b10462 || distinguishes (singletonReturnSignature [32]) b10462) = true := by
  rw [baseline10462, Bool.true_or]

def b10463 : Bucket := ([7021, 402, 1665], [[10, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10463 : b10463.2.all (fun w => decide (numericShortKey w = b10463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10463 : (mixedCheck b10463 || distinguishes numericPairs b10463) = true := by
  rw [show mixedCheck b10463 = true from (numericMixedCheck_eq b10463).symm.trans (by decide +kernel : numericMixedCheck b10463 = true), Bool.true_or]

private theorem pass10463 : (mixedCheck b10463 || distinguishes numericPairs b10463 || distinguishes (singletonReturnSignature [32]) b10463) = true := by
  rw [baseline10463, Bool.true_or]

def b10464 : Bucket := ([7021, 403, 1681], [[11, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10464 : b10464.2.all (fun w => decide (numericShortKey w = b10464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10464 : (mixedCheck b10464 || distinguishes numericPairs b10464) = true := by
  rw [show mixedCheck b10464 = true from (numericMixedCheck_eq b10464).symm.trans (by decide +kernel : numericMixedCheck b10464 = true), Bool.true_or]

private theorem pass10464 : (mixedCheck b10464 || distinguishes numericPairs b10464 || distinguishes (singletonReturnSignature [32]) b10464) = true := by
  rw [baseline10464, Bool.true_or]

def b10465 : Bucket := ([7022, 410, 1724], [[11, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10465 : b10465.2.all (fun w => decide (numericShortKey w = b10465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10465 : (mixedCheck b10465 || distinguishes numericPairs b10465) = true := by
  rw [show mixedCheck b10465 = true from (numericMixedCheck_eq b10465).symm.trans (by decide +kernel : numericMixedCheck b10465 = true), Bool.true_or]

private theorem pass10465 : (mixedCheck b10465 || distinguishes numericPairs b10465 || distinguishes (singletonReturnSignature [32]) b10465) = true := by
  rw [baseline10465, Bool.true_or]

def b10466 : Bucket := ([7027, 383, 1532], [[8, 7, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10466 : b10466.2.all (fun w => decide (numericShortKey w = b10466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10466 : (mixedCheck b10466 || distinguishes numericPairs b10466) = true := by
  rw [show mixedCheck b10466 = true from (numericMixedCheck_eq b10466).symm.trans (by decide +kernel : numericMixedCheck b10466 = true), Bool.true_or]

private theorem pass10466 : (mixedCheck b10466 || distinguishes numericPairs b10466 || distinguishes (singletonReturnSignature [32]) b10466) = true := by
  rw [baseline10466, Bool.true_or]

def b10467 : Bucket := ([7027, 396, 1650], [[10, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10467 : b10467.2.all (fun w => decide (numericShortKey w = b10467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10467 : (mixedCheck b10467 || distinguishes numericPairs b10467) = true := by
  rw [show mixedCheck b10467 = true from (numericMixedCheck_eq b10467).symm.trans (by decide +kernel : numericMixedCheck b10467 = true), Bool.true_or]

private theorem pass10467 : (mixedCheck b10467 || distinguishes numericPairs b10467 || distinguishes (singletonReturnSignature [32]) b10467) = true := by
  rw [baseline10467, Bool.true_or]

def b10468 : Bucket := ([7028, 381, 1516], [[8, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10468 : b10468.2.all (fun w => decide (numericShortKey w = b10468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10468 : (mixedCheck b10468 || distinguishes numericPairs b10468) = true := by
  rw [show mixedCheck b10468 = true from (numericMixedCheck_eq b10468).symm.trans (by decide +kernel : numericMixedCheck b10468 = true), Bool.true_or]

private theorem pass10468 : (mixedCheck b10468 || distinguishes numericPairs b10468 || distinguishes (singletonReturnSignature [32]) b10468) = true := by
  rw [baseline10468, Bool.true_or]

def b10469 : Bucket := ([7032, 389, 1586], [[8, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10469 : b10469.2.all (fun w => decide (numericShortKey w = b10469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10469 : (mixedCheck b10469 || distinguishes numericPairs b10469) = true := by
  rw [show mixedCheck b10469 = true from (numericMixedCheck_eq b10469).symm.trans (by decide +kernel : numericMixedCheck b10469 = true), Bool.true_or]

private theorem pass10469 : (mixedCheck b10469 || distinguishes numericPairs b10469 || distinguishes (singletonReturnSignature [32]) b10469) = true := by
  rw [baseline10469, Bool.true_or]

def b10470 : Bucket := ([7033, 390, 1594], [[10, 7, 4, 4, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs10470 : b10470.2.all (fun w => decide (numericShortKey w = b10470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10470 : (mixedCheck b10470 || distinguishes numericPairs b10470) = true := by
  rw [show mixedCheck b10470 = true from (numericMixedCheck_eq b10470).symm.trans (by decide +kernel : numericMixedCheck b10470 = true), Bool.true_or]

private theorem pass10470 : (mixedCheck b10470 || distinguishes numericPairs b10470 || distinguishes (singletonReturnSignature [32]) b10470) = true := by
  rw [baseline10470, Bool.true_or]

def b10471 : Bucket := ([7036, 388, 1571], [[9, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10471 : b10471.2.all (fun w => decide (numericShortKey w = b10471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10471 : (mixedCheck b10471 || distinguishes numericPairs b10471) = true := by
  rw [show mixedCheck b10471 = true from (numericMixedCheck_eq b10471).symm.trans (by decide +kernel : numericMixedCheck b10471 = true), Bool.true_or]

private theorem pass10471 : (mixedCheck b10471 || distinguishes numericPairs b10471 || distinguishes (singletonReturnSignature [32]) b10471) = true := by
  rw [baseline10471, Bool.true_or]

def b10472 : Bucket := ([7037, 400, 1655], [[10, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10472 : b10472.2.all (fun w => decide (numericShortKey w = b10472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10472 : (mixedCheck b10472 || distinguishes numericPairs b10472) = true := by
  rw [show mixedCheck b10472 = true from (numericMixedCheck_eq b10472).symm.trans (by decide +kernel : numericMixedCheck b10472 = true), Bool.true_or]

private theorem pass10472 : (mixedCheck b10472 || distinguishes numericPairs b10472 || distinguishes (singletonReturnSignature [32]) b10472) = true := by
  rw [baseline10472, Bool.true_or]

def b10473 : Bucket := ([7037, 401, 1658], [[11, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10473 : b10473.2.all (fun w => decide (numericShortKey w = b10473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10473 : (mixedCheck b10473 || distinguishes numericPairs b10473) = true := by
  rw [show mixedCheck b10473 = true from (numericMixedCheck_eq b10473).symm.trans (by decide +kernel : numericMixedCheck b10473 = true), Bool.true_or]

private theorem pass10473 : (mixedCheck b10473 || distinguishes numericPairs b10473 || distinguishes (singletonReturnSignature [32]) b10473) = true := by
  rw [baseline10473, Bool.true_or]

def b10474 : Bucket := ([7038, 404, 1700], [[11, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10474 : b10474.2.all (fun w => decide (numericShortKey w = b10474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10474 : (mixedCheck b10474 || distinguishes numericPairs b10474) = true := by
  rw [show mixedCheck b10474 = true from (numericMixedCheck_eq b10474).symm.trans (by decide +kernel : numericMixedCheck b10474 = true), Bool.true_or]

private theorem pass10474 : (mixedCheck b10474 || distinguishes numericPairs b10474 || distinguishes (singletonReturnSignature [32]) b10474) = true := by
  rw [baseline10474, Bool.true_or]

def b10475 : Bucket := ([7039, 381, 1502], [[9, 8, 5, 4, 3, 3, 2, 2, 1], [9, 8, 6, 4, 3, 2, 2, 2, 1]])

private theorem hs10475 : b10475.2.all (fun w => decide (numericShortKey w = b10475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10475 : (mixedCheck b10475 || distinguishes numericPairs b10475) = true := by
  rw [show mixedCheck b10475 = true from (numericMixedCheck_eq b10475).symm.trans (by decide +kernel : numericMixedCheck b10475 = true), Bool.true_or]

private theorem pass10475 : (mixedCheck b10475 || distinguishes numericPairs b10475 || distinguishes (singletonReturnSignature [32]) b10475) = true := by
  rw [baseline10475, Bool.true_or]

def b10476 : Bucket := ([7040, 386, 1567], [[9, 7, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs10476 : b10476.2.all (fun w => decide (numericShortKey w = b10476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10476 : (mixedCheck b10476 || distinguishes numericPairs b10476) = true := by
  rw [show mixedCheck b10476 = true from (numericMixedCheck_eq b10476).symm.trans (by decide +kernel : numericMixedCheck b10476 = true), Bool.true_or]

private theorem pass10476 : (mixedCheck b10476 || distinguishes numericPairs b10476 || distinguishes (singletonReturnSignature [32]) b10476) = true := by
  rw [baseline10476, Bool.true_or]

def b10477 : Bucket := ([7040, 395, 1619], [[10, 9, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10477 : b10477.2.all (fun w => decide (numericShortKey w = b10477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10477 : (mixedCheck b10477 || distinguishes numericPairs b10477) = true := by
  rw [show mixedCheck b10477 = true from (numericMixedCheck_eq b10477).symm.trans (by decide +kernel : numericMixedCheck b10477 = true), Bool.true_or]

private theorem pass10477 : (mixedCheck b10477 || distinguishes numericPairs b10477 || distinguishes (singletonReturnSignature [32]) b10477) = true := by
  rw [baseline10477, Bool.true_or]

def b10478 : Bucket := ([7043, 387, 1561], [[8, 7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10478 : b10478.2.all (fun w => decide (numericShortKey w = b10478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10478 : (mixedCheck b10478 || distinguishes numericPairs b10478) = true := by
  rw [show mixedCheck b10478 = true from (numericMixedCheck_eq b10478).symm.trans (by decide +kernel : numericMixedCheck b10478 = true), Bool.true_or]

private theorem pass10478 : (mixedCheck b10478 || distinguishes numericPairs b10478 || distinguishes (singletonReturnSignature [32]) b10478) = true := by
  rw [baseline10478, Bool.true_or]

def b10479 : Bucket := ([7043, 403, 1695], [[11, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10479 : b10479.2.all (fun w => decide (numericShortKey w = b10479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10479 : (mixedCheck b10479 || distinguishes numericPairs b10479) = true := by
  rw [show mixedCheck b10479 = true from (numericMixedCheck_eq b10479).symm.trans (by decide +kernel : numericMixedCheck b10479 = true), Bool.true_or]

private theorem pass10479 : (mixedCheck b10479 || distinguishes numericPairs b10479 || distinguishes (singletonReturnSignature [32]) b10479) = true := by
  rw [baseline10479, Bool.true_or]

def b10480 : Bucket := ([7044, 393, 1601], [[9, 8, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10480 : b10480.2.all (fun w => decide (numericShortKey w = b10480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10480 : (mixedCheck b10480 || distinguishes numericPairs b10480) = true := by
  rw [show mixedCheck b10480 = true from (numericMixedCheck_eq b10480).symm.trans (by decide +kernel : numericMixedCheck b10480 = true), Bool.true_or]

private theorem pass10480 : (mixedCheck b10480 || distinguishes numericPairs b10480 || distinguishes (singletonReturnSignature [32]) b10480) = true := by
  rw [baseline10480, Bool.true_or]

def b10481 : Bucket := ([7044, 395, 1640], [[10, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10481 : b10481.2.all (fun w => decide (numericShortKey w = b10481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10481 : (mixedCheck b10481 || distinguishes numericPairs b10481) = true := by
  rw [show mixedCheck b10481 = true from (numericMixedCheck_eq b10481).symm.trans (by decide +kernel : numericMixedCheck b10481 = true), Bool.true_or]

private theorem pass10481 : (mixedCheck b10481 || distinguishes numericPairs b10481 || distinguishes (singletonReturnSignature [32]) b10481) = true := by
  rw [baseline10481, Bool.true_or]

def b10482 : Bucket := ([7045, 390, 1604], [[9, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10482 : b10482.2.all (fun w => decide (numericShortKey w = b10482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10482 : (mixedCheck b10482 || distinguishes numericPairs b10482) = true := by
  rw [show mixedCheck b10482 = true from (numericMixedCheck_eq b10482).symm.trans (by decide +kernel : numericMixedCheck b10482 = true), Bool.true_or]

private theorem pass10482 : (mixedCheck b10482 || distinguishes numericPairs b10482 || distinguishes (singletonReturnSignature [32]) b10482) = true := by
  rw [baseline10482, Bool.true_or]

def b10483 : Bucket := ([7045, 400, 1675], [[10, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10483 : b10483.2.all (fun w => decide (numericShortKey w = b10483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10483 : (mixedCheck b10483 || distinguishes numericPairs b10483) = true := by
  rw [show mixedCheck b10483 = true from (numericMixedCheck_eq b10483).symm.trans (by decide +kernel : numericMixedCheck b10483 = true), Bool.true_or]

private theorem pass10483 : (mixedCheck b10483 || distinguishes numericPairs b10483 || distinguishes (singletonReturnSignature [32]) b10483) = true := by
  rw [baseline10483, Bool.true_or]

def b10484 : Bucket := ([7046, 402, 1662], [[9, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10484 : b10484.2.all (fun w => decide (numericShortKey w = b10484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10484 : (mixedCheck b10484 || distinguishes numericPairs b10484) = true := by
  rw [show mixedCheck b10484 = true from (numericMixedCheck_eq b10484).symm.trans (by decide +kernel : numericMixedCheck b10484 = true), Bool.true_or]

private theorem pass10484 : (mixedCheck b10484 || distinguishes numericPairs b10484 || distinguishes (singletonReturnSignature [32]) b10484) = true := by
  rw [baseline10484, Bool.true_or]

def b10485 : Bucket := ([7048, 398, 1661], [[11, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10485 : b10485.2.all (fun w => decide (numericShortKey w = b10485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10485 : (mixedCheck b10485 || distinguishes numericPairs b10485) = true := by
  rw [show mixedCheck b10485 = true from (numericMixedCheck_eq b10485).symm.trans (by decide +kernel : numericMixedCheck b10485 = true), Bool.true_or]

private theorem pass10485 : (mixedCheck b10485 || distinguishes numericPairs b10485 || distinguishes (singletonReturnSignature [32]) b10485) = true := by
  rw [baseline10485, Bool.true_or]

def b10486 : Bucket := ([7048, 399, 1667], [[10, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10486 : b10486.2.all (fun w => decide (numericShortKey w = b10486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10486 : (mixedCheck b10486 || distinguishes numericPairs b10486) = true := by
  rw [show mixedCheck b10486 = true from (numericMixedCheck_eq b10486).symm.trans (by decide +kernel : numericMixedCheck b10486 = true), Bool.true_or]

private theorem pass10486 : (mixedCheck b10486 || distinguishes numericPairs b10486 || distinguishes (singletonReturnSignature [32]) b10486) = true := by
  rw [baseline10486, Bool.true_or]

def b10487 : Bucket := ([7051, 390, 1601], [[10, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10487 : b10487.2.all (fun w => decide (numericShortKey w = b10487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10487 : (mixedCheck b10487 || distinguishes numericPairs b10487) = true := by
  rw [show mixedCheck b10487 = true from (numericMixedCheck_eq b10487).symm.trans (by decide +kernel : numericMixedCheck b10487 = true), Bool.true_or]

private theorem pass10487 : (mixedCheck b10487 || distinguishes numericPairs b10487 || distinguishes (singletonReturnSignature [32]) b10487) = true := by
  rw [baseline10487, Bool.true_or]

def b10488 : Bucket := ([7051, 397, 1627], [[9, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10488 : b10488.2.all (fun w => decide (numericShortKey w = b10488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10488 : (mixedCheck b10488 || distinguishes numericPairs b10488) = true := by
  rw [show mixedCheck b10488 = true from (numericMixedCheck_eq b10488).symm.trans (by decide +kernel : numericMixedCheck b10488 = true), Bool.true_or]

private theorem pass10488 : (mixedCheck b10488 || distinguishes numericPairs b10488 || distinguishes (singletonReturnSignature [32]) b10488) = true := by
  rw [baseline10488, Bool.true_or]

def b10489 : Bucket := ([7051, 403, 1695], [[11, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10489 : b10489.2.all (fun w => decide (numericShortKey w = b10489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10489 : (mixedCheck b10489 || distinguishes numericPairs b10489) = true := by
  rw [show mixedCheck b10489 = true from (numericMixedCheck_eq b10489).symm.trans (by decide +kernel : numericMixedCheck b10489 = true), Bool.true_or]

private theorem pass10489 : (mixedCheck b10489 || distinguishes numericPairs b10489 || distinguishes (singletonReturnSignature [32]) b10489) = true := by
  rw [baseline10489, Bool.true_or]

def b10490 : Bucket := ([7052, 385, 1565], [[9, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10490 : b10490.2.all (fun w => decide (numericShortKey w = b10490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10490 : (mixedCheck b10490 || distinguishes numericPairs b10490) = true := by
  rw [show mixedCheck b10490 = true from (numericMixedCheck_eq b10490).symm.trans (by decide +kernel : numericMixedCheck b10490 = true), Bool.true_or]

private theorem pass10490 : (mixedCheck b10490 || distinguishes numericPairs b10490 || distinguishes (singletonReturnSignature [32]) b10490) = true := by
  rw [baseline10490, Bool.true_or]

def b10491 : Bucket := ([7053, 403, 1698], [[11, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10491 : b10491.2.all (fun w => decide (numericShortKey w = b10491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10491 : (mixedCheck b10491 || distinguishes numericPairs b10491) = true := by
  rw [show mixedCheck b10491 = true from (numericMixedCheck_eq b10491).symm.trans (by decide +kernel : numericMixedCheck b10491 = true), Bool.true_or]

private theorem pass10491 : (mixedCheck b10491 || distinguishes numericPairs b10491 || distinguishes (singletonReturnSignature [32]) b10491) = true := by
  rw [baseline10491, Bool.true_or]

def b10492 : Bucket := ([7060, 403, 1697], [[10, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10492 : b10492.2.all (fun w => decide (numericShortKey w = b10492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10492 : (mixedCheck b10492 || distinguishes numericPairs b10492) = true := by
  rw [show mixedCheck b10492 = true from (numericMixedCheck_eq b10492).symm.trans (by decide +kernel : numericMixedCheck b10492 = true), Bool.true_or]

private theorem pass10492 : (mixedCheck b10492 || distinguishes numericPairs b10492 || distinguishes (singletonReturnSignature [32]) b10492) = true := by
  rw [baseline10492, Bool.true_or]

def b10493 : Bucket := ([7060, 405, 1705], [[11, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10493 : b10493.2.all (fun w => decide (numericShortKey w = b10493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10493 : (mixedCheck b10493 || distinguishes numericPairs b10493) = true := by
  rw [show mixedCheck b10493 = true from (numericMixedCheck_eq b10493).symm.trans (by decide +kernel : numericMixedCheck b10493 = true), Bool.true_or]

private theorem pass10493 : (mixedCheck b10493 || distinguishes numericPairs b10493 || distinguishes (singletonReturnSignature [32]) b10493) = true := by
  rw [baseline10493, Bool.true_or]

def b10494 : Bucket := ([7061, 399, 1655], [[10, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10494 : b10494.2.all (fun w => decide (numericShortKey w = b10494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10494 : (mixedCheck b10494 || distinguishes numericPairs b10494) = true := by
  rw [show mixedCheck b10494 = true from (numericMixedCheck_eq b10494).symm.trans (by decide +kernel : numericMixedCheck b10494 = true), Bool.true_or]

private theorem pass10494 : (mixedCheck b10494 || distinguishes numericPairs b10494 || distinguishes (singletonReturnSignature [32]) b10494) = true := by
  rw [baseline10494, Bool.true_or]

def b10495 : Bucket := ([7061, 408, 1726], [[11, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10495 : b10495.2.all (fun w => decide (numericShortKey w = b10495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10495 : (mixedCheck b10495 || distinguishes numericPairs b10495) = true := by
  rw [show mixedCheck b10495 = true from (numericMixedCheck_eq b10495).symm.trans (by decide +kernel : numericMixedCheck b10495 = true), Bool.true_or]

private theorem pass10495 : (mixedCheck b10495 || distinguishes numericPairs b10495 || distinguishes (singletonReturnSignature [32]) b10495) = true := by
  rw [baseline10495, Bool.true_or]

def chunk81 : List Bucket := [b10368, b10369, b10370, b10371, b10372, b10373, b10374, b10375, b10376, b10377, b10378, b10379, b10380, b10381, b10382, b10383, b10384, b10385, b10386, b10387, b10388, b10389, b10390, b10391, b10392, b10393, b10394, b10395, b10396, b10397, b10398, b10399, b10400, b10401, b10402, b10403, b10404, b10405, b10406, b10407, b10408, b10409, b10410, b10411, b10412, b10413, b10414, b10415, b10416, b10417, b10418, b10419, b10420, b10421, b10422, b10423, b10424, b10425, b10426, b10427, b10428, b10429, b10430, b10431, b10432, b10433, b10434, b10435, b10436, b10437, b10438, b10439, b10440, b10441, b10442, b10443, b10444, b10445, b10446, b10447, b10448, b10449, b10450, b10451, b10452, b10453, b10454, b10455, b10456, b10457, b10458, b10459, b10460, b10461, b10462, b10463, b10464, b10465, b10466, b10467, b10468, b10469, b10470, b10471, b10472, b10473, b10474, b10475, b10476, b10477, b10478, b10479, b10480, b10481, b10482, b10483, b10484, b10485, b10486, b10487, b10488, b10489, b10490, b10491, b10492, b10493, b10494, b10495]

theorem chunk81_checks : chunk81.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk81, List.all_cons, List.all_nil, Bool.true_and, pass10368, pass10369, pass10370, pass10371, pass10372, pass10373, pass10374, pass10375, pass10376, pass10377, pass10378, pass10379, pass10380, pass10381, pass10382, pass10383, pass10384, pass10385, pass10386, pass10387, pass10388, pass10389, pass10390, pass10391, pass10392, pass10393, pass10394, pass10395, pass10396, pass10397, pass10398, pass10399, pass10400, pass10401, pass10402, pass10403, pass10404, pass10405, pass10406, pass10407, pass10408, pass10409, pass10410, pass10411, pass10412, pass10413, pass10414, pass10415, pass10416, pass10417, pass10418, pass10419, pass10420, pass10421, pass10422, pass10423, pass10424, pass10425, pass10426, pass10427, pass10428, pass10429, pass10430, pass10431, pass10432, pass10433, pass10434, pass10435, pass10436, pass10437, pass10438, pass10439, pass10440, pass10441, pass10442, pass10443, pass10444, pass10445, pass10446, pass10447, pass10448, pass10449, pass10450, pass10451, pass10452, pass10453, pass10454, pass10455, pass10456, pass10457, pass10458, pass10459, pass10460, pass10461, pass10462, pass10463, pass10464, pass10465, pass10466, pass10467, pass10468, pass10469, pass10470, pass10471, pass10472, pass10473, pass10474, pass10475, pass10476, pass10477, pass10478, pass10479, pass10480, pass10481, pass10482, pass10483, pass10484, pass10485, pass10486, pass10487, pass10488, pass10489, pass10490, pass10491, pass10492, pass10493, pass10494, pass10495]

theorem chunk81_keys : chunk81.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk81, List.all_cons, List.all_nil, Bool.true_and, hs10368, hs10369, hs10370, hs10371, hs10372, hs10373, hs10374, hs10375, hs10376, hs10377, hs10378, hs10379, hs10380, hs10381, hs10382, hs10383, hs10384, hs10385, hs10386, hs10387, hs10388, hs10389, hs10390, hs10391, hs10392, hs10393, hs10394, hs10395, hs10396, hs10397, hs10398, hs10399, hs10400, hs10401, hs10402, hs10403, hs10404, hs10405, hs10406, hs10407, hs10408, hs10409, hs10410, hs10411, hs10412, hs10413, hs10414, hs10415, hs10416, hs10417, hs10418, hs10419, hs10420, hs10421, hs10422, hs10423, hs10424, hs10425, hs10426, hs10427, hs10428, hs10429, hs10430, hs10431, hs10432, hs10433, hs10434, hs10435, hs10436, hs10437, hs10438, hs10439, hs10440, hs10441, hs10442, hs10443, hs10444, hs10445, hs10446, hs10447, hs10448, hs10449, hs10450, hs10451, hs10452, hs10453, hs10454, hs10455, hs10456, hs10457, hs10458, hs10459, hs10460, hs10461, hs10462, hs10463, hs10464, hs10465, hs10466, hs10467, hs10468, hs10469, hs10470, hs10471, hs10472, hs10473, hs10474, hs10475, hs10476, hs10477, hs10478, hs10479, hs10480, hs10481, hs10482, hs10483, hs10484, hs10485, hs10486, hs10487, hs10488, hs10489, hs10490, hs10491, hs10492, hs10493, hs10494, hs10495]

end AllDiagrams.NumericCompact37
