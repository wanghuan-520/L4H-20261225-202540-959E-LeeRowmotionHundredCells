import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11392 : Bucket := ([7066, 403, 1643], [[10, 5, 5, 4, 4, 3, 2, 2, 2, 1], [10, 9, 6, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs11392 : b11392.2.all (fun w => decide (numericShortKey w = b11392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11392 : (mixedCheck b11392 || distinguishes numericPairs b11392) = true := by
  rw [show mixedCheck b11392 = true from (numericMixedCheck_eq b11392).symm.trans (by decide +kernel : numericMixedCheck b11392 = true), Bool.true_or]

private theorem pass11392 : (mixedCheck b11392 || distinguishes numericPairs b11392 || distinguishes area38Feature b11392) = true := by
  rw [baseline11392, Bool.true_or]

def b11393 : Bucket := ([7066, 420, 1779], [[10, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11393 : b11393.2.all (fun w => decide (numericShortKey w = b11393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11393 : (mixedCheck b11393 || distinguishes numericPairs b11393) = true := by
  rw [show mixedCheck b11393 = true from (numericMixedCheck_eq b11393).symm.trans (by decide +kernel : numericMixedCheck b11393 = true), Bool.true_or]

private theorem pass11393 : (mixedCheck b11393 || distinguishes numericPairs b11393 || distinguishes area38Feature b11393) = true := by
  rw [baseline11393, Bool.true_or]

def b11394 : Bucket := ([7067, 415, 1706], [[8, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11394 : b11394.2.all (fun w => decide (numericShortKey w = b11394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11394 : (mixedCheck b11394 || distinguishes numericPairs b11394) = true := by
  rw [show mixedCheck b11394 = true from (numericMixedCheck_eq b11394).symm.trans (by decide +kernel : numericMixedCheck b11394 = true), Bool.true_or]

private theorem pass11394 : (mixedCheck b11394 || distinguishes numericPairs b11394 || distinguishes area38Feature b11394) = true := by
  rw [baseline11394, Bool.true_or]

def b11395 : Bucket := ([7068, 396, 1555], [[8, 7, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs11395 : b11395.2.all (fun w => decide (numericShortKey w = b11395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11395 : (mixedCheck b11395 || distinguishes numericPairs b11395) = true := by
  rw [show mixedCheck b11395 = true from (numericMixedCheck_eq b11395).symm.trans (by decide +kernel : numericMixedCheck b11395 = true), Bool.true_or]

private theorem pass11395 : (mixedCheck b11395 || distinguishes numericPairs b11395 || distinguishes area38Feature b11395) = true := by
  rw [baseline11395, Bool.true_or]

def b11396 : Bucket := ([7068, 402, 1608], [[7, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11396 : b11396.2.all (fun w => decide (numericShortKey w = b11396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11396 : (mixedCheck b11396 || distinguishes numericPairs b11396) = true := by
  rw [show mixedCheck b11396 = true from (numericMixedCheck_eq b11396).symm.trans (by decide +kernel : numericMixedCheck b11396 = true), Bool.true_or]

private theorem pass11396 : (mixedCheck b11396 || distinguishes numericPairs b11396 || distinguishes area38Feature b11396) = true := by
  rw [baseline11396, Bool.true_or]

def b11397 : Bucket := ([7070, 389, 1532], [[8, 7, 5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs11397 : b11397.2.all (fun w => decide (numericShortKey w = b11397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11397 : (mixedCheck b11397 || distinguishes numericPairs b11397) = true := by
  rw [show mixedCheck b11397 = true from (numericMixedCheck_eq b11397).symm.trans (by decide +kernel : numericMixedCheck b11397 = true), Bool.true_or]

private theorem pass11397 : (mixedCheck b11397 || distinguishes numericPairs b11397 || distinguishes area38Feature b11397) = true := by
  rw [baseline11397, Bool.true_or]

def b11398 : Bucket := ([7070, 397, 1599], [[9, 7, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs11398 : b11398.2.all (fun w => decide (numericShortKey w = b11398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11398 : (mixedCheck b11398 || distinguishes numericPairs b11398) = true := by
  rw [show mixedCheck b11398 = true from (numericMixedCheck_eq b11398).symm.trans (by decide +kernel : numericMixedCheck b11398 = true), Bool.true_or]

private theorem pass11398 : (mixedCheck b11398 || distinguishes numericPairs b11398 || distinguishes area38Feature b11398) = true := by
  rw [baseline11398, Bool.true_or]

def b11399 : Bucket := ([7070, 406, 1630], [[9, 9, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs11399 : b11399.2.all (fun w => decide (numericShortKey w = b11399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11399 : (mixedCheck b11399 || distinguishes numericPairs b11399) = true := by
  rw [show mixedCheck b11399 = true from (numericMixedCheck_eq b11399).symm.trans (by decide +kernel : numericMixedCheck b11399 = true), Bool.true_or]

private theorem pass11399 : (mixedCheck b11399 || distinguishes numericPairs b11399 || distinguishes area38Feature b11399) = true := by
  rw [baseline11399, Bool.true_or]

def b11400 : Bucket := ([7070, 424, 1803], [[11, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11400 : b11400.2.all (fun w => decide (numericShortKey w = b11400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11400 : (mixedCheck b11400 || distinguishes numericPairs b11400) = true := by
  rw [show mixedCheck b11400 = true from (numericMixedCheck_eq b11400).symm.trans (by decide +kernel : numericMixedCheck b11400 = true), Bool.true_or]

private theorem pass11400 : (mixedCheck b11400 || distinguishes numericPairs b11400 || distinguishes area38Feature b11400) = true := by
  rw [baseline11400, Bool.true_or]

def b11401 : Bucket := ([7071, 408, 1693], [[10, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs11401 : b11401.2.all (fun w => decide (numericShortKey w = b11401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11401 : (mixedCheck b11401 || distinguishes numericPairs b11401) = true := by
  rw [show mixedCheck b11401 = true from (numericMixedCheck_eq b11401).symm.trans (by decide +kernel : numericMixedCheck b11401 = true), Bool.true_or]

private theorem pass11401 : (mixedCheck b11401 || distinguishes numericPairs b11401 || distinguishes area38Feature b11401) = true := by
  rw [baseline11401, Bool.true_or]

def b11402 : Bucket := ([7071, 433, 1849], [[12, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11402 : b11402.2.all (fun w => decide (numericShortKey w = b11402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11402 : (mixedCheck b11402 || distinguishes numericPairs b11402) = true := by
  rw [show mixedCheck b11402 = true from (numericMixedCheck_eq b11402).symm.trans (by decide +kernel : numericMixedCheck b11402 = true), Bool.true_or]

private theorem pass11402 : (mixedCheck b11402 || distinguishes numericPairs b11402 || distinguishes area38Feature b11402) = true := by
  rw [baseline11402, Bool.true_or]

def b11403 : Bucket := ([7071, 435, 1855], [[13, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11403 : b11403.2.all (fun w => decide (numericShortKey w = b11403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11403 : (mixedCheck b11403 || distinguishes numericPairs b11403) = true := by
  rw [show mixedCheck b11403 = true from (numericMixedCheck_eq b11403).symm.trans (by decide +kernel : numericMixedCheck b11403 = true), Bool.true_or]

private theorem pass11403 : (mixedCheck b11403 || distinguishes numericPairs b11403 || distinguishes area38Feature b11403) = true := by
  rw [baseline11403, Bool.true_or]

def b11404 : Bucket := ([7073, 399, 1598], [[7, 7, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11404 : b11404.2.all (fun w => decide (numericShortKey w = b11404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11404 : (mixedCheck b11404 || distinguishes numericPairs b11404) = true := by
  rw [show mixedCheck b11404 = true from (numericMixedCheck_eq b11404).symm.trans (by decide +kernel : numericMixedCheck b11404 = true), Bool.true_or]

private theorem pass11404 : (mixedCheck b11404 || distinguishes numericPairs b11404 || distinguishes area38Feature b11404) = true := by
  rw [baseline11404, Bool.true_or]

def b11405 : Bucket := ([7073, 413, 1685], [[9, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11405 : b11405.2.all (fun w => decide (numericShortKey w = b11405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11405 : (mixedCheck b11405 || distinguishes numericPairs b11405) = true := by
  rw [show mixedCheck b11405 = true from (numericMixedCheck_eq b11405).symm.trans (by decide +kernel : numericMixedCheck b11405 = true), Bool.true_or]

private theorem pass11405 : (mixedCheck b11405 || distinguishes numericPairs b11405 || distinguishes area38Feature b11405) = true := by
  rw [baseline11405, Bool.true_or]

def b11406 : Bucket := ([7073, 414, 1727], [[10, 7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11406 : b11406.2.all (fun w => decide (numericShortKey w = b11406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11406 : (mixedCheck b11406 || distinguishes numericPairs b11406) = true := by
  rw [show mixedCheck b11406 = true from (numericMixedCheck_eq b11406).symm.trans (by decide +kernel : numericMixedCheck b11406 = true), Bool.true_or]

private theorem pass11406 : (mixedCheck b11406 || distinguishes numericPairs b11406 || distinguishes area38Feature b11406) = true := by
  rw [baseline11406, Bool.true_or]

def b11407 : Bucket := ([7074, 391, 1538], [[8, 7, 6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs11407 : b11407.2.all (fun w => decide (numericShortKey w = b11407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11407 : (mixedCheck b11407 || distinguishes numericPairs b11407) = true := by
  rw [show mixedCheck b11407 = true from (numericMixedCheck_eq b11407).symm.trans (by decide +kernel : numericMixedCheck b11407 = true), Bool.true_or]

private theorem pass11407 : (mixedCheck b11407 || distinguishes numericPairs b11407 || distinguishes area38Feature b11407) = true := by
  rw [baseline11407, Bool.true_or]

def b11408 : Bucket := ([7075, 402, 1648], [[9, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11408 : b11408.2.all (fun w => decide (numericShortKey w = b11408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11408 : (mixedCheck b11408 || distinguishes numericPairs b11408) = true := by
  rw [show mixedCheck b11408 = true from (numericMixedCheck_eq b11408).symm.trans (by decide +kernel : numericMixedCheck b11408 = true), Bool.true_or]

private theorem pass11408 : (mixedCheck b11408 || distinguishes numericPairs b11408 || distinguishes area38Feature b11408) = true := by
  rw [baseline11408, Bool.true_or]

def b11409 : Bucket := ([7075, 412, 1676], [[8, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11409 : b11409.2.all (fun w => decide (numericShortKey w = b11409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11409 : (mixedCheck b11409 || distinguishes numericPairs b11409) = true := by
  rw [show mixedCheck b11409 = true from (numericMixedCheck_eq b11409).symm.trans (by decide +kernel : numericMixedCheck b11409 = true), Bool.true_or]

private theorem pass11409 : (mixedCheck b11409 || distinguishes numericPairs b11409 || distinguishes area38Feature b11409) = true := by
  rw [baseline11409, Bool.true_or]

def b11410 : Bucket := ([7076, 403, 1614], [[9, 7, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs11410 : b11410.2.all (fun w => decide (numericShortKey w = b11410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11410 : (mixedCheck b11410 || distinguishes numericPairs b11410) = true := by
  rw [show mixedCheck b11410 = true from (numericMixedCheck_eq b11410).symm.trans (by decide +kernel : numericMixedCheck b11410 = true), Bool.true_or]

private theorem pass11410 : (mixedCheck b11410 || distinguishes numericPairs b11410 || distinguishes area38Feature b11410) = true := by
  rw [baseline11410, Bool.true_or]

def b11411 : Bucket := ([7076, 408, 1670], [[8, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11411 : b11411.2.all (fun w => decide (numericShortKey w = b11411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11411 : (mixedCheck b11411 || distinguishes numericPairs b11411) = true := by
  rw [show mixedCheck b11411 = true from (numericMixedCheck_eq b11411).symm.trans (by decide +kernel : numericMixedCheck b11411 = true), Bool.true_or]

private theorem pass11411 : (mixedCheck b11411 || distinguishes numericPairs b11411 || distinguishes area38Feature b11411) = true := by
  rw [baseline11411, Bool.true_or]

def b11412 : Bucket := ([7076, 417, 1709], [[10, 10, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11412 : b11412.2.all (fun w => decide (numericShortKey w = b11412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11412 : (mixedCheck b11412 || distinguishes numericPairs b11412) = true := by
  rw [show mixedCheck b11412 = true from (numericMixedCheck_eq b11412).symm.trans (by decide +kernel : numericMixedCheck b11412 = true), Bool.true_or]

private theorem pass11412 : (mixedCheck b11412 || distinguishes numericPairs b11412 || distinguishes area38Feature b11412) = true := by
  rw [baseline11412, Bool.true_or]

def b11413 : Bucket := ([7077, 404, 1659], [[10, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs11413 : b11413.2.all (fun w => decide (numericShortKey w = b11413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11413 : (mixedCheck b11413 || distinguishes numericPairs b11413) = true := by
  rw [show mixedCheck b11413 = true from (numericMixedCheck_eq b11413).symm.trans (by decide +kernel : numericMixedCheck b11413 = true), Bool.true_or]

private theorem pass11413 : (mixedCheck b11413 || distinguishes numericPairs b11413 || distinguishes area38Feature b11413) = true := by
  rw [baseline11413, Bool.true_or]

def b11414 : Bucket := ([7077, 430, 1806], [[11, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11414 : b11414.2.all (fun w => decide (numericShortKey w = b11414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11414 : (mixedCheck b11414 || distinguishes numericPairs b11414) = true := by
  rw [show mixedCheck b11414 = true from (numericMixedCheck_eq b11414).symm.trans (by decide +kernel : numericMixedCheck b11414 = true), Bool.true_or]

private theorem pass11414 : (mixedCheck b11414 || distinguishes numericPairs b11414 || distinguishes area38Feature b11414) = true := by
  rw [baseline11414, Bool.true_or]

def b11415 : Bucket := ([7078, 414, 1730], [[11, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11415 : b11415.2.all (fun w => decide (numericShortKey w = b11415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11415 : (mixedCheck b11415 || distinguishes numericPairs b11415) = true := by
  rw [show mixedCheck b11415 = true from (numericMixedCheck_eq b11415).symm.trans (by decide +kernel : numericMixedCheck b11415 = true), Bool.true_or]

private theorem pass11415 : (mixedCheck b11415 || distinguishes numericPairs b11415 || distinguishes area38Feature b11415) = true := by
  rw [baseline11415, Bool.true_or]

def b11416 : Bucket := ([7079, 412, 1672], [[8, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11416 : b11416.2.all (fun w => decide (numericShortKey w = b11416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11416 : (mixedCheck b11416 || distinguishes numericPairs b11416) = true := by
  rw [show mixedCheck b11416 = true from (numericMixedCheck_eq b11416).symm.trans (by decide +kernel : numericMixedCheck b11416 = true), Bool.true_or]

private theorem pass11416 : (mixedCheck b11416 || distinguishes numericPairs b11416 || distinguishes area38Feature b11416) = true := by
  rw [baseline11416, Bool.true_or]

def b11417 : Bucket := ([7079, 418, 1737], [[9, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11417 : b11417.2.all (fun w => decide (numericShortKey w = b11417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11417 : (mixedCheck b11417 || distinguishes numericPairs b11417) = true := by
  rw [show mixedCheck b11417 = true from (numericMixedCheck_eq b11417).symm.trans (by decide +kernel : numericMixedCheck b11417 = true), Bool.true_or]

private theorem pass11417 : (mixedCheck b11417 || distinguishes numericPairs b11417 || distinguishes area38Feature b11417) = true := by
  rw [baseline11417, Bool.true_or]

def b11418 : Bucket := ([7079, 422, 1791], [[11, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11418 : b11418.2.all (fun w => decide (numericShortKey w = b11418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11418 : (mixedCheck b11418 || distinguishes numericPairs b11418) = true := by
  rw [show mixedCheck b11418 = true from (numericMixedCheck_eq b11418).symm.trans (by decide +kernel : numericMixedCheck b11418 = true), Bool.true_or]

private theorem pass11418 : (mixedCheck b11418 || distinguishes numericPairs b11418 || distinguishes area38Feature b11418) = true := by
  rw [baseline11418, Bool.true_or]

def b11419 : Bucket := ([7080, 424, 1764], [[10, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11419 : b11419.2.all (fun w => decide (numericShortKey w = b11419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11419 : (mixedCheck b11419 || distinguishes numericPairs b11419) = true := by
  rw [show mixedCheck b11419 = true from (numericMixedCheck_eq b11419).symm.trans (by decide +kernel : numericMixedCheck b11419 = true), Bool.true_or]

private theorem pass11419 : (mixedCheck b11419 || distinguishes numericPairs b11419 || distinguishes area38Feature b11419) = true := by
  rw [baseline11419, Bool.true_or]

def b11420 : Bucket := ([7081, 396, 1563], [[8, 7, 6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs11420 : b11420.2.all (fun w => decide (numericShortKey w = b11420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11420 : (mixedCheck b11420 || distinguishes numericPairs b11420) = true := by
  rw [show mixedCheck b11420 = true from (numericMixedCheck_eq b11420).symm.trans (by decide +kernel : numericMixedCheck b11420 = true), Bool.true_or]

private theorem pass11420 : (mixedCheck b11420 || distinguishes numericPairs b11420 || distinguishes area38Feature b11420) = true := by
  rw [baseline11420, Bool.true_or]

def b11421 : Bucket := ([7081, 407, 1667], [[10, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11421 : b11421.2.all (fun w => decide (numericShortKey w = b11421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11421 : (mixedCheck b11421 || distinguishes numericPairs b11421) = true := by
  rw [show mixedCheck b11421 = true from (numericMixedCheck_eq b11421).symm.trans (by decide +kernel : numericMixedCheck b11421 = true), Bool.true_or]

private theorem pass11421 : (mixedCheck b11421 || distinguishes numericPairs b11421 || distinguishes area38Feature b11421) = true := by
  rw [baseline11421, Bool.true_or]

def b11422 : Bucket := ([7081, 409, 1667], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11422 : b11422.2.all (fun w => decide (numericShortKey w = b11422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11422 : (mixedCheck b11422 || distinguishes numericPairs b11422) = true := by
  rw [show mixedCheck b11422 = true from (numericMixedCheck_eq b11422).symm.trans (by decide +kernel : numericMixedCheck b11422 = true), Bool.true_or]

private theorem pass11422 : (mixedCheck b11422 || distinguishes numericPairs b11422 || distinguishes area38Feature b11422) = true := by
  rw [baseline11422, Bool.true_or]

def b11423 : Bucket := ([7081, 432, 1855], [[12, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11423 : b11423.2.all (fun w => decide (numericShortKey w = b11423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11423 : (mixedCheck b11423 || distinguishes numericPairs b11423) = true := by
  rw [show mixedCheck b11423 = true from (numericMixedCheck_eq b11423).symm.trans (by decide +kernel : numericMixedCheck b11423 = true), Bool.true_or]

private theorem pass11423 : (mixedCheck b11423 || distinguishes numericPairs b11423 || distinguishes area38Feature b11423) = true := by
  rw [baseline11423, Bool.true_or]

def b11424 : Bucket := ([7081, 433, 1859], [[13, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11424 : b11424.2.all (fun w => decide (numericShortKey w = b11424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11424 : (mixedCheck b11424 || distinguishes numericPairs b11424) = true := by
  rw [show mixedCheck b11424 = true from (numericMixedCheck_eq b11424).symm.trans (by decide +kernel : numericMixedCheck b11424 = true), Bool.true_or]

private theorem pass11424 : (mixedCheck b11424 || distinguishes numericPairs b11424 || distinguishes area38Feature b11424) = true := by
  rw [baseline11424, Bool.true_or]

def b11425 : Bucket := ([7082, 394, 1572], [[8, 6, 6, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11425 : b11425.2.all (fun w => decide (numericShortKey w = b11425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11425 : (mixedCheck b11425 || distinguishes numericPairs b11425) = true := by
  rw [show mixedCheck b11425 = true from (numericMixedCheck_eq b11425).symm.trans (by decide +kernel : numericMixedCheck b11425 = true), Bool.true_or]

private theorem pass11425 : (mixedCheck b11425 || distinguishes numericPairs b11425 || distinguishes area38Feature b11425) = true := by
  rw [baseline11425, Bool.true_or]

def b11426 : Bucket := ([7083, 400, 1605], [[8, 7, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11426 : b11426.2.all (fun w => decide (numericShortKey w = b11426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11426 : (mixedCheck b11426 || distinguishes numericPairs b11426) = true := by
  rw [show mixedCheck b11426 = true from (numericMixedCheck_eq b11426).symm.trans (by decide +kernel : numericMixedCheck b11426 = true), Bool.true_or]

private theorem pass11426 : (mixedCheck b11426 || distinguishes numericPairs b11426 || distinguishes area38Feature b11426) = true := by
  rw [baseline11426, Bool.true_or]

def b11427 : Bucket := ([7083, 423, 1780], [[11, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11427 : b11427.2.all (fun w => decide (numericShortKey w = b11427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11427 : (mixedCheck b11427 || distinguishes numericPairs b11427) = true := by
  rw [show mixedCheck b11427 = true from (numericMixedCheck_eq b11427).symm.trans (by decide +kernel : numericMixedCheck b11427 = true), Bool.true_or]

private theorem pass11427 : (mixedCheck b11427 || distinguishes numericPairs b11427 || distinguishes area38Feature b11427) = true := by
  rw [baseline11427, Bool.true_or]

def b11428 : Bucket := ([7084, 401, 1610], [[8, 7, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11428 : b11428.2.all (fun w => decide (numericShortKey w = b11428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11428 : (mixedCheck b11428 || distinguishes numericPairs b11428) = true := by
  rw [show mixedCheck b11428 = true from (numericMixedCheck_eq b11428).symm.trans (by decide +kernel : numericMixedCheck b11428 = true), Bool.true_or]

private theorem pass11428 : (mixedCheck b11428 || distinguishes numericPairs b11428 || distinguishes area38Feature b11428) = true := by
  rw [baseline11428, Bool.true_or]

def b11429 : Bucket := ([7084, 403, 1628], [[8, 7, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11429 : b11429.2.all (fun w => decide (numericShortKey w = b11429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11429 : (mixedCheck b11429 || distinguishes numericPairs b11429) = true := by
  rw [show mixedCheck b11429 = true from (numericMixedCheck_eq b11429).symm.trans (by decide +kernel : numericMixedCheck b11429 = true), Bool.true_or]

private theorem pass11429 : (mixedCheck b11429 || distinguishes numericPairs b11429 || distinguishes area38Feature b11429) = true := by
  rw [baseline11429, Bool.true_or]

def b11430 : Bucket := ([7084, 413, 1732], [[11, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11430 : b11430.2.all (fun w => decide (numericShortKey w = b11430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11430 : (mixedCheck b11430 || distinguishes numericPairs b11430) = true := by
  rw [show mixedCheck b11430 = true from (numericMixedCheck_eq b11430).symm.trans (by decide +kernel : numericMixedCheck b11430 = true), Bool.true_or]

private theorem pass11430 : (mixedCheck b11430 || distinguishes numericPairs b11430 || distinguishes area38Feature b11430) = true := by
  rw [baseline11430, Bool.true_or]

def b11431 : Bucket := ([7085, 427, 1792], [[11, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11431 : b11431.2.all (fun w => decide (numericShortKey w = b11431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11431 : (mixedCheck b11431 || distinguishes numericPairs b11431) = true := by
  rw [show mixedCheck b11431 = true from (numericMixedCheck_eq b11431).symm.trans (by decide +kernel : numericMixedCheck b11431 = true), Bool.true_or]

private theorem pass11431 : (mixedCheck b11431 || distinguishes numericPairs b11431 || distinguishes area38Feature b11431) = true := by
  rw [baseline11431, Bool.true_or]

def b11432 : Bucket := ([7086, 395, 1573], [[9, 6, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs11432 : b11432.2.all (fun w => decide (numericShortKey w = b11432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11432 : (mixedCheck b11432 || distinguishes numericPairs b11432) = true := by
  rw [show mixedCheck b11432 = true from (numericMixedCheck_eq b11432).symm.trans (by decide +kernel : numericMixedCheck b11432 = true), Bool.true_or]

private theorem pass11432 : (mixedCheck b11432 || distinguishes numericPairs b11432 || distinguishes area38Feature b11432) = true := by
  rw [baseline11432, Bool.true_or]

def b11433 : Bucket := ([7088, 416, 1737], [[10, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11433 : b11433.2.all (fun w => decide (numericShortKey w = b11433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11433 : (mixedCheck b11433 || distinguishes numericPairs b11433) = true := by
  rw [show mixedCheck b11433 = true from (numericMixedCheck_eq b11433).symm.trans (by decide +kernel : numericMixedCheck b11433 = true), Bool.true_or]

private theorem pass11433 : (mixedCheck b11433 || distinguishes numericPairs b11433 || distinguishes area38Feature b11433) = true := by
  rw [baseline11433, Bool.true_or]

def b11434 : Bucket := ([7090, 388, 1525], [[9, 6, 5, 5, 4, 3, 3, 2, 1], [9, 8, 7, 5, 4, 2, 1, 1, 1]])

private theorem hs11434 : b11434.2.all (fun w => decide (numericShortKey w = b11434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11434 : (mixedCheck b11434 || distinguishes numericPairs b11434) = true := by
  rw [show mixedCheck b11434 = true from (numericMixedCheck_eq b11434).symm.trans (by decide +kernel : numericMixedCheck b11434 = true), Bool.true_or]

private theorem pass11434 : (mixedCheck b11434 || distinguishes numericPairs b11434 || distinguishes area38Feature b11434) = true := by
  rw [baseline11434, Bool.true_or]

def b11435 : Bucket := ([7090, 423, 1766], [[10, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11435 : b11435.2.all (fun w => decide (numericShortKey w = b11435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11435 : (mixedCheck b11435 || distinguishes numericPairs b11435) = true := by
  rw [show mixedCheck b11435 = true from (numericMixedCheck_eq b11435).symm.trans (by decide +kernel : numericMixedCheck b11435 = true), Bool.true_or]

private theorem pass11435 : (mixedCheck b11435 || distinguishes numericPairs b11435 || distinguishes area38Feature b11435) = true := by
  rw [baseline11435, Bool.true_or]

def b11436 : Bucket := ([7091, 412, 1724], [[10, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11436 : b11436.2.all (fun w => decide (numericShortKey w = b11436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11436 : (mixedCheck b11436 || distinguishes numericPairs b11436) = true := by
  rw [show mixedCheck b11436 = true from (numericMixedCheck_eq b11436).symm.trans (by decide +kernel : numericMixedCheck b11436 = true), Bool.true_or]

private theorem pass11436 : (mixedCheck b11436 || distinguishes numericPairs b11436 || distinguishes area38Feature b11436) = true := by
  rw [baseline11436, Bool.true_or]

def b11437 : Bucket := ([7091, 414, 1724], [[10, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11437 : b11437.2.all (fun w => decide (numericShortKey w = b11437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11437 : (mixedCheck b11437 || distinguishes numericPairs b11437) = true := by
  rw [show mixedCheck b11437 = true from (numericMixedCheck_eq b11437).symm.trans (by decide +kernel : numericMixedCheck b11437 = true), Bool.true_or]

private theorem pass11437 : (mixedCheck b11437 || distinguishes numericPairs b11437 || distinguishes area38Feature b11437) = true := by
  rw [baseline11437, Bool.true_or]

def b11438 : Bucket := ([7091, 425, 1796], [[10, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11438 : b11438.2.all (fun w => decide (numericShortKey w = b11438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11438 : (mixedCheck b11438 || distinguishes numericPairs b11438) = true := by
  rw [show mixedCheck b11438 = true from (numericMixedCheck_eq b11438).symm.trans (by decide +kernel : numericMixedCheck b11438 = true), Bool.true_or]

private theorem pass11438 : (mixedCheck b11438 || distinguishes numericPairs b11438 || distinguishes area38Feature b11438) = true := by
  rw [baseline11438, Bool.true_or]

def b11439 : Bucket := ([7092, 420, 1725], [[9, 8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11439 : b11439.2.all (fun w => decide (numericShortKey w = b11439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11439 : (mixedCheck b11439 || distinguishes numericPairs b11439) = true := by
  rw [show mixedCheck b11439 = true from (numericMixedCheck_eq b11439).symm.trans (by decide +kernel : numericMixedCheck b11439 = true), Bool.true_or]

private theorem pass11439 : (mixedCheck b11439 || distinguishes numericPairs b11439 || distinguishes area38Feature b11439) = true := by
  rw [baseline11439, Bool.true_or]

def b11440 : Bucket := ([7094, 430, 1836], [[12, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11440 : b11440.2.all (fun w => decide (numericShortKey w = b11440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11440 : (mixedCheck b11440 || distinguishes numericPairs b11440) = true := by
  rw [show mixedCheck b11440 = true from (numericMixedCheck_eq b11440).symm.trans (by decide +kernel : numericMixedCheck b11440 = true), Bool.true_or]

private theorem pass11440 : (mixedCheck b11440 || distinguishes numericPairs b11440 || distinguishes area38Feature b11440) = true := by
  rw [baseline11440, Bool.true_or]

def b11441 : Bucket := ([7095, 410, 1702], [[9, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11441 : b11441.2.all (fun w => decide (numericShortKey w = b11441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11441 : (mixedCheck b11441 || distinguishes numericPairs b11441) = true := by
  rw [show mixedCheck b11441 = true from (numericMixedCheck_eq b11441).symm.trans (by decide +kernel : numericMixedCheck b11441 = true), Bool.true_or]

private theorem pass11441 : (mixedCheck b11441 || distinguishes numericPairs b11441 || distinguishes area38Feature b11441) = true := by
  rw [baseline11441, Bool.true_or]

def b11442 : Bucket := ([7095, 414, 1705], [[10, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11442 : b11442.2.all (fun w => decide (numericShortKey w = b11442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11442 : (mixedCheck b11442 || distinguishes numericPairs b11442) = true := by
  rw [show mixedCheck b11442 = true from (numericMixedCheck_eq b11442).symm.trans (by decide +kernel : numericMixedCheck b11442 = true), Bool.true_or]

private theorem pass11442 : (mixedCheck b11442 || distinguishes numericPairs b11442 || distinguishes area38Feature b11442) = true := by
  rw [baseline11442, Bool.true_or]

def b11443 : Bucket := ([7096, 408, 1665], [[8, 7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11443 : b11443.2.all (fun w => decide (numericShortKey w = b11443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11443 : (mixedCheck b11443 || distinguishes numericPairs b11443) = true := by
  rw [show mixedCheck b11443 = true from (numericMixedCheck_eq b11443).symm.trans (by decide +kernel : numericMixedCheck b11443 = true), Bool.true_or]

private theorem pass11443 : (mixedCheck b11443 || distinguishes numericPairs b11443 || distinguishes area38Feature b11443) = true := by
  rw [baseline11443, Bool.true_or]

def b11444 : Bucket := ([7096, 430, 1852], [[12, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11444 : b11444.2.all (fun w => decide (numericShortKey w = b11444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11444 : (mixedCheck b11444 || distinguishes numericPairs b11444) = true := by
  rw [show mixedCheck b11444 = true from (numericMixedCheck_eq b11444).symm.trans (by decide +kernel : numericMixedCheck b11444 = true), Bool.true_or]

private theorem pass11444 : (mixedCheck b11444 || distinguishes numericPairs b11444 || distinguishes area38Feature b11444) = true := by
  rw [baseline11444, Bool.true_or]

def b11445 : Bucket := ([7096, 431, 1842], [[12, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11445 : b11445.2.all (fun w => decide (numericShortKey w = b11445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11445 : (mixedCheck b11445 || distinguishes numericPairs b11445) = true := by
  rw [show mixedCheck b11445 = true from (numericMixedCheck_eq b11445).symm.trans (by decide +kernel : numericMixedCheck b11445 = true), Bool.true_or]

private theorem pass11445 : (mixedCheck b11445 || distinguishes numericPairs b11445 || distinguishes area38Feature b11445) = true := by
  rw [baseline11445, Bool.true_or]

def b11446 : Bucket := ([7098, 414, 1695], [[9, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11446 : b11446.2.all (fun w => decide (numericShortKey w = b11446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11446 : (mixedCheck b11446 || distinguishes numericPairs b11446) = true := by
  rw [show mixedCheck b11446 = true from (numericMixedCheck_eq b11446).symm.trans (by decide +kernel : numericMixedCheck b11446 = true), Bool.true_or]

private theorem pass11446 : (mixedCheck b11446 || distinguishes numericPairs b11446 || distinguishes area38Feature b11446) = true := by
  rw [baseline11446, Bool.true_or]

def b11447 : Bucket := ([7099, 408, 1653], [[8, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11447 : b11447.2.all (fun w => decide (numericShortKey w = b11447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11447 : (mixedCheck b11447 || distinguishes numericPairs b11447) = true := by
  rw [show mixedCheck b11447 = true from (numericMixedCheck_eq b11447).symm.trans (by decide +kernel : numericMixedCheck b11447 = true), Bool.true_or]

private theorem pass11447 : (mixedCheck b11447 || distinguishes numericPairs b11447 || distinguishes area38Feature b11447) = true := by
  rw [baseline11447, Bool.true_or]

def b11448 : Bucket := ([7100, 398, 1584], [[8, 8, 6, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs11448 : b11448.2.all (fun w => decide (numericShortKey w = b11448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11448 : (mixedCheck b11448 || distinguishes numericPairs b11448) = true := by
  rw [show mixedCheck b11448 = true from (numericMixedCheck_eq b11448).symm.trans (by decide +kernel : numericMixedCheck b11448 = true), Bool.true_or]

private theorem pass11448 : (mixedCheck b11448 || distinguishes numericPairs b11448 || distinguishes area38Feature b11448) = true := by
  rw [baseline11448, Bool.true_or]

def b11449 : Bucket := ([7100, 402, 1632], [[9, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11449 : b11449.2.all (fun w => decide (numericShortKey w = b11449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11449 : (mixedCheck b11449 || distinguishes numericPairs b11449) = true := by
  rw [show mixedCheck b11449 = true from (numericMixedCheck_eq b11449).symm.trans (by decide +kernel : numericMixedCheck b11449 = true), Bool.true_or]

private theorem pass11449 : (mixedCheck b11449 || distinguishes numericPairs b11449 || distinguishes area38Feature b11449) = true := by
  rw [baseline11449, Bool.true_or]

def b11450 : Bucket := ([7101, 394, 1564], [[8, 8, 6, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs11450 : b11450.2.all (fun w => decide (numericShortKey w = b11450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11450 : (mixedCheck b11450 || distinguishes numericPairs b11450) = true := by
  rw [show mixedCheck b11450 = true from (numericMixedCheck_eq b11450).symm.trans (by decide +kernel : numericMixedCheck b11450 = true), Bool.true_or]

private theorem pass11450 : (mixedCheck b11450 || distinguishes numericPairs b11450 || distinguishes area38Feature b11450) = true := by
  rw [baseline11450, Bool.true_or]

def b11451 : Bucket := ([7102, 415, 1698], [[8, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11451 : b11451.2.all (fun w => decide (numericShortKey w = b11451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11451 : (mixedCheck b11451 || distinguishes numericPairs b11451) = true := by
  rw [show mixedCheck b11451 = true from (numericMixedCheck_eq b11451).symm.trans (by decide +kernel : numericMixedCheck b11451 = true), Bool.true_or]

private theorem pass11451 : (mixedCheck b11451 || distinguishes numericPairs b11451 || distinguishes area38Feature b11451) = true := by
  rw [baseline11451, Bool.true_or]

def b11452 : Bucket := ([7102, 425, 1810], [[11, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11452 : b11452.2.all (fun w => decide (numericShortKey w = b11452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11452 : (mixedCheck b11452 || distinguishes numericPairs b11452) = true := by
  rw [show mixedCheck b11452 = true from (numericMixedCheck_eq b11452).symm.trans (by decide +kernel : numericMixedCheck b11452 = true), Bool.true_or]

private theorem pass11452 : (mixedCheck b11452 || distinguishes numericPairs b11452 || distinguishes area38Feature b11452) = true := by
  rw [baseline11452, Bool.true_or]

def b11453 : Bucket := ([7105, 390, 1551], [[9, 7, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs11453 : b11453.2.all (fun w => decide (numericShortKey w = b11453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11453 : (mixedCheck b11453 || distinguishes numericPairs b11453) = true := by
  rw [show mixedCheck b11453 = true from (numericMixedCheck_eq b11453).symm.trans (by decide +kernel : numericMixedCheck b11453 = true), Bool.true_or]

private theorem pass11453 : (mixedCheck b11453 || distinguishes numericPairs b11453 || distinguishes area38Feature b11453) = true := by
  rw [baseline11453, Bool.true_or]

def b11454 : Bucket := ([7106, 407, 1684], [[9, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11454 : b11454.2.all (fun w => decide (numericShortKey w = b11454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11454 : (mixedCheck b11454 || distinguishes numericPairs b11454) = true := by
  rw [show mixedCheck b11454 = true from (numericMixedCheck_eq b11454).symm.trans (by decide +kernel : numericMixedCheck b11454 = true), Bool.true_or]

private theorem pass11454 : (mixedCheck b11454 || distinguishes numericPairs b11454 || distinguishes area38Feature b11454) = true := by
  rw [baseline11454, Bool.true_or]

def b11455 : Bucket := ([7106, 409, 1655], [[7, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11455 : b11455.2.all (fun w => decide (numericShortKey w = b11455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11455 : (mixedCheck b11455 || distinguishes numericPairs b11455) = true := by
  rw [show mixedCheck b11455 = true from (numericMixedCheck_eq b11455).symm.trans (by decide +kernel : numericMixedCheck b11455 = true), Bool.true_or]

private theorem pass11455 : (mixedCheck b11455 || distinguishes numericPairs b11455 || distinguishes area38Feature b11455) = true := by
  rw [baseline11455, Bool.true_or]

def b11456 : Bucket := ([7106, 431, 1860], [[12, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11456 : b11456.2.all (fun w => decide (numericShortKey w = b11456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11456 : (mixedCheck b11456 || distinguishes numericPairs b11456) = true := by
  rw [show mixedCheck b11456 = true from (numericMixedCheck_eq b11456).symm.trans (by decide +kernel : numericMixedCheck b11456 = true), Bool.true_or]

private theorem pass11456 : (mixedCheck b11456 || distinguishes numericPairs b11456 || distinguishes area38Feature b11456) = true := by
  rw [baseline11456, Bool.true_or]

def b11457 : Bucket := ([7108, 393, 1570], [[9, 7, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs11457 : b11457.2.all (fun w => decide (numericShortKey w = b11457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11457 : (mixedCheck b11457 || distinguishes numericPairs b11457) = true := by
  rw [show mixedCheck b11457 = true from (numericMixedCheck_eq b11457).symm.trans (by decide +kernel : numericMixedCheck b11457 = true), Bool.true_or]

private theorem pass11457 : (mixedCheck b11457 || distinguishes numericPairs b11457 || distinguishes area38Feature b11457) = true := by
  rw [baseline11457, Bool.true_or]

def b11458 : Bucket := ([7108, 413, 1706], [[10, 9, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs11458 : b11458.2.all (fun w => decide (numericShortKey w = b11458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11458 : (mixedCheck b11458 || distinguishes numericPairs b11458) = true := by
  rw [show mixedCheck b11458 = true from (numericMixedCheck_eq b11458).symm.trans (by decide +kernel : numericMixedCheck b11458 = true), Bool.true_or]

private theorem pass11458 : (mixedCheck b11458 || distinguishes numericPairs b11458 || distinguishes area38Feature b11458) = true := by
  rw [baseline11458, Bool.true_or]

def b11459 : Bucket := ([7109, 389, 1529], [[8, 6, 6, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs11459 : b11459.2.all (fun w => decide (numericShortKey w = b11459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11459 : (mixedCheck b11459 || distinguishes numericPairs b11459) = true := by
  rw [show mixedCheck b11459 = true from (numericMixedCheck_eq b11459).symm.trans (by decide +kernel : numericMixedCheck b11459 = true), Bool.true_or]

private theorem pass11459 : (mixedCheck b11459 || distinguishes numericPairs b11459 || distinguishes area38Feature b11459) = true := by
  rw [baseline11459, Bool.true_or]

def b11460 : Bucket := ([7109, 394, 1564], [[7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11460 : b11460.2.all (fun w => decide (numericShortKey w = b11460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11460 : (mixedCheck b11460 || distinguishes numericPairs b11460) = true := by
  rw [show mixedCheck b11460 = true from (numericMixedCheck_eq b11460).symm.trans (by decide +kernel : numericMixedCheck b11460 = true), Bool.true_or]

private theorem pass11460 : (mixedCheck b11460 || distinguishes numericPairs b11460 || distinguishes area38Feature b11460) = true := by
  rw [baseline11460, Bool.true_or]

def b11461 : Bucket := ([7109, 422, 1750], [[9, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11461 : b11461.2.all (fun w => decide (numericShortKey w = b11461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11461 : (mixedCheck b11461 || distinguishes numericPairs b11461) = true := by
  rw [show mixedCheck b11461 = true from (numericMixedCheck_eq b11461).symm.trans (by decide +kernel : numericMixedCheck b11461 = true), Bool.true_or]

private theorem pass11461 : (mixedCheck b11461 || distinguishes numericPairs b11461 || distinguishes area38Feature b11461) = true := by
  rw [baseline11461, Bool.true_or]

def b11462 : Bucket := ([7110, 424, 1759], [[9, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11462 : b11462.2.all (fun w => decide (numericShortKey w = b11462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11462 : (mixedCheck b11462 || distinguishes numericPairs b11462) = true := by
  rw [show mixedCheck b11462 = true from (numericMixedCheck_eq b11462).symm.trans (by decide +kernel : numericMixedCheck b11462 = true), Bool.true_or]

private theorem pass11462 : (mixedCheck b11462 || distinguishes numericPairs b11462 || distinguishes area38Feature b11462) = true := by
  rw [baseline11462, Bool.true_or]

def b11463 : Bucket := ([7111, 392, 1543], [[8, 6, 6, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs11463 : b11463.2.all (fun w => decide (numericShortKey w = b11463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11463 : (mixedCheck b11463 || distinguishes numericPairs b11463) = true := by
  rw [show mixedCheck b11463 = true from (numericMixedCheck_eq b11463).symm.trans (by decide +kernel : numericMixedCheck b11463 = true), Bool.true_or]

private theorem pass11463 : (mixedCheck b11463 || distinguishes numericPairs b11463 || distinguishes area38Feature b11463) = true := by
  rw [baseline11463, Bool.true_or]

def b11464 : Bucket := ([7111, 403, 1618], [[9, 8, 7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs11464 : b11464.2.all (fun w => decide (numericShortKey w = b11464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11464 : (mixedCheck b11464 || distinguishes numericPairs b11464) = true := by
  rw [show mixedCheck b11464 = true from (numericMixedCheck_eq b11464).symm.trans (by decide +kernel : numericMixedCheck b11464 = true), Bool.true_or]

private theorem pass11464 : (mixedCheck b11464 || distinguishes numericPairs b11464 || distinguishes area38Feature b11464) = true := by
  rw [baseline11464, Bool.true_or]

def b11465 : Bucket := ([7111, 419, 1756], [[10, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11465 : b11465.2.all (fun w => decide (numericShortKey w = b11465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11465 : (mixedCheck b11465 || distinguishes numericPairs b11465) = true := by
  rw [show mixedCheck b11465 = true from (numericMixedCheck_eq b11465).symm.trans (by decide +kernel : numericMixedCheck b11465 = true), Bool.true_or]

private theorem pass11465 : (mixedCheck b11465 || distinguishes numericPairs b11465 || distinguishes area38Feature b11465) = true := by
  rw [baseline11465, Bool.true_or]

def b11466 : Bucket := ([7113, 408, 1678], [[8, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11466 : b11466.2.all (fun w => decide (numericShortKey w = b11466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11466 : (mixedCheck b11466 || distinguishes numericPairs b11466) = true := by
  rw [show mixedCheck b11466 = true from (numericMixedCheck_eq b11466).symm.trans (by decide +kernel : numericMixedCheck b11466 = true), Bool.true_or]

private theorem pass11466 : (mixedCheck b11466 || distinguishes numericPairs b11466 || distinguishes area38Feature b11466) = true := by
  rw [baseline11466, Bool.true_or]

def b11467 : Bucket := ([7114, 398, 1586], [[8, 7, 7, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11467 : b11467.2.all (fun w => decide (numericShortKey w = b11467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11467 : (mixedCheck b11467 || distinguishes numericPairs b11467) = true := by
  rw [show mixedCheck b11467 = true from (numericMixedCheck_eq b11467).symm.trans (by decide +kernel : numericMixedCheck b11467 = true), Bool.true_or]

private theorem pass11467 : (mixedCheck b11467 || distinguishes numericPairs b11467 || distinguishes area38Feature b11467) = true := by
  rw [baseline11467, Bool.true_or]

def b11468 : Bucket := ([7115, 406, 1657], [[8, 7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11468 : b11468.2.all (fun w => decide (numericShortKey w = b11468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11468 : (mixedCheck b11468 || distinguishes numericPairs b11468) = true := by
  rw [show mixedCheck b11468 = true from (numericMixedCheck_eq b11468).symm.trans (by decide +kernel : numericMixedCheck b11468 = true), Bool.true_or]

private theorem pass11468 : (mixedCheck b11468 || distinguishes numericPairs b11468 || distinguishes area38Feature b11468) = true := by
  rw [baseline11468, Bool.true_or]

def b11469 : Bucket := ([7119, 394, 1564], [[8, 8, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs11469 : b11469.2.all (fun w => decide (numericShortKey w = b11469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11469 : (mixedCheck b11469 || distinguishes numericPairs b11469) = true := by
  rw [show mixedCheck b11469 = true from (numericMixedCheck_eq b11469).symm.trans (by decide +kernel : numericMixedCheck b11469 = true), Bool.true_or]

private theorem pass11469 : (mixedCheck b11469 || distinguishes numericPairs b11469 || distinguishes area38Feature b11469) = true := by
  rw [baseline11469, Bool.true_or]

def b11470 : Bucket := ([7119, 405, 1635], [[9, 9, 6, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11470 : b11470.2.all (fun w => decide (numericShortKey w = b11470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11470 : (mixedCheck b11470 || distinguishes numericPairs b11470) = true := by
  rw [show mixedCheck b11470 = true from (numericMixedCheck_eq b11470).symm.trans (by decide +kernel : numericMixedCheck b11470 = true), Bool.true_or]

private theorem pass11470 : (mixedCheck b11470 || distinguishes numericPairs b11470 || distinguishes area38Feature b11470) = true := by
  rw [baseline11470, Bool.true_or]

def b11471 : Bucket := ([7121, 410, 1697], [[10, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11471 : b11471.2.all (fun w => decide (numericShortKey w = b11471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11471 : (mixedCheck b11471 || distinguishes numericPairs b11471) = true := by
  rw [show mixedCheck b11471 = true from (numericMixedCheck_eq b11471).symm.trans (by decide +kernel : numericMixedCheck b11471 = true), Bool.true_or]

private theorem pass11471 : (mixedCheck b11471 || distinguishes numericPairs b11471 || distinguishes area38Feature b11471) = true := by
  rw [baseline11471, Bool.true_or]

def b11472 : Bucket := ([7121, 412, 1663], [[10, 9, 4, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11472 : b11472.2.all (fun w => decide (numericShortKey w = b11472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11472 : (mixedCheck b11472 || distinguishes numericPairs b11472) = true := by
  rw [show mixedCheck b11472 = true from (numericMixedCheck_eq b11472).symm.trans (by decide +kernel : numericMixedCheck b11472 = true), Bool.true_or]

private theorem pass11472 : (mixedCheck b11472 || distinguishes numericPairs b11472 || distinguishes area38Feature b11472) = true := by
  rw [baseline11472, Bool.true_or]

def b11473 : Bucket := ([7121, 418, 1720], [[8, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11473 : b11473.2.all (fun w => decide (numericShortKey w = b11473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11473 : (mixedCheck b11473 || distinguishes numericPairs b11473) = true := by
  rw [show mixedCheck b11473 = true from (numericMixedCheck_eq b11473).symm.trans (by decide +kernel : numericMixedCheck b11473 = true), Bool.true_or]

private theorem pass11473 : (mixedCheck b11473 || distinguishes numericPairs b11473 || distinguishes area38Feature b11473) = true := by
  rw [baseline11473, Bool.true_or]

def b11474 : Bucket := ([7122, 394, 1556], [[9, 7, 7, 4, 4, 2, 2, 2, 1], [9, 8, 5, 5, 3, 3, 3, 1, 1]])

private theorem hs11474 : b11474.2.all (fun w => decide (numericShortKey w = b11474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11474 : (mixedCheck b11474 || distinguishes numericPairs b11474) = true := by
  rw [show mixedCheck b11474 = true from (numericMixedCheck_eq b11474).symm.trans (by decide +kernel : numericMixedCheck b11474 = true), Bool.true_or]

private theorem pass11474 : (mixedCheck b11474 || distinguishes numericPairs b11474 || distinguishes area38Feature b11474) = true := by
  rw [baseline11474, Bool.true_or]

def b11475 : Bucket := ([7122, 410, 1690], [[8, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11475 : b11475.2.all (fun w => decide (numericShortKey w = b11475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11475 : (mixedCheck b11475 || distinguishes numericPairs b11475) = true := by
  rw [show mixedCheck b11475 = true from (numericMixedCheck_eq b11475).symm.trans (by decide +kernel : numericMixedCheck b11475 = true), Bool.true_or]

private theorem pass11475 : (mixedCheck b11475 || distinguishes numericPairs b11475 || distinguishes area38Feature b11475) = true := by
  rw [baseline11475, Bool.true_or]

def b11476 : Bucket := ([7122, 416, 1711], [[8, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11476 : b11476.2.all (fun w => decide (numericShortKey w = b11476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11476 : (mixedCheck b11476 || distinguishes numericPairs b11476) = true := by
  rw [show mixedCheck b11476 = true from (numericMixedCheck_eq b11476).symm.trans (by decide +kernel : numericMixedCheck b11476 = true), Bool.true_or]

private theorem pass11476 : (mixedCheck b11476 || distinguishes numericPairs b11476 || distinguishes area38Feature b11476) = true := by
  rw [baseline11476, Bool.true_or]

def b11477 : Bucket := ([7124, 432, 1849], [[13, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11477 : b11477.2.all (fun w => decide (numericShortKey w = b11477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11477 : (mixedCheck b11477 || distinguishes numericPairs b11477) = true := by
  rw [show mixedCheck b11477 = true from (numericMixedCheck_eq b11477).symm.trans (by decide +kernel : numericMixedCheck b11477 = true), Bool.true_or]

private theorem pass11477 : (mixedCheck b11477 || distinguishes numericPairs b11477 || distinguishes area38Feature b11477) = true := by
  rw [baseline11477, Bool.true_or]

def b11478 : Bucket := ([7125, 390, 1554], [[9, 6, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs11478 : b11478.2.all (fun w => decide (numericShortKey w = b11478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11478 : (mixedCheck b11478 || distinguishes numericPairs b11478) = true := by
  rw [show mixedCheck b11478 = true from (numericMixedCheck_eq b11478).symm.trans (by decide +kernel : numericMixedCheck b11478 = true), Bool.true_or]

private theorem pass11478 : (mixedCheck b11478 || distinguishes numericPairs b11478 || distinguishes area38Feature b11478) = true := by
  rw [baseline11478, Bool.true_or]

def b11479 : Bucket := ([7125, 397, 1573], [[9, 7, 6, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 3, 3, 2, 1, 1]])

private theorem hs11479 : b11479.2.all (fun w => decide (numericShortKey w = b11479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11479 : (mixedCheck b11479 || distinguishes numericPairs b11479) = true := by
  rw [show mixedCheck b11479 = true from (numericMixedCheck_eq b11479).symm.trans (by decide +kernel : numericMixedCheck b11479 = true), Bool.true_or]

private theorem pass11479 : (mixedCheck b11479 || distinguishes numericPairs b11479 || distinguishes area38Feature b11479) = true := by
  rw [baseline11479, Bool.true_or]

def b11480 : Bucket := ([7125, 413, 1693], [[9, 9, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11480 : b11480.2.all (fun w => decide (numericShortKey w = b11480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11480 : (mixedCheck b11480 || distinguishes numericPairs b11480) = true := by
  rw [show mixedCheck b11480 = true from (numericMixedCheck_eq b11480).symm.trans (by decide +kernel : numericMixedCheck b11480 = true), Bool.true_or]

private theorem pass11480 : (mixedCheck b11480 || distinguishes numericPairs b11480 || distinguishes area38Feature b11480) = true := by
  rw [baseline11480, Bool.true_or]

def b11481 : Bucket := ([7125, 415, 1703], [[9, 9, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11481 : b11481.2.all (fun w => decide (numericShortKey w = b11481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11481 : (mixedCheck b11481 || distinguishes numericPairs b11481) = true := by
  rw [show mixedCheck b11481 = true from (numericMixedCheck_eq b11481).symm.trans (by decide +kernel : numericMixedCheck b11481 = true), Bool.true_or]

private theorem pass11481 : (mixedCheck b11481 || distinguishes numericPairs b11481 || distinguishes area38Feature b11481) = true := by
  rw [baseline11481, Bool.true_or]

def b11482 : Bucket := ([7125, 416, 1721], [[9, 8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11482 : b11482.2.all (fun w => decide (numericShortKey w = b11482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11482 : (mixedCheck b11482 || distinguishes numericPairs b11482) = true := by
  rw [show mixedCheck b11482 = true from (numericMixedCheck_eq b11482).symm.trans (by decide +kernel : numericMixedCheck b11482 = true), Bool.true_or]

private theorem pass11482 : (mixedCheck b11482 || distinguishes numericPairs b11482 || distinguishes area38Feature b11482) = true := by
  rw [baseline11482, Bool.true_or]

def b11483 : Bucket := ([7128, 424, 1812], [[11, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11483 : b11483.2.all (fun w => decide (numericShortKey w = b11483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11483 : (mixedCheck b11483 || distinguishes numericPairs b11483) = true := by
  rw [show mixedCheck b11483 = true from (numericMixedCheck_eq b11483).symm.trans (by decide +kernel : numericMixedCheck b11483 = true), Bool.true_or]

private theorem pass11483 : (mixedCheck b11483 || distinguishes numericPairs b11483 || distinguishes area38Feature b11483) = true := by
  rw [baseline11483, Bool.true_or]

def b11484 : Bucket := ([7129, 414, 1703], [[8, 8, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11484 : b11484.2.all (fun w => decide (numericShortKey w = b11484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11484 : (mixedCheck b11484 || distinguishes numericPairs b11484) = true := by
  rw [show mixedCheck b11484 = true from (numericMixedCheck_eq b11484).symm.trans (by decide +kernel : numericMixedCheck b11484 = true), Bool.true_or]

private theorem pass11484 : (mixedCheck b11484 || distinguishes numericPairs b11484 || distinguishes area38Feature b11484) = true := by
  rw [baseline11484, Bool.true_or]

def b11485 : Bucket := ([7129, 416, 1717], [[9, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11485 : b11485.2.all (fun w => decide (numericShortKey w = b11485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11485 : (mixedCheck b11485 || distinguishes numericPairs b11485) = true := by
  rw [show mixedCheck b11485 = true from (numericMixedCheck_eq b11485).symm.trans (by decide +kernel : numericMixedCheck b11485 = true), Bool.true_or]

private theorem pass11485 : (mixedCheck b11485 || distinguishes numericPairs b11485 || distinguishes area38Feature b11485) = true := by
  rw [baseline11485, Bool.true_or]

def b11486 : Bucket := ([7130, 408, 1682], [[9, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11486 : b11486.2.all (fun w => decide (numericShortKey w = b11486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11486 : (mixedCheck b11486 || distinguishes numericPairs b11486) = true := by
  rw [show mixedCheck b11486 = true from (numericMixedCheck_eq b11486).symm.trans (by decide +kernel : numericMixedCheck b11486 = true), Bool.true_or]

private theorem pass11486 : (mixedCheck b11486 || distinguishes numericPairs b11486 || distinguishes area38Feature b11486) = true := by
  rw [baseline11486, Bool.true_or]

def b11487 : Bucket := ([7130, 410, 1706], [[9, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11487 : b11487.2.all (fun w => decide (numericShortKey w = b11487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11487 : (mixedCheck b11487 || distinguishes numericPairs b11487) = true := by
  rw [show mixedCheck b11487 = true from (numericMixedCheck_eq b11487).symm.trans (by decide +kernel : numericMixedCheck b11487 = true), Bool.true_or]

private theorem pass11487 : (mixedCheck b11487 || distinguishes numericPairs b11487 || distinguishes area38Feature b11487) = true := by
  rw [baseline11487, Bool.true_or]

def b11488 : Bucket := ([7131, 393, 1569], [[9, 6, 6, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs11488 : b11488.2.all (fun w => decide (numericShortKey w = b11488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11488 : (mixedCheck b11488 || distinguishes numericPairs b11488) = true := by
  rw [show mixedCheck b11488 = true from (numericMixedCheck_eq b11488).symm.trans (by decide +kernel : numericMixedCheck b11488 = true), Bool.true_or]

private theorem pass11488 : (mixedCheck b11488 || distinguishes numericPairs b11488 || distinguishes area38Feature b11488) = true := by
  rw [baseline11488, Bool.true_or]

def b11489 : Bucket := ([7131, 414, 1701], [[9, 9, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11489 : b11489.2.all (fun w => decide (numericShortKey w = b11489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11489 : (mixedCheck b11489 || distinguishes numericPairs b11489) = true := by
  rw [show mixedCheck b11489 = true from (numericMixedCheck_eq b11489).symm.trans (by decide +kernel : numericMixedCheck b11489 = true), Bool.true_or]

private theorem pass11489 : (mixedCheck b11489 || distinguishes numericPairs b11489 || distinguishes area38Feature b11489) = true := by
  rw [baseline11489, Bool.true_or]

def b11490 : Bucket := ([7131, 415, 1743], [[10, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11490 : b11490.2.all (fun w => decide (numericShortKey w = b11490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11490 : (mixedCheck b11490 || distinguishes numericPairs b11490) = true := by
  rw [show mixedCheck b11490 = true from (numericMixedCheck_eq b11490).symm.trans (by decide +kernel : numericMixedCheck b11490 = true), Bool.true_or]

private theorem pass11490 : (mixedCheck b11490 || distinguishes numericPairs b11490 || distinguishes area38Feature b11490) = true := by
  rw [baseline11490, Bool.true_or]

def b11491 : Bucket := ([7131, 418, 1749], [[10, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11491 : b11491.2.all (fun w => decide (numericShortKey w = b11491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11491 : (mixedCheck b11491 || distinguishes numericPairs b11491) = true := by
  rw [show mixedCheck b11491 = true from (numericMixedCheck_eq b11491).symm.trans (by decide +kernel : numericMixedCheck b11491 = true), Bool.true_or]

private theorem pass11491 : (mixedCheck b11491 || distinguishes numericPairs b11491 || distinguishes area38Feature b11491) = true := by
  rw [baseline11491, Bool.true_or]

def b11492 : Bucket := ([7132, 406, 1632], [[9, 8, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs11492 : b11492.2.all (fun w => decide (numericShortKey w = b11492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11492 : (mixedCheck b11492 || distinguishes numericPairs b11492) = true := by
  rw [show mixedCheck b11492 = true from (numericMixedCheck_eq b11492).symm.trans (by decide +kernel : numericMixedCheck b11492 = true), Bool.true_or]

private theorem pass11492 : (mixedCheck b11492 || distinguishes numericPairs b11492 || distinguishes area38Feature b11492) = true := by
  rw [baseline11492, Bool.true_or]

def b11493 : Bucket := ([7133, 412, 1677], [[8, 8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11493 : b11493.2.all (fun w => decide (numericShortKey w = b11493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11493 : (mixedCheck b11493 || distinguishes numericPairs b11493) = true := by
  rw [show mixedCheck b11493 = true from (numericMixedCheck_eq b11493).symm.trans (by decide +kernel : numericMixedCheck b11493 = true), Bool.true_or]

private theorem pass11493 : (mixedCheck b11493 || distinguishes numericPairs b11493 || distinguishes area38Feature b11493) = true := by
  rw [baseline11493, Bool.true_or]

def b11494 : Bucket := ([7134, 412, 1716], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11494 : b11494.2.all (fun w => decide (numericShortKey w = b11494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11494 : (mixedCheck b11494 || distinguishes numericPairs b11494) = true := by
  rw [show mixedCheck b11494 = true from (numericMixedCheck_eq b11494).symm.trans (by decide +kernel : numericMixedCheck b11494 = true), Bool.true_or]

private theorem pass11494 : (mixedCheck b11494 || distinguishes numericPairs b11494 || distinguishes area38Feature b11494) = true := by
  rw [baseline11494, Bool.true_or]

def b11495 : Bucket := ([7134, 414, 1729], [[9, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11495 : b11495.2.all (fun w => decide (numericShortKey w = b11495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11495 : (mixedCheck b11495 || distinguishes numericPairs b11495) = true := by
  rw [show mixedCheck b11495 = true from (numericMixedCheck_eq b11495).symm.trans (by decide +kernel : numericMixedCheck b11495 = true), Bool.true_or]

private theorem pass11495 : (mixedCheck b11495 || distinguishes numericPairs b11495 || distinguishes area38Feature b11495) = true := by
  rw [baseline11495, Bool.true_or]

def b11496 : Bucket := ([7134, 415, 1700], [[9, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11496 : b11496.2.all (fun w => decide (numericShortKey w = b11496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11496 : (mixedCheck b11496 || distinguishes numericPairs b11496) = true := by
  rw [show mixedCheck b11496 = true from (numericMixedCheck_eq b11496).symm.trans (by decide +kernel : numericMixedCheck b11496 = true), Bool.true_or]

private theorem pass11496 : (mixedCheck b11496 || distinguishes numericPairs b11496 || distinguishes area38Feature b11496) = true := by
  rw [baseline11496, Bool.true_or]

def b11497 : Bucket := ([7135, 398, 1612], [[8, 5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11497 : b11497.2.all (fun w => decide (numericShortKey w = b11497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11497 : (mixedCheck b11497 || distinguishes numericPairs b11497) = true := by
  rw [show mixedCheck b11497 = true from (numericMixedCheck_eq b11497).symm.trans (by decide +kernel : numericMixedCheck b11497 = true), Bool.true_or]

private theorem pass11497 : (mixedCheck b11497 || distinguishes numericPairs b11497 || distinguishes area38Feature b11497) = true := by
  rw [baseline11497, Bool.true_or]

def b11498 : Bucket := ([7137, 420, 1771], [[10, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11498 : b11498.2.all (fun w => decide (numericShortKey w = b11498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11498 : (mixedCheck b11498 || distinguishes numericPairs b11498) = true := by
  rw [show mixedCheck b11498 = true from (numericMixedCheck_eq b11498).symm.trans (by decide +kernel : numericMixedCheck b11498 = true), Bool.true_or]

private theorem pass11498 : (mixedCheck b11498 || distinguishes numericPairs b11498 || distinguishes area38Feature b11498) = true := by
  rw [baseline11498, Bool.true_or]

def b11499 : Bucket := ([7137, 425, 1796], [[10, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11499 : b11499.2.all (fun w => decide (numericShortKey w = b11499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11499 : (mixedCheck b11499 || distinguishes numericPairs b11499) = true := by
  rw [show mixedCheck b11499 = true from (numericMixedCheck_eq b11499).symm.trans (by decide +kernel : numericMixedCheck b11499 = true), Bool.true_or]

private theorem pass11499 : (mixedCheck b11499 || distinguishes numericPairs b11499 || distinguishes area38Feature b11499) = true := by
  rw [baseline11499, Bool.true_or]

def b11500 : Bucket := ([7138, 418, 1743], [[9, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11500 : b11500.2.all (fun w => decide (numericShortKey w = b11500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11500 : (mixedCheck b11500 || distinguishes numericPairs b11500) = true := by
  rw [show mixedCheck b11500 = true from (numericMixedCheck_eq b11500).symm.trans (by decide +kernel : numericMixedCheck b11500 = true), Bool.true_or]

private theorem pass11500 : (mixedCheck b11500 || distinguishes numericPairs b11500 || distinguishes area38Feature b11500) = true := by
  rw [baseline11500, Bool.true_or]

def b11501 : Bucket := ([7139, 409, 1689], [[9, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11501 : b11501.2.all (fun w => decide (numericShortKey w = b11501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11501 : (mixedCheck b11501 || distinguishes numericPairs b11501) = true := by
  rw [show mixedCheck b11501 = true from (numericMixedCheck_eq b11501).symm.trans (by decide +kernel : numericMixedCheck b11501 = true), Bool.true_or]

private theorem pass11501 : (mixedCheck b11501 || distinguishes numericPairs b11501 || distinguishes area38Feature b11501) = true := by
  rw [baseline11501, Bool.true_or]

def b11502 : Bucket := ([7139, 433, 1866], [[12, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11502 : b11502.2.all (fun w => decide (numericShortKey w = b11502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11502 : (mixedCheck b11502 || distinguishes numericPairs b11502) = true := by
  rw [show mixedCheck b11502 = true from (numericMixedCheck_eq b11502).symm.trans (by decide +kernel : numericMixedCheck b11502 = true), Bool.true_or]

private theorem pass11502 : (mixedCheck b11502 || distinguishes numericPairs b11502 || distinguishes area38Feature b11502) = true := by
  rw [baseline11502, Bool.true_or]

def b11503 : Bucket := ([7141, 401, 1609], [[7, 7, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11503 : b11503.2.all (fun w => decide (numericShortKey w = b11503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11503 : (mixedCheck b11503 || distinguishes numericPairs b11503) = true := by
  rw [show mixedCheck b11503 = true from (numericMixedCheck_eq b11503).symm.trans (by decide +kernel : numericMixedCheck b11503 = true), Bool.true_or]

private theorem pass11503 : (mixedCheck b11503 || distinguishes numericPairs b11503 || distinguishes area38Feature b11503) = true := by
  rw [baseline11503, Bool.true_or]

def b11504 : Bucket := ([7141, 435, 1864], [[13, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11504 : b11504.2.all (fun w => decide (numericShortKey w = b11504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11504 : (mixedCheck b11504 || distinguishes numericPairs b11504) = true := by
  rw [show mixedCheck b11504 = true from (numericMixedCheck_eq b11504).symm.trans (by decide +kernel : numericMixedCheck b11504 = true), Bool.true_or]

private theorem pass11504 : (mixedCheck b11504 || distinguishes numericPairs b11504 || distinguishes area38Feature b11504) = true := by
  rw [baseline11504, Bool.true_or]

def b11505 : Bucket := ([7143, 419, 1758], [[9, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11505 : b11505.2.all (fun w => decide (numericShortKey w = b11505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11505 : (mixedCheck b11505 || distinguishes numericPairs b11505) = true := by
  rw [show mixedCheck b11505 = true from (numericMixedCheck_eq b11505).symm.trans (by decide +kernel : numericMixedCheck b11505 = true), Bool.true_or]

private theorem pass11505 : (mixedCheck b11505 || distinguishes numericPairs b11505 || distinguishes area38Feature b11505) = true := by
  rw [baseline11505, Bool.true_or]

def b11506 : Bucket := ([7144, 412, 1682], [[9, 8, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11506 : b11506.2.all (fun w => decide (numericShortKey w = b11506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11506 : (mixedCheck b11506 || distinguishes numericPairs b11506) = true := by
  rw [show mixedCheck b11506 = true from (numericMixedCheck_eq b11506).symm.trans (by decide +kernel : numericMixedCheck b11506 = true), Bool.true_or]

private theorem pass11506 : (mixedCheck b11506 || distinguishes numericPairs b11506 || distinguishes area38Feature b11506) = true := by
  rw [baseline11506, Bool.true_or]

def b11507 : Bucket := ([7145, 399, 1604], [[8, 7, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11507 : b11507.2.all (fun w => decide (numericShortKey w = b11507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11507 : (mixedCheck b11507 || distinguishes numericPairs b11507) = true := by
  rw [show mixedCheck b11507 = true from (numericMixedCheck_eq b11507).symm.trans (by decide +kernel : numericMixedCheck b11507 = true), Bool.true_or]

private theorem pass11507 : (mixedCheck b11507 || distinguishes numericPairs b11507 || distinguishes area38Feature b11507) = true := by
  rw [baseline11507, Bool.true_or]

def b11508 : Bucket := ([7145, 411, 1709], [[9, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11508 : b11508.2.all (fun w => decide (numericShortKey w = b11508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11508 : (mixedCheck b11508 || distinguishes numericPairs b11508) = true := by
  rw [show mixedCheck b11508 = true from (numericMixedCheck_eq b11508).symm.trans (by decide +kernel : numericMixedCheck b11508 = true), Bool.true_or]

private theorem pass11508 : (mixedCheck b11508 || distinguishes numericPairs b11508 || distinguishes area38Feature b11508) = true := by
  rw [baseline11508, Bool.true_or]

def b11509 : Bucket := ([7145, 415, 1727], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11509 : b11509.2.all (fun w => decide (numericShortKey w = b11509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11509 : (mixedCheck b11509 || distinguishes numericPairs b11509) = true := by
  rw [show mixedCheck b11509 = true from (numericMixedCheck_eq b11509).symm.trans (by decide +kernel : numericMixedCheck b11509 = true), Bool.true_or]

private theorem pass11509 : (mixedCheck b11509 || distinguishes numericPairs b11509 || distinguishes area38Feature b11509) = true := by
  rw [baseline11509, Bool.true_or]

def b11510 : Bucket := ([7145, 421, 1745], [[11, 10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11510 : b11510.2.all (fun w => decide (numericShortKey w = b11510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11510 : (mixedCheck b11510 || distinguishes numericPairs b11510) = true := by
  rw [show mixedCheck b11510 = true from (numericMixedCheck_eq b11510).symm.trans (by decide +kernel : numericMixedCheck b11510 = true), Bool.true_or]

private theorem pass11510 : (mixedCheck b11510 || distinguishes numericPairs b11510 || distinguishes area38Feature b11510) = true := by
  rw [baseline11510, Bool.true_or]

def b11511 : Bucket := ([7145, 428, 1823], [[11, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11511 : b11511.2.all (fun w => decide (numericShortKey w = b11511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11511 : (mixedCheck b11511 || distinguishes numericPairs b11511) = true := by
  rw [show mixedCheck b11511 = true from (numericMixedCheck_eq b11511).symm.trans (by decide +kernel : numericMixedCheck b11511 = true), Bool.true_or]

private theorem pass11511 : (mixedCheck b11511 || distinguishes numericPairs b11511 || distinguishes area38Feature b11511) = true := by
  rw [baseline11511, Bool.true_or]

def b11512 : Bucket := ([7146, 396, 1588], [[9, 7, 7, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs11512 : b11512.2.all (fun w => decide (numericShortKey w = b11512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11512 : (mixedCheck b11512 || distinguishes numericPairs b11512) = true := by
  rw [show mixedCheck b11512 = true from (numericMixedCheck_eq b11512).symm.trans (by decide +kernel : numericMixedCheck b11512 = true), Bool.true_or]

private theorem pass11512 : (mixedCheck b11512 || distinguishes numericPairs b11512 || distinguishes area38Feature b11512) = true := by
  rw [baseline11512, Bool.true_or]

def b11513 : Bucket := ([7146, 434, 1872], [[13, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11513 : b11513.2.all (fun w => decide (numericShortKey w = b11513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11513 : (mixedCheck b11513 || distinguishes numericPairs b11513) = true := by
  rw [show mixedCheck b11513 = true from (numericMixedCheck_eq b11513).symm.trans (by decide +kernel : numericMixedCheck b11513 = true), Bool.true_or]

private theorem pass11513 : (mixedCheck b11513 || distinguishes numericPairs b11513 || distinguishes area38Feature b11513) = true := by
  rw [baseline11513, Bool.true_or]

def b11514 : Bucket := ([7147, 415, 1732], [[9, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11514 : b11514.2.all (fun w => decide (numericShortKey w = b11514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11514 : (mixedCheck b11514 || distinguishes numericPairs b11514) = true := by
  rw [show mixedCheck b11514 = true from (numericMixedCheck_eq b11514).symm.trans (by decide +kernel : numericMixedCheck b11514 = true), Bool.true_or]

private theorem pass11514 : (mixedCheck b11514 || distinguishes numericPairs b11514 || distinguishes area38Feature b11514) = true := by
  rw [baseline11514, Bool.true_or]

def b11515 : Bucket := ([7147, 417, 1715], [[8, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11515 : b11515.2.all (fun w => decide (numericShortKey w = b11515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11515 : (mixedCheck b11515 || distinguishes numericPairs b11515) = true := by
  rw [show mixedCheck b11515 = true from (numericMixedCheck_eq b11515).symm.trans (by decide +kernel : numericMixedCheck b11515 = true), Bool.true_or]

private theorem pass11515 : (mixedCheck b11515 || distinguishes numericPairs b11515 || distinguishes area38Feature b11515) = true := by
  rw [baseline11515, Bool.true_or]

def b11516 : Bucket := ([7148, 399, 1601], [[7, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11516 : b11516.2.all (fun w => decide (numericShortKey w = b11516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11516 : (mixedCheck b11516 || distinguishes numericPairs b11516) = true := by
  rw [show mixedCheck b11516 = true from (numericMixedCheck_eq b11516).symm.trans (by decide +kernel : numericMixedCheck b11516 = true), Bool.true_or]

private theorem pass11516 : (mixedCheck b11516 || distinguishes numericPairs b11516 || distinguishes area38Feature b11516) = true := by
  rw [baseline11516, Bool.true_or]

def b11517 : Bucket := ([7149, 410, 1689], [[10, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11517 : b11517.2.all (fun w => decide (numericShortKey w = b11517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11517 : (mixedCheck b11517 || distinguishes numericPairs b11517) = true := by
  rw [show mixedCheck b11517 = true from (numericMixedCheck_eq b11517).symm.trans (by decide +kernel : numericMixedCheck b11517 = true), Bool.true_or]

private theorem pass11517 : (mixedCheck b11517 || distinguishes numericPairs b11517 || distinguishes area38Feature b11517) = true := by
  rw [baseline11517, Bool.true_or]

def b11518 : Bucket := ([7149, 431, 1848], [[12, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11518 : b11518.2.all (fun w => decide (numericShortKey w = b11518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11518 : (mixedCheck b11518 || distinguishes numericPairs b11518) = true := by
  rw [show mixedCheck b11518 = true from (numericMixedCheck_eq b11518).symm.trans (by decide +kernel : numericMixedCheck b11518 = true), Bool.true_or]

private theorem pass11518 : (mixedCheck b11518 || distinguishes numericPairs b11518 || distinguishes area38Feature b11518) = true := by
  rw [baseline11518, Bool.true_or]

def b11519 : Bucket := ([7150, 386, 1498], [[8, 7, 6, 5, 4, 3, 2, 2, 1]])

private theorem hs11519 : b11519.2.all (fun w => decide (numericShortKey w = b11519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11519 : (mixedCheck b11519 || distinguishes numericPairs b11519) = true := by
  rw [show mixedCheck b11519 = true from (numericMixedCheck_eq b11519).symm.trans (by decide +kernel : numericMixedCheck b11519 = true), Bool.true_or]

private theorem pass11519 : (mixedCheck b11519 || distinguishes numericPairs b11519 || distinguishes area38Feature b11519) = true := by
  rw [baseline11519, Bool.true_or]

def chunk89 : List Bucket := [b11392, b11393, b11394, b11395, b11396, b11397, b11398, b11399, b11400, b11401, b11402, b11403, b11404, b11405, b11406, b11407, b11408, b11409, b11410, b11411, b11412, b11413, b11414, b11415, b11416, b11417, b11418, b11419, b11420, b11421, b11422, b11423, b11424, b11425, b11426, b11427, b11428, b11429, b11430, b11431, b11432, b11433, b11434, b11435, b11436, b11437, b11438, b11439, b11440, b11441, b11442, b11443, b11444, b11445, b11446, b11447, b11448, b11449, b11450, b11451, b11452, b11453, b11454, b11455, b11456, b11457, b11458, b11459, b11460, b11461, b11462, b11463, b11464, b11465, b11466, b11467, b11468, b11469, b11470, b11471, b11472, b11473, b11474, b11475, b11476, b11477, b11478, b11479, b11480, b11481, b11482, b11483, b11484, b11485, b11486, b11487, b11488, b11489, b11490, b11491, b11492, b11493, b11494, b11495, b11496, b11497, b11498, b11499, b11500, b11501, b11502, b11503, b11504, b11505, b11506, b11507, b11508, b11509, b11510, b11511, b11512, b11513, b11514, b11515, b11516, b11517, b11518, b11519]

theorem chunk89_checks : chunk89.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk89, List.all_cons, List.all_nil, Bool.true_and, pass11392, pass11393, pass11394, pass11395, pass11396, pass11397, pass11398, pass11399, pass11400, pass11401, pass11402, pass11403, pass11404, pass11405, pass11406, pass11407, pass11408, pass11409, pass11410, pass11411, pass11412, pass11413, pass11414, pass11415, pass11416, pass11417, pass11418, pass11419, pass11420, pass11421, pass11422, pass11423, pass11424, pass11425, pass11426, pass11427, pass11428, pass11429, pass11430, pass11431, pass11432, pass11433, pass11434, pass11435, pass11436, pass11437, pass11438, pass11439, pass11440, pass11441, pass11442, pass11443, pass11444, pass11445, pass11446, pass11447, pass11448, pass11449, pass11450, pass11451, pass11452, pass11453, pass11454, pass11455, pass11456, pass11457, pass11458, pass11459, pass11460, pass11461, pass11462, pass11463, pass11464, pass11465, pass11466, pass11467, pass11468, pass11469, pass11470, pass11471, pass11472, pass11473, pass11474, pass11475, pass11476, pass11477, pass11478, pass11479, pass11480, pass11481, pass11482, pass11483, pass11484, pass11485, pass11486, pass11487, pass11488, pass11489, pass11490, pass11491, pass11492, pass11493, pass11494, pass11495, pass11496, pass11497, pass11498, pass11499, pass11500, pass11501, pass11502, pass11503, pass11504, pass11505, pass11506, pass11507, pass11508, pass11509, pass11510, pass11511, pass11512, pass11513, pass11514, pass11515, pass11516, pass11517, pass11518, pass11519]

theorem chunk89_keys : chunk89.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk89, List.all_cons, List.all_nil, Bool.true_and, hs11392, hs11393, hs11394, hs11395, hs11396, hs11397, hs11398, hs11399, hs11400, hs11401, hs11402, hs11403, hs11404, hs11405, hs11406, hs11407, hs11408, hs11409, hs11410, hs11411, hs11412, hs11413, hs11414, hs11415, hs11416, hs11417, hs11418, hs11419, hs11420, hs11421, hs11422, hs11423, hs11424, hs11425, hs11426, hs11427, hs11428, hs11429, hs11430, hs11431, hs11432, hs11433, hs11434, hs11435, hs11436, hs11437, hs11438, hs11439, hs11440, hs11441, hs11442, hs11443, hs11444, hs11445, hs11446, hs11447, hs11448, hs11449, hs11450, hs11451, hs11452, hs11453, hs11454, hs11455, hs11456, hs11457, hs11458, hs11459, hs11460, hs11461, hs11462, hs11463, hs11464, hs11465, hs11466, hs11467, hs11468, hs11469, hs11470, hs11471, hs11472, hs11473, hs11474, hs11475, hs11476, hs11477, hs11478, hs11479, hs11480, hs11481, hs11482, hs11483, hs11484, hs11485, hs11486, hs11487, hs11488, hs11489, hs11490, hs11491, hs11492, hs11493, hs11494, hs11495, hs11496, hs11497, hs11498, hs11499, hs11500, hs11501, hs11502, hs11503, hs11504, hs11505, hs11506, hs11507, hs11508, hs11509, hs11510, hs11511, hs11512, hs11513, hs11514, hs11515, hs11516, hs11517, hs11518, hs11519]

end AllDiagrams.NumericCompact38
