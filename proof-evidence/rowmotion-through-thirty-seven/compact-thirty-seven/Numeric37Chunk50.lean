import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6400 : Bucket := ([4534, 390, 1446], [[8, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6400 : b6400.2.all (fun w => decide (numericShortKey w = b6400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6400 : (mixedCheck b6400 || distinguishes numericPairs b6400) = true := by
  rw [show mixedCheck b6400 = true from (numericMixedCheck_eq b6400).symm.trans (by decide +kernel : numericMixedCheck b6400 = true), Bool.true_or]

private theorem pass6400 : (mixedCheck b6400 || distinguishes numericPairs b6400 || distinguishes (singletonReturnSignature [32]) b6400) = true := by
  rw [baseline6400, Bool.true_or]

def b6401 : Bucket := ([4534, 391, 1480], [[9, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6401 : b6401.2.all (fun w => decide (numericShortKey w = b6401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6401 : (mixedCheck b6401 || distinguishes numericPairs b6401) = true := by
  rw [show mixedCheck b6401 = true from (numericMixedCheck_eq b6401).symm.trans (by decide +kernel : numericMixedCheck b6401 = true), Bool.true_or]

private theorem pass6401 : (mixedCheck b6401 || distinguishes numericPairs b6401 || distinguishes (singletonReturnSignature [32]) b6401) = true := by
  rw [baseline6401, Bool.true_or]

def b6402 : Bucket := ([4535, 363, 1284], [[7, 6, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6402 : b6402.2.all (fun w => decide (numericShortKey w = b6402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6402 : (mixedCheck b6402 || distinguishes numericPairs b6402) = true := by
  rw [show mixedCheck b6402 = true from (numericMixedCheck_eq b6402).symm.trans (by decide +kernel : numericMixedCheck b6402 = true), Bool.true_or]

private theorem pass6402 : (mixedCheck b6402 || distinguishes numericPairs b6402 || distinguishes (singletonReturnSignature [32]) b6402) = true := by
  rw [baseline6402, Bool.true_or]

def b6403 : Bucket := ([4535, 380, 1447], [[10, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6403 : b6403.2.all (fun w => decide (numericShortKey w = b6403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6403 : (mixedCheck b6403 || distinguishes numericPairs b6403) = true := by
  rw [show mixedCheck b6403 = true from (numericMixedCheck_eq b6403).symm.trans (by decide +kernel : numericMixedCheck b6403 = true), Bool.true_or]

private theorem pass6403 : (mixedCheck b6403 || distinguishes numericPairs b6403 || distinguishes (singletonReturnSignature [32]) b6403) = true := by
  rw [baseline6403, Bool.true_or]

def b6404 : Bucket := ([4535, 399, 1517], [[13, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], [13, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6404 : b6404.2.all (fun w => decide (numericShortKey w = b6404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6404 : (mixedCheck b6404 || distinguishes numericPairs b6404) = true := by
  rw [show mixedCheck b6404 = true from (numericMixedCheck_eq b6404).symm.trans (by decide +kernel : numericMixedCheck b6404 = true), Bool.true_or]

private theorem pass6404 : (mixedCheck b6404 || distinguishes numericPairs b6404 || distinguishes (singletonReturnSignature [32]) b6404) = true := by
  rw [baseline6404, Bool.true_or]

def b6405 : Bucket := ([4536, 375, 1382], [[10, 6, 3, 3, 3, 3, 3, 2, 2, 2], [10, 10, 7, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6405 : b6405.2.all (fun w => decide (numericShortKey w = b6405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6405 : (mixedCheck b6405 || distinguishes numericPairs b6405) = true := by
  rw [show mixedCheck b6405 = true from (numericMixedCheck_eq b6405).symm.trans (by decide +kernel : numericMixedCheck b6405 = true), Bool.true_or]

private theorem pass6405 : (mixedCheck b6405 || distinguishes numericPairs b6405 || distinguishes (singletonReturnSignature [32]) b6405) = true := by
  rw [baseline6405, Bool.true_or]

def b6406 : Bucket := ([4536, 388, 1454], [[9, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6406 : b6406.2.all (fun w => decide (numericShortKey w = b6406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6406 : (mixedCheck b6406 || distinguishes numericPairs b6406) = true := by
  rw [show mixedCheck b6406 = true from (numericMixedCheck_eq b6406).symm.trans (by decide +kernel : numericMixedCheck b6406 = true), Bool.true_or]

private theorem pass6406 : (mixedCheck b6406 || distinguishes numericPairs b6406 || distinguishes (singletonReturnSignature [32]) b6406) = true := by
  rw [baseline6406, Bool.true_or]

def b6407 : Bucket := ([4536, 398, 1541], [[11, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6407 : b6407.2.all (fun w => decide (numericShortKey w = b6407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6407 : (mixedCheck b6407 || distinguishes numericPairs b6407) = true := by
  rw [show mixedCheck b6407 = true from (numericMixedCheck_eq b6407).symm.trans (by decide +kernel : numericMixedCheck b6407 = true), Bool.true_or]

private theorem pass6407 : (mixedCheck b6407 || distinguishes numericPairs b6407 || distinguishes (singletonReturnSignature [32]) b6407) = true := by
  rw [baseline6407, Bool.true_or]

def b6408 : Bucket := ([4537, 380, 1413], [[7, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6408 : b6408.2.all (fun w => decide (numericShortKey w = b6408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6408 : (mixedCheck b6408 || distinguishes numericPairs b6408) = true := by
  rw [show mixedCheck b6408 = true from (numericMixedCheck_eq b6408).symm.trans (by decide +kernel : numericMixedCheck b6408 = true), Bool.true_or]

private theorem pass6408 : (mixedCheck b6408 || distinguishes numericPairs b6408 || distinguishes (singletonReturnSignature [32]) b6408) = true := by
  rw [baseline6408, Bool.true_or]

def b6409 : Bucket := ([4538, 358, 1269], [[6, 6, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6409 : b6409.2.all (fun w => decide (numericShortKey w = b6409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6409 : (mixedCheck b6409 || distinguishes numericPairs b6409) = true := by
  rw [show mixedCheck b6409 = true from (numericMixedCheck_eq b6409).symm.trans (by decide +kernel : numericMixedCheck b6409 = true), Bool.true_or]

private theorem pass6409 : (mixedCheck b6409 || distinguishes numericPairs b6409 || distinguishes (singletonReturnSignature [32]) b6409) = true := by
  rw [baseline6409, Bool.true_or]

def b6410 : Bucket := ([4538, 361, 1284], [[7, 7, 6, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6410 : b6410.2.all (fun w => decide (numericShortKey w = b6410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6410 : (mixedCheck b6410 || distinguishes numericPairs b6410) = true := by
  rw [show mixedCheck b6410 = true from (numericMixedCheck_eq b6410).symm.trans (by decide +kernel : numericMixedCheck b6410 = true), Bool.true_or]

private theorem pass6410 : (mixedCheck b6410 || distinguishes numericPairs b6410 || distinguishes (singletonReturnSignature [32]) b6410) = true := by
  rw [baseline6410, Bool.true_or]

def b6411 : Bucket := ([4538, 392, 1499], [[10, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6411 : b6411.2.all (fun w => decide (numericShortKey w = b6411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6411 : (mixedCheck b6411 || distinguishes numericPairs b6411) = true := by
  rw [show mixedCheck b6411 = true from (numericMixedCheck_eq b6411).symm.trans (by decide +kernel : numericMixedCheck b6411 = true), Bool.true_or]

private theorem pass6411 : (mixedCheck b6411 || distinguishes numericPairs b6411 || distinguishes (singletonReturnSignature [32]) b6411) = true := by
  rw [baseline6411, Bool.true_or]

def b6412 : Bucket := ([4539, 355, 1226], [[7, 7, 7, 5, 3, 3, 2, 2, 1]])

private theorem hs6412 : b6412.2.all (fun w => decide (numericShortKey w = b6412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6412 : (mixedCheck b6412 || distinguishes numericPairs b6412) = true := by
  rw [show mixedCheck b6412 = true from (numericMixedCheck_eq b6412).symm.trans (by decide +kernel : numericMixedCheck b6412 = true), Bool.true_or]

private theorem pass6412 : (mixedCheck b6412 || distinguishes numericPairs b6412 || distinguishes (singletonReturnSignature [32]) b6412) = true := by
  rw [baseline6412, Bool.true_or]

def b6413 : Bucket := ([4539, 359, 1260], [[7, 5, 5, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs6413 : b6413.2.all (fun w => decide (numericShortKey w = b6413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6413 : (mixedCheck b6413 || distinguishes numericPairs b6413) = true := by
  rw [show mixedCheck b6413 = true from (numericMixedCheck_eq b6413).symm.trans (by decide +kernel : numericMixedCheck b6413 = true), Bool.true_or]

private theorem pass6413 : (mixedCheck b6413 || distinguishes numericPairs b6413 || distinguishes (singletonReturnSignature [32]) b6413) = true := by
  rw [baseline6413, Bool.true_or]

def b6414 : Bucket := ([4539, 371, 1378], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6414 : b6414.2.all (fun w => decide (numericShortKey w = b6414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6414 : (mixedCheck b6414 || distinguishes numericPairs b6414) = true := by
  rw [show mixedCheck b6414 = true from (numericMixedCheck_eq b6414).symm.trans (by decide +kernel : numericMixedCheck b6414 = true), Bool.true_or]

private theorem pass6414 : (mixedCheck b6414 || distinguishes numericPairs b6414 || distinguishes (singletonReturnSignature [32]) b6414) = true := by
  rw [baseline6414, Bool.true_or]

def b6415 : Bucket := ([4539, 382, 1430], [[8, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6415 : b6415.2.all (fun w => decide (numericShortKey w = b6415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6415 : (mixedCheck b6415 || distinguishes numericPairs b6415) = true := by
  rw [show mixedCheck b6415 = true from (numericMixedCheck_eq b6415).symm.trans (by decide +kernel : numericMixedCheck b6415 = true), Bool.true_or]

private theorem pass6415 : (mixedCheck b6415 || distinguishes numericPairs b6415 || distinguishes (singletonReturnSignature [32]) b6415) = true := by
  rw [baseline6415, Bool.true_or]

def b6416 : Bucket := ([4540, 385, 1394], [[7, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6416 : b6416.2.all (fun w => decide (numericShortKey w = b6416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6416 : (mixedCheck b6416 || distinguishes numericPairs b6416) = true := by
  rw [show mixedCheck b6416 = true from (numericMixedCheck_eq b6416).symm.trans (by decide +kernel : numericMixedCheck b6416 = true), Bool.true_or]

private theorem pass6416 : (mixedCheck b6416 || distinguishes numericPairs b6416 || distinguishes (singletonReturnSignature [32]) b6416) = true := by
  rw [baseline6416, Bool.true_or]

def b6417 : Bucket := ([4541, 347, 1197], [[8, 6, 6, 5, 4, 4, 2, 2], [8, 8, 6, 6, 4, 3, 1, 1]])

private theorem hs6417 : b6417.2.all (fun w => decide (numericShortKey w = b6417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6417 : (mixedCheck b6417 || distinguishes numericPairs b6417) = true := by
  rw [show mixedCheck b6417 = true from (numericMixedCheck_eq b6417).symm.trans (by decide +kernel : numericMixedCheck b6417 = true), Bool.true_or]

private theorem pass6417 : (mixedCheck b6417 || distinguishes numericPairs b6417 || distinguishes (singletonReturnSignature [32]) b6417) = true := by
  rw [baseline6417, Bool.true_or]

def b6418 : Bucket := ([4541, 351, 1225], [[8, 6, 4, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs6418 : b6418.2.all (fun w => decide (numericShortKey w = b6418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6418 : (mixedCheck b6418 || distinguishes numericPairs b6418) = true := by
  rw [show mixedCheck b6418 = true from (numericMixedCheck_eq b6418).symm.trans (by decide +kernel : numericMixedCheck b6418 = true), Bool.true_or]

private theorem pass6418 : (mixedCheck b6418 || distinguishes numericPairs b6418 || distinguishes (singletonReturnSignature [32]) b6418) = true := by
  rw [baseline6418, Bool.true_or]

def b6419 : Bucket := ([4541, 365, 1343], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6419 : b6419.2.all (fun w => decide (numericShortKey w = b6419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6419 : (mixedCheck b6419 || distinguishes numericPairs b6419) = true := by
  rw [show mixedCheck b6419 = true from (numericMixedCheck_eq b6419).symm.trans (by decide +kernel : numericMixedCheck b6419 = true), Bool.true_or]

private theorem pass6419 : (mixedCheck b6419 || distinguishes numericPairs b6419 || distinguishes (singletonReturnSignature [32]) b6419) = true := by
  rw [baseline6419, Bool.true_or]

def b6420 : Bucket := ([4541, 367, 1323], [[6, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6420 : b6420.2.all (fun w => decide (numericShortKey w = b6420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6420 : (mixedCheck b6420 || distinguishes numericPairs b6420) = true := by
  rw [show mixedCheck b6420 = true from (numericMixedCheck_eq b6420).symm.trans (by decide +kernel : numericMixedCheck b6420 = true), Bool.true_or]

private theorem pass6420 : (mixedCheck b6420 || distinguishes numericPairs b6420 || distinguishes (singletonReturnSignature [32]) b6420) = true := by
  rw [baseline6420, Bool.true_or]

def b6421 : Bucket := ([4541, 382, 1379], [[7, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6421 : b6421.2.all (fun w => decide (numericShortKey w = b6421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6421 : (mixedCheck b6421 || distinguishes numericPairs b6421) = true := by
  rw [show mixedCheck b6421 = true from (numericMixedCheck_eq b6421).symm.trans (by decide +kernel : numericMixedCheck b6421 = true), Bool.true_or]

private theorem pass6421 : (mixedCheck b6421 || distinguishes numericPairs b6421 || distinguishes (singletonReturnSignature [32]) b6421) = true := by
  rw [baseline6421, Bool.true_or]

def b6422 : Bucket := ([4541, 392, 1490], [[11, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6422 : b6422.2.all (fun w => decide (numericShortKey w = b6422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6422 : (mixedCheck b6422 || distinguishes numericPairs b6422) = true := by
  rw [show mixedCheck b6422 = true from (numericMixedCheck_eq b6422).symm.trans (by decide +kernel : numericMixedCheck b6422 = true), Bool.true_or]

private theorem pass6422 : (mixedCheck b6422 || distinguishes numericPairs b6422 || distinguishes (singletonReturnSignature [32]) b6422) = true := by
  rw [baseline6422, Bool.true_or]

def b6423 : Bucket := ([4541, 398, 1485], [[10, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6423 : b6423.2.all (fun w => decide (numericShortKey w = b6423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6423 : (mixedCheck b6423 || distinguishes numericPairs b6423) = true := by
  rw [show mixedCheck b6423 = true from (numericMixedCheck_eq b6423).symm.trans (by decide +kernel : numericMixedCheck b6423 = true), Bool.true_or]

private theorem pass6423 : (mixedCheck b6423 || distinguishes numericPairs b6423 || distinguishes (singletonReturnSignature [32]) b6423) = true := by
  rw [baseline6423, Bool.true_or]

def b6424 : Bucket := ([4541, 398, 1487], [[10, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6424 : b6424.2.all (fun w => decide (numericShortKey w = b6424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6424 : (mixedCheck b6424 || distinguishes numericPairs b6424) = true := by
  rw [show mixedCheck b6424 = true from (numericMixedCheck_eq b6424).symm.trans (by decide +kernel : numericMixedCheck b6424 = true), Bool.true_or]

private theorem pass6424 : (mixedCheck b6424 || distinguishes numericPairs b6424 || distinguishes (singletonReturnSignature [32]) b6424) = true := by
  rw [baseline6424, Bool.true_or]

def b6425 : Bucket := ([4542, 349, 1235], [[8, 5, 5, 5, 5, 4, 2, 1, 1, 1]])

private theorem hs6425 : b6425.2.all (fun w => decide (numericShortKey w = b6425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6425 : (mixedCheck b6425 || distinguishes numericPairs b6425) = true := by
  rw [show mixedCheck b6425 = true from (numericMixedCheck_eq b6425).symm.trans (by decide +kernel : numericMixedCheck b6425 = true), Bool.true_or]

private theorem pass6425 : (mixedCheck b6425 || distinguishes numericPairs b6425 || distinguishes (singletonReturnSignature [32]) b6425) = true := by
  rw [baseline6425, Bool.true_or]

def b6426 : Bucket := ([4542, 372, 1335], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6426 : b6426.2.all (fun w => decide (numericShortKey w = b6426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6426 : (mixedCheck b6426 || distinguishes numericPairs b6426) = true := by
  rw [show mixedCheck b6426 = true from (numericMixedCheck_eq b6426).symm.trans (by decide +kernel : numericMixedCheck b6426 = true), Bool.true_or]

private theorem pass6426 : (mixedCheck b6426 || distinguishes numericPairs b6426 || distinguishes (singletonReturnSignature [32]) b6426) = true := by
  rw [baseline6426, Bool.true_or]

def b6427 : Bucket := ([4542, 379, 1367], [[7, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6427 : b6427.2.all (fun w => decide (numericShortKey w = b6427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6427 : (mixedCheck b6427 || distinguishes numericPairs b6427) = true := by
  rw [show mixedCheck b6427 = true from (numericMixedCheck_eq b6427).symm.trans (by decide +kernel : numericMixedCheck b6427 = true), Bool.true_or]

private theorem pass6427 : (mixedCheck b6427 || distinguishes numericPairs b6427 || distinguishes (singletonReturnSignature [32]) b6427) = true := by
  rw [baseline6427, Bool.true_or]

def b6428 : Bucket := ([4543, 345, 1179], [[7, 6, 6, 5, 5, 3, 2, 2, 1]])

private theorem hs6428 : b6428.2.all (fun w => decide (numericShortKey w = b6428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6428 : (mixedCheck b6428 || distinguishes numericPairs b6428) = true := by
  rw [show mixedCheck b6428 = true from (numericMixedCheck_eq b6428).symm.trans (by decide +kernel : numericMixedCheck b6428 = true), Bool.true_or]

private theorem pass6428 : (mixedCheck b6428 || distinguishes numericPairs b6428 || distinguishes (singletonReturnSignature [32]) b6428) = true := by
  rw [baseline6428, Bool.true_or]

def b6429 : Bucket := ([4543, 379, 1394], [[9, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6429 : b6429.2.all (fun w => decide (numericShortKey w = b6429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6429 : (mixedCheck b6429 || distinguishes numericPairs b6429) = true := by
  rw [show mixedCheck b6429 = true from (numericMixedCheck_eq b6429).symm.trans (by decide +kernel : numericMixedCheck b6429 = true), Bool.true_or]

private theorem pass6429 : (mixedCheck b6429 || distinguishes numericPairs b6429 || distinguishes (singletonReturnSignature [32]) b6429) = true := by
  rw [baseline6429, Bool.true_or]

def b6430 : Bucket := ([4544, 403, 1536], [[13, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6430 : b6430.2.all (fun w => decide (numericShortKey w = b6430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6430 : (mixedCheck b6430 || distinguishes numericPairs b6430) = true := by
  rw [show mixedCheck b6430 = true from (numericMixedCheck_eq b6430).symm.trans (by decide +kernel : numericMixedCheck b6430 = true), Bool.true_or]

private theorem pass6430 : (mixedCheck b6430 || distinguishes numericPairs b6430 || distinguishes (singletonReturnSignature [32]) b6430) = true := by
  rw [baseline6430, Bool.true_or]

def b6431 : Bucket := ([4545, 373, 1309], [[8, 8, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6431 : b6431.2.all (fun w => decide (numericShortKey w = b6431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6431 : (mixedCheck b6431 || distinguishes numericPairs b6431) = true := by
  rw [show mixedCheck b6431 = true from (numericMixedCheck_eq b6431).symm.trans (by decide +kernel : numericMixedCheck b6431 = true), Bool.true_or]

private theorem pass6431 : (mixedCheck b6431 || distinguishes numericPairs b6431 || distinguishes (singletonReturnSignature [32]) b6431) = true := by
  rw [baseline6431, Bool.true_or]

def b6432 : Bucket := ([4545, 376, 1410], [[10, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs6432 : b6432.2.all (fun w => decide (numericShortKey w = b6432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6432 : (mixedCheck b6432 || distinguishes numericPairs b6432) = true := by
  rw [show mixedCheck b6432 = true from (numericMixedCheck_eq b6432).symm.trans (by decide +kernel : numericMixedCheck b6432 = true), Bool.true_or]

private theorem pass6432 : (mixedCheck b6432 || distinguishes numericPairs b6432 || distinguishes (singletonReturnSignature [32]) b6432) = true := by
  rw [baseline6432, Bool.true_or]

def b6433 : Bucket := ([4545, 386, 1468], [[9, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6433 : b6433.2.all (fun w => decide (numericShortKey w = b6433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6433 : (mixedCheck b6433 || distinguishes numericPairs b6433) = true := by
  rw [show mixedCheck b6433 = true from (numericMixedCheck_eq b6433).symm.trans (by decide +kernel : numericMixedCheck b6433 = true), Bool.true_or]

private theorem pass6433 : (mixedCheck b6433 || distinguishes numericPairs b6433 || distinguishes (singletonReturnSignature [32]) b6433) = true := by
  rw [baseline6433, Bool.true_or]

def b6434 : Bucket := ([4545, 391, 1459], [[8, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6434 : b6434.2.all (fun w => decide (numericShortKey w = b6434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6434 : (mixedCheck b6434 || distinguishes numericPairs b6434) = true := by
  rw [show mixedCheck b6434 = true from (numericMixedCheck_eq b6434).symm.trans (by decide +kernel : numericMixedCheck b6434 = true), Bool.true_or]

private theorem pass6434 : (mixedCheck b6434 || distinguishes numericPairs b6434 || distinguishes (singletonReturnSignature [32]) b6434) = true := by
  rw [baseline6434, Bool.true_or]

def b6435 : Bucket := ([4546, 380, 1388], [[9, 7, 7, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6435 : b6435.2.all (fun w => decide (numericShortKey w = b6435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6435 : (mixedCheck b6435 || distinguishes numericPairs b6435) = true := by
  rw [show mixedCheck b6435 = true from (numericMixedCheck_eq b6435).symm.trans (by decide +kernel : numericMixedCheck b6435 = true), Bool.true_or]

private theorem pass6435 : (mixedCheck b6435 || distinguishes numericPairs b6435 || distinguishes (singletonReturnSignature [32]) b6435) = true := by
  rw [baseline6435, Bool.true_or]

def b6436 : Bucket := ([4546, 400, 1507], [[12, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6436 : b6436.2.all (fun w => decide (numericShortKey w = b6436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6436 : (mixedCheck b6436 || distinguishes numericPairs b6436) = true := by
  rw [show mixedCheck b6436 = true from (numericMixedCheck_eq b6436).symm.trans (by decide +kernel : numericMixedCheck b6436 = true), Bool.true_or]

private theorem pass6436 : (mixedCheck b6436 || distinguishes numericPairs b6436 || distinguishes (singletonReturnSignature [32]) b6436) = true := by
  rw [baseline6436, Bool.true_or]

def b6437 : Bucket := ([4547, 385, 1467], [[9, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6437 : b6437.2.all (fun w => decide (numericShortKey w = b6437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6437 : (mixedCheck b6437 || distinguishes numericPairs b6437) = true := by
  rw [show mixedCheck b6437 = true from (numericMixedCheck_eq b6437).symm.trans (by decide +kernel : numericMixedCheck b6437 = true), Bool.true_or]

private theorem pass6437 : (mixedCheck b6437 || distinguishes numericPairs b6437 || distinguishes (singletonReturnSignature [32]) b6437) = true := by
  rw [baseline6437, Bool.true_or]

def b6438 : Bucket := ([4547, 399, 1522], [[10, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6438 : b6438.2.all (fun w => decide (numericShortKey w = b6438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6438 : (mixedCheck b6438 || distinguishes numericPairs b6438) = true := by
  rw [show mixedCheck b6438 = true from (numericMixedCheck_eq b6438).symm.trans (by decide +kernel : numericMixedCheck b6438 = true), Bool.true_or]

private theorem pass6438 : (mixedCheck b6438 || distinguishes numericPairs b6438 || distinguishes (singletonReturnSignature [32]) b6438) = true := by
  rw [baseline6438, Bool.true_or]

def b6439 : Bucket := ([4548, 364, 1299], [[7, 7, 7, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs6439 : b6439.2.all (fun w => decide (numericShortKey w = b6439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6439 : (mixedCheck b6439 || distinguishes numericPairs b6439) = true := by
  rw [show mixedCheck b6439 = true from (numericMixedCheck_eq b6439).symm.trans (by decide +kernel : numericMixedCheck b6439 = true), Bool.true_or]

private theorem pass6439 : (mixedCheck b6439 || distinguishes numericPairs b6439 || distinguishes (singletonReturnSignature [32]) b6439) = true := by
  rw [baseline6439, Bool.true_or]

def b6440 : Bucket := ([4548, 372, 1374], [[10, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs6440 : b6440.2.all (fun w => decide (numericShortKey w = b6440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6440 : (mixedCheck b6440 || distinguishes numericPairs b6440) = true := by
  rw [show mixedCheck b6440 = true from (numericMixedCheck_eq b6440).symm.trans (by decide +kernel : numericMixedCheck b6440 = true), Bool.true_or]

private theorem pass6440 : (mixedCheck b6440 || distinguishes numericPairs b6440 || distinguishes (singletonReturnSignature [32]) b6440) = true := by
  rw [baseline6440, Bool.true_or]

def b6441 : Bucket := ([4548, 381, 1368], [[7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6441 : b6441.2.all (fun w => decide (numericShortKey w = b6441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6441 : (mixedCheck b6441 || distinguishes numericPairs b6441) = true := by
  rw [show mixedCheck b6441 = true from (numericMixedCheck_eq b6441).symm.trans (by decide +kernel : numericMixedCheck b6441 = true), Bool.true_or]

private theorem pass6441 : (mixedCheck b6441 || distinguishes numericPairs b6441 || distinguishes (singletonReturnSignature [32]) b6441) = true := by
  rw [baseline6441, Bool.true_or]

def b6442 : Bucket := ([4549, 367, 1350], [[8, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6442 : b6442.2.all (fun w => decide (numericShortKey w = b6442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6442 : (mixedCheck b6442 || distinguishes numericPairs b6442) = true := by
  rw [show mixedCheck b6442 = true from (numericMixedCheck_eq b6442).symm.trans (by decide +kernel : numericMixedCheck b6442 = true), Bool.true_or]

private theorem pass6442 : (mixedCheck b6442 || distinguishes numericPairs b6442 || distinguishes (singletonReturnSignature [32]) b6442) = true := by
  rw [baseline6442, Bool.true_or]

def b6443 : Bucket := ([4550, 394, 1451], [[9, 9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6443 : b6443.2.all (fun w => decide (numericShortKey w = b6443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6443 : (mixedCheck b6443 || distinguishes numericPairs b6443) = true := by
  rw [show mixedCheck b6443 = true from (numericMixedCheck_eq b6443).symm.trans (by decide +kernel : numericMixedCheck b6443 = true), Bool.true_or]

private theorem pass6443 : (mixedCheck b6443 || distinguishes numericPairs b6443 || distinguishes (singletonReturnSignature [32]) b6443) = true := by
  rw [baseline6443, Bool.true_or]

def b6444 : Bucket := ([4551, 359, 1272], [[7, 7, 6, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6444 : b6444.2.all (fun w => decide (numericShortKey w = b6444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6444 : (mixedCheck b6444 || distinguishes numericPairs b6444) = true := by
  rw [show mixedCheck b6444 = true from (numericMixedCheck_eq b6444).symm.trans (by decide +kernel : numericMixedCheck b6444 = true), Bool.true_or]

private theorem pass6444 : (mixedCheck b6444 || distinguishes numericPairs b6444 || distinguishes (singletonReturnSignature [32]) b6444) = true := by
  rw [baseline6444, Bool.true_or]

def b6445 : Bucket := ([4551, 390, 1442], [[8, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6445 : b6445.2.all (fun w => decide (numericShortKey w = b6445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6445 : (mixedCheck b6445 || distinguishes numericPairs b6445) = true := by
  rw [show mixedCheck b6445 = true from (numericMixedCheck_eq b6445).symm.trans (by decide +kernel : numericMixedCheck b6445 = true), Bool.true_or]

private theorem pass6445 : (mixedCheck b6445 || distinguishes numericPairs b6445 || distinguishes (singletonReturnSignature [32]) b6445) = true := by
  rw [baseline6445, Bool.true_or]

def b6446 : Bucket := ([4551, 403, 1551], [[12, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6446 : b6446.2.all (fun w => decide (numericShortKey w = b6446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6446 : (mixedCheck b6446 || distinguishes numericPairs b6446) = true := by
  rw [show mixedCheck b6446 = true from (numericMixedCheck_eq b6446).symm.trans (by decide +kernel : numericMixedCheck b6446 = true), Bool.true_or]

private theorem pass6446 : (mixedCheck b6446 || distinguishes numericPairs b6446 || distinguishes (singletonReturnSignature [32]) b6446) = true := by
  rw [baseline6446, Bool.true_or]

def b6447 : Bucket := ([4551, 406, 1560], [[13, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6447 : b6447.2.all (fun w => decide (numericShortKey w = b6447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6447 : (mixedCheck b6447 || distinguishes numericPairs b6447) = true := by
  rw [show mixedCheck b6447 = true from (numericMixedCheck_eq b6447).symm.trans (by decide +kernel : numericMixedCheck b6447 = true), Bool.true_or]

private theorem pass6447 : (mixedCheck b6447 || distinguishes numericPairs b6447 || distinguishes (singletonReturnSignature [32]) b6447) = true := by
  rw [baseline6447, Bool.true_or]

def b6448 : Bucket := ([4552, 367, 1304], [[6, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6448 : b6448.2.all (fun w => decide (numericShortKey w = b6448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6448 : (mixedCheck b6448 || distinguishes numericPairs b6448) = true := by
  rw [show mixedCheck b6448 = true from (numericMixedCheck_eq b6448).symm.trans (by decide +kernel : numericMixedCheck b6448 = true), Bool.true_or]

private theorem pass6448 : (mixedCheck b6448 || distinguishes numericPairs b6448 || distinguishes (singletonReturnSignature [32]) b6448) = true := by
  rw [baseline6448, Bool.true_or]

def b6449 : Bucket := ([4552, 386, 1432], [[8, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6449 : b6449.2.all (fun w => decide (numericShortKey w = b6449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6449 : (mixedCheck b6449 || distinguishes numericPairs b6449) = true := by
  rw [show mixedCheck b6449 = true from (numericMixedCheck_eq b6449).symm.trans (by decide +kernel : numericMixedCheck b6449 = true), Bool.true_or]

private theorem pass6449 : (mixedCheck b6449 || distinguishes numericPairs b6449 || distinguishes (singletonReturnSignature [32]) b6449) = true := by
  rw [baseline6449, Bool.true_or]

def b6450 : Bucket := ([4553, 380, 1426], [[8, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6450 : b6450.2.all (fun w => decide (numericShortKey w = b6450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6450 : (mixedCheck b6450 || distinguishes numericPairs b6450) = true := by
  rw [show mixedCheck b6450 = true from (numericMixedCheck_eq b6450).symm.trans (by decide +kernel : numericMixedCheck b6450 = true), Bool.true_or]

private theorem pass6450 : (mixedCheck b6450 || distinguishes numericPairs b6450 || distinguishes (singletonReturnSignature [32]) b6450) = true := by
  rw [baseline6450, Bool.true_or]

def b6451 : Bucket := ([4553, 397, 1527], [[11, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6451 : b6451.2.all (fun w => decide (numericShortKey w = b6451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6451 : (mixedCheck b6451 || distinguishes numericPairs b6451) = true := by
  rw [show mixedCheck b6451 = true from (numericMixedCheck_eq b6451).symm.trans (by decide +kernel : numericMixedCheck b6451 = true), Bool.true_or]

private theorem pass6451 : (mixedCheck b6451 || distinguishes numericPairs b6451 || distinguishes (singletonReturnSignature [32]) b6451) = true := by
  rw [baseline6451, Bool.true_or]

def b6452 : Bucket := ([4555, 383, 1388], [[8, 7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6452 : b6452.2.all (fun w => decide (numericShortKey w = b6452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6452 : (mixedCheck b6452 || distinguishes numericPairs b6452) = true := by
  rw [show mixedCheck b6452 = true from (numericMixedCheck_eq b6452).symm.trans (by decide +kernel : numericMixedCheck b6452 = true), Bool.true_or]

private theorem pass6452 : (mixedCheck b6452 || distinguishes numericPairs b6452 || distinguishes (singletonReturnSignature [32]) b6452) = true := by
  rw [baseline6452, Bool.true_or]

def b6453 : Bucket := ([4556, 375, 1356], [[7, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6453 : b6453.2.all (fun w => decide (numericShortKey w = b6453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6453 : (mixedCheck b6453 || distinguishes numericPairs b6453) = true := by
  rw [show mixedCheck b6453 = true from (numericMixedCheck_eq b6453).symm.trans (by decide +kernel : numericMixedCheck b6453 = true), Bool.true_or]

private theorem pass6453 : (mixedCheck b6453 || distinguishes numericPairs b6453 || distinguishes (singletonReturnSignature [32]) b6453) = true := by
  rw [baseline6453, Bool.true_or]

def b6454 : Bucket := ([4557, 361, 1275], [[8, 8, 6, 6, 2, 2, 2, 2, 1]])

private theorem hs6454 : b6454.2.all (fun w => decide (numericShortKey w = b6454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6454 : (mixedCheck b6454 || distinguishes numericPairs b6454) = true := by
  rw [show mixedCheck b6454 = true from (numericMixedCheck_eq b6454).symm.trans (by decide +kernel : numericMixedCheck b6454 = true), Bool.true_or]

private theorem pass6454 : (mixedCheck b6454 || distinguishes numericPairs b6454 || distinguishes (singletonReturnSignature [32]) b6454) = true := by
  rw [baseline6454, Bool.true_or]

def b6455 : Bucket := ([4557, 364, 1290], [[9, 6, 6, 6, 2, 2, 2, 2, 2], [9, 9, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs6455 : b6455.2.all (fun w => decide (numericShortKey w = b6455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6455 : (mixedCheck b6455 || distinguishes numericPairs b6455) = true := by
  rw [show mixedCheck b6455 = true from (numericMixedCheck_eq b6455).symm.trans (by decide +kernel : numericMixedCheck b6455 = true), Bool.true_or]

private theorem pass6455 : (mixedCheck b6455 || distinguishes numericPairs b6455 || distinguishes (singletonReturnSignature [32]) b6455) = true := by
  rw [baseline6455, Bool.true_or]

def b6456 : Bucket := ([4557, 368, 1336], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6456 : b6456.2.all (fun w => decide (numericShortKey w = b6456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6456 : (mixedCheck b6456 || distinguishes numericPairs b6456) = true := by
  rw [show mixedCheck b6456 = true from (numericMixedCheck_eq b6456).symm.trans (by decide +kernel : numericMixedCheck b6456 = true), Bool.true_or]

private theorem pass6456 : (mixedCheck b6456 || distinguishes numericPairs b6456 || distinguishes (singletonReturnSignature [32]) b6456) = true := by
  rw [baseline6456, Bool.true_or]

def b6457 : Bucket := ([4557, 370, 1346], [[8, 8, 7, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6457 : b6457.2.all (fun w => decide (numericShortKey w = b6457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6457 : (mixedCheck b6457 || distinguishes numericPairs b6457) = true := by
  rw [show mixedCheck b6457 = true from (numericMixedCheck_eq b6457).symm.trans (by decide +kernel : numericMixedCheck b6457 = true), Bool.true_or]

private theorem pass6457 : (mixedCheck b6457 || distinguishes numericPairs b6457 || distinguishes (singletonReturnSignature [32]) b6457) = true := by
  rw [baseline6457, Bool.true_or]

def b6458 : Bucket := ([4557, 393, 1455], [[10, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6458 : b6458.2.all (fun w => decide (numericShortKey w = b6458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6458 : (mixedCheck b6458 || distinguishes numericPairs b6458) = true := by
  rw [show mixedCheck b6458 = true from (numericMixedCheck_eq b6458).symm.trans (by decide +kernel : numericMixedCheck b6458 = true), Bool.true_or]

private theorem pass6458 : (mixedCheck b6458 || distinguishes numericPairs b6458 || distinguishes (singletonReturnSignature [32]) b6458) = true := by
  rw [baseline6458, Bool.true_or]

def b6459 : Bucket := ([4558, 361, 1284], [[6, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6459 : b6459.2.all (fun w => decide (numericShortKey w = b6459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6459 : (mixedCheck b6459 || distinguishes numericPairs b6459) = true := by
  rw [show mixedCheck b6459 = true from (numericMixedCheck_eq b6459).symm.trans (by decide +kernel : numericMixedCheck b6459 = true), Bool.true_or]

private theorem pass6459 : (mixedCheck b6459 || distinguishes numericPairs b6459 || distinguishes (singletonReturnSignature [32]) b6459) = true := by
  rw [baseline6459, Bool.true_or]

def b6460 : Bucket := ([4559, 349, 1208], [[7, 7, 5, 5, 5, 3, 2, 2, 1]])

private theorem hs6460 : b6460.2.all (fun w => decide (numericShortKey w = b6460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6460 : (mixedCheck b6460 || distinguishes numericPairs b6460) = true := by
  rw [show mixedCheck b6460 = true from (numericMixedCheck_eq b6460).symm.trans (by decide +kernel : numericMixedCheck b6460 = true), Bool.true_or]

private theorem pass6460 : (mixedCheck b6460 || distinguishes numericPairs b6460 || distinguishes (singletonReturnSignature [32]) b6460) = true := by
  rw [baseline6460, Bool.true_or]

def b6461 : Bucket := ([4559, 366, 1309], [[6, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6461 : b6461.2.all (fun w => decide (numericShortKey w = b6461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6461 : (mixedCheck b6461 || distinguishes numericPairs b6461) = true := by
  rw [show mixedCheck b6461 = true from (numericMixedCheck_eq b6461).symm.trans (by decide +kernel : numericMixedCheck b6461 = true), Bool.true_or]

private theorem pass6461 : (mixedCheck b6461 || distinguishes numericPairs b6461 || distinguishes (singletonReturnSignature [32]) b6461) = true := by
  rw [baseline6461, Bool.true_or]

def b6462 : Bucket := ([4559, 370, 1378], [[8, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6462 : b6462.2.all (fun w => decide (numericShortKey w = b6462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6462 : (mixedCheck b6462 || distinguishes numericPairs b6462) = true := by
  rw [show mixedCheck b6462 = true from (numericMixedCheck_eq b6462).symm.trans (by decide +kernel : numericMixedCheck b6462 = true), Bool.true_or]

private theorem pass6462 : (mixedCheck b6462 || distinguishes numericPairs b6462 || distinguishes (singletonReturnSignature [32]) b6462) = true := by
  rw [baseline6462, Bool.true_or]

def b6463 : Bucket := ([4559, 390, 1457], [[10, 9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6463 : b6463.2.all (fun w => decide (numericShortKey w = b6463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6463 : (mixedCheck b6463 || distinguishes numericPairs b6463) = true := by
  rw [show mixedCheck b6463 = true from (numericMixedCheck_eq b6463).symm.trans (by decide +kernel : numericMixedCheck b6463 = true), Bool.true_or]

private theorem pass6463 : (mixedCheck b6463 || distinguishes numericPairs b6463 || distinguishes (singletonReturnSignature [32]) b6463) = true := by
  rw [baseline6463, Bool.true_or]

def b6464 : Bucket := ([4559, 391, 1451], [[9, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6464 : b6464.2.all (fun w => decide (numericShortKey w = b6464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6464 : (mixedCheck b6464 || distinguishes numericPairs b6464) = true := by
  rw [show mixedCheck b6464 = true from (numericMixedCheck_eq b6464).symm.trans (by decide +kernel : numericMixedCheck b6464 = true), Bool.true_or]

private theorem pass6464 : (mixedCheck b6464 || distinguishes numericPairs b6464 || distinguishes (singletonReturnSignature [32]) b6464) = true := by
  rw [baseline6464, Bool.true_or]

def b6465 : Bucket := ([4560, 345, 1183], [[8, 7, 5, 5, 5, 3, 3, 1], [8, 7, 7, 5, 5, 2, 2, 1]])

private theorem hs6465 : b6465.2.all (fun w => decide (numericShortKey w = b6465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6465 : (mixedCheck b6465 || distinguishes numericPairs b6465) = true := by
  rw [show mixedCheck b6465 = true from (numericMixedCheck_eq b6465).symm.trans (by decide +kernel : numericMixedCheck b6465 = true), Bool.true_or]

private theorem pass6465 : (mixedCheck b6465 || distinguishes numericPairs b6465 || distinguishes (singletonReturnSignature [32]) b6465) = true := by
  rw [baseline6465, Bool.true_or]

def b6466 : Bucket := ([4561, 352, 1238], [[8, 6, 4, 4, 4, 4, 3, 2, 2]])

private theorem hs6466 : b6466.2.all (fun w => decide (numericShortKey w = b6466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6466 : (mixedCheck b6466 || distinguishes numericPairs b6466) = true := by
  rw [show mixedCheck b6466 = true from (numericMixedCheck_eq b6466).symm.trans (by decide +kernel : numericMixedCheck b6466 = true), Bool.true_or]

private theorem pass6466 : (mixedCheck b6466 || distinguishes numericPairs b6466 || distinguishes (singletonReturnSignature [32]) b6466) = true := by
  rw [baseline6466, Bool.true_or]

def b6467 : Bucket := ([4561, 367, 1308], [[6, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6467 : b6467.2.all (fun w => decide (numericShortKey w = b6467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6467 : (mixedCheck b6467 || distinguishes numericPairs b6467) = true := by
  rw [show mixedCheck b6467 = true from (numericMixedCheck_eq b6467).symm.trans (by decide +kernel : numericMixedCheck b6467 = true), Bool.true_or]

private theorem pass6467 : (mixedCheck b6467 || distinguishes numericPairs b6467 || distinguishes (singletonReturnSignature [32]) b6467) = true := by
  rw [baseline6467, Bool.true_or]

def b6468 : Bucket := ([4561, 370, 1329], [[9, 9, 8, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6468 : b6468.2.all (fun w => decide (numericShortKey w = b6468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6468 : (mixedCheck b6468 || distinguishes numericPairs b6468) = true := by
  rw [show mixedCheck b6468 = true from (numericMixedCheck_eq b6468).symm.trans (by decide +kernel : numericMixedCheck b6468 = true), Bool.true_or]

private theorem pass6468 : (mixedCheck b6468 || distinguishes numericPairs b6468 || distinguishes (singletonReturnSignature [32]) b6468) = true := by
  rw [baseline6468, Bool.true_or]

def b6469 : Bucket := ([4561, 399, 1521], [[10, 8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6469 : b6469.2.all (fun w => decide (numericShortKey w = b6469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6469 : (mixedCheck b6469 || distinguishes numericPairs b6469) = true := by
  rw [show mixedCheck b6469 = true from (numericMixedCheck_eq b6469).symm.trans (by decide +kernel : numericMixedCheck b6469 = true), Bool.true_or]

private theorem pass6469 : (mixedCheck b6469 || distinguishes numericPairs b6469 || distinguishes (singletonReturnSignature [32]) b6469) = true := by
  rw [baseline6469, Bool.true_or]

def b6470 : Bucket := ([4562, 353, 1257], [[9, 5, 5, 5, 5, 3, 3, 1, 1], [9, 7, 7, 5, 5, 1, 1, 1, 1]])

private theorem hs6470 : b6470.2.all (fun w => decide (numericShortKey w = b6470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6470 : (mixedCheck b6470 || distinguishes numericPairs b6470) = true := by
  rw [show mixedCheck b6470 = true from (numericMixedCheck_eq b6470).symm.trans (by decide +kernel : numericMixedCheck b6470 = true), Bool.true_or]

private theorem pass6470 : (mixedCheck b6470 || distinguishes numericPairs b6470 || distinguishes (singletonReturnSignature [32]) b6470) = true := by
  rw [baseline6470, Bool.true_or]

def b6471 : Bucket := ([4563, 370, 1313], [[7, 7, 6, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6471 : b6471.2.all (fun w => decide (numericShortKey w = b6471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6471 : (mixedCheck b6471 || distinguishes numericPairs b6471) = true := by
  rw [show mixedCheck b6471 = true from (numericMixedCheck_eq b6471).symm.trans (by decide +kernel : numericMixedCheck b6471 = true), Bool.true_or]

private theorem pass6471 : (mixedCheck b6471 || distinguishes numericPairs b6471 || distinguishes (singletonReturnSignature [32]) b6471) = true := by
  rw [baseline6471, Bool.true_or]

def b6472 : Bucket := ([4563, 370, 1338], [[6, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6472 : b6472.2.all (fun w => decide (numericShortKey w = b6472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6472 : (mixedCheck b6472 || distinguishes numericPairs b6472) = true := by
  rw [show mixedCheck b6472 = true from (numericMixedCheck_eq b6472).symm.trans (by decide +kernel : numericMixedCheck b6472 = true), Bool.true_or]

private theorem pass6472 : (mixedCheck b6472 || distinguishes numericPairs b6472 || distinguishes (singletonReturnSignature [32]) b6472) = true := by
  rw [baseline6472, Bool.true_or]

def b6473 : Bucket := ([4563, 376, 1350], [[8, 7, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6473 : b6473.2.all (fun w => decide (numericShortKey w = b6473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6473 : (mixedCheck b6473 || distinguishes numericPairs b6473) = true := by
  rw [show mixedCheck b6473 = true from (numericMixedCheck_eq b6473).symm.trans (by decide +kernel : numericMixedCheck b6473 = true), Bool.true_or]

private theorem pass6473 : (mixedCheck b6473 || distinguishes numericPairs b6473 || distinguishes (singletonReturnSignature [32]) b6473) = true := by
  rw [baseline6473, Bool.true_or]

def b6474 : Bucket := ([4564, 349, 1207], [[7, 7, 5, 4, 4, 4, 3, 2, 1]])

private theorem hs6474 : b6474.2.all (fun w => decide (numericShortKey w = b6474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6474 : (mixedCheck b6474 || distinguishes numericPairs b6474) = true := by
  rw [show mixedCheck b6474 = true from (numericMixedCheck_eq b6474).symm.trans (by decide +kernel : numericMixedCheck b6474 = true), Bool.true_or]

private theorem pass6474 : (mixedCheck b6474 || distinguishes numericPairs b6474 || distinguishes (singletonReturnSignature [32]) b6474) = true := by
  rw [baseline6474, Bool.true_or]

def b6475 : Bucket := ([4564, 357, 1264], [[8, 5, 5, 5, 5, 2, 2, 2, 2, 1]])

private theorem hs6475 : b6475.2.all (fun w => decide (numericShortKey w = b6475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6475 : (mixedCheck b6475 || distinguishes numericPairs b6475) = true := by
  rw [show mixedCheck b6475 = true from (numericMixedCheck_eq b6475).symm.trans (by decide +kernel : numericMixedCheck b6475 = true), Bool.true_or]

private theorem pass6475 : (mixedCheck b6475 || distinguishes numericPairs b6475 || distinguishes (singletonReturnSignature [32]) b6475) = true := by
  rw [baseline6475, Bool.true_or]

def b6476 : Bucket := ([4564, 368, 1336], [[6, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6476 : b6476.2.all (fun w => decide (numericShortKey w = b6476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6476 : (mixedCheck b6476 || distinguishes numericPairs b6476) = true := by
  rw [show mixedCheck b6476 = true from (numericMixedCheck_eq b6476).symm.trans (by decide +kernel : numericMixedCheck b6476 = true), Bool.true_or]

private theorem pass6476 : (mixedCheck b6476 || distinguishes numericPairs b6476 || distinguishes (singletonReturnSignature [32]) b6476) = true := by
  rw [baseline6476, Bool.true_or]

def b6477 : Bucket := ([4565, 363, 1282], [[7, 7, 6, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs6477 : b6477.2.all (fun w => decide (numericShortKey w = b6477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6477 : (mixedCheck b6477 || distinguishes numericPairs b6477) = true := by
  rw [show mixedCheck b6477 = true from (numericMixedCheck_eq b6477).symm.trans (by decide +kernel : numericMixedCheck b6477 = true), Bool.true_or]

private theorem pass6477 : (mixedCheck b6477 || distinguishes numericPairs b6477 || distinguishes (singletonReturnSignature [32]) b6477) = true := by
  rw [baseline6477, Bool.true_or]

def b6478 : Bucket := ([4565, 398, 1533], [[11, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6478 : b6478.2.all (fun w => decide (numericShortKey w = b6478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6478 : (mixedCheck b6478 || distinguishes numericPairs b6478) = true := by
  rw [show mixedCheck b6478 = true from (numericMixedCheck_eq b6478).symm.trans (by decide +kernel : numericMixedCheck b6478 = true), Bool.true_or]

private theorem pass6478 : (mixedCheck b6478 || distinguishes numericPairs b6478 || distinguishes (singletonReturnSignature [32]) b6478) = true := by
  rw [baseline6478, Bool.true_or]

def b6479 : Bucket := ([4566, 355, 1232], [[8, 8, 5, 4, 4, 4, 2, 2], [8, 8, 6, 6, 3, 2, 2, 2]])

private theorem hs6479 : b6479.2.all (fun w => decide (numericShortKey w = b6479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6479 : (mixedCheck b6479 || distinguishes numericPairs b6479) = true := by
  rw [show mixedCheck b6479 = true from (numericMixedCheck_eq b6479).symm.trans (by decide +kernel : numericMixedCheck b6479 = true), Bool.true_or]

private theorem pass6479 : (mixedCheck b6479 || distinguishes numericPairs b6479 || distinguishes (singletonReturnSignature [32]) b6479) = true := by
  rw [baseline6479, Bool.true_or]

def b6480 : Bucket := ([4566, 357, 1264], [[6, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6480 : b6480.2.all (fun w => decide (numericShortKey w = b6480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6480 : (mixedCheck b6480 || distinguishes numericPairs b6480) = true := by
  rw [show mixedCheck b6480 = true from (numericMixedCheck_eq b6480).symm.trans (by decide +kernel : numericMixedCheck b6480 = true), Bool.true_or]

private theorem pass6480 : (mixedCheck b6480 || distinguishes numericPairs b6480 || distinguishes (singletonReturnSignature [32]) b6480) = true := by
  rw [baseline6480, Bool.true_or]

def b6481 : Bucket := ([4566, 376, 1398], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6481 : b6481.2.all (fun w => decide (numericShortKey w = b6481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6481 : (mixedCheck b6481 || distinguishes numericPairs b6481) = true := by
  rw [show mixedCheck b6481 = true from (numericMixedCheck_eq b6481).symm.trans (by decide +kernel : numericMixedCheck b6481 = true), Bool.true_or]

private theorem pass6481 : (mixedCheck b6481 || distinguishes numericPairs b6481 || distinguishes (singletonReturnSignature [32]) b6481) = true := by
  rw [baseline6481, Bool.true_or]

def b6482 : Bucket := ([4566, 388, 1450], [[8, 6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6482 : b6482.2.all (fun w => decide (numericShortKey w = b6482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6482 : (mixedCheck b6482 || distinguishes numericPairs b6482) = true := by
  rw [show mixedCheck b6482 = true from (numericMixedCheck_eq b6482).symm.trans (by decide +kernel : numericMixedCheck b6482 = true), Bool.true_or]

private theorem pass6482 : (mixedCheck b6482 || distinguishes numericPairs b6482 || distinguishes (singletonReturnSignature [32]) b6482) = true := by
  rw [baseline6482, Bool.true_or]

def b6483 : Bucket := ([4567, 389, 1448], [[8, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6483 : b6483.2.all (fun w => decide (numericShortKey w = b6483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6483 : (mixedCheck b6483 || distinguishes numericPairs b6483) = true := by
  rw [show mixedCheck b6483 = true from (numericMixedCheck_eq b6483).symm.trans (by decide +kernel : numericMixedCheck b6483 = true), Bool.true_or]

private theorem pass6483 : (mixedCheck b6483 || distinguishes numericPairs b6483 || distinguishes (singletonReturnSignature [32]) b6483) = true := by
  rw [baseline6483, Bool.true_or]

def b6484 : Bucket := ([4567, 399, 1541], [[12, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6484 : b6484.2.all (fun w => decide (numericShortKey w = b6484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6484 : (mixedCheck b6484 || distinguishes numericPairs b6484) = true := by
  rw [show mixedCheck b6484 = true from (numericMixedCheck_eq b6484).symm.trans (by decide +kernel : numericMixedCheck b6484 = true), Bool.true_or]

private theorem pass6484 : (mixedCheck b6484 || distinguishes numericPairs b6484 || distinguishes (singletonReturnSignature [32]) b6484) = true := by
  rw [baseline6484, Bool.true_or]

def b6485 : Bucket := ([4568, 362, 1287], [[7, 7, 7, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6485 : b6485.2.all (fun w => decide (numericShortKey w = b6485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6485 : (mixedCheck b6485 || distinguishes numericPairs b6485) = true := by
  rw [show mixedCheck b6485 = true from (numericMixedCheck_eq b6485).symm.trans (by decide +kernel : numericMixedCheck b6485 = true), Bool.true_or]

private theorem pass6485 : (mixedCheck b6485 || distinguishes numericPairs b6485 || distinguishes (singletonReturnSignature [32]) b6485) = true := by
  rw [baseline6485, Bool.true_or]

def b6486 : Bucket := ([4568, 364, 1300], [[7, 7, 7, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6486 : b6486.2.all (fun w => decide (numericShortKey w = b6486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6486 : (mixedCheck b6486 || distinguishes numericPairs b6486) = true := by
  rw [show mixedCheck b6486 = true from (numericMixedCheck_eq b6486).symm.trans (by decide +kernel : numericMixedCheck b6486 = true), Bool.true_or]

private theorem pass6486 : (mixedCheck b6486 || distinguishes numericPairs b6486 || distinguishes (singletonReturnSignature [32]) b6486) = true := by
  rw [baseline6486, Bool.true_or]

def b6487 : Bucket := ([4568, 394, 1473], [[11, 10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6487 : b6487.2.all (fun w => decide (numericShortKey w = b6487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6487 : (mixedCheck b6487 || distinguishes numericPairs b6487) = true := by
  rw [show mixedCheck b6487 = true from (numericMixedCheck_eq b6487).symm.trans (by decide +kernel : numericMixedCheck b6487 = true), Bool.true_or]

private theorem pass6487 : (mixedCheck b6487 || distinguishes numericPairs b6487 || distinguishes (singletonReturnSignature [32]) b6487) = true := by
  rw [baseline6487, Bool.true_or]

def b6488 : Bucket := ([4569, 355, 1227], [[7, 7, 7, 4, 4, 3, 2, 2, 1]])

private theorem hs6488 : b6488.2.all (fun w => decide (numericShortKey w = b6488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6488 : (mixedCheck b6488 || distinguishes numericPairs b6488) = true := by
  rw [show mixedCheck b6488 = true from (numericMixedCheck_eq b6488).symm.trans (by decide +kernel : numericMixedCheck b6488 = true), Bool.true_or]

private theorem pass6488 : (mixedCheck b6488 || distinguishes numericPairs b6488 || distinguishes (singletonReturnSignature [32]) b6488) = true := by
  rw [baseline6488, Bool.true_or]

def b6489 : Bucket := ([4569, 358, 1247], [[8, 8, 5, 5, 3, 3, 3, 2], [8, 8, 7, 4, 4, 2, 2, 2]])

private theorem hs6489 : b6489.2.all (fun w => decide (numericShortKey w = b6489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6489 : (mixedCheck b6489 || distinguishes numericPairs b6489) = true := by
  rw [show mixedCheck b6489 = true from (numericMixedCheck_eq b6489).symm.trans (by decide +kernel : numericMixedCheck b6489 = true), Bool.true_or]

private theorem pass6489 : (mixedCheck b6489 || distinguishes numericPairs b6489 || distinguishes (singletonReturnSignature [32]) b6489) = true := by
  rw [baseline6489, Bool.true_or]

def b6490 : Bucket := ([4569, 382, 1364], [[7, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6490 : b6490.2.all (fun w => decide (numericShortKey w = b6490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6490 : (mixedCheck b6490 || distinguishes numericPairs b6490) = true := by
  rw [show mixedCheck b6490 = true from (numericMixedCheck_eq b6490).symm.trans (by decide +kernel : numericMixedCheck b6490 = true), Bool.true_or]

private theorem pass6490 : (mixedCheck b6490 || distinguishes numericPairs b6490 || distinguishes (singletonReturnSignature [32]) b6490) = true := by
  rw [baseline6490, Bool.true_or]

def b6491 : Bucket := ([4571, 364, 1301], [[7, 7, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6491 : b6491.2.all (fun w => decide (numericShortKey w = b6491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6491 : (mixedCheck b6491 || distinguishes numericPairs b6491) = true := by
  rw [show mixedCheck b6491 = true from (numericMixedCheck_eq b6491).symm.trans (by decide +kernel : numericMixedCheck b6491 = true), Bool.true_or]

private theorem pass6491 : (mixedCheck b6491 || distinguishes numericPairs b6491 || distinguishes (singletonReturnSignature [32]) b6491) = true := by
  rw [baseline6491, Bool.true_or]

def b6492 : Bucket := ([4571, 364, 1322], [[8, 5, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6492 : b6492.2.all (fun w => decide (numericShortKey w = b6492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6492 : (mixedCheck b6492 || distinguishes numericPairs b6492) = true := by
  rw [show mixedCheck b6492 = true from (numericMixedCheck_eq b6492).symm.trans (by decide +kernel : numericMixedCheck b6492 = true), Bool.true_or]

private theorem pass6492 : (mixedCheck b6492 || distinguishes numericPairs b6492 || distinguishes (singletonReturnSignature [32]) b6492) = true := by
  rw [baseline6492, Bool.true_or]

def b6493 : Bucket := ([4571, 365, 1316], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6493 : b6493.2.all (fun w => decide (numericShortKey w = b6493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6493 : (mixedCheck b6493 || distinguishes numericPairs b6493) = true := by
  rw [show mixedCheck b6493 = true from (numericMixedCheck_eq b6493).symm.trans (by decide +kernel : numericMixedCheck b6493 = true), Bool.true_or]

private theorem pass6493 : (mixedCheck b6493 || distinguishes numericPairs b6493 || distinguishes (singletonReturnSignature [32]) b6493) = true := by
  rw [baseline6493, Bool.true_or]

def b6494 : Bucket := ([4571, 390, 1441], [[10, 10, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6494 : b6494.2.all (fun w => decide (numericShortKey w = b6494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6494 : (mixedCheck b6494 || distinguishes numericPairs b6494) = true := by
  rw [show mixedCheck b6494 = true from (numericMixedCheck_eq b6494).symm.trans (by decide +kernel : numericMixedCheck b6494 = true), Bool.true_or]

private theorem pass6494 : (mixedCheck b6494 || distinguishes numericPairs b6494 || distinguishes (singletonReturnSignature [32]) b6494) = true := by
  rw [baseline6494, Bool.true_or]

def b6495 : Bucket := ([4572, 362, 1268], [[8, 8, 7, 3, 3, 3, 3, 1, 1]])

private theorem hs6495 : b6495.2.all (fun w => decide (numericShortKey w = b6495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6495 : (mixedCheck b6495 || distinguishes numericPairs b6495) = true := by
  rw [show mixedCheck b6495 = true from (numericMixedCheck_eq b6495).symm.trans (by decide +kernel : numericMixedCheck b6495 = true), Bool.true_or]

private theorem pass6495 : (mixedCheck b6495 || distinguishes numericPairs b6495 || distinguishes (singletonReturnSignature [32]) b6495) = true := by
  rw [baseline6495, Bool.true_or]

def b6496 : Bucket := ([4573, 384, 1399], [[8, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6496 : b6496.2.all (fun w => decide (numericShortKey w = b6496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6496 : (mixedCheck b6496 || distinguishes numericPairs b6496) = true := by
  rw [show mixedCheck b6496 = true from (numericMixedCheck_eq b6496).symm.trans (by decide +kernel : numericMixedCheck b6496 = true), Bool.true_or]

private theorem pass6496 : (mixedCheck b6496 || distinguishes numericPairs b6496 || distinguishes (singletonReturnSignature [32]) b6496) = true := by
  rw [baseline6496, Bool.true_or]

def b6497 : Bucket := ([4574, 343, 1174], [[7, 6, 5, 5, 4, 4, 3, 2, 1]])

private theorem hs6497 : b6497.2.all (fun w => decide (numericShortKey w = b6497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6497 : (mixedCheck b6497 || distinguishes numericPairs b6497) = true := by
  rw [show mixedCheck b6497 = true from (numericMixedCheck_eq b6497).symm.trans (by decide +kernel : numericMixedCheck b6497 = true), Bool.true_or]

private theorem pass6497 : (mixedCheck b6497 || distinguishes numericPairs b6497 || distinguishes (singletonReturnSignature [32]) b6497) = true := by
  rw [baseline6497, Bool.true_or]

def b6498 : Bucket := ([4574, 378, 1361], [[6, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6498 : b6498.2.all (fun w => decide (numericShortKey w = b6498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6498 : (mixedCheck b6498 || distinguishes numericPairs b6498) = true := by
  rw [show mixedCheck b6498 = true from (numericMixedCheck_eq b6498).symm.trans (by decide +kernel : numericMixedCheck b6498 = true), Bool.true_or]

private theorem pass6498 : (mixedCheck b6498 || distinguishes numericPairs b6498 || distinguishes (singletonReturnSignature [32]) b6498) = true := by
  rw [baseline6498, Bool.true_or]

def b6499 : Bucket := ([4574, 392, 1484], [[11, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6499 : b6499.2.all (fun w => decide (numericShortKey w = b6499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6499 : (mixedCheck b6499 || distinguishes numericPairs b6499) = true := by
  rw [show mixedCheck b6499 = true from (numericMixedCheck_eq b6499).symm.trans (by decide +kernel : numericMixedCheck b6499 = true), Bool.true_or]

private theorem pass6499 : (mixedCheck b6499 || distinguishes numericPairs b6499 || distinguishes (singletonReturnSignature [32]) b6499) = true := by
  rw [baseline6499, Bool.true_or]

def b6500 : Bucket := ([4575, 354, 1253], [[8, 5, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs6500 : b6500.2.all (fun w => decide (numericShortKey w = b6500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6500 : (mixedCheck b6500 || distinguishes numericPairs b6500) = true := by
  rw [show mixedCheck b6500 = true from (numericMixedCheck_eq b6500).symm.trans (by decide +kernel : numericMixedCheck b6500 = true), Bool.true_or]

private theorem pass6500 : (mixedCheck b6500 || distinguishes numericPairs b6500 || distinguishes (singletonReturnSignature [32]) b6500) = true := by
  rw [baseline6500, Bool.true_or]

def b6501 : Bucket := ([4575, 359, 1277], [[7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6501 : b6501.2.all (fun w => decide (numericShortKey w = b6501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6501 : (mixedCheck b6501 || distinguishes numericPairs b6501) = true := by
  rw [show mixedCheck b6501 = true from (numericMixedCheck_eq b6501).symm.trans (by decide +kernel : numericMixedCheck b6501 = true), Bool.true_or]

private theorem pass6501 : (mixedCheck b6501 || distinguishes numericPairs b6501 || distinguishes (singletonReturnSignature [32]) b6501) = true := by
  rw [baseline6501, Bool.true_or]

def b6502 : Bucket := ([4575, 360, 1254], [[8, 8, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs6502 : b6502.2.all (fun w => decide (numericShortKey w = b6502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6502 : (mixedCheck b6502 || distinguishes numericPairs b6502) = true := by
  rw [show mixedCheck b6502 = true from (numericMixedCheck_eq b6502).symm.trans (by decide +kernel : numericMixedCheck b6502 = true), Bool.true_or]

private theorem pass6502 : (mixedCheck b6502 || distinguishes numericPairs b6502 || distinguishes (singletonReturnSignature [32]) b6502) = true := by
  rw [baseline6502, Bool.true_or]

def b6503 : Bucket := ([4575, 373, 1384], [[7, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6503 : b6503.2.all (fun w => decide (numericShortKey w = b6503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6503 : (mixedCheck b6503 || distinguishes numericPairs b6503) = true := by
  rw [show mixedCheck b6503 = true from (numericMixedCheck_eq b6503).symm.trans (by decide +kernel : numericMixedCheck b6503 = true), Bool.true_or]

private theorem pass6503 : (mixedCheck b6503 || distinguishes numericPairs b6503 || distinguishes (singletonReturnSignature [32]) b6503) = true := by
  rw [baseline6503, Bool.true_or]

def b6504 : Bucket := ([4575, 391, 1451], [[10, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6504 : b6504.2.all (fun w => decide (numericShortKey w = b6504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6504 : (mixedCheck b6504 || distinguishes numericPairs b6504) = true := by
  rw [show mixedCheck b6504 = true from (numericMixedCheck_eq b6504).symm.trans (by decide +kernel : numericMixedCheck b6504 = true), Bool.true_or]

private theorem pass6504 : (mixedCheck b6504 || distinguishes numericPairs b6504 || distinguishes (singletonReturnSignature [32]) b6504) = true := by
  rw [baseline6504, Bool.true_or]

def b6505 : Bucket := ([4576, 380, 1391], [[9, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6505 : b6505.2.all (fun w => decide (numericShortKey w = b6505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6505 : (mixedCheck b6505 || distinguishes numericPairs b6505) = true := by
  rw [show mixedCheck b6505 = true from (numericMixedCheck_eq b6505).symm.trans (by decide +kernel : numericMixedCheck b6505 = true), Bool.true_or]

private theorem pass6505 : (mixedCheck b6505 || distinguishes numericPairs b6505 || distinguishes (singletonReturnSignature [32]) b6505) = true := by
  rw [baseline6505, Bool.true_or]

def b6506 : Bucket := ([4577, 363, 1286], [[6, 5, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6506 : b6506.2.all (fun w => decide (numericShortKey w = b6506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6506 : (mixedCheck b6506 || distinguishes numericPairs b6506) = true := by
  rw [show mixedCheck b6506 = true from (numericMixedCheck_eq b6506).symm.trans (by decide +kernel : numericMixedCheck b6506 = true), Bool.true_or]

private theorem pass6506 : (mixedCheck b6506 || distinguishes numericPairs b6506 || distinguishes (singletonReturnSignature [32]) b6506) = true := by
  rw [baseline6506, Bool.true_or]

def b6507 : Bucket := ([4577, 369, 1333], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6507 : b6507.2.all (fun w => decide (numericShortKey w = b6507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6507 : (mixedCheck b6507 || distinguishes numericPairs b6507) = true := by
  rw [show mixedCheck b6507 = true from (numericMixedCheck_eq b6507).symm.trans (by decide +kernel : numericMixedCheck b6507 = true), Bool.true_or]

private theorem pass6507 : (mixedCheck b6507 || distinguishes numericPairs b6507 || distinguishes (singletonReturnSignature [32]) b6507) = true := by
  rw [baseline6507, Bool.true_or]

def b6508 : Bucket := ([4577, 398, 1502], [[11, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6508 : b6508.2.all (fun w => decide (numericShortKey w = b6508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6508 : (mixedCheck b6508 || distinguishes numericPairs b6508) = true := by
  rw [show mixedCheck b6508 = true from (numericMixedCheck_eq b6508).symm.trans (by decide +kernel : numericMixedCheck b6508 = true), Bool.true_or]

private theorem pass6508 : (mixedCheck b6508 || distinguishes numericPairs b6508 || distinguishes (singletonReturnSignature [32]) b6508) = true := by
  rw [baseline6508, Bool.true_or]

def b6509 : Bucket := ([4578, 363, 1309], [[8, 7, 6, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6509 : b6509.2.all (fun w => decide (numericShortKey w = b6509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6509 : (mixedCheck b6509 || distinguishes numericPairs b6509) = true := by
  rw [show mixedCheck b6509 = true from (numericMixedCheck_eq b6509).symm.trans (by decide +kernel : numericMixedCheck b6509 = true), Bool.true_or]

private theorem pass6509 : (mixedCheck b6509 || distinguishes numericPairs b6509 || distinguishes (singletonReturnSignature [32]) b6509) = true := by
  rw [baseline6509, Bool.true_or]

def b6510 : Bucket := ([4578, 372, 1383], [[8, 6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6510 : b6510.2.all (fun w => decide (numericShortKey w = b6510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6510 : (mixedCheck b6510 || distinguishes numericPairs b6510) = true := by
  rw [show mixedCheck b6510 = true from (numericMixedCheck_eq b6510).symm.trans (by decide +kernel : numericMixedCheck b6510 = true), Bool.true_or]

private theorem pass6510 : (mixedCheck b6510 || distinguishes numericPairs b6510 || distinguishes (singletonReturnSignature [32]) b6510) = true := by
  rw [baseline6510, Bool.true_or]

def b6511 : Bucket := ([4578, 373, 1364], [[8, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6511 : b6511.2.all (fun w => decide (numericShortKey w = b6511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6511 : (mixedCheck b6511 || distinguishes numericPairs b6511) = true := by
  rw [show mixedCheck b6511 = true from (numericMixedCheck_eq b6511).symm.trans (by decide +kernel : numericMixedCheck b6511 = true), Bool.true_or]

private theorem pass6511 : (mixedCheck b6511 || distinguishes numericPairs b6511 || distinguishes (singletonReturnSignature [32]) b6511) = true := by
  rw [baseline6511, Bool.true_or]

def b6512 : Bucket := ([4578, 383, 1460], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6512 : b6512.2.all (fun w => decide (numericShortKey w = b6512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6512 : (mixedCheck b6512 || distinguishes numericPairs b6512) = true := by
  rw [show mixedCheck b6512 = true from (numericMixedCheck_eq b6512).symm.trans (by decide +kernel : numericMixedCheck b6512 = true), Bool.true_or]

private theorem pass6512 : (mixedCheck b6512 || distinguishes numericPairs b6512 || distinguishes (singletonReturnSignature [32]) b6512) = true := by
  rw [baseline6512, Bool.true_or]

def b6513 : Bucket := ([4578, 400, 1513], [[11, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6513 : b6513.2.all (fun w => decide (numericShortKey w = b6513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6513 : (mixedCheck b6513 || distinguishes numericPairs b6513) = true := by
  rw [show mixedCheck b6513 = true from (numericMixedCheck_eq b6513).symm.trans (by decide +kernel : numericMixedCheck b6513 = true), Bool.true_or]

private theorem pass6513 : (mixedCheck b6513 || distinguishes numericPairs b6513 || distinguishes (singletonReturnSignature [32]) b6513) = true := by
  rw [baseline6513, Bool.true_or]

def b6514 : Bucket := ([4579, 384, 1399], [[8, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6514 : b6514.2.all (fun w => decide (numericShortKey w = b6514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6514 : (mixedCheck b6514 || distinguishes numericPairs b6514) = true := by
  rw [show mixedCheck b6514 = true from (numericMixedCheck_eq b6514).symm.trans (by decide +kernel : numericMixedCheck b6514 = true), Bool.true_or]

private theorem pass6514 : (mixedCheck b6514 || distinguishes numericPairs b6514 || distinguishes (singletonReturnSignature [32]) b6514) = true := by
  rw [baseline6514, Bool.true_or]

def b6515 : Bucket := ([4580, 360, 1275], [[7, 5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6515 : b6515.2.all (fun w => decide (numericShortKey w = b6515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6515 : (mixedCheck b6515 || distinguishes numericPairs b6515) = true := by
  rw [show mixedCheck b6515 = true from (numericMixedCheck_eq b6515).symm.trans (by decide +kernel : numericMixedCheck b6515 = true), Bool.true_or]

private theorem pass6515 : (mixedCheck b6515 || distinguishes numericPairs b6515 || distinguishes (singletonReturnSignature [32]) b6515) = true := by
  rw [baseline6515, Bool.true_or]

def b6516 : Bucket := ([4581, 354, 1241], [[7, 6, 4, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs6516 : b6516.2.all (fun w => decide (numericShortKey w = b6516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6516 : (mixedCheck b6516 || distinguishes numericPairs b6516) = true := by
  rw [show mixedCheck b6516 = true from (numericMixedCheck_eq b6516).symm.trans (by decide +kernel : numericMixedCheck b6516 = true), Bool.true_or]

private theorem pass6516 : (mixedCheck b6516 || distinguishes numericPairs b6516 || distinguishes (singletonReturnSignature [32]) b6516) = true := by
  rw [baseline6516, Bool.true_or]

def b6517 : Bucket := ([4581, 367, 1321], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6517 : b6517.2.all (fun w => decide (numericShortKey w = b6517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6517 : (mixedCheck b6517 || distinguishes numericPairs b6517) = true := by
  rw [show mixedCheck b6517 = true from (numericMixedCheck_eq b6517).symm.trans (by decide +kernel : numericMixedCheck b6517 = true), Bool.true_or]

private theorem pass6517 : (mixedCheck b6517 || distinguishes numericPairs b6517 || distinguishes (singletonReturnSignature [32]) b6517) = true := by
  rw [baseline6517, Bool.true_or]

def b6518 : Bucket := ([4582, 399, 1553], [[12, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6518 : b6518.2.all (fun w => decide (numericShortKey w = b6518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6518 : (mixedCheck b6518 || distinguishes numericPairs b6518) = true := by
  rw [show mixedCheck b6518 = true from (numericMixedCheck_eq b6518).symm.trans (by decide +kernel : numericMixedCheck b6518 = true), Bool.true_or]

private theorem pass6518 : (mixedCheck b6518 || distinguishes numericPairs b6518 || distinguishes (singletonReturnSignature [32]) b6518) = true := by
  rw [baseline6518, Bool.true_or]

def b6519 : Bucket := ([4583, 392, 1465], [[8, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6519 : b6519.2.all (fun w => decide (numericShortKey w = b6519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6519 : (mixedCheck b6519 || distinguishes numericPairs b6519) = true := by
  rw [show mixedCheck b6519 = true from (numericMixedCheck_eq b6519).symm.trans (by decide +kernel : numericMixedCheck b6519 = true), Bool.true_or]

private theorem pass6519 : (mixedCheck b6519 || distinguishes numericPairs b6519 || distinguishes (singletonReturnSignature [32]) b6519) = true := by
  rw [baseline6519, Bool.true_or]

def b6520 : Bucket := ([4583, 396, 1461], [[10, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6520 : b6520.2.all (fun w => decide (numericShortKey w = b6520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6520 : (mixedCheck b6520 || distinguishes numericPairs b6520) = true := by
  rw [show mixedCheck b6520 = true from (numericMixedCheck_eq b6520).symm.trans (by decide +kernel : numericMixedCheck b6520 = true), Bool.true_or]

private theorem pass6520 : (mixedCheck b6520 || distinguishes numericPairs b6520 || distinguishes (singletonReturnSignature [32]) b6520) = true := by
  rw [baseline6520, Bool.true_or]

def b6521 : Bucket := ([4585, 355, 1254], [[7, 6, 4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs6521 : b6521.2.all (fun w => decide (numericShortKey w = b6521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6521 : (mixedCheck b6521 || distinguishes numericPairs b6521) = true := by
  rw [show mixedCheck b6521 = true from (numericMixedCheck_eq b6521).symm.trans (by decide +kernel : numericMixedCheck b6521 = true), Bool.true_or]

private theorem pass6521 : (mixedCheck b6521 || distinguishes numericPairs b6521 || distinguishes (singletonReturnSignature [32]) b6521) = true := by
  rw [baseline6521, Bool.true_or]

def b6522 : Bucket := ([4585, 363, 1299], [[7, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6522 : b6522.2.all (fun w => decide (numericShortKey w = b6522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6522 : (mixedCheck b6522 || distinguishes numericPairs b6522) = true := by
  rw [show mixedCheck b6522 = true from (numericMixedCheck_eq b6522).symm.trans (by decide +kernel : numericMixedCheck b6522 = true), Bool.true_or]

private theorem pass6522 : (mixedCheck b6522 || distinguishes numericPairs b6522 || distinguishes (singletonReturnSignature [32]) b6522) = true := by
  rw [baseline6522, Bool.true_or]

def b6523 : Bucket := ([4585, 387, 1444], [[8, 8, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6523 : b6523.2.all (fun w => decide (numericShortKey w = b6523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6523 : (mixedCheck b6523 || distinguishes numericPairs b6523) = true := by
  rw [show mixedCheck b6523 = true from (numericMixedCheck_eq b6523).symm.trans (by decide +kernel : numericMixedCheck b6523 = true), Bool.true_or]

private theorem pass6523 : (mixedCheck b6523 || distinguishes numericPairs b6523 || distinguishes (singletonReturnSignature [32]) b6523) = true := by
  rw [baseline6523, Bool.true_or]

def b6524 : Bucket := ([4585, 390, 1410], [[8, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6524 : b6524.2.all (fun w => decide (numericShortKey w = b6524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6524 : (mixedCheck b6524 || distinguishes numericPairs b6524) = true := by
  rw [show mixedCheck b6524 = true from (numericMixedCheck_eq b6524).symm.trans (by decide +kernel : numericMixedCheck b6524 = true), Bool.true_or]

private theorem pass6524 : (mixedCheck b6524 || distinguishes numericPairs b6524 || distinguishes (singletonReturnSignature [32]) b6524) = true := by
  rw [baseline6524, Bool.true_or]

def b6525 : Bucket := ([4586, 356, 1224], [[7, 6, 6, 6, 3, 2, 2, 2, 2, 1]])

private theorem hs6525 : b6525.2.all (fun w => decide (numericShortKey w = b6525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6525 : (mixedCheck b6525 || distinguishes numericPairs b6525) = true := by
  rw [show mixedCheck b6525 = true from (numericMixedCheck_eq b6525).symm.trans (by decide +kernel : numericMixedCheck b6525 = true), Bool.true_or]

private theorem pass6525 : (mixedCheck b6525 || distinguishes numericPairs b6525 || distinguishes (singletonReturnSignature [32]) b6525) = true := by
  rw [baseline6525, Bool.true_or]

def b6526 : Bucket := ([4586, 393, 1479], [[10, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6526 : b6526.2.all (fun w => decide (numericShortKey w = b6526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6526 : (mixedCheck b6526 || distinguishes numericPairs b6526) = true := by
  rw [show mixedCheck b6526 = true from (numericMixedCheck_eq b6526).symm.trans (by decide +kernel : numericMixedCheck b6526 = true), Bool.true_or]

private theorem pass6526 : (mixedCheck b6526 || distinguishes numericPairs b6526 || distinguishes (singletonReturnSignature [32]) b6526) = true := by
  rw [baseline6526, Bool.true_or]

def b6527 : Bucket := ([4587, 357, 1267], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6527 : b6527.2.all (fun w => decide (numericShortKey w = b6527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6527 : (mixedCheck b6527 || distinguishes numericPairs b6527) = true := by
  rw [show mixedCheck b6527 = true from (numericMixedCheck_eq b6527).symm.trans (by decide +kernel : numericMixedCheck b6527 = true), Bool.true_or]

private theorem pass6527 : (mixedCheck b6527 || distinguishes numericPairs b6527 || distinguishes (singletonReturnSignature [32]) b6527) = true := by
  rw [baseline6527, Bool.true_or]

def chunk50 : List Bucket := [b6400, b6401, b6402, b6403, b6404, b6405, b6406, b6407, b6408, b6409, b6410, b6411, b6412, b6413, b6414, b6415, b6416, b6417, b6418, b6419, b6420, b6421, b6422, b6423, b6424, b6425, b6426, b6427, b6428, b6429, b6430, b6431, b6432, b6433, b6434, b6435, b6436, b6437, b6438, b6439, b6440, b6441, b6442, b6443, b6444, b6445, b6446, b6447, b6448, b6449, b6450, b6451, b6452, b6453, b6454, b6455, b6456, b6457, b6458, b6459, b6460, b6461, b6462, b6463, b6464, b6465, b6466, b6467, b6468, b6469, b6470, b6471, b6472, b6473, b6474, b6475, b6476, b6477, b6478, b6479, b6480, b6481, b6482, b6483, b6484, b6485, b6486, b6487, b6488, b6489, b6490, b6491, b6492, b6493, b6494, b6495, b6496, b6497, b6498, b6499, b6500, b6501, b6502, b6503, b6504, b6505, b6506, b6507, b6508, b6509, b6510, b6511, b6512, b6513, b6514, b6515, b6516, b6517, b6518, b6519, b6520, b6521, b6522, b6523, b6524, b6525, b6526, b6527]

theorem chunk50_checks : chunk50.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk50, List.all_cons, List.all_nil, Bool.true_and, pass6400, pass6401, pass6402, pass6403, pass6404, pass6405, pass6406, pass6407, pass6408, pass6409, pass6410, pass6411, pass6412, pass6413, pass6414, pass6415, pass6416, pass6417, pass6418, pass6419, pass6420, pass6421, pass6422, pass6423, pass6424, pass6425, pass6426, pass6427, pass6428, pass6429, pass6430, pass6431, pass6432, pass6433, pass6434, pass6435, pass6436, pass6437, pass6438, pass6439, pass6440, pass6441, pass6442, pass6443, pass6444, pass6445, pass6446, pass6447, pass6448, pass6449, pass6450, pass6451, pass6452, pass6453, pass6454, pass6455, pass6456, pass6457, pass6458, pass6459, pass6460, pass6461, pass6462, pass6463, pass6464, pass6465, pass6466, pass6467, pass6468, pass6469, pass6470, pass6471, pass6472, pass6473, pass6474, pass6475, pass6476, pass6477, pass6478, pass6479, pass6480, pass6481, pass6482, pass6483, pass6484, pass6485, pass6486, pass6487, pass6488, pass6489, pass6490, pass6491, pass6492, pass6493, pass6494, pass6495, pass6496, pass6497, pass6498, pass6499, pass6500, pass6501, pass6502, pass6503, pass6504, pass6505, pass6506, pass6507, pass6508, pass6509, pass6510, pass6511, pass6512, pass6513, pass6514, pass6515, pass6516, pass6517, pass6518, pass6519, pass6520, pass6521, pass6522, pass6523, pass6524, pass6525, pass6526, pass6527]

theorem chunk50_keys : chunk50.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk50, List.all_cons, List.all_nil, Bool.true_and, hs6400, hs6401, hs6402, hs6403, hs6404, hs6405, hs6406, hs6407, hs6408, hs6409, hs6410, hs6411, hs6412, hs6413, hs6414, hs6415, hs6416, hs6417, hs6418, hs6419, hs6420, hs6421, hs6422, hs6423, hs6424, hs6425, hs6426, hs6427, hs6428, hs6429, hs6430, hs6431, hs6432, hs6433, hs6434, hs6435, hs6436, hs6437, hs6438, hs6439, hs6440, hs6441, hs6442, hs6443, hs6444, hs6445, hs6446, hs6447, hs6448, hs6449, hs6450, hs6451, hs6452, hs6453, hs6454, hs6455, hs6456, hs6457, hs6458, hs6459, hs6460, hs6461, hs6462, hs6463, hs6464, hs6465, hs6466, hs6467, hs6468, hs6469, hs6470, hs6471, hs6472, hs6473, hs6474, hs6475, hs6476, hs6477, hs6478, hs6479, hs6480, hs6481, hs6482, hs6483, hs6484, hs6485, hs6486, hs6487, hs6488, hs6489, hs6490, hs6491, hs6492, hs6493, hs6494, hs6495, hs6496, hs6497, hs6498, hs6499, hs6500, hs6501, hs6502, hs6503, hs6504, hs6505, hs6506, hs6507, hs6508, hs6509, hs6510, hs6511, hs6512, hs6513, hs6514, hs6515, hs6516, hs6517, hs6518, hs6519, hs6520, hs6521, hs6522, hs6523, hs6524, hs6525, hs6526, hs6527]

end AllDiagrams.NumericCompact37
