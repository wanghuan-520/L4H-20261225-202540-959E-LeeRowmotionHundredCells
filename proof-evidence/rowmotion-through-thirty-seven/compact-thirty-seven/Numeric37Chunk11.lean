import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1408 : Bucket := ([2023, 305, 805], [[5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1408 : b1408.2.all (fun w => decide (numericShortKey w = b1408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1408 : (mixedCheck b1408 || distinguishes numericPairs b1408) = true := by
  rw [show mixedCheck b1408 = true from (numericMixedCheck_eq b1408).symm.trans (by decide +kernel : numericMixedCheck b1408 = true), Bool.true_or]

private theorem pass1408 : (mixedCheck b1408 || distinguishes numericPairs b1408 || distinguishes (singletonReturnSignature [32]) b1408) = true := by
  rw [baseline1408, Bool.true_or]

def b1409 : Bucket := ([2023, 361, 1008], [[9, 9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1409 : b1409.2.all (fun w => decide (numericShortKey w = b1409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1409 : (mixedCheck b1409 || distinguishes numericPairs b1409) = true := by
  rw [show mixedCheck b1409 = true from (numericMixedCheck_eq b1409).symm.trans (by decide +kernel : numericMixedCheck b1409 = true), Bool.true_or]

private theorem pass1409 : (mixedCheck b1409 || distinguishes numericPairs b1409 || distinguishes (singletonReturnSignature [32]) b1409) = true := by
  rw [baseline1409, Bool.true_or]

def b1410 : Bucket := ([2024, 315, 903], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1410 : b1410.2.all (fun w => decide (numericShortKey w = b1410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1410 : (mixedCheck b1410 || distinguishes numericPairs b1410) = true := by
  rw [show mixedCheck b1410 = true from (numericMixedCheck_eq b1410).symm.trans (by decide +kernel : numericMixedCheck b1410 = true), Bool.true_or]

private theorem pass1410 : (mixedCheck b1410 || distinguishes numericPairs b1410 || distinguishes (singletonReturnSignature [32]) b1410) = true := by
  rw [baseline1410, Bool.true_or]

def b1411 : Bucket := ([2025, 333, 935], [[4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1411 : b1411.2.all (fun w => decide (numericShortKey w = b1411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1411 : (mixedCheck b1411 || distinguishes numericPairs b1411) = true := by
  rw [show mixedCheck b1411 = true from (numericMixedCheck_eq b1411).symm.trans (by decide +kernel : numericMixedCheck b1411 = true), Bool.true_or]

private theorem pass1411 : (mixedCheck b1411 || distinguishes numericPairs b1411 || distinguishes (singletonReturnSignature [32]) b1411) = true := by
  rw [baseline1411, Bool.true_or]

def b1412 : Bucket := ([2026, 294, 748], [[6, 5, 5, 5, 5, 4, 4, 3]])

private theorem hs1412 : b1412.2.all (fun w => decide (numericShortKey w = b1412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1412 : (mixedCheck b1412 || distinguishes numericPairs b1412) = true := by
  rw [show mixedCheck b1412 = true from (numericMixedCheck_eq b1412).symm.trans (by decide +kernel : numericMixedCheck b1412 = true), Bool.true_or]

private theorem pass1412 : (mixedCheck b1412 || distinguishes numericPairs b1412 || distinguishes (singletonReturnSignature [32]) b1412) = true := by
  rw [baseline1412, Bool.true_or]

def b1413 : Bucket := ([2026, 325, 862], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1413 : b1413.2.all (fun w => decide (numericShortKey w = b1413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1413 : (mixedCheck b1413 || distinguishes numericPairs b1413) = true := by
  rw [show mixedCheck b1413 = true from (numericMixedCheck_eq b1413).symm.trans (by decide +kernel : numericMixedCheck b1413 = true), Bool.true_or]

private theorem pass1413 : (mixedCheck b1413 || distinguishes numericPairs b1413 || distinguishes (singletonReturnSignature [32]) b1413) = true := by
  rw [baseline1413, Bool.true_or]

def b1414 : Bucket := ([2026, 340, 908], [[5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1414 : b1414.2.all (fun w => decide (numericShortKey w = b1414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1414 : (mixedCheck b1414 || distinguishes numericPairs b1414) = true := by
  rw [show mixedCheck b1414 = true from (numericMixedCheck_eq b1414).symm.trans (by decide +kernel : numericMixedCheck b1414 = true), Bool.true_or]

private theorem pass1414 : (mixedCheck b1414 || distinguishes numericPairs b1414 || distinguishes (singletonReturnSignature [32]) b1414) = true := by
  rw [baseline1414, Bool.true_or]

def b1415 : Bucket := ([2026, 370, 1060], [[12, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1415 : b1415.2.all (fun w => decide (numericShortKey w = b1415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1415 : (mixedCheck b1415 || distinguishes numericPairs b1415) = true := by
  rw [show mixedCheck b1415 = true from (numericMixedCheck_eq b1415).symm.trans (by decide +kernel : numericMixedCheck b1415 = true), Bool.true_or]

private theorem pass1415 : (mixedCheck b1415 || distinguishes numericPairs b1415 || distinguishes (singletonReturnSignature [32]) b1415) = true := by
  rw [baseline1415, Bool.true_or]

def b1416 : Bucket := ([2027, 333, 933], [[6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1416 : b1416.2.all (fun w => decide (numericShortKey w = b1416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1416 : (mixedCheck b1416 || distinguishes numericPairs b1416) = true := by
  rw [show mixedCheck b1416 = true from (numericMixedCheck_eq b1416).symm.trans (by decide +kernel : numericMixedCheck b1416 = true), Bool.true_or]

private theorem pass1416 : (mixedCheck b1416 || distinguishes numericPairs b1416 || distinguishes (singletonReturnSignature [32]) b1416) = true := by
  rw [baseline1416, Bool.true_or]

def b1417 : Bucket := ([2027, 350, 910], [[6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1417 : b1417.2.all (fun w => decide (numericShortKey w = b1417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1417 : (mixedCheck b1417 || distinguishes numericPairs b1417) = true := by
  rw [show mixedCheck b1417 = true from (numericMixedCheck_eq b1417).symm.trans (by decide +kernel : numericMixedCheck b1417 = true), Bool.true_or]

private theorem pass1417 : (mixedCheck b1417 || distinguishes numericPairs b1417 || distinguishes (singletonReturnSignature [32]) b1417) = true := by
  rw [baseline1417, Bool.true_or]

def b1418 : Bucket := ([2027, 351, 1002], [[9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1418 : b1418.2.all (fun w => decide (numericShortKey w = b1418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1418 : (mixedCheck b1418 || distinguishes numericPairs b1418) = true := by
  rw [show mixedCheck b1418 = true from (numericMixedCheck_eq b1418).symm.trans (by decide +kernel : numericMixedCheck b1418 = true), Bool.true_or]

private theorem pass1418 : (mixedCheck b1418 || distinguishes numericPairs b1418 || distinguishes (singletonReturnSignature [32]) b1418) = true := by
  rw [baseline1418, Bool.true_or]

def b1419 : Bucket := ([2027, 363, 1014], [[10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1419 : b1419.2.all (fun w => decide (numericShortKey w = b1419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1419 : (mixedCheck b1419 || distinguishes numericPairs b1419) = true := by
  rw [show mixedCheck b1419 = true from (numericMixedCheck_eq b1419).symm.trans (by decide +kernel : numericMixedCheck b1419 = true), Bool.true_or]

private theorem pass1419 : (mixedCheck b1419 || distinguishes numericPairs b1419 || distinguishes (singletonReturnSignature [32]) b1419) = true := by
  rw [baseline1419, Bool.true_or]

def b1420 : Bucket := ([2028, 337, 893], [[7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1420 : b1420.2.all (fun w => decide (numericShortKey w = b1420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1420 : (mixedCheck b1420 || distinguishes numericPairs b1420) = true := by
  rw [show mixedCheck b1420 = true from (numericMixedCheck_eq b1420).symm.trans (by decide +kernel : numericMixedCheck b1420 = true), Bool.true_or]

private theorem pass1420 : (mixedCheck b1420 || distinguishes numericPairs b1420 || distinguishes (singletonReturnSignature [32]) b1420) = true := by
  rw [baseline1420, Bool.true_or]

def b1421 : Bucket := ([2030, 313, 829], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1421 : b1421.2.all (fun w => decide (numericShortKey w = b1421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1421 : (mixedCheck b1421 || distinguishes numericPairs b1421) = true := by
  rw [show mixedCheck b1421 = true from (numericMixedCheck_eq b1421).symm.trans (by decide +kernel : numericMixedCheck b1421 = true), Bool.true_or]

private theorem pass1421 : (mixedCheck b1421 || distinguishes numericPairs b1421 || distinguishes (singletonReturnSignature [32]) b1421) = true := by
  rw [baseline1421, Bool.true_or]

def b1422 : Bucket := ([2030, 386, 1126], [[15, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1422 : b1422.2.all (fun w => decide (numericShortKey w = b1422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1422 : (mixedCheck b1422 || distinguishes numericPairs b1422) = true := by
  rw [show mixedCheck b1422 = true from (numericMixedCheck_eq b1422).symm.trans (by decide +kernel : numericMixedCheck b1422 = true), Bool.true_or]

private theorem pass1422 : (mixedCheck b1422 || distinguishes numericPairs b1422 || distinguishes (singletonReturnSignature [32]) b1422) = true := by
  rw [baseline1422, Bool.true_or]

def b1423 : Bucket := ([2031, 337, 916], [[5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1423 : b1423.2.all (fun w => decide (numericShortKey w = b1423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1423 : (mixedCheck b1423 || distinguishes numericPairs b1423) = true := by
  rw [show mixedCheck b1423 = true from (numericMixedCheck_eq b1423).symm.trans (by decide +kernel : numericMixedCheck b1423 = true), Bool.true_or]

private theorem pass1423 : (mixedCheck b1423 || distinguishes numericPairs b1423 || distinguishes (singletonReturnSignature [32]) b1423) = true := by
  rw [baseline1423, Bool.true_or]

def b1424 : Bucket := ([2031, 353, 1045], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1424 : b1424.2.all (fun w => decide (numericShortKey w = b1424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1424 : (mixedCheck b1424 || distinguishes numericPairs b1424) = true := by
  rw [show mixedCheck b1424 = true from (numericMixedCheck_eq b1424).symm.trans (by decide +kernel : numericMixedCheck b1424 = true), Bool.true_or]

private theorem pass1424 : (mixedCheck b1424 || distinguishes numericPairs b1424 || distinguishes (singletonReturnSignature [32]) b1424) = true := by
  rw [baseline1424, Bool.true_or]

def b1425 : Bucket := ([2031, 369, 1046], [[10, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1425 : b1425.2.all (fun w => decide (numericShortKey w = b1425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1425 : (mixedCheck b1425 || distinguishes numericPairs b1425) = true := by
  rw [show mixedCheck b1425 = true from (numericMixedCheck_eq b1425).symm.trans (by decide +kernel : numericMixedCheck b1425 = true), Bool.true_or]

private theorem pass1425 : (mixedCheck b1425 || distinguishes numericPairs b1425 || distinguishes (singletonReturnSignature [32]) b1425) = true := by
  rw [baseline1425, Bool.true_or]

def b1426 : Bucket := ([2035, 337, 949], [[4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1426 : b1426.2.all (fun w => decide (numericShortKey w = b1426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1426 : (mixedCheck b1426 || distinguishes numericPairs b1426) = true := by
  rw [show mixedCheck b1426 = true from (numericMixedCheck_eq b1426).symm.trans (by decide +kernel : numericMixedCheck b1426 = true), Bool.true_or]

private theorem pass1426 : (mixedCheck b1426 || distinguishes numericPairs b1426 || distinguishes (singletonReturnSignature [32]) b1426) = true := by
  rw [baseline1426, Bool.true_or]

def b1427 : Bucket := ([2035, 387, 1129], [[16, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [16, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1427 : b1427.2.all (fun w => decide (numericShortKey w = b1427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1427 : (mixedCheck b1427 || distinguishes numericPairs b1427) = true := by
  rw [show mixedCheck b1427 = true from (numericMixedCheck_eq b1427).symm.trans (by decide +kernel : numericMixedCheck b1427 = true), Bool.true_or]

private theorem pass1427 : (mixedCheck b1427 || distinguishes numericPairs b1427 || distinguishes (singletonReturnSignature [32]) b1427) = true := by
  rw [baseline1427, Bool.true_or]

def b1428 : Bucket := ([2036, 326, 896], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1428 : b1428.2.all (fun w => decide (numericShortKey w = b1428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1428 : (mixedCheck b1428 || distinguishes numericPairs b1428) = true := by
  rw [show mixedCheck b1428 = true from (numericMixedCheck_eq b1428).symm.trans (by decide +kernel : numericMixedCheck b1428 = true), Bool.true_or]

private theorem pass1428 : (mixedCheck b1428 || distinguishes numericPairs b1428 || distinguishes (singletonReturnSignature [32]) b1428) = true := by
  rw [baseline1428, Bool.true_or]

def b1429 : Bucket := ([2037, 303, 795], [[5, 5, 5, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs1429 : b1429.2.all (fun w => decide (numericShortKey w = b1429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1429 : (mixedCheck b1429 || distinguishes numericPairs b1429) = true := by
  rw [show mixedCheck b1429 = true from (numericMixedCheck_eq b1429).symm.trans (by decide +kernel : numericMixedCheck b1429 = true), Bool.true_or]

private theorem pass1429 : (mixedCheck b1429 || distinguishes numericPairs b1429 || distinguishes (singletonReturnSignature [32]) b1429) = true := by
  rw [baseline1429, Bool.true_or]

def b1430 : Bucket := ([2037, 319, 903], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1430 : b1430.2.all (fun w => decide (numericShortKey w = b1430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1430 : (mixedCheck b1430 || distinguishes numericPairs b1430) = true := by
  rw [show mixedCheck b1430 = true from (numericMixedCheck_eq b1430).symm.trans (by decide +kernel : numericMixedCheck b1430 = true), Bool.true_or]

private theorem pass1430 : (mixedCheck b1430 || distinguishes numericPairs b1430 || distinguishes (singletonReturnSignature [32]) b1430) = true := by
  rw [baseline1430, Bool.true_or]

def b1431 : Bucket := ([2037, 343, 984], [[10, 10, 9, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1431 : b1431.2.all (fun w => decide (numericShortKey w = b1431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1431 : (mixedCheck b1431 || distinguishes numericPairs b1431) = true := by
  rw [show mixedCheck b1431 = true from (numericMixedCheck_eq b1431).symm.trans (by decide +kernel : numericMixedCheck b1431 = true), Bool.true_or]

private theorem pass1431 : (mixedCheck b1431 || distinguishes numericPairs b1431 || distinguishes (singletonReturnSignature [32]) b1431) = true := by
  rw [baseline1431, Bool.true_or]

def b1432 : Bucket := ([2038, 331, 943], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1432 : b1432.2.all (fun w => decide (numericShortKey w = b1432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1432 : (mixedCheck b1432 || distinguishes numericPairs b1432) = true := by
  rw [show mixedCheck b1432 = true from (numericMixedCheck_eq b1432).symm.trans (by decide +kernel : numericMixedCheck b1432 = true), Bool.true_or]

private theorem pass1432 : (mixedCheck b1432 || distinguishes numericPairs b1432 || distinguishes (singletonReturnSignature [32]) b1432) = true := by
  rw [baseline1432, Bool.true_or]

def b1433 : Bucket := ([2038, 332, 942], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1433 : b1433.2.all (fun w => decide (numericShortKey w = b1433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1433 : (mixedCheck b1433 || distinguishes numericPairs b1433) = true := by
  rw [show mixedCheck b1433 = true from (numericMixedCheck_eq b1433).symm.trans (by decide +kernel : numericMixedCheck b1433 = true), Bool.true_or]

private theorem pass1433 : (mixedCheck b1433 || distinguishes numericPairs b1433 || distinguishes (singletonReturnSignature [32]) b1433) = true := by
  rw [baseline1433, Bool.true_or]

def b1434 : Bucket := ([2038, 352, 1054], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1434 : b1434.2.all (fun w => decide (numericShortKey w = b1434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1434 : (mixedCheck b1434 || distinguishes numericPairs b1434) = true := by
  rw [show mixedCheck b1434 = true from (numericMixedCheck_eq b1434).symm.trans (by decide +kernel : numericMixedCheck b1434 = true), Bool.true_or]

private theorem pass1434 : (mixedCheck b1434 || distinguishes numericPairs b1434 || distinguishes (singletonReturnSignature [32]) b1434) = true := by
  rw [baseline1434, Bool.true_or]

def b1435 : Bucket := ([2038, 355, 985], [[7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1435 : b1435.2.all (fun w => decide (numericShortKey w = b1435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1435 : (mixedCheck b1435 || distinguishes numericPairs b1435) = true := by
  rw [show mixedCheck b1435 = true from (numericMixedCheck_eq b1435).symm.trans (by decide +kernel : numericMixedCheck b1435 = true), Bool.true_or]

private theorem pass1435 : (mixedCheck b1435 || distinguishes numericPairs b1435 || distinguishes (singletonReturnSignature [32]) b1435) = true := by
  rw [baseline1435, Bool.true_or]

def b1436 : Bucket := ([2039, 336, 895], [[5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1436 : b1436.2.all (fun w => decide (numericShortKey w = b1436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1436 : (mixedCheck b1436 || distinguishes numericPairs b1436) = true := by
  rw [show mixedCheck b1436 = true from (numericMixedCheck_eq b1436).symm.trans (by decide +kernel : numericMixedCheck b1436 = true), Bool.true_or]

private theorem pass1436 : (mixedCheck b1436 || distinguishes numericPairs b1436 || distinguishes (singletonReturnSignature [32]) b1436) = true := by
  rw [baseline1436, Bool.true_or]

def b1437 : Bucket := ([2041, 355, 1060], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1437 : b1437.2.all (fun w => decide (numericShortKey w = b1437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1437 : (mixedCheck b1437 || distinguishes numericPairs b1437) = true := by
  rw [show mixedCheck b1437 = true from (numericMixedCheck_eq b1437).symm.trans (by decide +kernel : numericMixedCheck b1437 = true), Bool.true_or]

private theorem pass1437 : (mixedCheck b1437 || distinguishes numericPairs b1437 || distinguishes (singletonReturnSignature [32]) b1437) = true := by
  rw [baseline1437, Bool.true_or]

def b1438 : Bucket := ([2042, 358, 1046], [[9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1438 : b1438.2.all (fun w => decide (numericShortKey w = b1438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1438 : (mixedCheck b1438 || distinguishes numericPairs b1438) = true := by
  rw [show mixedCheck b1438 = true from (numericMixedCheck_eq b1438).symm.trans (by decide +kernel : numericMixedCheck b1438 = true), Bool.true_or]

private theorem pass1438 : (mixedCheck b1438 || distinguishes numericPairs b1438 || distinguishes (singletonReturnSignature [32]) b1438) = true := by
  rw [baseline1438, Bool.true_or]

def b1439 : Bucket := ([2043, 371, 1007], [[13, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1439 : b1439.2.all (fun w => decide (numericShortKey w = b1439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1439 : (mixedCheck b1439 || distinguishes numericPairs b1439) = true := by
  rw [show mixedCheck b1439 = true from (numericMixedCheck_eq b1439).symm.trans (by decide +kernel : numericMixedCheck b1439 = true), Bool.true_or]

private theorem pass1439 : (mixedCheck b1439 || distinguishes numericPairs b1439 || distinguishes (singletonReturnSignature [32]) b1439) = true := by
  rw [baseline1439, Bool.true_or]

def b1440 : Bucket := ([2045, 327, 924], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1440 : b1440.2.all (fun w => decide (numericShortKey w = b1440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1440 : (mixedCheck b1440 || distinguishes numericPairs b1440) = true := by
  rw [show mixedCheck b1440 = true from (numericMixedCheck_eq b1440).symm.trans (by decide +kernel : numericMixedCheck b1440 = true), Bool.true_or]

private theorem pass1440 : (mixedCheck b1440 || distinguishes numericPairs b1440 || distinguishes (singletonReturnSignature [32]) b1440) = true := by
  rw [baseline1440, Bool.true_or]

def b1441 : Bucket := ([2045, 339, 975], [[7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1441 : b1441.2.all (fun w => decide (numericShortKey w = b1441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1441 : (mixedCheck b1441 || distinguishes numericPairs b1441) = true := by
  rw [show mixedCheck b1441 = true from (numericMixedCheck_eq b1441).symm.trans (by decide +kernel : numericMixedCheck b1441 = true), Bool.true_or]

private theorem pass1441 : (mixedCheck b1441 || distinguishes numericPairs b1441 || distinguishes (singletonReturnSignature [32]) b1441) = true := by
  rw [baseline1441, Bool.true_or]

def b1442 : Bucket := ([2047, 358, 1051], [[11, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1442 : b1442.2.all (fun w => decide (numericShortKey w = b1442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1442 : (mixedCheck b1442 || distinguishes numericPairs b1442) = true := by
  rw [show mixedCheck b1442 = true from (numericMixedCheck_eq b1442).symm.trans (by decide +kernel : numericMixedCheck b1442 = true), Bool.true_or]

private theorem pass1442 : (mixedCheck b1442 || distinguishes numericPairs b1442 || distinguishes (singletonReturnSignature [32]) b1442) = true := by
  rw [baseline1442, Bool.true_or]

def b1443 : Bucket := ([2052, 331, 963], [[9, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1443 : b1443.2.all (fun w => decide (numericShortKey w = b1443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1443 : (mixedCheck b1443 || distinguishes numericPairs b1443) = true := by
  rw [show mixedCheck b1443 = true from (numericMixedCheck_eq b1443).symm.trans (by decide +kernel : numericMixedCheck b1443 = true), Bool.true_or]

private theorem pass1443 : (mixedCheck b1443 || distinguishes numericPairs b1443 || distinguishes (singletonReturnSignature [32]) b1443) = true := by
  rw [baseline1443, Bool.true_or]

def b1444 : Bucket := ([2054, 304, 812], [[5, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs1444 : b1444.2.all (fun w => decide (numericShortKey w = b1444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1444 : (mixedCheck b1444 || distinguishes numericPairs b1444) = true := by
  rw [show mixedCheck b1444 = true from (numericMixedCheck_eq b1444).symm.trans (by decide +kernel : numericMixedCheck b1444 = true), Bool.true_or]

private theorem pass1444 : (mixedCheck b1444 || distinguishes numericPairs b1444 || distinguishes (singletonReturnSignature [32]) b1444) = true := by
  rw [baseline1444, Bool.true_or]

def b1445 : Bucket := ([2055, 337, 945], [[6, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1445 : b1445.2.all (fun w => decide (numericShortKey w = b1445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1445 : (mixedCheck b1445 || distinguishes numericPairs b1445) = true := by
  rw [show mixedCheck b1445 = true from (numericMixedCheck_eq b1445).symm.trans (by decide +kernel : numericMixedCheck b1445 = true), Bool.true_or]

private theorem pass1445 : (mixedCheck b1445 || distinguishes numericPairs b1445 || distinguishes (singletonReturnSignature [32]) b1445) = true := by
  rw [baseline1445, Bool.true_or]

def b1446 : Bucket := ([2055, 347, 970], [[7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1446 : b1446.2.all (fun w => decide (numericShortKey w = b1446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1446 : (mixedCheck b1446 || distinguishes numericPairs b1446) = true := by
  rw [show mixedCheck b1446 = true from (numericMixedCheck_eq b1446).symm.trans (by decide +kernel : numericMixedCheck b1446 = true), Bool.true_or]

private theorem pass1446 : (mixedCheck b1446 || distinguishes numericPairs b1446 || distinguishes (singletonReturnSignature [32]) b1446) = true := by
  rw [baseline1446, Bool.true_or]

def b1447 : Bucket := ([2056, 328, 954], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1447 : b1447.2.all (fun w => decide (numericShortKey w = b1447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1447 : (mixedCheck b1447 || distinguishes numericPairs b1447) = true := by
  rw [show mixedCheck b1447 = true from (numericMixedCheck_eq b1447).symm.trans (by decide +kernel : numericMixedCheck b1447 = true), Bool.true_or]

private theorem pass1447 : (mixedCheck b1447 || distinguishes numericPairs b1447 || distinguishes (singletonReturnSignature [32]) b1447) = true := by
  rw [baseline1447, Bool.true_or]

def b1448 : Bucket := ([2057, 323, 928], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1448 : b1448.2.all (fun w => decide (numericShortKey w = b1448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1448 : (mixedCheck b1448 || distinguishes numericPairs b1448) = true := by
  rw [show mixedCheck b1448 = true from (numericMixedCheck_eq b1448).symm.trans (by decide +kernel : numericMixedCheck b1448 = true), Bool.true_or]

private theorem pass1448 : (mixedCheck b1448 || distinguishes numericPairs b1448 || distinguishes (singletonReturnSignature [32]) b1448) = true := by
  rw [baseline1448, Bool.true_or]

def b1449 : Bucket := ([2058, 306, 803], [[5, 5, 5, 5, 5, 5, 2, 2, 2, 1]])

private theorem hs1449 : b1449.2.all (fun w => decide (numericShortKey w = b1449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1449 : (mixedCheck b1449 || distinguishes numericPairs b1449) = true := by
  rw [show mixedCheck b1449 = true from (numericMixedCheck_eq b1449).symm.trans (by decide +kernel : numericMixedCheck b1449 = true), Bool.true_or]

private theorem pass1449 : (mixedCheck b1449 || distinguishes numericPairs b1449 || distinguishes (singletonReturnSignature [32]) b1449) = true := by
  rw [baseline1449, Bool.true_or]

def b1450 : Bucket := ([2058, 372, 1054], [[13, 11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1450 : b1450.2.all (fun w => decide (numericShortKey w = b1450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1450 : (mixedCheck b1450 || distinguishes numericPairs b1450) = true := by
  rw [show mixedCheck b1450 = true from (numericMixedCheck_eq b1450).symm.trans (by decide +kernel : numericMixedCheck b1450 = true), Bool.true_or]

private theorem pass1450 : (mixedCheck b1450 || distinguishes numericPairs b1450 || distinguishes (singletonReturnSignature [32]) b1450) = true := by
  rw [baseline1450, Bool.true_or]

def b1451 : Bucket := ([2062, 355, 1069], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1451 : b1451.2.all (fun w => decide (numericShortKey w = b1451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1451 : (mixedCheck b1451 || distinguishes numericPairs b1451) = true := by
  rw [show mixedCheck b1451 = true from (numericMixedCheck_eq b1451).symm.trans (by decide +kernel : numericMixedCheck b1451 = true), Bool.true_or]

private theorem pass1451 : (mixedCheck b1451 || distinguishes numericPairs b1451 || distinguishes (singletonReturnSignature [32]) b1451) = true := by
  rw [baseline1451, Bool.true_or]

def b1452 : Bucket := ([2063, 361, 998], [[9, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1452 : b1452.2.all (fun w => decide (numericShortKey w = b1452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1452 : (mixedCheck b1452 || distinguishes numericPairs b1452) = true := by
  rw [show mixedCheck b1452 = true from (numericMixedCheck_eq b1452).symm.trans (by decide +kernel : numericMixedCheck b1452 = true), Bool.true_or]

private theorem pass1452 : (mixedCheck b1452 || distinguishes numericPairs b1452 || distinguishes (singletonReturnSignature [32]) b1452) = true := by
  rw [baseline1452, Bool.true_or]

def b1453 : Bucket := ([2064, 342, 922], [[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1453 : b1453.2.all (fun w => decide (numericShortKey w = b1453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1453 : (mixedCheck b1453 || distinguishes numericPairs b1453) = true := by
  rw [show mixedCheck b1453 = true from (numericMixedCheck_eq b1453).symm.trans (by decide +kernel : numericMixedCheck b1453 = true), Bool.true_or]

private theorem pass1453 : (mixedCheck b1453 || distinguishes numericPairs b1453 || distinguishes (singletonReturnSignature [32]) b1453) = true := by
  rw [baseline1453, Bool.true_or]

def b1454 : Bucket := ([2065, 379, 1060], [[12, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1454 : b1454.2.all (fun w => decide (numericShortKey w = b1454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1454 : (mixedCheck b1454 || distinguishes numericPairs b1454) = true := by
  rw [show mixedCheck b1454 = true from (numericMixedCheck_eq b1454).symm.trans (by decide +kernel : numericMixedCheck b1454 = true), Bool.true_or]

private theorem pass1454 : (mixedCheck b1454 || distinguishes numericPairs b1454 || distinguishes (singletonReturnSignature [32]) b1454) = true := by
  rw [baseline1454, Bool.true_or]

def b1455 : Bucket := ([2065, 379, 1063], [[12, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1455 : b1455.2.all (fun w => decide (numericShortKey w = b1455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1455 : (mixedCheck b1455 || distinguishes numericPairs b1455) = true := by
  rw [show mixedCheck b1455 = true from (numericMixedCheck_eq b1455).symm.trans (by decide +kernel : numericMixedCheck b1455 = true), Bool.true_or]

private theorem pass1455 : (mixedCheck b1455 || distinguishes numericPairs b1455 || distinguishes (singletonReturnSignature [32]) b1455) = true := by
  rw [baseline1455, Bool.true_or]

def b1456 : Bucket := ([2066, 338, 974], [[7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1456 : b1456.2.all (fun w => decide (numericShortKey w = b1456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1456 : (mixedCheck b1456 || distinguishes numericPairs b1456) = true := by
  rw [show mixedCheck b1456 = true from (numericMixedCheck_eq b1456).symm.trans (by decide +kernel : numericMixedCheck b1456 = true), Bool.true_or]

private theorem pass1456 : (mixedCheck b1456 || distinguishes numericPairs b1456 || distinguishes (singletonReturnSignature [32]) b1456) = true := by
  rw [baseline1456, Bool.true_or]

def b1457 : Bucket := ([2067, 302, 792], [[5, 4, 4, 4, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs1457 : b1457.2.all (fun w => decide (numericShortKey w = b1457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1457 : (mixedCheck b1457 || distinguishes numericPairs b1457) = true := by
  rw [show mixedCheck b1457 = true from (numericMixedCheck_eq b1457).symm.trans (by decide +kernel : numericMixedCheck b1457 = true), Bool.true_or]

private theorem pass1457 : (mixedCheck b1457 || distinguishes numericPairs b1457 || distinguishes (singletonReturnSignature [32]) b1457) = true := by
  rw [baseline1457, Bool.true_or]

def b1458 : Bucket := ([2068, 320, 930], [[8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1458 : b1458.2.all (fun w => decide (numericShortKey w = b1458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1458 : (mixedCheck b1458 || distinguishes numericPairs b1458) = true := by
  rw [show mixedCheck b1458 = true from (numericMixedCheck_eq b1458).symm.trans (by decide +kernel : numericMixedCheck b1458 = true), Bool.true_or]

private theorem pass1458 : (mixedCheck b1458 || distinguishes numericPairs b1458 || distinguishes (singletonReturnSignature [32]) b1458) = true := by
  rw [baseline1458, Bool.true_or]

def b1459 : Bucket := ([2068, 382, 1078], [[14, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1459 : b1459.2.all (fun w => decide (numericShortKey w = b1459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1459 : (mixedCheck b1459 || distinguishes numericPairs b1459) = true := by
  rw [show mixedCheck b1459 = true from (numericMixedCheck_eq b1459).symm.trans (by decide +kernel : numericMixedCheck b1459 = true), Bool.true_or]

private theorem pass1459 : (mixedCheck b1459 || distinguishes numericPairs b1459 || distinguishes (singletonReturnSignature [32]) b1459) = true := by
  rw [baseline1459, Bool.true_or]

def b1460 : Bucket := ([2070, 305, 805], [[5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs1460 : b1460.2.all (fun w => decide (numericShortKey w = b1460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1460 : (mixedCheck b1460 || distinguishes numericPairs b1460) = true := by
  rw [show mixedCheck b1460 = true from (numericMixedCheck_eq b1460).symm.trans (by decide +kernel : numericMixedCheck b1460 = true), Bool.true_or]

private theorem pass1460 : (mixedCheck b1460 || distinguishes numericPairs b1460 || distinguishes (singletonReturnSignature [32]) b1460) = true := by
  rw [baseline1460, Bool.true_or]

def b1461 : Bucket := ([2070, 363, 1003], [[10, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1461 : b1461.2.all (fun w => decide (numericShortKey w = b1461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1461 : (mixedCheck b1461 || distinguishes numericPairs b1461) = true := by
  rw [show mixedCheck b1461 = true from (numericMixedCheck_eq b1461).symm.trans (by decide +kernel : numericMixedCheck b1461 = true), Bool.true_or]

private theorem pass1461 : (mixedCheck b1461 || distinguishes numericPairs b1461 || distinguishes (singletonReturnSignature [32]) b1461) = true := by
  rw [baseline1461, Bool.true_or]

def b1462 : Bucket := ([2071, 360, 973], [[9, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1462 : b1462.2.all (fun w => decide (numericShortKey w = b1462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1462 : (mixedCheck b1462 || distinguishes numericPairs b1462) = true := by
  rw [show mixedCheck b1462 = true from (numericMixedCheck_eq b1462).symm.trans (by decide +kernel : numericMixedCheck b1462 = true), Bool.true_or]

private theorem pass1462 : (mixedCheck b1462 || distinguishes numericPairs b1462 || distinguishes (singletonReturnSignature [32]) b1462) = true := by
  rw [baseline1462, Bool.true_or]

def b1463 : Bucket := ([2071, 365, 975], [[9, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1463 : b1463.2.all (fun w => decide (numericShortKey w = b1463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1463 : (mixedCheck b1463 || distinguishes numericPairs b1463) = true := by
  rw [show mixedCheck b1463 = true from (numericMixedCheck_eq b1463).symm.trans (by decide +kernel : numericMixedCheck b1463 = true), Bool.true_or]

private theorem pass1463 : (mixedCheck b1463 || distinguishes numericPairs b1463 || distinguishes (singletonReturnSignature [32]) b1463) = true := by
  rw [baseline1463, Bool.true_or]

def b1464 : Bucket := ([2072, 308, 830], [[5, 5, 5, 5, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs1464 : b1464.2.all (fun w => decide (numericShortKey w = b1464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1464 : (mixedCheck b1464 || distinguishes numericPairs b1464) = true := by
  rw [show mixedCheck b1464 = true from (numericMixedCheck_eq b1464).symm.trans (by decide +kernel : numericMixedCheck b1464 = true), Bool.true_or]

private theorem pass1464 : (mixedCheck b1464 || distinguishes numericPairs b1464 || distinguishes (singletonReturnSignature [32]) b1464) = true := by
  rw [baseline1464, Bool.true_or]

def b1465 : Bucket := ([2072, 355, 944], [[6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1465 : b1465.2.all (fun w => decide (numericShortKey w = b1465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1465 : (mixedCheck b1465 || distinguishes numericPairs b1465) = true := by
  rw [show mixedCheck b1465 = true from (numericMixedCheck_eq b1465).symm.trans (by decide +kernel : numericMixedCheck b1465 = true), Bool.true_or]

private theorem pass1465 : (mixedCheck b1465 || distinguishes numericPairs b1465 || distinguishes (singletonReturnSignature [32]) b1465) = true := by
  rw [baseline1465, Bool.true_or]

def b1466 : Bucket := ([2072, 369, 1025], [[9, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1466 : b1466.2.all (fun w => decide (numericShortKey w = b1466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1466 : (mixedCheck b1466 || distinguishes numericPairs b1466) = true := by
  rw [show mixedCheck b1466 = true from (numericMixedCheck_eq b1466).symm.trans (by decide +kernel : numericMixedCheck b1466 = true), Bool.true_or]

private theorem pass1466 : (mixedCheck b1466 || distinguishes numericPairs b1466 || distinguishes (singletonReturnSignature [32]) b1466) = true := by
  rw [baseline1466, Bool.true_or]

def b1467 : Bucket := ([2075, 337, 879], [[7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1467 : b1467.2.all (fun w => decide (numericShortKey w = b1467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1467 : (mixedCheck b1467 || distinguishes numericPairs b1467) = true := by
  rw [show mixedCheck b1467 = true from (numericMixedCheck_eq b1467).symm.trans (by decide +kernel : numericMixedCheck b1467 = true), Bool.true_or]

private theorem pass1467 : (mixedCheck b1467 || distinguishes numericPairs b1467 || distinguishes (singletonReturnSignature [32]) b1467) = true := by
  rw [baseline1467, Bool.true_or]

def b1468 : Bucket := ([2077, 323, 924], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1468 : b1468.2.all (fun w => decide (numericShortKey w = b1468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1468 : (mixedCheck b1468 || distinguishes numericPairs b1468) = true := by
  rw [show mixedCheck b1468 = true from (numericMixedCheck_eq b1468).symm.trans (by decide +kernel : numericMixedCheck b1468 = true), Bool.true_or]

private theorem pass1468 : (mixedCheck b1468 || distinguishes numericPairs b1468 || distinguishes (singletonReturnSignature [32]) b1468) = true := by
  rw [baseline1468, Bool.true_or]

def b1469 : Bucket := ([2078, 335, 931], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1469 : b1469.2.all (fun w => decide (numericShortKey w = b1469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1469 : (mixedCheck b1469 || distinguishes numericPairs b1469) = true := by
  rw [show mixedCheck b1469 = true from (numericMixedCheck_eq b1469).symm.trans (by decide +kernel : numericMixedCheck b1469 = true), Bool.true_or]

private theorem pass1469 : (mixedCheck b1469 || distinguishes numericPairs b1469 || distinguishes (singletonReturnSignature [32]) b1469) = true := by
  rw [baseline1469, Bool.true_or]

def b1470 : Bucket := ([2082, 301, 807], [[5, 5, 4, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs1470 : b1470.2.all (fun w => decide (numericShortKey w = b1470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1470 : (mixedCheck b1470 || distinguishes numericPairs b1470) = true := by
  rw [show mixedCheck b1470 = true from (numericMixedCheck_eq b1470).symm.trans (by decide +kernel : numericMixedCheck b1470 = true), Bool.true_or]

private theorem pass1470 : (mixedCheck b1470 || distinguishes numericPairs b1470 || distinguishes (singletonReturnSignature [32]) b1470) = true := by
  rw [baseline1470, Bool.true_or]

def b1471 : Bucket := ([2082, 303, 803], [[5, 5, 4, 4, 4, 4, 4, 3, 2, 2]])

private theorem hs1471 : b1471.2.all (fun w => decide (numericShortKey w = b1471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1471 : (mixedCheck b1471 || distinguishes numericPairs b1471) = true := by
  rw [show mixedCheck b1471 = true from (numericMixedCheck_eq b1471).symm.trans (by decide +kernel : numericMixedCheck b1471 = true), Bool.true_or]

private theorem pass1471 : (mixedCheck b1471 || distinguishes numericPairs b1471 || distinguishes (singletonReturnSignature [32]) b1471) = true := by
  rw [baseline1471, Bool.true_or]

def b1472 : Bucket := ([2082, 364, 1008], [[9, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1472 : b1472.2.all (fun w => decide (numericShortKey w = b1472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1472 : (mixedCheck b1472 || distinguishes numericPairs b1472) = true := by
  rw [show mixedCheck b1472 = true from (numericMixedCheck_eq b1472).symm.trans (by decide +kernel : numericMixedCheck b1472 = true), Bool.true_or]

private theorem pass1472 : (mixedCheck b1472 || distinguishes numericPairs b1472 || distinguishes (singletonReturnSignature [32]) b1472) = true := by
  rw [baseline1472, Bool.true_or]

def b1473 : Bucket := ([2084, 310, 852], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1473 : b1473.2.all (fun w => decide (numericShortKey w = b1473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1473 : (mixedCheck b1473 || distinguishes numericPairs b1473) = true := by
  rw [show mixedCheck b1473 = true from (numericMixedCheck_eq b1473).symm.trans (by decide +kernel : numericMixedCheck b1473 = true), Bool.true_or]

private theorem pass1473 : (mixedCheck b1473 || distinguishes numericPairs b1473 || distinguishes (singletonReturnSignature [32]) b1473) = true := by
  rw [baseline1473, Bool.true_or]

def b1474 : Bucket := ([2084, 329, 928], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1474 : b1474.2.all (fun w => decide (numericShortKey w = b1474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1474 : (mixedCheck b1474 || distinguishes numericPairs b1474) = true := by
  rw [show mixedCheck b1474 = true from (numericMixedCheck_eq b1474).symm.trans (by decide +kernel : numericMixedCheck b1474 = true), Bool.true_or]

private theorem pass1474 : (mixedCheck b1474 || distinguishes numericPairs b1474 || distinguishes (singletonReturnSignature [32]) b1474) = true := by
  rw [baseline1474, Bool.true_or]

def b1475 : Bucket := ([2085, 321, 930], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1475 : b1475.2.all (fun w => decide (numericShortKey w = b1475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1475 : (mixedCheck b1475 || distinguishes numericPairs b1475) = true := by
  rw [show mixedCheck b1475 = true from (numericMixedCheck_eq b1475).symm.trans (by decide +kernel : numericMixedCheck b1475 = true), Bool.true_or]

private theorem pass1475 : (mixedCheck b1475 || distinguishes numericPairs b1475 || distinguishes (singletonReturnSignature [32]) b1475) = true := by
  rw [baseline1475, Bool.true_or]

def b1476 : Bucket := ([2086, 303, 800], [[5, 4, 4, 4, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs1476 : b1476.2.all (fun w => decide (numericShortKey w = b1476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1476 : (mixedCheck b1476 || distinguishes numericPairs b1476) = true := by
  rw [show mixedCheck b1476 = true from (numericMixedCheck_eq b1476).symm.trans (by decide +kernel : numericMixedCheck b1476 = true), Bool.true_or]

private theorem pass1476 : (mixedCheck b1476 || distinguishes numericPairs b1476 || distinguishes (singletonReturnSignature [32]) b1476) = true := by
  rw [baseline1476, Bool.true_or]

def b1477 : Bucket := ([2086, 303, 805], [[5, 5, 5, 5, 5, 5, 3, 2, 1, 1]])

private theorem hs1477 : b1477.2.all (fun w => decide (numericShortKey w = b1477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1477 : (mixedCheck b1477 || distinguishes numericPairs b1477) = true := by
  rw [show mixedCheck b1477 = true from (numericMixedCheck_eq b1477).symm.trans (by decide +kernel : numericMixedCheck b1477 = true), Bool.true_or]

private theorem pass1477 : (mixedCheck b1477 || distinguishes numericPairs b1477 || distinguishes (singletonReturnSignature [32]) b1477) = true := by
  rw [baseline1477, Bool.true_or]

def b1478 : Bucket := ([2086, 310, 842], [[5, 5, 5, 5, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs1478 : b1478.2.all (fun w => decide (numericShortKey w = b1478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1478 : (mixedCheck b1478 || distinguishes numericPairs b1478) = true := by
  rw [show mixedCheck b1478 = true from (numericMixedCheck_eq b1478).symm.trans (by decide +kernel : numericMixedCheck b1478 = true), Bool.true_or]

private theorem pass1478 : (mixedCheck b1478 || distinguishes numericPairs b1478 || distinguishes (singletonReturnSignature [32]) b1478) = true := by
  rw [baseline1478, Bool.true_or]

def b1479 : Bucket := ([2088, 304, 807], [[5, 5, 4, 4, 4, 4, 3, 3, 3, 2]])

private theorem hs1479 : b1479.2.all (fun w => decide (numericShortKey w = b1479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1479 : (mixedCheck b1479 || distinguishes numericPairs b1479) = true := by
  rw [show mixedCheck b1479 = true from (numericMixedCheck_eq b1479).symm.trans (by decide +kernel : numericMixedCheck b1479 = true), Bool.true_or]

private theorem pass1479 : (mixedCheck b1479 || distinguishes numericPairs b1479 || distinguishes (singletonReturnSignature [32]) b1479) = true := by
  rw [baseline1479, Bool.true_or]

def b1480 : Bucket := ([2088, 377, 1093], [[13, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1480 : b1480.2.all (fun w => decide (numericShortKey w = b1480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1480 : (mixedCheck b1480 || distinguishes numericPairs b1480) = true := by
  rw [show mixedCheck b1480 = true from (numericMixedCheck_eq b1480).symm.trans (by decide +kernel : numericMixedCheck b1480 = true), Bool.true_or]

private theorem pass1480 : (mixedCheck b1480 || distinguishes numericPairs b1480 || distinguishes (singletonReturnSignature [32]) b1480) = true := by
  rw [baseline1480, Bool.true_or]

def b1481 : Bucket := ([2093, 345, 895], [[7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1481 : b1481.2.all (fun w => decide (numericShortKey w = b1481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1481 : (mixedCheck b1481 || distinguishes numericPairs b1481) = true := by
  rw [show mixedCheck b1481 = true from (numericMixedCheck_eq b1481).symm.trans (by decide +kernel : numericMixedCheck b1481 = true), Bool.true_or]

private theorem pass1481 : (mixedCheck b1481 || distinguishes numericPairs b1481 || distinguishes (singletonReturnSignature [32]) b1481) = true := by
  rw [baseline1481, Bool.true_or]

def b1482 : Bucket := ([2093, 354, 999], [[10, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1482 : b1482.2.all (fun w => decide (numericShortKey w = b1482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1482 : (mixedCheck b1482 || distinguishes numericPairs b1482) = true := by
  rw [show mixedCheck b1482 = true from (numericMixedCheck_eq b1482).symm.trans (by decide +kernel : numericMixedCheck b1482 = true), Bool.true_or]

private theorem pass1482 : (mixedCheck b1482 || distinguishes numericPairs b1482 || distinguishes (singletonReturnSignature [32]) b1482) = true := by
  rw [baseline1482, Bool.true_or]

def b1483 : Bucket := ([2095, 321, 928], [[7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1483 : b1483.2.all (fun w => decide (numericShortKey w = b1483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1483 : (mixedCheck b1483 || distinguishes numericPairs b1483) = true := by
  rw [show mixedCheck b1483 = true from (numericMixedCheck_eq b1483).symm.trans (by decide +kernel : numericMixedCheck b1483 = true), Bool.true_or]

private theorem pass1483 : (mixedCheck b1483 || distinguishes numericPairs b1483 || distinguishes (singletonReturnSignature [32]) b1483) = true := by
  rw [baseline1483, Bool.true_or]

def b1484 : Bucket := ([2096, 284, 724], [[7, 6, 6, 6, 6, 5, 1]])

private theorem hs1484 : b1484.2.all (fun w => decide (numericShortKey w = b1484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1484 : (mixedCheck b1484 || distinguishes numericPairs b1484) = true := by
  rw [show mixedCheck b1484 = true from (numericMixedCheck_eq b1484).symm.trans (by decide +kernel : numericMixedCheck b1484 = true), Bool.true_or]

private theorem pass1484 : (mixedCheck b1484 || distinguishes numericPairs b1484 || distinguishes (singletonReturnSignature [32]) b1484) = true := by
  rw [baseline1484, Bool.true_or]

def b1485 : Bucket := ([2096, 308, 812], [[5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs1485 : b1485.2.all (fun w => decide (numericShortKey w = b1485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1485 : (mixedCheck b1485 || distinguishes numericPairs b1485) = true := by
  rw [show mixedCheck b1485 = true from (numericMixedCheck_eq b1485).symm.trans (by decide +kernel : numericMixedCheck b1485 = true), Bool.true_or]

private theorem pass1485 : (mixedCheck b1485 || distinguishes numericPairs b1485 || distinguishes (singletonReturnSignature [32]) b1485) = true := by
  rw [baseline1485, Bool.true_or]

def b1486 : Bucket := ([2098, 337, 949], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1486 : b1486.2.all (fun w => decide (numericShortKey w = b1486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1486 : (mixedCheck b1486 || distinguishes numericPairs b1486) = true := by
  rw [show mixedCheck b1486 = true from (numericMixedCheck_eq b1486).symm.trans (by decide +kernel : numericMixedCheck b1486 = true), Bool.true_or]

private theorem pass1486 : (mixedCheck b1486 || distinguishes numericPairs b1486 || distinguishes (singletonReturnSignature [32]) b1486) = true := by
  rw [baseline1486, Bool.true_or]

def b1487 : Bucket := ([2100, 324, 938], [[7, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1487 : b1487.2.all (fun w => decide (numericShortKey w = b1487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1487 : (mixedCheck b1487 || distinguishes numericPairs b1487) = true := by
  rw [show mixedCheck b1487 = true from (numericMixedCheck_eq b1487).symm.trans (by decide +kernel : numericMixedCheck b1487 = true), Bool.true_or]

private theorem pass1487 : (mixedCheck b1487 || distinguishes numericPairs b1487 || distinguishes (singletonReturnSignature [32]) b1487) = true := by
  rw [baseline1487, Bool.true_or]

def b1488 : Bucket := ([2101, 331, 943], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1488 : b1488.2.all (fun w => decide (numericShortKey w = b1488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1488 : (mixedCheck b1488 || distinguishes numericPairs b1488) = true := by
  rw [show mixedCheck b1488 = true from (numericMixedCheck_eq b1488).symm.trans (by decide +kernel : numericMixedCheck b1488 = true), Bool.true_or]

private theorem pass1488 : (mixedCheck b1488 || distinguishes numericPairs b1488 || distinguishes (singletonReturnSignature [32]) b1488) = true := by
  rw [baseline1488, Bool.true_or]

def b1489 : Bucket := ([2101, 341, 878], [[5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1489 : b1489.2.all (fun w => decide (numericShortKey w = b1489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1489 : (mixedCheck b1489 || distinguishes numericPairs b1489) = true := by
  rw [show mixedCheck b1489 = true from (numericMixedCheck_eq b1489).symm.trans (by decide +kernel : numericMixedCheck b1489 = true), Bool.true_or]

private theorem pass1489 : (mixedCheck b1489 || distinguishes numericPairs b1489 || distinguishes (singletonReturnSignature [32]) b1489) = true := by
  rw [baseline1489, Bool.true_or]

def b1490 : Bucket := ([2102, 299, 803], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs1490 : b1490.2.all (fun w => decide (numericShortKey w = b1490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1490 : (mixedCheck b1490 || distinguishes numericPairs b1490) = true := by
  rw [show mixedCheck b1490 = true from (numericMixedCheck_eq b1490).symm.trans (by decide +kernel : numericMixedCheck b1490 = true), Bool.true_or]

private theorem pass1490 : (mixedCheck b1490 || distinguishes numericPairs b1490 || distinguishes (singletonReturnSignature [32]) b1490) = true := by
  rw [baseline1490, Bool.true_or]

def b1491 : Bucket := ([2102, 368, 1096], [[11, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1491 : b1491.2.all (fun w => decide (numericShortKey w = b1491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1491 : (mixedCheck b1491 || distinguishes numericPairs b1491) = true := by
  rw [show mixedCheck b1491 = true from (numericMixedCheck_eq b1491).symm.trans (by decide +kernel : numericMixedCheck b1491 = true), Bool.true_or]

private theorem pass1491 : (mixedCheck b1491 || distinguishes numericPairs b1491 || distinguishes (singletonReturnSignature [32]) b1491) = true := by
  rw [baseline1491, Bool.true_or]

def b1492 : Bucket := ([2103, 377, 1037], [[14, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1492 : b1492.2.all (fun w => decide (numericShortKey w = b1492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1492 : (mixedCheck b1492 || distinguishes numericPairs b1492) = true := by
  rw [show mixedCheck b1492 = true from (numericMixedCheck_eq b1492).symm.trans (by decide +kernel : numericMixedCheck b1492 = true), Bool.true_or]

private theorem pass1492 : (mixedCheck b1492 || distinguishes numericPairs b1492 || distinguishes (singletonReturnSignature [32]) b1492) = true := by
  rw [baseline1492, Bool.true_or]

def b1493 : Bucket := ([2105, 363, 1095], [[10, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1493 : b1493.2.all (fun w => decide (numericShortKey w = b1493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1493 : (mixedCheck b1493 || distinguishes numericPairs b1493) = true := by
  rw [show mixedCheck b1493 = true from (numericMixedCheck_eq b1493).symm.trans (by decide +kernel : numericMixedCheck b1493 = true), Bool.true_or]

private theorem pass1493 : (mixedCheck b1493 || distinguishes numericPairs b1493 || distinguishes (singletonReturnSignature [32]) b1493) = true := by
  rw [baseline1493, Bool.true_or]

def b1494 : Bucket := ([2106, 313, 834], [[5, 5, 5, 5, 3, 3, 3, 3, 3, 2]])

private theorem hs1494 : b1494.2.all (fun w => decide (numericShortKey w = b1494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1494 : (mixedCheck b1494 || distinguishes numericPairs b1494) = true := by
  rw [show mixedCheck b1494 = true from (numericMixedCheck_eq b1494).symm.trans (by decide +kernel : numericMixedCheck b1494 = true), Bool.true_or]

private theorem pass1494 : (mixedCheck b1494 || distinguishes numericPairs b1494 || distinguishes (singletonReturnSignature [32]) b1494) = true := by
  rw [baseline1494, Bool.true_or]

def b1495 : Bucket := ([2106, 338, 893], [[5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1495 : b1495.2.all (fun w => decide (numericShortKey w = b1495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1495 : (mixedCheck b1495 || distinguishes numericPairs b1495) = true := by
  rw [show mixedCheck b1495 = true from (numericMixedCheck_eq b1495).symm.trans (by decide +kernel : numericMixedCheck b1495 = true), Bool.true_or]

private theorem pass1495 : (mixedCheck b1495 || distinguishes numericPairs b1495 || distinguishes (singletonReturnSignature [32]) b1495) = true := by
  rw [baseline1495, Bool.true_or]

def b1496 : Bucket := ([2106, 373, 1009], [[10, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1496 : b1496.2.all (fun w => decide (numericShortKey w = b1496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1496 : (mixedCheck b1496 || distinguishes numericPairs b1496) = true := by
  rw [show mixedCheck b1496 = true from (numericMixedCheck_eq b1496).symm.trans (by decide +kernel : numericMixedCheck b1496 = true), Bool.true_or]

private theorem pass1496 : (mixedCheck b1496 || distinguishes numericPairs b1496 || distinguishes (singletonReturnSignature [32]) b1496) = true := by
  rw [baseline1496, Bool.true_or]

def b1497 : Bucket := ([2107, 334, 878], [[5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1497 : b1497.2.all (fun w => decide (numericShortKey w = b1497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1497 : (mixedCheck b1497 || distinguishes numericPairs b1497) = true := by
  rw [show mixedCheck b1497 = true from (numericMixedCheck_eq b1497).symm.trans (by decide +kernel : numericMixedCheck b1497 = true), Bool.true_or]

private theorem pass1497 : (mixedCheck b1497 || distinguishes numericPairs b1497 || distinguishes (singletonReturnSignature [32]) b1497) = true := by
  rw [baseline1497, Bool.true_or]

def b1498 : Bucket := ([2107, 337, 997], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1498 : b1498.2.all (fun w => decide (numericShortKey w = b1498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1498 : (mixedCheck b1498 || distinguishes numericPairs b1498) = true := by
  rw [show mixedCheck b1498 = true from (numericMixedCheck_eq b1498).symm.trans (by decide +kernel : numericMixedCheck b1498 = true), Bool.true_or]

private theorem pass1498 : (mixedCheck b1498 || distinguishes numericPairs b1498 || distinguishes (singletonReturnSignature [32]) b1498) = true := by
  rw [baseline1498, Bool.true_or]

def b1499 : Bucket := ([2109, 305, 818], [[5, 5, 5, 5, 5, 4, 4, 2, 1, 1]])

private theorem hs1499 : b1499.2.all (fun w => decide (numericShortKey w = b1499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1499 : (mixedCheck b1499 || distinguishes numericPairs b1499) = true := by
  rw [show mixedCheck b1499 = true from (numericMixedCheck_eq b1499).symm.trans (by decide +kernel : numericMixedCheck b1499 = true), Bool.true_or]

private theorem pass1499 : (mixedCheck b1499 || distinguishes numericPairs b1499 || distinguishes (singletonReturnSignature [32]) b1499) = true := by
  rw [baseline1499, Bool.true_or]

def b1500 : Bucket := ([2110, 308, 834], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1500 : b1500.2.all (fun w => decide (numericShortKey w = b1500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1500 : (mixedCheck b1500 || distinguishes numericPairs b1500) = true := by
  rw [show mixedCheck b1500 = true from (numericMixedCheck_eq b1500).symm.trans (by decide +kernel : numericMixedCheck b1500 = true), Bool.true_or]

private theorem pass1500 : (mixedCheck b1500 || distinguishes numericPairs b1500 || distinguishes (singletonReturnSignature [32]) b1500) = true := by
  rw [baseline1500, Bool.true_or]

def b1501 : Bucket := ([2112, 328, 934], [[5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1501 : b1501.2.all (fun w => decide (numericShortKey w = b1501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1501 : (mixedCheck b1501 || distinguishes numericPairs b1501) = true := by
  rw [show mixedCheck b1501 = true from (numericMixedCheck_eq b1501).symm.trans (by decide +kernel : numericMixedCheck b1501 = true), Bool.true_or]

private theorem pass1501 : (mixedCheck b1501 || distinguishes numericPairs b1501 || distinguishes (singletonReturnSignature [32]) b1501) = true := by
  rw [baseline1501, Bool.true_or]

def b1502 : Bucket := ([2113, 332, 876], [[6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1502 : b1502.2.all (fun w => decide (numericShortKey w = b1502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1502 : (mixedCheck b1502 || distinguishes numericPairs b1502) = true := by
  rw [show mixedCheck b1502 = true from (numericMixedCheck_eq b1502).symm.trans (by decide +kernel : numericMixedCheck b1502 = true), Bool.true_or]

private theorem pass1502 : (mixedCheck b1502 || distinguishes numericPairs b1502 || distinguishes (singletonReturnSignature [32]) b1502) = true := by
  rw [baseline1502, Bool.true_or]

def b1503 : Bucket := ([2115, 331, 954], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1503 : b1503.2.all (fun w => decide (numericShortKey w = b1503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1503 : (mixedCheck b1503 || distinguishes numericPairs b1503) = true := by
  rw [show mixedCheck b1503 = true from (numericMixedCheck_eq b1503).symm.trans (by decide +kernel : numericMixedCheck b1503 = true), Bool.true_or]

private theorem pass1503 : (mixedCheck b1503 || distinguishes numericPairs b1503 || distinguishes (singletonReturnSignature [32]) b1503) = true := by
  rw [baseline1503, Bool.true_or]

def b1504 : Bucket := ([2116, 382, 1096], [[13, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1504 : b1504.2.all (fun w => decide (numericShortKey w = b1504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1504 : (mixedCheck b1504 || distinguishes numericPairs b1504) = true := by
  rw [show mixedCheck b1504 = true from (numericMixedCheck_eq b1504).symm.trans (by decide +kernel : numericMixedCheck b1504 = true), Bool.true_or]

private theorem pass1504 : (mixedCheck b1504 || distinguishes numericPairs b1504 || distinguishes (singletonReturnSignature [32]) b1504) = true := by
  rw [baseline1504, Bool.true_or]

def b1505 : Bucket := ([2116, 385, 1105], [[15, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1505 : b1505.2.all (fun w => decide (numericShortKey w = b1505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1505 : (mixedCheck b1505 || distinguishes numericPairs b1505) = true := by
  rw [show mixedCheck b1505 = true from (numericMixedCheck_eq b1505).symm.trans (by decide +kernel : numericMixedCheck b1505 = true), Bool.true_or]

private theorem pass1505 : (mixedCheck b1505 || distinguishes numericPairs b1505 || distinguishes (singletonReturnSignature [32]) b1505) = true := by
  rw [baseline1505, Bool.true_or]

def b1506 : Bucket := ([2118, 316, 881], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1506 : b1506.2.all (fun w => decide (numericShortKey w = b1506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1506 : (mixedCheck b1506 || distinguishes numericPairs b1506) = true := by
  rw [show mixedCheck b1506 = true from (numericMixedCheck_eq b1506).symm.trans (by decide +kernel : numericMixedCheck b1506 = true), Bool.true_or]

private theorem pass1506 : (mixedCheck b1506 || distinguishes numericPairs b1506 || distinguishes (singletonReturnSignature [32]) b1506) = true := by
  rw [baseline1506, Bool.true_or]

def b1507 : Bucket := ([2119, 332, 901], [[6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1507 : b1507.2.all (fun w => decide (numericShortKey w = b1507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1507 : (mixedCheck b1507 || distinguishes numericPairs b1507) = true := by
  rw [show mixedCheck b1507 = true from (numericMixedCheck_eq b1507).symm.trans (by decide +kernel : numericMixedCheck b1507 = true), Bool.true_or]

private theorem pass1507 : (mixedCheck b1507 || distinguishes numericPairs b1507 || distinguishes (singletonReturnSignature [32]) b1507) = true := by
  rw [baseline1507, Bool.true_or]

def b1508 : Bucket := ([2119, 367, 1034], [[9, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1508 : b1508.2.all (fun w => decide (numericShortKey w = b1508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1508 : (mixedCheck b1508 || distinguishes numericPairs b1508) = true := by
  rw [show mixedCheck b1508 = true from (numericMixedCheck_eq b1508).symm.trans (by decide +kernel : numericMixedCheck b1508 = true), Bool.true_or]

private theorem pass1508 : (mixedCheck b1508 || distinguishes numericPairs b1508 || distinguishes (singletonReturnSignature [32]) b1508) = true := by
  rw [baseline1508, Bool.true_or]

def b1509 : Bucket := ([2120, 306, 836], [[5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1509 : b1509.2.all (fun w => decide (numericShortKey w = b1509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1509 : (mixedCheck b1509 || distinguishes numericPairs b1509) = true := by
  rw [show mixedCheck b1509 = true from (numericMixedCheck_eq b1509).symm.trans (by decide +kernel : numericMixedCheck b1509 = true), Bool.true_or]

private theorem pass1509 : (mixedCheck b1509 || distinguishes numericPairs b1509 || distinguishes (singletonReturnSignature [32]) b1509) = true := by
  rw [baseline1509, Bool.true_or]

def b1510 : Bucket := ([2120, 339, 888], [[6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1510 : b1510.2.all (fun w => decide (numericShortKey w = b1510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1510 : (mixedCheck b1510 || distinguishes numericPairs b1510) = true := by
  rw [show mixedCheck b1510 = true from (numericMixedCheck_eq b1510).symm.trans (by decide +kernel : numericMixedCheck b1510 = true), Bool.true_or]

private theorem pass1510 : (mixedCheck b1510 || distinguishes numericPairs b1510 || distinguishes (singletonReturnSignature [32]) b1510) = true := by
  rw [baseline1510, Bool.true_or]

def b1511 : Bucket := ([2121, 323, 935], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1511 : b1511.2.all (fun w => decide (numericShortKey w = b1511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1511 : (mixedCheck b1511 || distinguishes numericPairs b1511) = true := by
  rw [show mixedCheck b1511 = true from (numericMixedCheck_eq b1511).symm.trans (by decide +kernel : numericMixedCheck b1511 = true), Bool.true_or]

private theorem pass1511 : (mixedCheck b1511 || distinguishes numericPairs b1511 || distinguishes (singletonReturnSignature [32]) b1511) = true := by
  rw [baseline1511, Bool.true_or]

def b1512 : Bucket := ([2121, 364, 999], [[8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1512 : b1512.2.all (fun w => decide (numericShortKey w = b1512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1512 : (mixedCheck b1512 || distinguishes numericPairs b1512) = true := by
  rw [show mixedCheck b1512 = true from (numericMixedCheck_eq b1512).symm.trans (by decide +kernel : numericMixedCheck b1512 = true), Bool.true_or]

private theorem pass1512 : (mixedCheck b1512 || distinguishes numericPairs b1512 || distinguishes (singletonReturnSignature [32]) b1512) = true := by
  rw [baseline1512, Bool.true_or]

def b1513 : Bucket := ([2124, 364, 1050], [[11, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1513 : b1513.2.all (fun w => decide (numericShortKey w = b1513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1513 : (mixedCheck b1513 || distinguishes numericPairs b1513) = true := by
  rw [show mixedCheck b1513 = true from (numericMixedCheck_eq b1513).symm.trans (by decide +kernel : numericMixedCheck b1513 = true), Bool.true_or]

private theorem pass1513 : (mixedCheck b1513 || distinguishes numericPairs b1513 || distinguishes (singletonReturnSignature [32]) b1513) = true := by
  rw [baseline1513, Bool.true_or]

def b1514 : Bucket := ([2125, 305, 819], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs1514 : b1514.2.all (fun w => decide (numericShortKey w = b1514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1514 : (mixedCheck b1514 || distinguishes numericPairs b1514) = true := by
  rw [show mixedCheck b1514 = true from (numericMixedCheck_eq b1514).symm.trans (by decide +kernel : numericMixedCheck b1514 = true), Bool.true_or]

private theorem pass1514 : (mixedCheck b1514 || distinguishes numericPairs b1514 || distinguishes (singletonReturnSignature [32]) b1514) = true := by
  rw [baseline1514, Bool.true_or]

def b1515 : Bucket := ([2126, 360, 1098], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1515 : b1515.2.all (fun w => decide (numericShortKey w = b1515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1515 : (mixedCheck b1515 || distinguishes numericPairs b1515) = true := by
  rw [show mixedCheck b1515 = true from (numericMixedCheck_eq b1515).symm.trans (by decide +kernel : numericMixedCheck b1515 = true), Bool.true_or]

private theorem pass1515 : (mixedCheck b1515 || distinguishes numericPairs b1515 || distinguishes (singletonReturnSignature [32]) b1515) = true := by
  rw [baseline1515, Bool.true_or]

def b1516 : Bucket := ([2127, 316, 842], [[5, 5, 5, 5, 5, 4, 2, 2, 2, 2]])

private theorem hs1516 : b1516.2.all (fun w => decide (numericShortKey w = b1516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1516 : (mixedCheck b1516 || distinguishes numericPairs b1516) = true := by
  rw [show mixedCheck b1516 = true from (numericMixedCheck_eq b1516).symm.trans (by decide +kernel : numericMixedCheck b1516 = true), Bool.true_or]

private theorem pass1516 : (mixedCheck b1516 || distinguishes numericPairs b1516 || distinguishes (singletonReturnSignature [32]) b1516) = true := by
  rw [baseline1516, Bool.true_or]

def b1517 : Bucket := ([2127, 334, 881], [[6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1517 : b1517.2.all (fun w => decide (numericShortKey w = b1517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1517 : (mixedCheck b1517 || distinguishes numericPairs b1517) = true := by
  rw [show mixedCheck b1517 = true from (numericMixedCheck_eq b1517).symm.trans (by decide +kernel : numericMixedCheck b1517 = true), Bool.true_or]

private theorem pass1517 : (mixedCheck b1517 || distinguishes numericPairs b1517 || distinguishes (singletonReturnSignature [32]) b1517) = true := by
  rw [baseline1517, Bool.true_or]

def b1518 : Bucket := ([2127, 351, 982], [[8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1518 : b1518.2.all (fun w => decide (numericShortKey w = b1518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1518 : (mixedCheck b1518 || distinguishes numericPairs b1518) = true := by
  rw [show mixedCheck b1518 = true from (numericMixedCheck_eq b1518).symm.trans (by decide +kernel : numericMixedCheck b1518 = true), Bool.true_or]

private theorem pass1518 : (mixedCheck b1518 || distinguishes numericPairs b1518 || distinguishes (singletonReturnSignature [32]) b1518) = true := by
  rw [baseline1518, Bool.true_or]

def b1519 : Bucket := ([2128, 336, 951], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1519 : b1519.2.all (fun w => decide (numericShortKey w = b1519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1519 : (mixedCheck b1519 || distinguishes numericPairs b1519) = true := by
  rw [show mixedCheck b1519 = true from (numericMixedCheck_eq b1519).symm.trans (by decide +kernel : numericMixedCheck b1519 = true), Bool.true_or]

private theorem pass1519 : (mixedCheck b1519 || distinguishes numericPairs b1519 || distinguishes (singletonReturnSignature [32]) b1519) = true := by
  rw [baseline1519, Bool.true_or]

def b1520 : Bucket := ([2128, 343, 907], [[5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1520 : b1520.2.all (fun w => decide (numericShortKey w = b1520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1520 : (mixedCheck b1520 || distinguishes numericPairs b1520) = true := by
  rw [show mixedCheck b1520 = true from (numericMixedCheck_eq b1520).symm.trans (by decide +kernel : numericMixedCheck b1520 = true), Bool.true_or]

private theorem pass1520 : (mixedCheck b1520 || distinguishes numericPairs b1520 || distinguishes (singletonReturnSignature [32]) b1520) = true := by
  rw [baseline1520, Bool.true_or]

def b1521 : Bucket := ([2128, 343, 1012], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1521 : b1521.2.all (fun w => decide (numericShortKey w = b1521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1521 : (mixedCheck b1521 || distinguishes numericPairs b1521) = true := by
  rw [show mixedCheck b1521 = true from (numericMixedCheck_eq b1521).symm.trans (by decide +kernel : numericMixedCheck b1521 = true), Bool.true_or]

private theorem pass1521 : (mixedCheck b1521 || distinguishes numericPairs b1521 || distinguishes (singletonReturnSignature [32]) b1521) = true := by
  rw [baseline1521, Bool.true_or]

def b1522 : Bucket := ([2128, 382, 1114], [[14, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1522 : b1522.2.all (fun w => decide (numericShortKey w = b1522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1522 : (mixedCheck b1522 || distinguishes numericPairs b1522) = true := by
  rw [show mixedCheck b1522 = true from (numericMixedCheck_eq b1522).symm.trans (by decide +kernel : numericMixedCheck b1522 = true), Bool.true_or]

private theorem pass1522 : (mixedCheck b1522 || distinguishes numericPairs b1522 || distinguishes (singletonReturnSignature [32]) b1522) = true := by
  rw [baseline1522, Bool.true_or]

def b1523 : Bucket := ([2130, 334, 950], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1523 : b1523.2.all (fun w => decide (numericShortKey w = b1523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1523 : (mixedCheck b1523 || distinguishes numericPairs b1523) = true := by
  rw [show mixedCheck b1523 = true from (numericMixedCheck_eq b1523).symm.trans (by decide +kernel : numericMixedCheck b1523 = true), Bool.true_or]

private theorem pass1523 : (mixedCheck b1523 || distinguishes numericPairs b1523 || distinguishes (singletonReturnSignature [32]) b1523) = true := by
  rw [baseline1523, Bool.true_or]

def b1524 : Bucket := ([2131, 339, 973], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1524 : b1524.2.all (fun w => decide (numericShortKey w = b1524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1524 : (mixedCheck b1524 || distinguishes numericPairs b1524) = true := by
  rw [show mixedCheck b1524 = true from (numericMixedCheck_eq b1524).symm.trans (by decide +kernel : numericMixedCheck b1524 = true), Bool.true_or]

private theorem pass1524 : (mixedCheck b1524 || distinguishes numericPairs b1524 || distinguishes (singletonReturnSignature [32]) b1524) = true := by
  rw [baseline1524, Bool.true_or]

def b1525 : Bucket := ([2133, 334, 920], [[5, 5, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1525 : b1525.2.all (fun w => decide (numericShortKey w = b1525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1525 : (mixedCheck b1525 || distinguishes numericPairs b1525) = true := by
  rw [show mixedCheck b1525 = true from (numericMixedCheck_eq b1525).symm.trans (by decide +kernel : numericMixedCheck b1525 = true), Bool.true_or]

private theorem pass1525 : (mixedCheck b1525 || distinguishes numericPairs b1525 || distinguishes (singletonReturnSignature [32]) b1525) = true := by
  rw [baseline1525, Bool.true_or]

def b1526 : Bucket := ([2133, 373, 1059], [[12, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1526 : b1526.2.all (fun w => decide (numericShortKey w = b1526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1526 : (mixedCheck b1526 || distinguishes numericPairs b1526) = true := by
  rw [show mixedCheck b1526 = true from (numericMixedCheck_eq b1526).symm.trans (by decide +kernel : numericMixedCheck b1526 = true), Bool.true_or]

private theorem pass1526 : (mixedCheck b1526 || distinguishes numericPairs b1526 || distinguishes (singletonReturnSignature [32]) b1526) = true := by
  rw [baseline1526, Bool.true_or]

def b1527 : Bucket := ([2135, 337, 974], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1527 : b1527.2.all (fun w => decide (numericShortKey w = b1527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1527 : (mixedCheck b1527 || distinguishes numericPairs b1527) = true := by
  rw [show mixedCheck b1527 = true from (numericMixedCheck_eq b1527).symm.trans (by decide +kernel : numericMixedCheck b1527 = true), Bool.true_or]

private theorem pass1527 : (mixedCheck b1527 || distinguishes numericPairs b1527 || distinguishes (singletonReturnSignature [32]) b1527) = true := by
  rw [baseline1527, Bool.true_or]

def b1528 : Bucket := ([2135, 373, 1034], [[9, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1528 : b1528.2.all (fun w => decide (numericShortKey w = b1528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1528 : (mixedCheck b1528 || distinguishes numericPairs b1528) = true := by
  rw [show mixedCheck b1528 = true from (numericMixedCheck_eq b1528).symm.trans (by decide +kernel : numericMixedCheck b1528 = true), Bool.true_or]

private theorem pass1528 : (mixedCheck b1528 || distinguishes numericPairs b1528 || distinguishes (singletonReturnSignature [32]) b1528) = true := by
  rw [baseline1528, Bool.true_or]

def b1529 : Bucket := ([2136, 306, 828], [[5, 5, 5, 5, 4, 4, 4, 3, 1, 1]])

private theorem hs1529 : b1529.2.all (fun w => decide (numericShortKey w = b1529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1529 : (mixedCheck b1529 || distinguishes numericPairs b1529) = true := by
  rw [show mixedCheck b1529 = true from (numericMixedCheck_eq b1529).symm.trans (by decide +kernel : numericMixedCheck b1529 = true), Bool.true_or]

private theorem pass1529 : (mixedCheck b1529 || distinguishes numericPairs b1529 || distinguishes (singletonReturnSignature [32]) b1529) = true := by
  rw [baseline1529, Bool.true_or]

def b1530 : Bucket := ([2137, 342, 894], [[6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1530 : b1530.2.all (fun w => decide (numericShortKey w = b1530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1530 : (mixedCheck b1530 || distinguishes numericPairs b1530) = true := by
  rw [show mixedCheck b1530 = true from (numericMixedCheck_eq b1530).symm.trans (by decide +kernel : numericMixedCheck b1530 = true), Bool.true_or]

private theorem pass1530 : (mixedCheck b1530 || distinguishes numericPairs b1530 || distinguishes (singletonReturnSignature [32]) b1530) = true := by
  rw [baseline1530, Bool.true_or]

def b1531 : Bucket := ([2138, 372, 1098], [[13, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1531 : b1531.2.all (fun w => decide (numericShortKey w = b1531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1531 : (mixedCheck b1531 || distinguishes numericPairs b1531) = true := by
  rw [show mixedCheck b1531 = true from (numericMixedCheck_eq b1531).symm.trans (by decide +kernel : numericMixedCheck b1531 = true), Bool.true_or]

private theorem pass1531 : (mixedCheck b1531 || distinguishes numericPairs b1531 || distinguishes (singletonReturnSignature [32]) b1531) = true := by
  rw [baseline1531, Bool.true_or]

def b1532 : Bucket := ([2140, 379, 1099], [[13, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1532 : b1532.2.all (fun w => decide (numericShortKey w = b1532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1532 : (mixedCheck b1532 || distinguishes numericPairs b1532) = true := by
  rw [show mixedCheck b1532 = true from (numericMixedCheck_eq b1532).symm.trans (by decide +kernel : numericMixedCheck b1532 = true), Bool.true_or]

private theorem pass1532 : (mixedCheck b1532 || distinguishes numericPairs b1532 || distinguishes (singletonReturnSignature [32]) b1532) = true := by
  rw [baseline1532, Bool.true_or]

def b1533 : Bucket := ([2142, 298, 809], [[5, 5, 4, 4, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs1533 : b1533.2.all (fun w => decide (numericShortKey w = b1533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1533 : (mixedCheck b1533 || distinguishes numericPairs b1533) = true := by
  rw [show mixedCheck b1533 = true from (numericMixedCheck_eq b1533).symm.trans (by decide +kernel : numericMixedCheck b1533 = true), Bool.true_or]

private theorem pass1533 : (mixedCheck b1533 || distinguishes numericPairs b1533 || distinguishes (singletonReturnSignature [32]) b1533) = true := by
  rw [baseline1533, Bool.true_or]

def b1534 : Bucket := ([2142, 323, 949], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1534 : b1534.2.all (fun w => decide (numericShortKey w = b1534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1534 : (mixedCheck b1534 || distinguishes numericPairs b1534) = true := by
  rw [show mixedCheck b1534 = true from (numericMixedCheck_eq b1534).symm.trans (by decide +kernel : numericMixedCheck b1534 = true), Bool.true_or]

private theorem pass1534 : (mixedCheck b1534 || distinguishes numericPairs b1534 || distinguishes (singletonReturnSignature [32]) b1534) = true := by
  rw [baseline1534, Bool.true_or]

def b1535 : Bucket := ([2142, 336, 898], [[5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1535 : b1535.2.all (fun w => decide (numericShortKey w = b1535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1535 : (mixedCheck b1535 || distinguishes numericPairs b1535) = true := by
  rw [show mixedCheck b1535 = true from (numericMixedCheck_eq b1535).symm.trans (by decide +kernel : numericMixedCheck b1535 = true), Bool.true_or]

private theorem pass1535 : (mixedCheck b1535 || distinguishes numericPairs b1535 || distinguishes (singletonReturnSignature [32]) b1535) = true := by
  rw [baseline1535, Bool.true_or]

def chunk11 : List Bucket := [b1408, b1409, b1410, b1411, b1412, b1413, b1414, b1415, b1416, b1417, b1418, b1419, b1420, b1421, b1422, b1423, b1424, b1425, b1426, b1427, b1428, b1429, b1430, b1431, b1432, b1433, b1434, b1435, b1436, b1437, b1438, b1439, b1440, b1441, b1442, b1443, b1444, b1445, b1446, b1447, b1448, b1449, b1450, b1451, b1452, b1453, b1454, b1455, b1456, b1457, b1458, b1459, b1460, b1461, b1462, b1463, b1464, b1465, b1466, b1467, b1468, b1469, b1470, b1471, b1472, b1473, b1474, b1475, b1476, b1477, b1478, b1479, b1480, b1481, b1482, b1483, b1484, b1485, b1486, b1487, b1488, b1489, b1490, b1491, b1492, b1493, b1494, b1495, b1496, b1497, b1498, b1499, b1500, b1501, b1502, b1503, b1504, b1505, b1506, b1507, b1508, b1509, b1510, b1511, b1512, b1513, b1514, b1515, b1516, b1517, b1518, b1519, b1520, b1521, b1522, b1523, b1524, b1525, b1526, b1527, b1528, b1529, b1530, b1531, b1532, b1533, b1534, b1535]

theorem chunk11_checks : chunk11.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, Bool.true_and, pass1408, pass1409, pass1410, pass1411, pass1412, pass1413, pass1414, pass1415, pass1416, pass1417, pass1418, pass1419, pass1420, pass1421, pass1422, pass1423, pass1424, pass1425, pass1426, pass1427, pass1428, pass1429, pass1430, pass1431, pass1432, pass1433, pass1434, pass1435, pass1436, pass1437, pass1438, pass1439, pass1440, pass1441, pass1442, pass1443, pass1444, pass1445, pass1446, pass1447, pass1448, pass1449, pass1450, pass1451, pass1452, pass1453, pass1454, pass1455, pass1456, pass1457, pass1458, pass1459, pass1460, pass1461, pass1462, pass1463, pass1464, pass1465, pass1466, pass1467, pass1468, pass1469, pass1470, pass1471, pass1472, pass1473, pass1474, pass1475, pass1476, pass1477, pass1478, pass1479, pass1480, pass1481, pass1482, pass1483, pass1484, pass1485, pass1486, pass1487, pass1488, pass1489, pass1490, pass1491, pass1492, pass1493, pass1494, pass1495, pass1496, pass1497, pass1498, pass1499, pass1500, pass1501, pass1502, pass1503, pass1504, pass1505, pass1506, pass1507, pass1508, pass1509, pass1510, pass1511, pass1512, pass1513, pass1514, pass1515, pass1516, pass1517, pass1518, pass1519, pass1520, pass1521, pass1522, pass1523, pass1524, pass1525, pass1526, pass1527, pass1528, pass1529, pass1530, pass1531, pass1532, pass1533, pass1534, pass1535]

theorem chunk11_keys : chunk11.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, Bool.true_and, hs1408, hs1409, hs1410, hs1411, hs1412, hs1413, hs1414, hs1415, hs1416, hs1417, hs1418, hs1419, hs1420, hs1421, hs1422, hs1423, hs1424, hs1425, hs1426, hs1427, hs1428, hs1429, hs1430, hs1431, hs1432, hs1433, hs1434, hs1435, hs1436, hs1437, hs1438, hs1439, hs1440, hs1441, hs1442, hs1443, hs1444, hs1445, hs1446, hs1447, hs1448, hs1449, hs1450, hs1451, hs1452, hs1453, hs1454, hs1455, hs1456, hs1457, hs1458, hs1459, hs1460, hs1461, hs1462, hs1463, hs1464, hs1465, hs1466, hs1467, hs1468, hs1469, hs1470, hs1471, hs1472, hs1473, hs1474, hs1475, hs1476, hs1477, hs1478, hs1479, hs1480, hs1481, hs1482, hs1483, hs1484, hs1485, hs1486, hs1487, hs1488, hs1489, hs1490, hs1491, hs1492, hs1493, hs1494, hs1495, hs1496, hs1497, hs1498, hs1499, hs1500, hs1501, hs1502, hs1503, hs1504, hs1505, hs1506, hs1507, hs1508, hs1509, hs1510, hs1511, hs1512, hs1513, hs1514, hs1515, hs1516, hs1517, hs1518, hs1519, hs1520, hs1521, hs1522, hs1523, hs1524, hs1525, hs1526, hs1527, hs1528, hs1529, hs1530, hs1531, hs1532, hs1533, hs1534, hs1535]

end AllDiagrams.NumericCompact37
