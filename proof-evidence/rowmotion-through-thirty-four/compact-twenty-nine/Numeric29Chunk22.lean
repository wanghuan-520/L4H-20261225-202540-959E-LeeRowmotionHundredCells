import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1408 : Bucket := ([1345, 235, 625], [[10, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1408 : b1408.2.all (fun w => decide (numericShortKey w = b1408.1)) = true := by decide +kernel

private theorem baseline1408 : (mixedCheck b1408 || distinguishes numericPairs b1408) = true := by
  rw [show mixedCheck b1408 = true from (numericMixedCheck_eq b1408).symm.trans (by decide +kernel : numericMixedCheck b1408 = true), Bool.true_or]

private theorem pass1408 : (mixedCheck b1408 || distinguishes numericPairs b1408 || distinguishes (singletonReturnKey 10) b1408) = true := by
  rw [baseline1408, Bool.true_or]

def b1409 : Bucket := ([1347, 202, 489], [[7, 6, 4, 4, 4, 3, 1], [7, 6, 6, 5, 2, 2, 1]])

private theorem hs1409 : b1409.2.all (fun w => decide (numericShortKey w = b1409.1)) = true := by decide +kernel

private theorem baseline1409 : (mixedCheck b1409 || distinguishes numericPairs b1409) = true := by
  rw [show mixedCheck b1409 = true from (numericMixedCheck_eq b1409).symm.trans (by decide +kernel : numericMixedCheck b1409 = true), Bool.true_or]

private theorem pass1409 : (mixedCheck b1409 || distinguishes numericPairs b1409 || distinguishes (singletonReturnKey 10) b1409) = true := by
  rw [baseline1409, Bool.true_or]

def b1410 : Bucket := ([1347, 219, 550], [[5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1410 : b1410.2.all (fun w => decide (numericShortKey w = b1410.1)) = true := by decide +kernel

private theorem baseline1410 : (mixedCheck b1410 || distinguishes numericPairs b1410) = true := by
  rw [show mixedCheck b1410 = true from (numericMixedCheck_eq b1410).symm.trans (by decide +kernel : numericMixedCheck b1410 = true), Bool.true_or]

private theorem pass1410 : (mixedCheck b1410 || distinguishes numericPairs b1410 || distinguishes (singletonReturnKey 10) b1410) = true := by
  rw [baseline1410, Bool.true_or]

def b1411 : Bucket := ([1348, 228, 562], [[7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1411 : b1411.2.all (fun w => decide (numericShortKey w = b1411.1)) = true := by decide +kernel

private theorem baseline1411 : (mixedCheck b1411 || distinguishes numericPairs b1411) = true := by
  rw [show mixedCheck b1411 = true from (numericMixedCheck_eq b1411).symm.trans (by decide +kernel : numericMixedCheck b1411 = true), Bool.true_or]

private theorem pass1411 : (mixedCheck b1411 || distinguishes numericPairs b1411 || distinguishes (singletonReturnKey 10) b1411) = true := by
  rw [baseline1411, Bool.true_or]

def b1412 : Bucket := ([1348, 238, 630], [[11, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1412 : b1412.2.all (fun w => decide (numericShortKey w = b1412.1)) = true := by decide +kernel

private theorem baseline1412 : (mixedCheck b1412 || distinguishes numericPairs b1412) = true := by
  rw [show mixedCheck b1412 = true from (numericMixedCheck_eq b1412).symm.trans (by decide +kernel : numericMixedCheck b1412 = true), Bool.true_or]

private theorem pass1412 : (mixedCheck b1412 || distinguishes numericPairs b1412 || distinguishes (singletonReturnKey 10) b1412) = true := by
  rw [baseline1412, Bool.true_or]

def b1413 : Bucket := ([1349, 213, 531], [[5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1413 : b1413.2.all (fun w => decide (numericShortKey w = b1413.1)) = true := by decide +kernel

private theorem baseline1413 : (mixedCheck b1413 || distinguishes numericPairs b1413) = true := by
  rw [show mixedCheck b1413 = true from (numericMixedCheck_eq b1413).symm.trans (by decide +kernel : numericMixedCheck b1413 = true), Bool.true_or]

private theorem pass1413 : (mixedCheck b1413 || distinguishes numericPairs b1413 || distinguishes (singletonReturnKey 10) b1413) = true := by
  rw [baseline1413, Bool.true_or]

def b1414 : Bucket := ([1350, 205, 490], [[7, 6, 6, 3, 3, 3, 1]])

private theorem hs1414 : b1414.2.all (fun w => decide (numericShortKey w = b1414.1)) = true := by decide +kernel

private theorem baseline1414 : (mixedCheck b1414 || distinguishes numericPairs b1414) = true := by
  rw [show mixedCheck b1414 = true from (numericMixedCheck_eq b1414).symm.trans (by decide +kernel : numericMixedCheck b1414 = true), Bool.true_or]

private theorem pass1414 : (mixedCheck b1414 || distinguishes numericPairs b1414 || distinguishes (singletonReturnKey 10) b1414) = true := by
  rw [baseline1414, Bool.true_or]

def b1415 : Bucket := ([1350, 209, 506], [[6, 5, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs1415 : b1415.2.all (fun w => decide (numericShortKey w = b1415.1)) = true := by decide +kernel

private theorem baseline1415 : (mixedCheck b1415 || distinguishes numericPairs b1415) = true := by
  rw [show mixedCheck b1415 = true from (numericMixedCheck_eq b1415).symm.trans (by decide +kernel : numericMixedCheck b1415 = true), Bool.true_or]

private theorem pass1415 : (mixedCheck b1415 || distinguishes numericPairs b1415 || distinguishes (singletonReturnKey 10) b1415) = true := by
  rw [baseline1415, Bool.true_or]

def b1416 : Bucket := ([1350, 225, 574], [[7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1416 : b1416.2.all (fun w => decide (numericShortKey w = b1416.1)) = true := by decide +kernel

private theorem baseline1416 : (mixedCheck b1416 || distinguishes numericPairs b1416) = true := by
  rw [show mixedCheck b1416 = true from (numericMixedCheck_eq b1416).symm.trans (by decide +kernel : numericMixedCheck b1416 = true), Bool.true_or]

private theorem pass1416 : (mixedCheck b1416 || distinguishes numericPairs b1416 || distinguishes (singletonReturnKey 10) b1416) = true := by
  rw [baseline1416, Bool.true_or]

def b1417 : Bucket := ([1350, 235, 600], [[10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1417 : b1417.2.all (fun w => decide (numericShortKey w = b1417.1)) = true := by decide +kernel

private theorem baseline1417 : (mixedCheck b1417 || distinguishes numericPairs b1417) = true := by
  rw [show mixedCheck b1417 = true from (numericMixedCheck_eq b1417).symm.trans (by decide +kernel : numericMixedCheck b1417 = true), Bool.true_or]

private theorem pass1417 : (mixedCheck b1417 || distinguishes numericPairs b1417 || distinguishes (singletonReturnKey 10) b1417) = true := by
  rw [baseline1417, Bool.true_or]

def b1418 : Bucket := ([1350, 236, 636], [[10, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1418 : b1418.2.all (fun w => decide (numericShortKey w = b1418.1)) = true := by decide +kernel

private theorem baseline1418 : (mixedCheck b1418 || distinguishes numericPairs b1418) = true := by
  rw [show mixedCheck b1418 = true from (numericMixedCheck_eq b1418).symm.trans (by decide +kernel : numericMixedCheck b1418 = true), Bool.true_or]

private theorem pass1418 : (mixedCheck b1418 || distinguishes numericPairs b1418 || distinguishes (singletonReturnKey 10) b1418) = true := by
  rw [baseline1418, Bool.true_or]

def b1419 : Bucket := ([1351, 209, 523], [[8, 4, 4, 3, 3, 3, 3, 1], [8, 7, 7, 3, 1, 1, 1, 1]])

private theorem hs1419 : b1419.2.all (fun w => decide (numericShortKey w = b1419.1)) = true := by decide +kernel

private theorem baseline1419 : (mixedCheck b1419 || distinguishes numericPairs b1419) = true := by
  rw [show mixedCheck b1419 = true from (numericMixedCheck_eq b1419).symm.trans (by decide +kernel : numericMixedCheck b1419 = true), Bool.true_or]

private theorem pass1419 : (mixedCheck b1419 || distinguishes numericPairs b1419 || distinguishes (singletonReturnKey 10) b1419) = true := by
  rw [baseline1419, Bool.true_or]

def b1420 : Bucket := ([1351, 230, 605], [[9, 6, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1420 : b1420.2.all (fun w => decide (numericShortKey w = b1420.1)) = true := by decide +kernel

private theorem baseline1420 : (mixedCheck b1420 || distinguishes numericPairs b1420) = true := by
  rw [show mixedCheck b1420 = true from (numericMixedCheck_eq b1420).symm.trans (by decide +kernel : numericMixedCheck b1420 = true), Bool.true_or]

private theorem pass1420 : (mixedCheck b1420 || distinguishes numericPairs b1420 || distinguishes (singletonReturnKey 10) b1420) = true := by
  rw [baseline1420, Bool.true_or]

def b1421 : Bucket := ([1352, 206, 496], [[6, 5, 5, 4, 3, 2, 2, 2]])

private theorem hs1421 : b1421.2.all (fun w => decide (numericShortKey w = b1421.1)) = true := by decide +kernel

private theorem baseline1421 : (mixedCheck b1421 || distinguishes numericPairs b1421) = true := by
  rw [show mixedCheck b1421 = true from (numericMixedCheck_eq b1421).symm.trans (by decide +kernel : numericMixedCheck b1421 = true), Bool.true_or]

private theorem pass1421 : (mixedCheck b1421 || distinguishes numericPairs b1421 || distinguishes (singletonReturnKey 10) b1421) = true := by
  rw [baseline1421, Bool.true_or]

def b1422 : Bucket := ([1354, 206, 501], [[6, 6, 6, 4, 3, 2, 1, 1]])

private theorem hs1422 : b1422.2.all (fun w => decide (numericShortKey w = b1422.1)) = true := by decide +kernel

private theorem baseline1422 : (mixedCheck b1422 || distinguishes numericPairs b1422) = true := by
  rw [show mixedCheck b1422 = true from (numericMixedCheck_eq b1422).symm.trans (by decide +kernel : numericMixedCheck b1422 = true), Bool.true_or]

private theorem pass1422 : (mixedCheck b1422 || distinguishes numericPairs b1422 || distinguishes (singletonReturnKey 10) b1422) = true := by
  rw [baseline1422, Bool.true_or]

def b1423 : Bucket := ([1354, 216, 547], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1423 : b1423.2.all (fun w => decide (numericShortKey w = b1423.1)) = true := by decide +kernel

private theorem baseline1423 : (mixedCheck b1423 || distinguishes numericPairs b1423) = true := by
  rw [show mixedCheck b1423 = true from (numericMixedCheck_eq b1423).symm.trans (by decide +kernel : numericMixedCheck b1423 = true), Bool.true_or]

private theorem pass1423 : (mixedCheck b1423 || distinguishes numericPairs b1423 || distinguishes (singletonReturnKey 10) b1423) = true := by
  rw [baseline1423, Bool.true_or]

def b1424 : Bucket := ([1354, 229, 574], [[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1424 : b1424.2.all (fun w => decide (numericShortKey w = b1424.1)) = true := by decide +kernel

private theorem baseline1424 : (mixedCheck b1424 || distinguishes numericPairs b1424) = true := by
  rw [show mixedCheck b1424 = true from (numericMixedCheck_eq b1424).symm.trans (by decide +kernel : numericMixedCheck b1424 = true), Bool.true_or]

private theorem pass1424 : (mixedCheck b1424 || distinguishes numericPairs b1424 || distinguishes (singletonReturnKey 10) b1424) = true := by
  rw [baseline1424, Bool.true_or]

def b1425 : Bucket := ([1355, 204, 498], [[6, 6, 5, 5, 3, 2, 1, 1]])

private theorem hs1425 : b1425.2.all (fun w => decide (numericShortKey w = b1425.1)) = true := by decide +kernel

private theorem baseline1425 : (mixedCheck b1425 || distinguishes numericPairs b1425) = true := by
  rw [show mixedCheck b1425 = true from (numericMixedCheck_eq b1425).symm.trans (by decide +kernel : numericMixedCheck b1425 = true), Bool.true_or]

private theorem pass1425 : (mixedCheck b1425 || distinguishes numericPairs b1425 || distinguishes (singletonReturnKey 10) b1425) = true := by
  rw [baseline1425, Bool.true_or]

def b1426 : Bucket := ([1355, 208, 518], [[6, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs1426 : b1426.2.all (fun w => decide (numericShortKey w = b1426.1)) = true := by decide +kernel

private theorem baseline1426 : (mixedCheck b1426 || distinguishes numericPairs b1426) = true := by
  rw [show mixedCheck b1426 = true from (numericMixedCheck_eq b1426).symm.trans (by decide +kernel : numericMixedCheck b1426 = true), Bool.true_or]

private theorem pass1426 : (mixedCheck b1426 || distinguishes numericPairs b1426 || distinguishes (singletonReturnKey 10) b1426) = true := by
  rw [baseline1426, Bool.true_or]

def b1427 : Bucket := ([1355, 209, 510], [[6, 6, 4, 4, 3, 2, 2, 2]])

private theorem hs1427 : b1427.2.all (fun w => decide (numericShortKey w = b1427.1)) = true := by decide +kernel

private theorem baseline1427 : (mixedCheck b1427 || distinguishes numericPairs b1427) = true := by
  rw [show mixedCheck b1427 = true from (numericMixedCheck_eq b1427).symm.trans (by decide +kernel : numericMixedCheck b1427 = true), Bool.true_or]

private theorem pass1427 : (mixedCheck b1427 || distinguishes numericPairs b1427 || distinguishes (singletonReturnKey 10) b1427) = true := by
  rw [baseline1427, Bool.true_or]

def b1428 : Bucket := ([1355, 233, 616], [[8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1428 : b1428.2.all (fun w => decide (numericShortKey w = b1428.1)) = true := by decide +kernel

private theorem baseline1428 : (mixedCheck b1428 || distinguishes numericPairs b1428) = true := by
  rw [show mixedCheck b1428 = true from (numericMixedCheck_eq b1428).symm.trans (by decide +kernel : numericMixedCheck b1428 = true), Bool.true_or]

private theorem pass1428 : (mixedCheck b1428 || distinguishes numericPairs b1428 || distinguishes (singletonReturnKey 10) b1428) = true := by
  rw [baseline1428, Bool.true_or]

def b1429 : Bucket := ([1357, 219, 539], [[6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1429 : b1429.2.all (fun w => decide (numericShortKey w = b1429.1)) = true := by decide +kernel

private theorem baseline1429 : (mixedCheck b1429 || distinguishes numericPairs b1429) = true := by
  rw [show mixedCheck b1429 = true from (numericMixedCheck_eq b1429).symm.trans (by decide +kernel : numericMixedCheck b1429 = true), Bool.true_or]

private theorem pass1429 : (mixedCheck b1429 || distinguishes numericPairs b1429 || distinguishes (singletonReturnKey 10) b1429) = true := by
  rw [baseline1429, Bool.true_or]

def b1430 : Bucket := ([1359, 207, 506], [[7, 7, 7, 3, 2, 1, 1, 1]])

private theorem hs1430 : b1430.2.all (fun w => decide (numericShortKey w = b1430.1)) = true := by decide +kernel

private theorem baseline1430 : (mixedCheck b1430 || distinguishes numericPairs b1430) = true := by
  rw [show mixedCheck b1430 = true from (numericMixedCheck_eq b1430).symm.trans (by decide +kernel : numericMixedCheck b1430 = true), Bool.true_or]

private theorem pass1430 : (mixedCheck b1430 || distinguishes numericPairs b1430 || distinguishes (singletonReturnKey 10) b1430) = true := by
  rw [baseline1430, Bool.true_or]

def b1431 : Bucket := ([1359, 231, 618], [[8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1431 : b1431.2.all (fun w => decide (numericShortKey w = b1431.1)) = true := by decide +kernel

private theorem baseline1431 : (mixedCheck b1431 || distinguishes numericPairs b1431) = true := by
  rw [show mixedCheck b1431 = true from (numericMixedCheck_eq b1431).symm.trans (by decide +kernel : numericMixedCheck b1431 = true), Bool.true_or]

private theorem pass1431 : (mixedCheck b1431 || distinguishes numericPairs b1431 || distinguishes (singletonReturnKey 10) b1431) = true := by
  rw [baseline1431, Bool.true_or]

def b1432 : Bucket := ([1360, 206, 501], [[7, 6, 5, 5, 2, 2, 2], [7, 7, 4, 4, 4, 2, 1]])

private theorem hs1432 : b1432.2.all (fun w => decide (numericShortKey w = b1432.1)) = true := by decide +kernel

private theorem baseline1432 : (mixedCheck b1432 || distinguishes numericPairs b1432) = true := by
  rw [show mixedCheck b1432 = true from (numericMixedCheck_eq b1432).symm.trans (by decide +kernel : numericMixedCheck b1432 = true), Bool.true_or]

private theorem pass1432 : (mixedCheck b1432 || distinguishes numericPairs b1432 || distinguishes (singletonReturnKey 10) b1432) = true := by
  rw [baseline1432, Bool.true_or]

def b1433 : Bucket := ([1361, 204, 500], [[6, 6, 5, 4, 4, 2, 1, 1]])

private theorem hs1433 : b1433.2.all (fun w => decide (numericShortKey w = b1433.1)) = true := by decide +kernel

private theorem baseline1433 : (mixedCheck b1433 || distinguishes numericPairs b1433) = true := by
  rw [show mixedCheck b1433 = true from (numericMixedCheck_eq b1433).symm.trans (by decide +kernel : numericMixedCheck b1433 = true), Bool.true_or]

private theorem pass1433 : (mixedCheck b1433 || distinguishes numericPairs b1433 || distinguishes (singletonReturnKey 10) b1433) = true := by
  rw [baseline1433, Bool.true_or]

def b1434 : Bucket := ([1361, 232, 613], [[10, 5, 2, 2, 2, 2, 2, 2, 1, 1], [10, 8, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1434 : b1434.2.all (fun w => decide (numericShortKey w = b1434.1)) = true := by decide +kernel

private theorem baseline1434 : (mixedCheck b1434 || distinguishes numericPairs b1434) = true := by
  rw [show mixedCheck b1434 = true from (numericMixedCheck_eq b1434).symm.trans (by decide +kernel : numericMixedCheck b1434 = true), Bool.true_or]

private theorem pass1434 : (mixedCheck b1434 || distinguishes numericPairs b1434 || distinguishes (singletonReturnKey 10) b1434) = true := by
  rw [baseline1434, Bool.true_or]

def b1435 : Bucket := ([1363, 222, 565], [[6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1435 : b1435.2.all (fun w => decide (numericShortKey w = b1435.1)) = true := by decide +kernel

private theorem baseline1435 : (mixedCheck b1435 || distinguishes numericPairs b1435) = true := by
  rw [show mixedCheck b1435 = true from (numericMixedCheck_eq b1435).symm.trans (by decide +kernel : numericMixedCheck b1435 = true), Bool.true_or]

private theorem pass1435 : (mixedCheck b1435 || distinguishes numericPairs b1435 || distinguishes (singletonReturnKey 10) b1435) = true := by
  rw [baseline1435, Bool.true_or]

def b1436 : Bucket := ([1363, 235, 618], [[9, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1436 : b1436.2.all (fun w => decide (numericShortKey w = b1436.1)) = true := by decide +kernel

private theorem baseline1436 : (mixedCheck b1436 || distinguishes numericPairs b1436) = true := by
  rw [show mixedCheck b1436 = true from (numericMixedCheck_eq b1436).symm.trans (by decide +kernel : numericMixedCheck b1436 = true), Bool.true_or]

private theorem pass1436 : (mixedCheck b1436 || distinguishes numericPairs b1436 || distinguishes (singletonReturnKey 10) b1436) = true := by
  rw [baseline1436, Bool.true_or]

def b1437 : Bucket := ([1364, 220, 554], [[6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1437 : b1437.2.all (fun w => decide (numericShortKey w = b1437.1)) = true := by decide +kernel

private theorem baseline1437 : (mixedCheck b1437 || distinguishes numericPairs b1437) = true := by
  rw [show mixedCheck b1437 = true from (numericMixedCheck_eq b1437).symm.trans (by decide +kernel : numericMixedCheck b1437 = true), Bool.true_or]

private theorem pass1437 : (mixedCheck b1437 || distinguishes numericPairs b1437 || distinguishes (singletonReturnKey 10) b1437) = true := by
  rw [baseline1437, Bool.true_or]

def b1438 : Bucket := ([1364, 232, 628], [[9, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1438 : b1438.2.all (fun w => decide (numericShortKey w = b1438.1)) = true := by decide +kernel

private theorem baseline1438 : (mixedCheck b1438 || distinguishes numericPairs b1438) = true := by
  rw [show mixedCheck b1438 = true from (numericMixedCheck_eq b1438).symm.trans (by decide +kernel : numericMixedCheck b1438 = true), Bool.true_or]

private theorem pass1438 : (mixedCheck b1438 || distinguishes numericPairs b1438 || distinguishes (singletonReturnKey 10) b1438) = true := by
  rw [baseline1438, Bool.true_or]

def b1439 : Bucket := ([1364, 234, 631], [[10, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1439 : b1439.2.all (fun w => decide (numericShortKey w = b1439.1)) = true := by decide +kernel

private theorem baseline1439 : (mixedCheck b1439 || distinguishes numericPairs b1439) = true := by
  rw [show mixedCheck b1439 = true from (numericMixedCheck_eq b1439).symm.trans (by decide +kernel : numericMixedCheck b1439 = true), Bool.true_or]

private theorem pass1439 : (mixedCheck b1439 || distinguishes numericPairs b1439 || distinguishes (singletonReturnKey 10) b1439) = true := by
  rw [baseline1439, Bool.true_or]

def b1440 : Bucket := ([1365, 213, 535], [[5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1440 : b1440.2.all (fun w => decide (numericShortKey w = b1440.1)) = true := by decide +kernel

private theorem baseline1440 : (mixedCheck b1440 || distinguishes numericPairs b1440) = true := by
  rw [show mixedCheck b1440 = true from (numericMixedCheck_eq b1440).symm.trans (by decide +kernel : numericMixedCheck b1440 = true), Bool.true_or]

private theorem pass1440 : (mixedCheck b1440 || distinguishes numericPairs b1440 || distinguishes (singletonReturnKey 10) b1440) = true := by
  rw [baseline1440, Bool.true_or]

def b1441 : Bucket := ([1365, 225, 577], [[7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1441 : b1441.2.all (fun w => decide (numericShortKey w = b1441.1)) = true := by decide +kernel

private theorem baseline1441 : (mixedCheck b1441 || distinguishes numericPairs b1441) = true := by
  rw [show mixedCheck b1441 = true from (numericMixedCheck_eq b1441).symm.trans (by decide +kernel : numericMixedCheck b1441 = true), Bool.true_or]

private theorem pass1441 : (mixedCheck b1441 || distinguishes numericPairs b1441 || distinguishes (singletonReturnKey 10) b1441) = true := by
  rw [baseline1441, Bool.true_or]

def b1442 : Bucket := ([1365, 234, 628], [[10, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1442 : b1442.2.all (fun w => decide (numericShortKey w = b1442.1)) = true := by decide +kernel

private theorem baseline1442 : (mixedCheck b1442 || distinguishes numericPairs b1442) = true := by
  rw [show mixedCheck b1442 = true from (numericMixedCheck_eq b1442).symm.trans (by decide +kernel : numericMixedCheck b1442 = true), Bool.true_or]

private theorem pass1442 : (mixedCheck b1442 || distinguishes numericPairs b1442 || distinguishes (singletonReturnKey 10) b1442) = true := by
  rw [baseline1442, Bool.true_or]

def b1443 : Bucket := ([1366, 205, 502], [[7, 5, 5, 4, 3, 3, 2], [7, 7, 6, 4, 3, 1, 1]])

private theorem hs1443 : b1443.2.all (fun w => decide (numericShortKey w = b1443.1)) = true := by decide +kernel

private theorem baseline1443 : (mixedCheck b1443 || distinguishes numericPairs b1443) = true := by
  rw [show mixedCheck b1443 = true from (numericMixedCheck_eq b1443).symm.trans (by decide +kernel : numericMixedCheck b1443 = true), Bool.true_or]

private theorem pass1443 : (mixedCheck b1443 || distinguishes numericPairs b1443 || distinguishes (singletonReturnKey 10) b1443) = true := by
  rw [baseline1443, Bool.true_or]

def b1444 : Bucket := ([1366, 208, 509], [[6, 6, 5, 3, 3, 3, 2, 1]])

private theorem hs1444 : b1444.2.all (fun w => decide (numericShortKey w = b1444.1)) = true := by decide +kernel

private theorem baseline1444 : (mixedCheck b1444 || distinguishes numericPairs b1444) = true := by
  rw [show mixedCheck b1444 = true from (numericMixedCheck_eq b1444).symm.trans (by decide +kernel : numericMixedCheck b1444 = true), Bool.true_or]

private theorem pass1444 : (mixedCheck b1444 || distinguishes numericPairs b1444 || distinguishes (singletonReturnKey 10) b1444) = true := by
  rw [baseline1444, Bool.true_or]

def b1445 : Bucket := ([1367, 208, 508], [[6, 5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs1445 : b1445.2.all (fun w => decide (numericShortKey w = b1445.1)) = true := by decide +kernel

private theorem baseline1445 : (mixedCheck b1445 || distinguishes numericPairs b1445) = true := by
  rw [show mixedCheck b1445 = true from (numericMixedCheck_eq b1445).symm.trans (by decide +kernel : numericMixedCheck b1445 = true), Bool.true_or]

private theorem pass1445 : (mixedCheck b1445 || distinguishes numericPairs b1445 || distinguishes (singletonReturnKey 10) b1445) = true := by
  rw [baseline1445, Bool.true_or]

def b1446 : Bucket := ([1367, 213, 539], [[6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1446 : b1446.2.all (fun w => decide (numericShortKey w = b1446.1)) = true := by decide +kernel

private theorem baseline1446 : (mixedCheck b1446 || distinguishes numericPairs b1446) = true := by
  rw [show mixedCheck b1446 = true from (numericMixedCheck_eq b1446).symm.trans (by decide +kernel : numericMixedCheck b1446 = true), Bool.true_or]

private theorem pass1446 : (mixedCheck b1446 || distinguishes numericPairs b1446 || distinguishes (singletonReturnKey 10) b1446) = true := by
  rw [baseline1446, Bool.true_or]

def b1447 : Bucket := ([1367, 219, 560], [[6, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1447 : b1447.2.all (fun w => decide (numericShortKey w = b1447.1)) = true := by decide +kernel

private theorem baseline1447 : (mixedCheck b1447 || distinguishes numericPairs b1447) = true := by
  rw [show mixedCheck b1447 = true from (numericMixedCheck_eq b1447).symm.trans (by decide +kernel : numericMixedCheck b1447 = true), Bool.true_or]

private theorem pass1447 : (mixedCheck b1447 || distinguishes numericPairs b1447 || distinguishes (singletonReturnKey 10) b1447) = true := by
  rw [baseline1447, Bool.true_or]

def b1448 : Bucket := ([1368, 222, 557], [[7, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1448 : b1448.2.all (fun w => decide (numericShortKey w = b1448.1)) = true := by decide +kernel

private theorem baseline1448 : (mixedCheck b1448 || distinguishes numericPairs b1448) = true := by
  rw [show mixedCheck b1448 = true from (numericMixedCheck_eq b1448).symm.trans (by decide +kernel : numericMixedCheck b1448 = true), Bool.true_or]

private theorem pass1448 : (mixedCheck b1448 || distinguishes numericPairs b1448 || distinguishes (singletonReturnKey 10) b1448) = true := by
  rw [baseline1448, Bool.true_or]

def b1449 : Bucket := ([1368, 227, 573], [[7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1449 : b1449.2.all (fun w => decide (numericShortKey w = b1449.1)) = true := by decide +kernel

private theorem baseline1449 : (mixedCheck b1449 || distinguishes numericPairs b1449) = true := by
  rw [show mixedCheck b1449 = true from (numericMixedCheck_eq b1449).symm.trans (by decide +kernel : numericMixedCheck b1449 = true), Bool.true_or]

private theorem pass1449 : (mixedCheck b1449 || distinguishes numericPairs b1449 || distinguishes (singletonReturnKey 10) b1449) = true := by
  rw [baseline1449, Bool.true_or]

def b1450 : Bucket := ([1369, 221, 567], [[7, 7, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1450 : b1450.2.all (fun w => decide (numericShortKey w = b1450.1)) = true := by decide +kernel

private theorem baseline1450 : (mixedCheck b1450 || distinguishes numericPairs b1450) = true := by
  rw [show mixedCheck b1450 = true from (numericMixedCheck_eq b1450).symm.trans (by decide +kernel : numericMixedCheck b1450 = true), Bool.true_or]

private theorem pass1450 : (mixedCheck b1450 || distinguishes numericPairs b1450 || distinguishes (singletonReturnKey 10) b1450) = true := by
  rw [baseline1450, Bool.true_or]

def b1451 : Bucket := ([1370, 223, 571], [[9, 4, 4, 2, 2, 2, 2, 2, 2], [9, 9, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1451 : b1451.2.all (fun w => decide (numericShortKey w = b1451.1)) = true := by decide +kernel

private theorem baseline1451 : (mixedCheck b1451 || distinguishes numericPairs b1451) = true := by
  rw [show mixedCheck b1451 = true from (numericMixedCheck_eq b1451).symm.trans (by decide +kernel : numericMixedCheck b1451 = true), Bool.true_or]

private theorem pass1451 : (mixedCheck b1451 || distinguishes numericPairs b1451 || distinguishes (singletonReturnKey 10) b1451) = true := by
  rw [baseline1451, Bool.true_or]

def b1452 : Bucket := ([1370, 229, 586], [[8, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1452 : b1452.2.all (fun w => decide (numericShortKey w = b1452.1)) = true := by decide +kernel

private theorem baseline1452 : (mixedCheck b1452 || distinguishes numericPairs b1452) = true := by
  rw [show mixedCheck b1452 = true from (numericMixedCheck_eq b1452).symm.trans (by decide +kernel : numericMixedCheck b1452 = true), Bool.true_or]

private theorem pass1452 : (mixedCheck b1452 || distinguishes numericPairs b1452 || distinguishes (singletonReturnKey 10) b1452) = true := by
  rw [baseline1452, Bool.true_or]

def b1453 : Bucket := ([1372, 232, 620], [[8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1453 : b1453.2.all (fun w => decide (numericShortKey w = b1453.1)) = true := by decide +kernel

private theorem baseline1453 : (mixedCheck b1453 || distinguishes numericPairs b1453) = true := by
  rw [show mixedCheck b1453 = true from (numericMixedCheck_eq b1453).symm.trans (by decide +kernel : numericMixedCheck b1453 = true), Bool.true_or]

private theorem pass1453 : (mixedCheck b1453 || distinguishes numericPairs b1453 || distinguishes (singletonReturnKey 10) b1453) = true := by
  rw [baseline1453, Bool.true_or]

def b1454 : Bucket := ([1374, 231, 618], [[9, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1454 : b1454.2.all (fun w => decide (numericShortKey w = b1454.1)) = true := by decide +kernel

private theorem baseline1454 : (mixedCheck b1454 || distinguishes numericPairs b1454) = true := by
  rw [show mixedCheck b1454 = true from (numericMixedCheck_eq b1454).symm.trans (by decide +kernel : numericMixedCheck b1454 = true), Bool.true_or]

private theorem pass1454 : (mixedCheck b1454 || distinguishes numericPairs b1454 || distinguishes (singletonReturnKey 10) b1454) = true := by
  rw [baseline1454, Bool.true_or]

def b1455 : Bucket := ([1375, 225, 565], [[9, 9, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1455 : b1455.2.all (fun w => decide (numericShortKey w = b1455.1)) = true := by decide +kernel

private theorem baseline1455 : (mixedCheck b1455 || distinguishes numericPairs b1455) = true := by
  rw [show mixedCheck b1455 = true from (numericMixedCheck_eq b1455).symm.trans (by decide +kernel : numericMixedCheck b1455 = true), Bool.true_or]

private theorem pass1455 : (mixedCheck b1455 || distinguishes numericPairs b1455 || distinguishes (singletonReturnKey 10) b1455) = true := by
  rw [baseline1455, Bool.true_or]

def b1456 : Bucket := ([1376, 210, 536], [[7, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1456 : b1456.2.all (fun w => decide (numericShortKey w = b1456.1)) = true := by decide +kernel

private theorem baseline1456 : (mixedCheck b1456 || distinguishes numericPairs b1456) = true := by
  rw [show mixedCheck b1456 = true from (numericMixedCheck_eq b1456).symm.trans (by decide +kernel : numericMixedCheck b1456 = true), Bool.true_or]

private theorem pass1456 : (mixedCheck b1456 || distinguishes numericPairs b1456 || distinguishes (singletonReturnKey 10) b1456) = true := by
  rw [baseline1456, Bool.true_or]

def b1457 : Bucket := ([1377, 219, 553], [[6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1457 : b1457.2.all (fun w => decide (numericShortKey w = b1457.1)) = true := by decide +kernel

private theorem baseline1457 : (mixedCheck b1457 || distinguishes numericPairs b1457) = true := by
  rw [show mixedCheck b1457 = true from (numericMixedCheck_eq b1457).symm.trans (by decide +kernel : numericMixedCheck b1457 = true), Bool.true_or]

private theorem pass1457 : (mixedCheck b1457 || distinguishes numericPairs b1457 || distinguishes (singletonReturnKey 10) b1457) = true := by
  rw [baseline1457, Bool.true_or]

def b1458 : Bucket := ([1378, 232, 616], [[9, 7, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1458 : b1458.2.all (fun w => decide (numericShortKey w = b1458.1)) = true := by decide +kernel

private theorem baseline1458 : (mixedCheck b1458 || distinguishes numericPairs b1458) = true := by
  rw [show mixedCheck b1458 = true from (numericMixedCheck_eq b1458).symm.trans (by decide +kernel : numericMixedCheck b1458 = true), Bool.true_or]

private theorem pass1458 : (mixedCheck b1458 || distinguishes numericPairs b1458 || distinguishes (singletonReturnKey 10) b1458) = true := by
  rw [baseline1458, Bool.true_or]

def b1459 : Bucket := ([1378, 236, 626], [[9, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1459 : b1459.2.all (fun w => decide (numericShortKey w = b1459.1)) = true := by decide +kernel

private theorem baseline1459 : (mixedCheck b1459 || distinguishes numericPairs b1459) = true := by
  rw [show mixedCheck b1459 = true from (numericMixedCheck_eq b1459).symm.trans (by decide +kernel : numericMixedCheck b1459 = true), Bool.true_or]

private theorem pass1459 : (mixedCheck b1459 || distinguishes numericPairs b1459 || distinguishes (singletonReturnKey 10) b1459) = true := by
  rw [baseline1459, Bool.true_or]

def b1460 : Bucket := ([1379, 213, 521], [[6, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs1460 : b1460.2.all (fun w => decide (numericShortKey w = b1460.1)) = true := by decide +kernel

private theorem baseline1460 : (mixedCheck b1460 || distinguishes numericPairs b1460) = true := by
  rw [show mixedCheck b1460 = true from (numericMixedCheck_eq b1460).symm.trans (by decide +kernel : numericMixedCheck b1460 = true), Bool.true_or]

private theorem pass1460 : (mixedCheck b1460 || distinguishes numericPairs b1460 || distinguishes (singletonReturnKey 10) b1460) = true := by
  rw [baseline1460, Bool.true_or]

def b1461 : Bucket := ([1380, 204, 506], [[6, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs1461 : b1461.2.all (fun w => decide (numericShortKey w = b1461.1)) = true := by decide +kernel

private theorem baseline1461 : (mixedCheck b1461 || distinguishes numericPairs b1461) = true := by
  rw [show mixedCheck b1461 = true from (numericMixedCheck_eq b1461).symm.trans (by decide +kernel : numericMixedCheck b1461 = true), Bool.true_or]

private theorem pass1461 : (mixedCheck b1461 || distinguishes numericPairs b1461 || distinguishes (singletonReturnKey 10) b1461) = true := by
  rw [baseline1461, Bool.true_or]

def b1462 : Bucket := ([1380, 208, 507], [[7, 6, 6, 4, 2, 2, 2], [7, 7, 4, 4, 3, 3, 1]])

private theorem hs1462 : b1462.2.all (fun w => decide (numericShortKey w = b1462.1)) = true := by decide +kernel

private theorem baseline1462 : (mixedCheck b1462 || distinguishes numericPairs b1462) = true := by
  rw [show mixedCheck b1462 = true from (numericMixedCheck_eq b1462).symm.trans (by decide +kernel : numericMixedCheck b1462 = true), Bool.true_or]

private theorem pass1462 : (mixedCheck b1462 || distinguishes numericPairs b1462 || distinguishes (singletonReturnKey 10) b1462) = true := by
  rw [baseline1462, Bool.true_or]

def b1463 : Bucket := ([1381, 206, 507], [[7, 6, 4, 4, 4, 2, 2], [7, 7, 5, 5, 2, 2, 1]])

private theorem hs1463 : b1463.2.all (fun w => decide (numericShortKey w = b1463.1)) = true := by decide +kernel

private theorem baseline1463 : (mixedCheck b1463 || distinguishes numericPairs b1463) = true := by
  rw [show mixedCheck b1463 = true from (numericMixedCheck_eq b1463).symm.trans (by decide +kernel : numericMixedCheck b1463 = true), Bool.true_or]

private theorem pass1463 : (mixedCheck b1463 || distinguishes numericPairs b1463 || distinguishes (singletonReturnKey 10) b1463) = true := by
  rw [baseline1463, Bool.true_or]

def b1464 : Bucket := ([1382, 206, 507], [[6, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs1464 : b1464.2.all (fun w => decide (numericShortKey w = b1464.1)) = true := by decide +kernel

private theorem baseline1464 : (mixedCheck b1464 || distinguishes numericPairs b1464) = true := by
  rw [show mixedCheck b1464 = true from (numericMixedCheck_eq b1464).symm.trans (by decide +kernel : numericMixedCheck b1464 = true), Bool.true_or]

private theorem pass1464 : (mixedCheck b1464 || distinguishes numericPairs b1464 || distinguishes (singletonReturnKey 10) b1464) = true := by
  rw [baseline1464, Bool.true_or]

def b1465 : Bucket := ([1382, 212, 540], [[8, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1465 : b1465.2.all (fun w => decide (numericShortKey w = b1465.1)) = true := by decide +kernel

private theorem baseline1465 : (mixedCheck b1465 || distinguishes numericPairs b1465) = true := by
  rw [show mixedCheck b1465 = true from (numericMixedCheck_eq b1465).symm.trans (by decide +kernel : numericMixedCheck b1465 = true), Bool.true_or]

private theorem pass1465 : (mixedCheck b1465 || distinguishes numericPairs b1465 || distinguishes (singletonReturnKey 10) b1465) = true := by
  rw [baseline1465, Bool.true_or]

def b1466 : Bucket := ([1382, 220, 558], [[6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1466 : b1466.2.all (fun w => decide (numericShortKey w = b1466.1)) = true := by decide +kernel

private theorem baseline1466 : (mixedCheck b1466 || distinguishes numericPairs b1466) = true := by
  rw [show mixedCheck b1466 = true from (numericMixedCheck_eq b1466).symm.trans (by decide +kernel : numericMixedCheck b1466 = true), Bool.true_or]

private theorem pass1466 : (mixedCheck b1466 || distinguishes numericPairs b1466 || distinguishes (singletonReturnKey 10) b1466) = true := by
  rw [baseline1466, Bool.true_or]

def b1467 : Bucket := ([1383, 216, 547], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1467 : b1467.2.all (fun w => decide (numericShortKey w = b1467.1)) = true := by decide +kernel

private theorem baseline1467 : (mixedCheck b1467 || distinguishes numericPairs b1467) = true := by
  rw [show mixedCheck b1467 = true from (numericMixedCheck_eq b1467).symm.trans (by decide +kernel : numericMixedCheck b1467 = true), Bool.true_or]

private theorem pass1467 : (mixedCheck b1467 || distinguishes numericPairs b1467 || distinguishes (singletonReturnKey 10) b1467) = true := by
  rw [baseline1467, Bool.true_or]

def b1468 : Bucket := ([1384, 225, 577], [[6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1468 : b1468.2.all (fun w => decide (numericShortKey w = b1468.1)) = true := by decide +kernel

private theorem baseline1468 : (mixedCheck b1468 || distinguishes numericPairs b1468) = true := by
  rw [show mixedCheck b1468 = true from (numericMixedCheck_eq b1468).symm.trans (by decide +kernel : numericMixedCheck b1468 = true), Bool.true_or]

private theorem pass1468 : (mixedCheck b1468 || distinguishes numericPairs b1468 || distinguishes (singletonReturnKey 10) b1468) = true := by
  rw [baseline1468, Bool.true_or]

def b1469 : Bucket := ([1385, 237, 625], [[10, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1469 : b1469.2.all (fun w => decide (numericShortKey w = b1469.1)) = true := by decide +kernel

private theorem baseline1469 : (mixedCheck b1469 || distinguishes numericPairs b1469) = true := by
  rw [show mixedCheck b1469 = true from (numericMixedCheck_eq b1469).symm.trans (by decide +kernel : numericMixedCheck b1469 = true), Bool.true_or]

private theorem pass1469 : (mixedCheck b1469 || distinguishes numericPairs b1469 || distinguishes (singletonReturnKey 10) b1469) = true := by
  rw [baseline1469, Bool.true_or]

def b1470 : Bucket := ([1386, 219, 574], [[8, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs1470 : b1470.2.all (fun w => decide (numericShortKey w = b1470.1)) = true := by decide +kernel

private theorem baseline1470 : (mixedCheck b1470 || distinguishes numericPairs b1470) = true := by
  rw [show mixedCheck b1470 = true from (numericMixedCheck_eq b1470).symm.trans (by decide +kernel : numericMixedCheck b1470 = true), Bool.true_or]

private theorem pass1470 : (mixedCheck b1470 || distinguishes numericPairs b1470 || distinguishes (singletonReturnKey 10) b1470) = true := by
  rw [baseline1470, Bool.true_or]

def b1471 : Bucket := ([1387, 224, 565], [[6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1471 : b1471.2.all (fun w => decide (numericShortKey w = b1471.1)) = true := by decide +kernel

private theorem baseline1471 : (mixedCheck b1471 || distinguishes numericPairs b1471) = true := by
  rw [show mixedCheck b1471 = true from (numericMixedCheck_eq b1471).symm.trans (by decide +kernel : numericMixedCheck b1471 = true), Bool.true_or]

private theorem pass1471 : (mixedCheck b1471 || distinguishes numericPairs b1471 || distinguishes (singletonReturnKey 10) b1471) = true := by
  rw [baseline1471, Bool.true_or]

def chunk22 : List Bucket := [b1408, b1409, b1410, b1411, b1412, b1413, b1414, b1415, b1416, b1417, b1418, b1419, b1420, b1421, b1422, b1423, b1424, b1425, b1426, b1427, b1428, b1429, b1430, b1431, b1432, b1433, b1434, b1435, b1436, b1437, b1438, b1439, b1440, b1441, b1442, b1443, b1444, b1445, b1446, b1447, b1448, b1449, b1450, b1451, b1452, b1453, b1454, b1455, b1456, b1457, b1458, b1459, b1460, b1461, b1462, b1463, b1464, b1465, b1466, b1467, b1468, b1469, b1470, b1471]

theorem chunk22_checks : chunk22.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, Bool.true_and, pass1408, pass1409, pass1410, pass1411, pass1412, pass1413, pass1414, pass1415, pass1416, pass1417, pass1418, pass1419, pass1420, pass1421, pass1422, pass1423, pass1424, pass1425, pass1426, pass1427, pass1428, pass1429, pass1430, pass1431, pass1432, pass1433, pass1434, pass1435, pass1436, pass1437, pass1438, pass1439, pass1440, pass1441, pass1442, pass1443, pass1444, pass1445, pass1446, pass1447, pass1448, pass1449, pass1450, pass1451, pass1452, pass1453, pass1454, pass1455, pass1456, pass1457, pass1458, pass1459, pass1460, pass1461, pass1462, pass1463, pass1464, pass1465, pass1466, pass1467, pass1468, pass1469, pass1470, pass1471]

theorem chunk22_keys : chunk22.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, Bool.true_and, hs1408, hs1409, hs1410, hs1411, hs1412, hs1413, hs1414, hs1415, hs1416, hs1417, hs1418, hs1419, hs1420, hs1421, hs1422, hs1423, hs1424, hs1425, hs1426, hs1427, hs1428, hs1429, hs1430, hs1431, hs1432, hs1433, hs1434, hs1435, hs1436, hs1437, hs1438, hs1439, hs1440, hs1441, hs1442, hs1443, hs1444, hs1445, hs1446, hs1447, hs1448, hs1449, hs1450, hs1451, hs1452, hs1453, hs1454, hs1455, hs1456, hs1457, hs1458, hs1459, hs1460, hs1461, hs1462, hs1463, hs1464, hs1465, hs1466, hs1467, hs1468, hs1469, hs1470, hs1471]

end AllDiagrams.NumericCompact29
