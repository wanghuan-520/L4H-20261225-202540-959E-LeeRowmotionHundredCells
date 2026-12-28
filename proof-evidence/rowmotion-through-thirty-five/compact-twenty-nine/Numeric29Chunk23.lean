import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1472 : Bucket := ([1387, 225, 575], [[7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1472 : b1472.2.all (fun w => decide (numericShortKey w = b1472.1)) = true := by decide +kernel

private theorem baseline1472 : (mixedCheck b1472 || distinguishes numericPairs b1472) = true := by
  rw [show mixedCheck b1472 = true from (numericMixedCheck_eq b1472).symm.trans (by decide +kernel : numericMixedCheck b1472 = true), Bool.true_or]

private theorem pass1472 : (mixedCheck b1472 || distinguishes numericPairs b1472 || distinguishes (singletonReturnKey 10) b1472) = true := by
  rw [baseline1472, Bool.true_or]

def b1473 : Bucket := ([1388, 210, 524], [[6, 6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs1473 : b1473.2.all (fun w => decide (numericShortKey w = b1473.1)) = true := by decide +kernel

private theorem baseline1473 : (mixedCheck b1473 || distinguishes numericPairs b1473) = true := by
  rw [show mixedCheck b1473 = true from (numericMixedCheck_eq b1473).symm.trans (by decide +kernel : numericMixedCheck b1473 = true), Bool.true_or]

private theorem pass1473 : (mixedCheck b1473 || distinguishes numericPairs b1473 || distinguishes (singletonReturnKey 10) b1473) = true := by
  rw [baseline1473, Bool.true_or]

def b1474 : Bucket := ([1388, 237, 628], [[10, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1474 : b1474.2.all (fun w => decide (numericShortKey w = b1474.1)) = true := by decide +kernel

private theorem baseline1474 : (mixedCheck b1474 || distinguishes numericPairs b1474) = true := by
  rw [show mixedCheck b1474 = true from (numericMixedCheck_eq b1474).symm.trans (by decide +kernel : numericMixedCheck b1474 = true), Bool.true_or]

private theorem pass1474 : (mixedCheck b1474 || distinguishes numericPairs b1474 || distinguishes (singletonReturnKey 10) b1474) = true := by
  rw [baseline1474, Bool.true_or]

def b1475 : Bucket := ([1389, 210, 526], [[7, 7, 4, 4, 4, 1, 1, 1]])

private theorem hs1475 : b1475.2.all (fun w => decide (numericShortKey w = b1475.1)) = true := by decide +kernel

private theorem baseline1475 : (mixedCheck b1475 || distinguishes numericPairs b1475) = true := by
  rw [show mixedCheck b1475 = true from (numericMixedCheck_eq b1475).symm.trans (by decide +kernel : numericMixedCheck b1475 = true), Bool.true_or]

private theorem pass1475 : (mixedCheck b1475 || distinguishes numericPairs b1475 || distinguishes (singletonReturnKey 10) b1475) = true := by
  rw [baseline1475, Bool.true_or]

def b1476 : Bucket := ([1390, 207, 511], [[6, 6, 4, 4, 3, 3, 2, 1]])

private theorem hs1476 : b1476.2.all (fun w => decide (numericShortKey w = b1476.1)) = true := by decide +kernel

private theorem baseline1476 : (mixedCheck b1476 || distinguishes numericPairs b1476) = true := by
  rw [show mixedCheck b1476 = true from (numericMixedCheck_eq b1476).symm.trans (by decide +kernel : numericMixedCheck b1476 = true), Bool.true_or]

private theorem pass1476 : (mixedCheck b1476 || distinguishes numericPairs b1476 || distinguishes (singletonReturnKey 10) b1476) = true := by
  rw [baseline1476, Bool.true_or]

def b1477 : Bucket := ([1390, 217, 551], [[5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1477 : b1477.2.all (fun w => decide (numericShortKey w = b1477.1)) = true := by decide +kernel

private theorem baseline1477 : (mixedCheck b1477 || distinguishes numericPairs b1477) = true := by
  rw [show mixedCheck b1477 = true from (numericMixedCheck_eq b1477).symm.trans (by decide +kernel : numericMixedCheck b1477 = true), Bool.true_or]

private theorem pass1477 : (mixedCheck b1477 || distinguishes numericPairs b1477 || distinguishes (singletonReturnKey 10) b1477) = true := by
  rw [baseline1477, Bool.true_or]

def b1478 : Bucket := ([1391, 204, 498], [[6, 5, 5, 4, 3, 3, 2, 1]])

private theorem hs1478 : b1478.2.all (fun w => decide (numericShortKey w = b1478.1)) = true := by decide +kernel

private theorem baseline1478 : (mixedCheck b1478 || distinguishes numericPairs b1478) = true := by
  rw [show mixedCheck b1478 = true from (numericMixedCheck_eq b1478).symm.trans (by decide +kernel : numericMixedCheck b1478 = true), Bool.true_or]

private theorem pass1478 : (mixedCheck b1478 || distinguishes numericPairs b1478 || distinguishes (singletonReturnKey 10) b1478) = true := by
  rw [baseline1478, Bool.true_or]

def b1479 : Bucket := ([1391, 211, 537], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1479 : b1479.2.all (fun w => decide (numericShortKey w = b1479.1)) = true := by decide +kernel

private theorem baseline1479 : (mixedCheck b1479 || distinguishes numericPairs b1479) = true := by
  rw [show mixedCheck b1479 = true from (numericMixedCheck_eq b1479).symm.trans (by decide +kernel : numericMixedCheck b1479 = true), Bool.true_or]

private theorem pass1479 : (mixedCheck b1479 || distinguishes numericPairs b1479 || distinguishes (singletonReturnKey 10) b1479) = true := by
  rw [baseline1479, Bool.true_or]

def b1480 : Bucket := ([1391, 238, 637], [[10, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1480 : b1480.2.all (fun w => decide (numericShortKey w = b1480.1)) = true := by decide +kernel

private theorem baseline1480 : (mixedCheck b1480 || distinguishes numericPairs b1480) = true := by
  rw [show mixedCheck b1480 = true from (numericMixedCheck_eq b1480).symm.trans (by decide +kernel : numericMixedCheck b1480 = true), Bool.true_or]

private theorem pass1480 : (mixedCheck b1480 || distinguishes numericPairs b1480 || distinguishes (singletonReturnKey 10) b1480) = true := by
  rw [baseline1480, Bool.true_or]

def b1481 : Bucket := ([1392, 238, 618], [[11, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1481 : b1481.2.all (fun w => decide (numericShortKey w = b1481.1)) = true := by decide +kernel

private theorem baseline1481 : (mixedCheck b1481 || distinguishes numericPairs b1481) = true := by
  rw [show mixedCheck b1481 = true from (numericMixedCheck_eq b1481).symm.trans (by decide +kernel : numericMixedCheck b1481 = true), Bool.true_or]

private theorem pass1481 : (mixedCheck b1481 || distinguishes numericPairs b1481 || distinguishes (singletonReturnKey 10) b1481) = true := by
  rw [baseline1481, Bool.true_or]

def b1482 : Bucket := ([1393, 228, 580], [[7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1482 : b1482.2.all (fun w => decide (numericShortKey w = b1482.1)) = true := by decide +kernel

private theorem baseline1482 : (mixedCheck b1482 || distinguishes numericPairs b1482) = true := by
  rw [show mixedCheck b1482 = true from (numericMixedCheck_eq b1482).symm.trans (by decide +kernel : numericMixedCheck b1482 = true), Bool.true_or]

private theorem pass1482 : (mixedCheck b1482 || distinguishes numericPairs b1482 || distinguishes (singletonReturnKey 10) b1482) = true := by
  rw [baseline1482, Bool.true_or]

def b1483 : Bucket := ([1394, 225, 575], [[6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1483 : b1483.2.all (fun w => decide (numericShortKey w = b1483.1)) = true := by decide +kernel

private theorem baseline1483 : (mixedCheck b1483 || distinguishes numericPairs b1483) = true := by
  rw [show mixedCheck b1483 = true from (numericMixedCheck_eq b1483).symm.trans (by decide +kernel : numericMixedCheck b1483 = true), Bool.true_or]

private theorem pass1483 : (mixedCheck b1483 || distinguishes numericPairs b1483 || distinguishes (singletonReturnKey 10) b1483) = true := by
  rw [baseline1483, Bool.true_or]

def b1484 : Bucket := ([1395, 212, 529], [[6, 6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs1484 : b1484.2.all (fun w => decide (numericShortKey w = b1484.1)) = true := by decide +kernel

private theorem baseline1484 : (mixedCheck b1484 || distinguishes numericPairs b1484) = true := by
  rw [show mixedCheck b1484 = true from (numericMixedCheck_eq b1484).symm.trans (by decide +kernel : numericMixedCheck b1484 = true), Bool.true_or]

private theorem pass1484 : (mixedCheck b1484 || distinguishes numericPairs b1484 || distinguishes (singletonReturnKey 10) b1484) = true := by
  rw [baseline1484, Bool.true_or]

def b1485 : Bucket := ([1397, 211, 539], [[6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1485 : b1485.2.all (fun w => decide (numericShortKey w = b1485.1)) = true := by decide +kernel

private theorem baseline1485 : (mixedCheck b1485 || distinguishes numericPairs b1485) = true := by
  rw [show mixedCheck b1485 = true from (numericMixedCheck_eq b1485).symm.trans (by decide +kernel : numericMixedCheck b1485 = true), Bool.true_or]

private theorem pass1485 : (mixedCheck b1485 || distinguishes numericPairs b1485 || distinguishes (singletonReturnKey 10) b1485) = true := by
  rw [baseline1485, Bool.true_or]

def b1486 : Bucket := ([1399, 212, 544], [[8, 4, 4, 4, 4, 2, 2, 1], [8, 7, 5, 5, 1, 1, 1, 1]])

private theorem hs1486 : b1486.2.all (fun w => decide (numericShortKey w = b1486.1)) = true := by decide +kernel

private theorem baseline1486 : (mixedCheck b1486 || distinguishes numericPairs b1486) = true := by
  rw [show mixedCheck b1486 = true from (numericMixedCheck_eq b1486).symm.trans (by decide +kernel : numericMixedCheck b1486 = true), Bool.true_or]

private theorem pass1486 : (mixedCheck b1486 || distinguishes numericPairs b1486 || distinguishes (singletonReturnKey 10) b1486) = true := by
  rw [baseline1486, Bool.true_or]

def b1487 : Bucket := ([1400, 209, 511], [[7, 6, 6, 3, 3, 2, 2], [7, 7, 5, 3, 3, 3, 1]])

private theorem hs1487 : b1487.2.all (fun w => decide (numericShortKey w = b1487.1)) = true := by decide +kernel

private theorem baseline1487 : (mixedCheck b1487 || distinguishes numericPairs b1487) = true := by
  rw [show mixedCheck b1487 = true from (numericMixedCheck_eq b1487).symm.trans (by decide +kernel : numericMixedCheck b1487 = true), Bool.true_or]

private theorem pass1487 : (mixedCheck b1487 || distinguishes numericPairs b1487 || distinguishes (singletonReturnKey 10) b1487) = true := by
  rw [baseline1487, Bool.true_or]

def b1488 : Bucket := ([1400, 220, 580], [[9, 4, 4, 4, 4, 1, 1, 1, 1], [9, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs1488 : b1488.2.all (fun w => decide (numericShortKey w = b1488.1)) = true := by decide +kernel

private theorem baseline1488 : (mixedCheck b1488 || distinguishes numericPairs b1488) = true := by
  rw [show mixedCheck b1488 = true from (numericMixedCheck_eq b1488).symm.trans (by decide +kernel : numericMixedCheck b1488 = true), Bool.true_or]

private theorem pass1488 : (mixedCheck b1488 || distinguishes numericPairs b1488 || distinguishes (singletonReturnKey 10) b1488) = true := by
  rw [baseline1488, Bool.true_or]

def b1489 : Bucket := ([1400, 235, 628], [[9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1489 : b1489.2.all (fun w => decide (numericShortKey w = b1489.1)) = true := by decide +kernel

private theorem baseline1489 : (mixedCheck b1489 || distinguishes numericPairs b1489) = true := by
  rw [show mixedCheck b1489 = true from (numericMixedCheck_eq b1489).symm.trans (by decide +kernel : numericMixedCheck b1489 = true), Bool.true_or]

private theorem pass1489 : (mixedCheck b1489 || distinguishes numericPairs b1489 || distinguishes (singletonReturnKey 10) b1489) = true := by
  rw [baseline1489, Bool.true_or]

def b1490 : Bucket := ([1401, 214, 548], [[8, 4, 4, 3, 3, 3, 2, 2], [8, 8, 6, 3, 1, 1, 1, 1]])

private theorem hs1490 : b1490.2.all (fun w => decide (numericShortKey w = b1490.1)) = true := by decide +kernel

private theorem baseline1490 : (mixedCheck b1490 || distinguishes numericPairs b1490) = true := by
  rw [show mixedCheck b1490 = true from (numericMixedCheck_eq b1490).symm.trans (by decide +kernel : numericMixedCheck b1490 = true), Bool.true_or]

private theorem pass1490 : (mixedCheck b1490 || distinguishes numericPairs b1490 || distinguishes (singletonReturnKey 10) b1490) = true := by
  rw [baseline1490, Bool.true_or]

def b1491 : Bucket := ([1404, 208, 530], [[7, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs1491 : b1491.2.all (fun w => decide (numericShortKey w = b1491.1)) = true := by decide +kernel

private theorem baseline1491 : (mixedCheck b1491 || distinguishes numericPairs b1491) = true := by
  rw [show mixedCheck b1491 = true from (numericMixedCheck_eq b1491).symm.trans (by decide +kernel : numericMixedCheck b1491 = true), Bool.true_or]

private theorem pass1491 : (mixedCheck b1491 || distinguishes numericPairs b1491 || distinguishes (singletonReturnKey 10) b1491) = true := by
  rw [baseline1491, Bool.true_or]

def b1492 : Bucket := ([1404, 219, 571], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1492 : b1492.2.all (fun w => decide (numericShortKey w = b1492.1)) = true := by decide +kernel

private theorem baseline1492 : (mixedCheck b1492 || distinguishes numericPairs b1492) = true := by
  rw [show mixedCheck b1492 = true from (numericMixedCheck_eq b1492).symm.trans (by decide +kernel : numericMixedCheck b1492 = true), Bool.true_or]

private theorem pass1492 : (mixedCheck b1492 || distinguishes numericPairs b1492 || distinguishes (singletonReturnKey 10) b1492) = true := by
  rw [baseline1492, Bool.true_or]

def b1493 : Bucket := ([1406, 216, 554], [[6, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1493 : b1493.2.all (fun w => decide (numericShortKey w = b1493.1)) = true := by decide +kernel

private theorem baseline1493 : (mixedCheck b1493 || distinguishes numericPairs b1493) = true := by
  rw [show mixedCheck b1493 = true from (numericMixedCheck_eq b1493).symm.trans (by decide +kernel : numericMixedCheck b1493 = true), Bool.true_or]

private theorem pass1493 : (mixedCheck b1493 || distinguishes numericPairs b1493 || distinguishes (singletonReturnKey 10) b1493) = true := by
  rw [baseline1493, Bool.true_or]

def b1494 : Bucket := ([1406, 239, 624], [[12, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1494 : b1494.2.all (fun w => decide (numericShortKey w = b1494.1)) = true := by decide +kernel

private theorem baseline1494 : (mixedCheck b1494 || distinguishes numericPairs b1494) = true := by
  rw [show mixedCheck b1494 = true from (numericMixedCheck_eq b1494).symm.trans (by decide +kernel : numericMixedCheck b1494 = true), Bool.true_or]

private theorem pass1494 : (mixedCheck b1494 || distinguishes numericPairs b1494 || distinguishes (singletonReturnKey 10) b1494) = true := by
  rw [baseline1494, Bool.true_or]

def b1495 : Bucket := ([1407, 223, 574], [[6, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1495 : b1495.2.all (fun w => decide (numericShortKey w = b1495.1)) = true := by decide +kernel

private theorem baseline1495 : (mixedCheck b1495 || distinguishes numericPairs b1495) = true := by
  rw [show mixedCheck b1495 = true from (numericMixedCheck_eq b1495).symm.trans (by decide +kernel : numericMixedCheck b1495 = true), Bool.true_or]

private theorem pass1495 : (mixedCheck b1495 || distinguishes numericPairs b1495 || distinguishes (singletonReturnKey 10) b1495) = true := by
  rw [baseline1495, Bool.true_or]

def b1496 : Bucket := ([1409, 210, 530], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1496 : b1496.2.all (fun w => decide (numericShortKey w = b1496.1)) = true := by decide +kernel

private theorem baseline1496 : (mixedCheck b1496 || distinguishes numericPairs b1496) = true := by
  rw [show mixedCheck b1496 = true from (numericMixedCheck_eq b1496).symm.trans (by decide +kernel : numericMixedCheck b1496 = true), Bool.true_or]

private theorem pass1496 : (mixedCheck b1496 || distinguishes numericPairs b1496 || distinguishes (singletonReturnKey 10) b1496) = true := by
  rw [baseline1496, Bool.true_or]

def b1497 : Bucket := ([1409, 211, 533], [[8, 5, 3, 3, 3, 3, 3, 1], [8, 7, 7, 2, 2, 1, 1, 1]])

private theorem hs1497 : b1497.2.all (fun w => decide (numericShortKey w = b1497.1)) = true := by decide +kernel

private theorem baseline1497 : (mixedCheck b1497 || distinguishes numericPairs b1497) = true := by
  rw [show mixedCheck b1497 = true from (numericMixedCheck_eq b1497).symm.trans (by decide +kernel : numericMixedCheck b1497 = true), Bool.true_or]

private theorem pass1497 : (mixedCheck b1497 || distinguishes numericPairs b1497 || distinguishes (singletonReturnKey 10) b1497) = true := by
  rw [baseline1497, Bool.true_or]

def b1498 : Bucket := ([1409, 214, 551], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1498 : b1498.2.all (fun w => decide (numericShortKey w = b1498.1)) = true := by decide +kernel

private theorem baseline1498 : (mixedCheck b1498 || distinguishes numericPairs b1498) = true := by
  rw [show mixedCheck b1498 = true from (numericMixedCheck_eq b1498).symm.trans (by decide +kernel : numericMixedCheck b1498 = true), Bool.true_or]

private theorem pass1498 : (mixedCheck b1498 || distinguishes numericPairs b1498 || distinguishes (singletonReturnKey 10) b1498) = true := by
  rw [baseline1498, Bool.true_or]

def b1499 : Bucket := ([1410, 214, 530], [[6, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs1499 : b1499.2.all (fun w => decide (numericShortKey w = b1499.1)) = true := by decide +kernel

private theorem baseline1499 : (mixedCheck b1499 || distinguishes numericPairs b1499) = true := by
  rw [show mixedCheck b1499 = true from (numericMixedCheck_eq b1499).symm.trans (by decide +kernel : numericMixedCheck b1499 = true), Bool.true_or]

private theorem pass1499 : (mixedCheck b1499 || distinguishes numericPairs b1499 || distinguishes (singletonReturnKey 10) b1499) = true := by
  rw [baseline1499, Bool.true_or]

def b1500 : Bucket := ([1410, 221, 562], [[6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1500 : b1500.2.all (fun w => decide (numericShortKey w = b1500.1)) = true := by decide +kernel

private theorem baseline1500 : (mixedCheck b1500 || distinguishes numericPairs b1500) = true := by
  rw [show mixedCheck b1500 = true from (numericMixedCheck_eq b1500).symm.trans (by decide +kernel : numericMixedCheck b1500 = true), Bool.true_or]

private theorem pass1500 : (mixedCheck b1500 || distinguishes numericPairs b1500 || distinguishes (singletonReturnKey 10) b1500) = true := by
  rw [baseline1500, Bool.true_or]

def b1501 : Bucket := ([1410, 227, 586], [[7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1501 : b1501.2.all (fun w => decide (numericShortKey w = b1501.1)) = true := by decide +kernel

private theorem baseline1501 : (mixedCheck b1501 || distinguishes numericPairs b1501) = true := by
  rw [show mixedCheck b1501 = true from (numericMixedCheck_eq b1501).symm.trans (by decide +kernel : numericMixedCheck b1501 = true), Bool.true_or]

private theorem pass1501 : (mixedCheck b1501 || distinguishes numericPairs b1501 || distinguishes (singletonReturnKey 10) b1501) = true := by
  rw [baseline1501, Bool.true_or]

def b1502 : Bucket := ([1413, 215, 553], [[6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1502 : b1502.2.all (fun w => decide (numericShortKey w = b1502.1)) = true := by decide +kernel

private theorem baseline1502 : (mixedCheck b1502 || distinguishes numericPairs b1502) = true := by
  rw [show mixedCheck b1502 = true from (numericMixedCheck_eq b1502).symm.trans (by decide +kernel : numericMixedCheck b1502 = true), Bool.true_or]

private theorem pass1502 : (mixedCheck b1502 || distinguishes numericPairs b1502 || distinguishes (singletonReturnKey 10) b1502) = true := by
  rw [baseline1502, Bool.true_or]

def b1503 : Bucket := ([1413, 217, 557], [[6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1503 : b1503.2.all (fun w => decide (numericShortKey w = b1503.1)) = true := by decide +kernel

private theorem baseline1503 : (mixedCheck b1503 || distinguishes numericPairs b1503) = true := by
  rw [show mixedCheck b1503 = true from (numericMixedCheck_eq b1503).symm.trans (by decide +kernel : numericMixedCheck b1503 = true), Bool.true_or]

private theorem pass1503 : (mixedCheck b1503 || distinguishes numericPairs b1503 || distinguishes (singletonReturnKey 10) b1503) = true := by
  rw [baseline1503, Bool.true_or]

def b1504 : Bucket := ([1415, 212, 538], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1504 : b1504.2.all (fun w => decide (numericShortKey w = b1504.1)) = true := by decide +kernel

private theorem baseline1504 : (mixedCheck b1504 || distinguishes numericPairs b1504) = true := by
  rw [show mixedCheck b1504 = true from (numericMixedCheck_eq b1504).symm.trans (by decide +kernel : numericMixedCheck b1504 = true), Bool.true_or]

private theorem pass1504 : (mixedCheck b1504 || distinguishes numericPairs b1504 || distinguishes (singletonReturnKey 10) b1504) = true := by
  rw [baseline1504, Bool.true_or]

def b1505 : Bucket := ([1415, 221, 564], [[7, 7, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1505 : b1505.2.all (fun w => decide (numericShortKey w = b1505.1)) = true := by decide +kernel

private theorem baseline1505 : (mixedCheck b1505 || distinguishes numericPairs b1505) = true := by
  rw [show mixedCheck b1505 = true from (numericMixedCheck_eq b1505).symm.trans (by decide +kernel : numericMixedCheck b1505 = true), Bool.true_or]

private theorem pass1505 : (mixedCheck b1505 || distinguishes numericPairs b1505 || distinguishes (singletonReturnKey 10) b1505) = true := by
  rw [baseline1505, Bool.true_or]

def b1506 : Bucket := ([1415, 229, 589], [[7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1506 : b1506.2.all (fun w => decide (numericShortKey w = b1506.1)) = true := by decide +kernel

private theorem baseline1506 : (mixedCheck b1506 || distinguishes numericPairs b1506) = true := by
  rw [show mixedCheck b1506 = true from (numericMixedCheck_eq b1506).symm.trans (by decide +kernel : numericMixedCheck b1506 = true), Bool.true_or]

private theorem pass1506 : (mixedCheck b1506 || distinguishes numericPairs b1506 || distinguishes (singletonReturnKey 10) b1506) = true := by
  rw [baseline1506, Bool.true_or]

def b1507 : Bucket := ([1415, 232, 607], [[8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1507 : b1507.2.all (fun w => decide (numericShortKey w = b1507.1)) = true := by decide +kernel

private theorem baseline1507 : (mixedCheck b1507 || distinguishes numericPairs b1507) = true := by
  rw [show mixedCheck b1507 = true from (numericMixedCheck_eq b1507).symm.trans (by decide +kernel : numericMixedCheck b1507 = true), Bool.true_or]

private theorem pass1507 : (mixedCheck b1507 || distinguishes numericPairs b1507 || distinguishes (singletonReturnKey 10) b1507) = true := by
  rw [baseline1507, Bool.true_or]

def b1508 : Bucket := ([1416, 232, 588], [[8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1508 : b1508.2.all (fun w => decide (numericShortKey w = b1508.1)) = true := by decide +kernel

private theorem baseline1508 : (mixedCheck b1508 || distinguishes numericPairs b1508) = true := by
  rw [show mixedCheck b1508 = true from (numericMixedCheck_eq b1508).symm.trans (by decide +kernel : numericMixedCheck b1508 = true), Bool.true_or]

private theorem pass1508 : (mixedCheck b1508 || distinguishes numericPairs b1508 || distinguishes (singletonReturnKey 10) b1508) = true := by
  rw [baseline1508, Bool.true_or]

def b1509 : Bucket := ([1417, 212, 529], [[6, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs1509 : b1509.2.all (fun w => decide (numericShortKey w = b1509.1)) = true := by decide +kernel

private theorem baseline1509 : (mixedCheck b1509 || distinguishes numericPairs b1509) = true := by
  rw [show mixedCheck b1509 = true from (numericMixedCheck_eq b1509).symm.trans (by decide +kernel : numericMixedCheck b1509 = true), Bool.true_or]

private theorem pass1509 : (mixedCheck b1509 || distinguishes numericPairs b1509 || distinguishes (singletonReturnKey 10) b1509) = true := by
  rw [baseline1509, Bool.true_or]

def b1510 : Bucket := ([1417, 223, 577], [[6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1510 : b1510.2.all (fun w => decide (numericShortKey w = b1510.1)) = true := by decide +kernel

private theorem baseline1510 : (mixedCheck b1510 || distinguishes numericPairs b1510) = true := by
  rw [show mixedCheck b1510 = true from (numericMixedCheck_eq b1510).symm.trans (by decide +kernel : numericMixedCheck b1510 = true), Bool.true_or]

private theorem pass1510 : (mixedCheck b1510 || distinguishes numericPairs b1510 || distinguishes (singletonReturnKey 10) b1510) = true := by
  rw [baseline1510, Bool.true_or]

def b1511 : Bucket := ([1417, 229, 595], [[8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1511 : b1511.2.all (fun w => decide (numericShortKey w = b1511.1)) = true := by decide +kernel

private theorem baseline1511 : (mixedCheck b1511 || distinguishes numericPairs b1511) = true := by
  rw [show mixedCheck b1511 = true from (numericMixedCheck_eq b1511).symm.trans (by decide +kernel : numericMixedCheck b1511 = true), Bool.true_or]

private theorem pass1511 : (mixedCheck b1511 || distinguishes numericPairs b1511 || distinguishes (singletonReturnKey 10) b1511) = true := by
  rw [baseline1511, Bool.true_or]

def b1512 : Bucket := ([1418, 236, 642], [[9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1512 : b1512.2.all (fun w => decide (numericShortKey w = b1512.1)) = true := by decide +kernel

private theorem baseline1512 : (mixedCheck b1512 || distinguishes numericPairs b1512) = true := by
  rw [show mixedCheck b1512 = true from (numericMixedCheck_eq b1512).symm.trans (by decide +kernel : numericMixedCheck b1512 = true), Bool.true_or]

private theorem pass1512 : (mixedCheck b1512 || distinguishes numericPairs b1512 || distinguishes (singletonReturnKey 10) b1512) = true := by
  rw [baseline1512, Bool.true_or]

def b1513 : Bucket := ([1418, 239, 640], [[11, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1513 : b1513.2.all (fun w => decide (numericShortKey w = b1513.1)) = true := by decide +kernel

private theorem baseline1513 : (mixedCheck b1513 || distinguishes numericPairs b1513) = true := by
  rw [show mixedCheck b1513 = true from (numericMixedCheck_eq b1513).symm.trans (by decide +kernel : numericMixedCheck b1513 = true), Bool.true_or]

private theorem pass1513 : (mixedCheck b1513 || distinguishes numericPairs b1513 || distinguishes (singletonReturnKey 10) b1513) = true := by
  rw [baseline1513, Bool.true_or]

def b1514 : Bucket := ([1419, 231, 595], [[8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1514 : b1514.2.all (fun w => decide (numericShortKey w = b1514.1)) = true := by decide +kernel

private theorem baseline1514 : (mixedCheck b1514 || distinguishes numericPairs b1514) = true := by
  rw [show mixedCheck b1514 = true from (numericMixedCheck_eq b1514).symm.trans (by decide +kernel : numericMixedCheck b1514 = true), Bool.true_or]

private theorem pass1514 : (mixedCheck b1514 || distinguishes numericPairs b1514 || distinguishes (singletonReturnKey 10) b1514) = true := by
  rw [baseline1514, Bool.true_or]

def b1515 : Bucket := ([1419, 239, 641], [[11, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1515 : b1515.2.all (fun w => decide (numericShortKey w = b1515.1)) = true := by decide +kernel

private theorem baseline1515 : (mixedCheck b1515 || distinguishes numericPairs b1515) = true := by
  rw [show mixedCheck b1515 = true from (numericMixedCheck_eq b1515).symm.trans (by decide +kernel : numericMixedCheck b1515 = true), Bool.true_or]

private theorem pass1515 : (mixedCheck b1515 || distinguishes numericPairs b1515 || distinguishes (singletonReturnKey 10) b1515) = true := by
  rw [baseline1515, Bool.true_or]

def b1516 : Bucket := ([1420, 221, 574], [[6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1516 : b1516.2.all (fun w => decide (numericShortKey w = b1516.1)) = true := by decide +kernel

private theorem baseline1516 : (mixedCheck b1516 || distinguishes numericPairs b1516) = true := by
  rw [show mixedCheck b1516 = true from (numericMixedCheck_eq b1516).symm.trans (by decide +kernel : numericMixedCheck b1516 = true), Bool.true_or]

private theorem pass1516 : (mixedCheck b1516 || distinguishes numericPairs b1516 || distinguishes (singletonReturnKey 10) b1516) = true := by
  rw [baseline1516, Bool.true_or]

def b1517 : Bucket := ([1420, 225, 586], [[7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1517 : b1517.2.all (fun w => decide (numericShortKey w = b1517.1)) = true := by decide +kernel

private theorem baseline1517 : (mixedCheck b1517 || distinguishes numericPairs b1517) = true := by
  rw [show mixedCheck b1517 = true from (numericMixedCheck_eq b1517).symm.trans (by decide +kernel : numericMixedCheck b1517 = true), Bool.true_or]

private theorem pass1517 : (mixedCheck b1517 || distinguishes numericPairs b1517 || distinguishes (singletonReturnKey 10) b1517) = true := by
  rw [baseline1517, Bool.true_or]

def b1518 : Bucket := ([1420, 226, 584], [[7, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1518 : b1518.2.all (fun w => decide (numericShortKey w = b1518.1)) = true := by decide +kernel

private theorem baseline1518 : (mixedCheck b1518 || distinguishes numericPairs b1518) = true := by
  rw [show mixedCheck b1518 = true from (numericMixedCheck_eq b1518).symm.trans (by decide +kernel : numericMixedCheck b1518 = true), Bool.true_or]

private theorem pass1518 : (mixedCheck b1518 || distinguishes numericPairs b1518 || distinguishes (singletonReturnKey 10) b1518) = true := by
  rw [baseline1518, Bool.true_or]

def b1519 : Bucket := ([1420, 235, 635], [[9, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1519 : b1519.2.all (fun w => decide (numericShortKey w = b1519.1)) = true := by decide +kernel

private theorem baseline1519 : (mixedCheck b1519 || distinguishes numericPairs b1519) = true := by
  rw [show mixedCheck b1519 = true from (numericMixedCheck_eq b1519).symm.trans (by decide +kernel : numericMixedCheck b1519 = true), Bool.true_or]

private theorem pass1519 : (mixedCheck b1519 || distinguishes numericPairs b1519 || distinguishes (singletonReturnKey 10) b1519) = true := by
  rw [baseline1519, Bool.true_or]

def b1520 : Bucket := ([1422, 209, 517], [[7, 6, 5, 3, 3, 3, 2], [7, 7, 6, 3, 3, 2, 1]])

private theorem hs1520 : b1520.2.all (fun w => decide (numericShortKey w = b1520.1)) = true := by decide +kernel

private theorem baseline1520 : (mixedCheck b1520 || distinguishes numericPairs b1520) = true := by
  rw [show mixedCheck b1520 = true from (numericMixedCheck_eq b1520).symm.trans (by decide +kernel : numericMixedCheck b1520 = true), Bool.true_or]

private theorem pass1520 : (mixedCheck b1520 || distinguishes numericPairs b1520 || distinguishes (singletonReturnKey 10) b1520) = true := by
  rw [baseline1520, Bool.true_or]

def b1521 : Bucket := ([1423, 208, 517], [[7, 6, 4, 4, 3, 3, 2], [7, 7, 6, 4, 2, 2, 1]])

private theorem hs1521 : b1521.2.all (fun w => decide (numericShortKey w = b1521.1)) = true := by decide +kernel

private theorem baseline1521 : (mixedCheck b1521 || distinguishes numericPairs b1521) = true := by
  rw [show mixedCheck b1521 = true from (numericMixedCheck_eq b1521).symm.trans (by decide +kernel : numericMixedCheck b1521 = true), Bool.true_or]

private theorem pass1521 : (mixedCheck b1521 || distinguishes numericPairs b1521 || distinguishes (singletonReturnKey 10) b1521) = true := by
  rw [baseline1521, Bool.true_or]

def b1522 : Bucket := ([1423, 219, 566], [[6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1522 : b1522.2.all (fun w => decide (numericShortKey w = b1522.1)) = true := by decide +kernel

private theorem baseline1522 : (mixedCheck b1522 || distinguishes numericPairs b1522) = true := by
  rw [show mixedCheck b1522 = true from (numericMixedCheck_eq b1522).symm.trans (by decide +kernel : numericMixedCheck b1522 = true), Bool.true_or]

private theorem pass1522 : (mixedCheck b1522 || distinguishes numericPairs b1522 || distinguishes (singletonReturnKey 10) b1522) = true := by
  rw [baseline1522, Bool.true_or]

def b1523 : Bucket := ([1424, 206, 516], [[7, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs1523 : b1523.2.all (fun w => decide (numericShortKey w = b1523.1)) = true := by decide +kernel

private theorem baseline1523 : (mixedCheck b1523 || distinguishes numericPairs b1523) = true := by
  rw [show mixedCheck b1523 = true from (numericMixedCheck_eq b1523).symm.trans (by decide +kernel : numericMixedCheck b1523 = true), Bool.true_or]

private theorem pass1523 : (mixedCheck b1523 || distinguishes numericPairs b1523 || distinguishes (singletonReturnKey 10) b1523) = true := by
  rw [baseline1523, Bool.true_or]

def b1524 : Bucket := ([1424, 230, 584], [[7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1524 : b1524.2.all (fun w => decide (numericShortKey w = b1524.1)) = true := by decide +kernel

private theorem baseline1524 : (mixedCheck b1524 || distinguishes numericPairs b1524) = true := by
  rw [show mixedCheck b1524 = true from (numericMixedCheck_eq b1524).symm.trans (by decide +kernel : numericMixedCheck b1524 = true), Bool.true_or]

private theorem pass1524 : (mixedCheck b1524 || distinguishes numericPairs b1524 || distinguishes (singletonReturnKey 10) b1524) = true := by
  rw [baseline1524, Bool.true_or]

def b1525 : Bucket := ([1425, 213, 534], [[6, 6, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs1525 : b1525.2.all (fun w => decide (numericShortKey w = b1525.1)) = true := by decide +kernel

private theorem baseline1525 : (mixedCheck b1525 || distinguishes numericPairs b1525) = true := by
  rw [show mixedCheck b1525 = true from (numericMixedCheck_eq b1525).symm.trans (by decide +kernel : numericMixedCheck b1525 = true), Bool.true_or]

private theorem pass1525 : (mixedCheck b1525 || distinguishes numericPairs b1525 || distinguishes (singletonReturnKey 10) b1525) = true := by
  rw [baseline1525, Bool.true_or]

def b1526 : Bucket := ([1425, 217, 559], [[8, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs1526 : b1526.2.all (fun w => decide (numericShortKey w = b1526.1)) = true := by decide +kernel

private theorem baseline1526 : (mixedCheck b1526 || distinguishes numericPairs b1526) = true := by
  rw [show mixedCheck b1526 = true from (numericMixedCheck_eq b1526).symm.trans (by decide +kernel : numericMixedCheck b1526 = true), Bool.true_or]

private theorem pass1526 : (mixedCheck b1526 || distinguishes numericPairs b1526 || distinguishes (singletonReturnKey 10) b1526) = true := by
  rw [baseline1526, Bool.true_or]

def b1527 : Bucket := ([1425, 240, 651], [[11, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1527 : b1527.2.all (fun w => decide (numericShortKey w = b1527.1)) = true := by decide +kernel

private theorem baseline1527 : (mixedCheck b1527 || distinguishes numericPairs b1527) = true := by
  rw [show mixedCheck b1527 = true from (numericMixedCheck_eq b1527).symm.trans (by decide +kernel : numericMixedCheck b1527 = true), Bool.true_or]

private theorem pass1527 : (mixedCheck b1527 || distinguishes numericPairs b1527 || distinguishes (singletonReturnKey 10) b1527) = true := by
  rw [baseline1527, Bool.true_or]

def b1528 : Bucket := ([1426, 212, 528], [[7, 7, 4, 4, 3, 2, 2], [7, 7, 5, 4, 2, 2, 2]])

private theorem hs1528 : b1528.2.all (fun w => decide (numericShortKey w = b1528.1)) = true := by decide +kernel

private theorem baseline1528 : (mixedCheck b1528 || distinguishes numericPairs b1528) = true := by
  rw [show mixedCheck b1528 = true from (numericMixedCheck_eq b1528).symm.trans (by decide +kernel : numericMixedCheck b1528 = true), Bool.true_or]

private theorem pass1528 : (mixedCheck b1528 || distinguishes numericPairs b1528 || distinguishes (singletonReturnKey 10) b1528) = true := by
  rw [baseline1528, Bool.true_or]

def b1529 : Bucket := ([1426, 219, 574], [[7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1529 : b1529.2.all (fun w => decide (numericShortKey w = b1529.1)) = true := by decide +kernel

private theorem baseline1529 : (mixedCheck b1529 || distinguishes numericPairs b1529) = true := by
  rw [show mixedCheck b1529 = true from (numericMixedCheck_eq b1529).symm.trans (by decide +kernel : numericMixedCheck b1529 = true), Bool.true_or]

private theorem pass1529 : (mixedCheck b1529 || distinguishes numericPairs b1529 || distinguishes (singletonReturnKey 10) b1529) = true := by
  rw [baseline1529, Bool.true_or]

def b1530 : Bucket := ([1426, 222, 574], [[6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1530 : b1530.2.all (fun w => decide (numericShortKey w = b1530.1)) = true := by decide +kernel

private theorem baseline1530 : (mixedCheck b1530 || distinguishes numericPairs b1530) = true := by
  rw [show mixedCheck b1530 = true from (numericMixedCheck_eq b1530).symm.trans (by decide +kernel : numericMixedCheck b1530 = true), Bool.true_or]

private theorem pass1530 : (mixedCheck b1530 || distinguishes numericPairs b1530 || distinguishes (singletonReturnKey 10) b1530) = true := by
  rw [baseline1530, Bool.true_or]

def b1531 : Bucket := ([1427, 205, 512], [[6, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs1531 : b1531.2.all (fun w => decide (numericShortKey w = b1531.1)) = true := by decide +kernel

private theorem baseline1531 : (mixedCheck b1531 || distinguishes numericPairs b1531) = true := by
  rw [show mixedCheck b1531 = true from (numericMixedCheck_eq b1531).symm.trans (by decide +kernel : numericMixedCheck b1531 = true), Bool.true_or]

private theorem pass1531 : (mixedCheck b1531 || distinguishes numericPairs b1531 || distinguishes (singletonReturnKey 10) b1531) = true := by
  rw [baseline1531, Bool.true_or]

def b1532 : Bucket := ([1427, 207, 515], [[6, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs1532 : b1532.2.all (fun w => decide (numericShortKey w = b1532.1)) = true := by decide +kernel

private theorem baseline1532 : (mixedCheck b1532 || distinguishes numericPairs b1532) = true := by
  rw [show mixedCheck b1532 = true from (numericMixedCheck_eq b1532).symm.trans (by decide +kernel : numericMixedCheck b1532 = true), Bool.true_or]

private theorem pass1532 : (mixedCheck b1532 || distinguishes numericPairs b1532 || distinguishes (singletonReturnKey 10) b1532) = true := by
  rw [baseline1532, Bool.true_or]

def b1533 : Bucket := ([1427, 210, 536], [[6, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1533 : b1533.2.all (fun w => decide (numericShortKey w = b1533.1)) = true := by decide +kernel

private theorem baseline1533 : (mixedCheck b1533 || distinguishes numericPairs b1533) = true := by
  rw [show mixedCheck b1533 = true from (numericMixedCheck_eq b1533).symm.trans (by decide +kernel : numericMixedCheck b1533 = true), Bool.true_or]

private theorem pass1533 : (mixedCheck b1533 || distinguishes numericPairs b1533 || distinguishes (singletonReturnKey 10) b1533) = true := by
  rw [baseline1533, Bool.true_or]

def b1534 : Bucket := ([1427, 223, 574], [[6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1534 : b1534.2.all (fun w => decide (numericShortKey w = b1534.1)) = true := by decide +kernel

private theorem baseline1534 : (mixedCheck b1534 || distinguishes numericPairs b1534) = true := by
  rw [show mixedCheck b1534 = true from (numericMixedCheck_eq b1534).symm.trans (by decide +kernel : numericMixedCheck b1534 = true), Bool.true_or]

private theorem pass1534 : (mixedCheck b1534 || distinguishes numericPairs b1534 || distinguishes (singletonReturnKey 10) b1534) = true := by
  rw [baseline1534, Bool.true_or]

def b1535 : Bucket := ([1427, 232, 593], [[8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1535 : b1535.2.all (fun w => decide (numericShortKey w = b1535.1)) = true := by decide +kernel

private theorem baseline1535 : (mixedCheck b1535 || distinguishes numericPairs b1535) = true := by
  rw [show mixedCheck b1535 = true from (numericMixedCheck_eq b1535).symm.trans (by decide +kernel : numericMixedCheck b1535 = true), Bool.true_or]

private theorem pass1535 : (mixedCheck b1535 || distinguishes numericPairs b1535 || distinguishes (singletonReturnKey 10) b1535) = true := by
  rw [baseline1535, Bool.true_or]

def chunk23 : List Bucket := [b1472, b1473, b1474, b1475, b1476, b1477, b1478, b1479, b1480, b1481, b1482, b1483, b1484, b1485, b1486, b1487, b1488, b1489, b1490, b1491, b1492, b1493, b1494, b1495, b1496, b1497, b1498, b1499, b1500, b1501, b1502, b1503, b1504, b1505, b1506, b1507, b1508, b1509, b1510, b1511, b1512, b1513, b1514, b1515, b1516, b1517, b1518, b1519, b1520, b1521, b1522, b1523, b1524, b1525, b1526, b1527, b1528, b1529, b1530, b1531, b1532, b1533, b1534, b1535]

theorem chunk23_checks : chunk23.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, pass1472, pass1473, pass1474, pass1475, pass1476, pass1477, pass1478, pass1479, pass1480, pass1481, pass1482, pass1483, pass1484, pass1485, pass1486, pass1487, pass1488, pass1489, pass1490, pass1491, pass1492, pass1493, pass1494, pass1495, pass1496, pass1497, pass1498, pass1499, pass1500, pass1501, pass1502, pass1503, pass1504, pass1505, pass1506, pass1507, pass1508, pass1509, pass1510, pass1511, pass1512, pass1513, pass1514, pass1515, pass1516, pass1517, pass1518, pass1519, pass1520, pass1521, pass1522, pass1523, pass1524, pass1525, pass1526, pass1527, pass1528, pass1529, pass1530, pass1531, pass1532, pass1533, pass1534, pass1535]

theorem chunk23_keys : chunk23.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, hs1472, hs1473, hs1474, hs1475, hs1476, hs1477, hs1478, hs1479, hs1480, hs1481, hs1482, hs1483, hs1484, hs1485, hs1486, hs1487, hs1488, hs1489, hs1490, hs1491, hs1492, hs1493, hs1494, hs1495, hs1496, hs1497, hs1498, hs1499, hs1500, hs1501, hs1502, hs1503, hs1504, hs1505, hs1506, hs1507, hs1508, hs1509, hs1510, hs1511, hs1512, hs1513, hs1514, hs1515, hs1516, hs1517, hs1518, hs1519, hs1520, hs1521, hs1522, hs1523, hs1524, hs1525, hs1526, hs1527, hs1528, hs1529, hs1530, hs1531, hs1532, hs1533, hs1534, hs1535]

end AllDiagrams.NumericCompact29
