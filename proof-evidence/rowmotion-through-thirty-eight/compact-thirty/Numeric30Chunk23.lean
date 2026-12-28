import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1472 : Bucket := ([1445, 232, 592], [[6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1472 : b1472.2.all (fun w => decide (numericShortKey w = b1472.1)) = true := by decide +kernel

private theorem pass1472 : (mixedCheck b1472 || distinguishes numericPairs b1472) = true := by
  rw [show mixedCheck b1472 = true from (numericMixedCheck_eq b1472).symm.trans (by decide +kernel : numericMixedCheck b1472 = true), Bool.true_or]

def b1473 : Bucket := ([1445, 250, 669], [[11, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], [11, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1473 : b1473.2.all (fun w => decide (numericShortKey w = b1473.1)) = true := by decide +kernel

private theorem pass1473 : (mixedCheck b1473 || distinguishes numericPairs b1473) = true := by
  rw [show mixedCheck b1473 = true from (numericMixedCheck_eq b1473).symm.trans (by decide +kernel : numericMixedCheck b1473 = true), Bool.true_or]

def b1474 : Bucket := ([1446, 225, 575], [[6, 6, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1474 : b1474.2.all (fun w => decide (numericShortKey w = b1474.1)) = true := by decide +kernel

private theorem pass1474 : (mixedCheck b1474 || distinguishes numericPairs b1474) = true := by
  rw [show mixedCheck b1474 = true from (numericMixedCheck_eq b1474).symm.trans (by decide +kernel : numericMixedCheck b1474 = true), Bool.true_or]

def b1475 : Bucket := ([1446, 230, 588], [[5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1475 : b1475.2.all (fun w => decide (numericShortKey w = b1475.1)) = true := by decide +kernel

private theorem pass1475 : (mixedCheck b1475 || distinguishes numericPairs b1475) = true := by
  rw [show mixedCheck b1475 = true from (numericMixedCheck_eq b1475).symm.trans (by decide +kernel : numericMixedCheck b1475 = true), Bool.true_or]

def b1476 : Bucket := ([1447, 214, 521], [[6, 5, 5, 5, 3, 3, 2, 1]])

private theorem hs1476 : b1476.2.all (fun w => decide (numericShortKey w = b1476.1)) = true := by decide +kernel

private theorem pass1476 : (mixedCheck b1476 || distinguishes numericPairs b1476) = true := by
  rw [show mixedCheck b1476 = true from (numericMixedCheck_eq b1476).symm.trans (by decide +kernel : numericMixedCheck b1476 = true), Bool.true_or]

def b1477 : Bucket := ([1448, 216, 534], [[6, 6, 5, 5, 3, 3, 1, 1]])

private theorem hs1477 : b1477.2.all (fun w => decide (numericShortKey w = b1477.1)) = true := by decide +kernel

private theorem pass1477 : (mixedCheck b1477 || distinguishes numericPairs b1477) = true := by
  rw [show mixedCheck b1477 = true from (numericMixedCheck_eq b1477).symm.trans (by decide +kernel : numericMixedCheck b1477 = true), Bool.true_or]

def b1478 : Bucket := ([1449, 223, 570], [[8, 4, 4, 3, 3, 3, 3, 2], [8, 8, 7, 3, 1, 1, 1, 1]])

private theorem hs1478 : b1478.2.all (fun w => decide (numericShortKey w = b1478.1)) = true := by decide +kernel

private theorem pass1478 : (mixedCheck b1478 || distinguishes numericPairs b1478) = true := by
  rw [show mixedCheck b1478 = true from (numericMixedCheck_eq b1478).symm.trans (by decide +kernel : numericMixedCheck b1478 = true), Bool.true_or]

def b1479 : Bucket := ([1449, 233, 595], [[5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1479 : b1479.2.all (fun w => decide (numericShortKey w = b1479.1)) = true := by decide +kernel

private theorem pass1479 : (mixedCheck b1479 || distinguishes numericPairs b1479) = true := by
  rw [show mixedCheck b1479 = true from (numericMixedCheck_eq b1479).symm.trans (by decide +kernel : numericMixedCheck b1479 = true), Bool.true_or]

def b1480 : Bucket := ([1450, 218, 531], [[7, 6, 5, 3, 3, 3, 3], [7, 7, 7, 3, 3, 2, 1]])

private theorem hs1480 : b1480.2.all (fun w => decide (numericShortKey w = b1480.1)) = true := by decide +kernel

private theorem pass1480 : (mixedCheck b1480 || distinguishes numericPairs b1480) = true := by
  rw [show mixedCheck b1480 = true from (numericMixedCheck_eq b1480).symm.trans (by decide +kernel : numericMixedCheck b1480 = true), Bool.true_or]

def b1481 : Bucket := ([1450, 218, 536], [[7, 6, 6, 5, 2, 2, 2], [7, 7, 4, 4, 4, 3, 1]])

private theorem hs1481 : b1481.2.all (fun w => decide (numericShortKey w = b1481.1)) = true := by decide +kernel

private theorem pass1481 : (mixedCheck b1481 || distinguishes numericPairs b1481) = true := by
  rw [show mixedCheck b1481 = true from (numericMixedCheck_eq b1481).symm.trans (by decide +kernel : numericMixedCheck b1481 = true), Bool.true_or]

def b1482 : Bucket := ([1450, 248, 676], [[9, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1482 : b1482.2.all (fun w => decide (numericShortKey w = b1482.1)) = true := by decide +kernel

private theorem pass1482 : (mixedCheck b1482 || distinguishes numericPairs b1482) = true := by
  rw [show mixedCheck b1482 = true from (numericMixedCheck_eq b1482).symm.trans (by decide +kernel : numericMixedCheck b1482 = true), Bool.true_or]

def b1483 : Bucket := ([1451, 220, 551], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1483 : b1483.2.all (fun w => decide (numericShortKey w = b1483.1)) = true := by decide +kernel

private theorem pass1483 : (mixedCheck b1483 || distinguishes numericPairs b1483) = true := by
  rw [show mixedCheck b1483 = true from (numericMixedCheck_eq b1483).symm.trans (by decide +kernel : numericMixedCheck b1483 = true), Bool.true_or]

def b1484 : Bucket := ([1451, 240, 613], [[6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1484 : b1484.2.all (fun w => decide (numericShortKey w = b1484.1)) = true := by decide +kernel

private theorem pass1484 : (mixedCheck b1484 || distinguishes numericPairs b1484) = true := by
  rw [show mixedCheck b1484 = true from (numericMixedCheck_eq b1484).symm.trans (by decide +kernel : numericMixedCheck b1484 = true), Bool.true_or]

def b1485 : Bucket := ([1452, 243, 653], [[9, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1485 : b1485.2.all (fun w => decide (numericShortKey w = b1485.1)) = true := by decide +kernel

private theorem pass1485 : (mixedCheck b1485 || distinguishes numericPairs b1485) = true := by
  rw [show mixedCheck b1485 = true from (numericMixedCheck_eq b1485).symm.trans (by decide +kernel : numericMixedCheck b1485 = true), Bool.true_or]

def b1486 : Bucket := ([1453, 228, 583], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1486 : b1486.2.all (fun w => decide (numericShortKey w = b1486.1)) = true := by decide +kernel

private theorem pass1486 : (mixedCheck b1486 || distinguishes numericPairs b1486) = true := by
  rw [show mixedCheck b1486 = true from (numericMixedCheck_eq b1486).symm.trans (by decide +kernel : numericMixedCheck b1486 = true), Bool.true_or]

def b1487 : Bucket := ([1455, 217, 533], [[7, 6, 4, 4, 3, 3, 3], [7, 7, 7, 4, 2, 2, 1]])

private theorem hs1487 : b1487.2.all (fun w => decide (numericShortKey w = b1487.1)) = true := by decide +kernel

private theorem pass1487 : (mixedCheck b1487 || distinguishes numericPairs b1487) = true := by
  rw [show mixedCheck b1487 = true from (numericMixedCheck_eq b1487).symm.trans (by decide +kernel : numericMixedCheck b1487 = true), Bool.true_or]

def b1488 : Bucket := ([1455, 222, 557], [[6, 6, 6, 5, 2, 2, 1, 1, 1]])

private theorem hs1488 : b1488.2.all (fun w => decide (numericShortKey w = b1488.1)) = true := by decide +kernel

private theorem pass1488 : (mixedCheck b1488 || distinguishes numericPairs b1488) = true := by
  rw [show mixedCheck b1488 = true from (numericMixedCheck_eq b1488).symm.trans (by decide +kernel : numericMixedCheck b1488 = true), Bool.true_or]

def b1489 : Bucket := ([1455, 224, 575], [[6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1489 : b1489.2.all (fun w => decide (numericShortKey w = b1489.1)) = true := by decide +kernel

private theorem pass1489 : (mixedCheck b1489 || distinguishes numericPairs b1489) = true := by
  rw [show mixedCheck b1489 = true from (numericMixedCheck_eq b1489).symm.trans (by decide +kernel : numericMixedCheck b1489 = true), Bool.true_or]

def b1490 : Bucket := ([1455, 231, 604], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1490 : b1490.2.all (fun w => decide (numericShortKey w = b1490.1)) = true := by decide +kernel

private theorem pass1490 : (mixedCheck b1490 || distinguishes numericPairs b1490) = true := by
  rw [show mixedCheck b1490 = true from (numericMixedCheck_eq b1490).symm.trans (by decide +kernel : numericMixedCheck b1490 = true), Bool.true_or]

def b1491 : Bucket := ([1455, 249, 665], [[8, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1491 : b1491.2.all (fun w => decide (numericShortKey w = b1491.1)) = true := by decide +kernel

private theorem pass1491 : (mixedCheck b1491 || distinguishes numericPairs b1491) = true := by
  rw [show mixedCheck b1491 = true from (numericMixedCheck_eq b1491).symm.trans (by decide +kernel : numericMixedCheck b1491 = true), Bool.true_or]

def b1492 : Bucket := ([1455, 249, 679], [[10, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1492 : b1492.2.all (fun w => decide (numericShortKey w = b1492.1)) = true := by decide +kernel

private theorem pass1492 : (mixedCheck b1492 || distinguishes numericPairs b1492) = true := by
  rw [show mixedCheck b1492 = true from (numericMixedCheck_eq b1492).symm.trans (by decide +kernel : numericMixedCheck b1492 = true), Bool.true_or]

def b1493 : Bucket := ([1456, 215, 534], [[7, 5, 5, 4, 4, 3, 2], [7, 7, 6, 5, 3, 1, 1]])

private theorem hs1493 : b1493.2.all (fun w => decide (numericShortKey w = b1493.1)) = true := by decide +kernel

private theorem pass1493 : (mixedCheck b1493 || distinguishes numericPairs b1493) = true := by
  rw [show mixedCheck b1493 = true from (numericMixedCheck_eq b1493).symm.trans (by decide +kernel : numericMixedCheck b1493 = true), Bool.true_or]

def b1494 : Bucket := ([1456, 222, 559], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1494 : b1494.2.all (fun w => decide (numericShortKey w = b1494.1)) = true := by decide +kernel

private theorem pass1494 : (mixedCheck b1494 || distinguishes numericPairs b1494) = true := by
  rw [show mixedCheck b1494 = true from (numericMixedCheck_eq b1494).symm.trans (by decide +kernel : numericMixedCheck b1494 = true), Bool.true_or]

def b1495 : Bucket := ([1456, 228, 580], [[5, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1495 : b1495.2.all (fun w => decide (numericShortKey w = b1495.1)) = true := by decide +kernel

private theorem pass1495 : (mixedCheck b1495 || distinguishes numericPairs b1495) = true := by
  rw [show mixedCheck b1495 = true from (numericMixedCheck_eq b1495).symm.trans (by decide +kernel : numericMixedCheck b1495 = true), Bool.true_or]

def b1496 : Bucket := ([1456, 232, 604], [[6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1496 : b1496.2.all (fun w => decide (numericShortKey w = b1496.1)) = true := by decide +kernel

private theorem pass1496 : (mixedCheck b1496 || distinguishes numericPairs b1496) = true := by
  rw [show mixedCheck b1496 = true from (numericMixedCheck_eq b1496).symm.trans (by decide +kernel : numericMixedCheck b1496 = true), Bool.true_or]

def b1497 : Bucket := ([1456, 233, 605], [[7, 7, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1497 : b1497.2.all (fun w => decide (numericShortKey w = b1497.1)) = true := by decide +kernel

private theorem pass1497 : (mixedCheck b1497 || distinguishes numericPairs b1497) = true := by
  rw [show mixedCheck b1497 = true from (numericMixedCheck_eq b1497).symm.trans (by decide +kernel : numericMixedCheck b1497 = true), Bool.true_or]

def b1498 : Bucket := ([1456, 246, 654], [[9, 8, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1498 : b1498.2.all (fun w => decide (numericShortKey w = b1498.1)) = true := by decide +kernel

private theorem pass1498 : (mixedCheck b1498 || distinguishes numericPairs b1498) = true := by
  rw [show mixedCheck b1498 = true from (numericMixedCheck_eq b1498).symm.trans (by decide +kernel : numericMixedCheck b1498 = true), Bool.true_or]

def b1499 : Bucket := ([1456, 249, 684], [[9, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1499 : b1499.2.all (fun w => decide (numericShortKey w = b1499.1)) = true := by decide +kernel

private theorem pass1499 : (mixedCheck b1499 || distinguishes numericPairs b1499) = true := by
  rw [show mixedCheck b1499 = true from (numericMixedCheck_eq b1499).symm.trans (by decide +kernel : numericMixedCheck b1499 = true), Bool.true_or]

def b1500 : Bucket := ([1457, 221, 563], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1500 : b1500.2.all (fun w => decide (numericShortKey w = b1500.1)) = true := by decide +kernel

private theorem pass1500 : (mixedCheck b1500 || distinguishes numericPairs b1500) = true := by
  rw [show mixedCheck b1500 = true from (numericMixedCheck_eq b1500).symm.trans (by decide +kernel : numericMixedCheck b1500 = true), Bool.true_or]

def b1501 : Bucket := ([1457, 222, 551], [[6, 6, 5, 3, 3, 3, 2, 2]])

private theorem hs1501 : b1501.2.all (fun w => decide (numericShortKey w = b1501.1)) = true := by decide +kernel

private theorem pass1501 : (mixedCheck b1501 || distinguishes numericPairs b1501) = true := by
  rw [show mixedCheck b1501 = true from (numericMixedCheck_eq b1501).symm.trans (by decide +kernel : numericMixedCheck b1501 = true), Bool.true_or]

def b1502 : Bucket := ([1457, 236, 602], [[6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1502 : b1502.2.all (fun w => decide (numericShortKey w = b1502.1)) = true := by decide +kernel

private theorem pass1502 : (mixedCheck b1502 || distinguishes numericPairs b1502) = true := by
  rw [show mixedCheck b1502 = true from (numericMixedCheck_eq b1502).symm.trans (by decide +kernel : numericMixedCheck b1502 = true), Bool.true_or]

def b1503 : Bucket := ([1458, 243, 618], [[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1503 : b1503.2.all (fun w => decide (numericShortKey w = b1503.1)) = true := by decide +kernel

private theorem pass1503 : (mixedCheck b1503 || distinguishes numericPairs b1503) = true := by
  rw [show mixedCheck b1503 = true from (numericMixedCheck_eq b1503).symm.trans (by decide +kernel : numericMixedCheck b1503 = true), Bool.true_or]

def b1504 : Bucket := ([1458, 252, 695], [[11, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], [11, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1504 : b1504.2.all (fun w => decide (numericShortKey w = b1504.1)) = true := by decide +kernel

private theorem pass1504 : (mixedCheck b1504 || distinguishes numericPairs b1504) = true := by
  rw [show mixedCheck b1504 = true from (numericMixedCheck_eq b1504).symm.trans (by decide +kernel : numericMixedCheck b1504 = true), Bool.true_or]

def b1505 : Bucket := ([1460, 220, 564], [[6, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1505 : b1505.2.all (fun w => decide (numericShortKey w = b1505.1)) = true := by decide +kernel

private theorem pass1505 : (mixedCheck b1505 || distinguishes numericPairs b1505) = true := by
  rw [show mixedCheck b1505 = true from (numericMixedCheck_eq b1505).symm.trans (by decide +kernel : numericMixedCheck b1505 = true), Bool.true_or]

def b1506 : Bucket := ([1460, 229, 595], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1506 : b1506.2.all (fun w => decide (numericShortKey w = b1506.1)) = true := by decide +kernel

private theorem pass1506 : (mixedCheck b1506 || distinguishes numericPairs b1506) = true := by
  rw [show mixedCheck b1506 = true from (numericMixedCheck_eq b1506).symm.trans (by decide +kernel : numericMixedCheck b1506 = true), Bool.true_or]

def b1507 : Bucket := ([1460, 244, 670], [[8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1507 : b1507.2.all (fun w => decide (numericShortKey w = b1507.1)) = true := by decide +kernel

private theorem pass1507 : (mixedCheck b1507 || distinguishes numericPairs b1507) = true := by
  rw [show mixedCheck b1507 = true from (numericMixedCheck_eq b1507).symm.trans (by decide +kernel : numericMixedCheck b1507 = true), Bool.true_or]

def b1508 : Bucket := ([1460, 249, 673], [[9, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1508 : b1508.2.all (fun w => decide (numericShortKey w = b1508.1)) = true := by decide +kernel

private theorem pass1508 : (mixedCheck b1508 || distinguishes numericPairs b1508) = true := by
  rw [show mixedCheck b1508 = true from (numericMixedCheck_eq b1508).symm.trans (by decide +kernel : numericMixedCheck b1508 = true), Bool.true_or]

def b1509 : Bucket := ([1460, 251, 688], [[10, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1509 : b1509.2.all (fun w => decide (numericShortKey w = b1509.1)) = true := by decide +kernel

private theorem pass1509 : (mixedCheck b1509 || distinguishes numericPairs b1509) = true := by
  rw [show mixedCheck b1509 = true from (numericMixedCheck_eq b1509).symm.trans (by decide +kernel : numericMixedCheck b1509 = true), Bool.true_or]

def b1510 : Bucket := ([1460, 252, 682], [[10, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1510 : b1510.2.all (fun w => decide (numericShortKey w = b1510.1)) = true := by decide +kernel

private theorem pass1510 : (mixedCheck b1510 || distinguishes numericPairs b1510) = true := by
  rw [show mixedCheck b1510 = true from (numericMixedCheck_eq b1510).symm.trans (by decide +kernel : numericMixedCheck b1510 = true), Bool.true_or]

def b1511 : Bucket := ([1461, 240, 660], [[8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1511 : b1511.2.all (fun w => decide (numericShortKey w = b1511.1)) = true := by decide +kernel

private theorem pass1511 : (mixedCheck b1511 || distinguishes numericPairs b1511) = true := by
  rw [show mixedCheck b1511 = true from (numericMixedCheck_eq b1511).symm.trans (by decide +kernel : numericMixedCheck b1511 = true), Bool.true_or]

def b1512 : Bucket := ([1461, 243, 609], [[7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1512 : b1512.2.all (fun w => decide (numericShortKey w = b1512.1)) = true := by decide +kernel

private theorem pass1512 : (mixedCheck b1512 || distinguishes numericPairs b1512) = true := by
  rw [show mixedCheck b1512 = true from (numericMixedCheck_eq b1512).symm.trans (by decide +kernel : numericMixedCheck b1512 = true), Bool.true_or]

def b1513 : Bucket := ([1461, 252, 684], [[10, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1513 : b1513.2.all (fun w => decide (numericShortKey w = b1513.1)) = true := by decide +kernel

private theorem pass1513 : (mixedCheck b1513 || distinguishes numericPairs b1513) = true := by
  rw [show mixedCheck b1513 = true from (numericMixedCheck_eq b1513).symm.trans (by decide +kernel : numericMixedCheck b1513 = true), Bool.true_or]

def b1514 : Bucket := ([1462, 231, 572], [[6, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1514 : b1514.2.all (fun w => decide (numericShortKey w = b1514.1)) = true := by decide +kernel

private theorem pass1514 : (mixedCheck b1514 || distinguishes numericPairs b1514) = true := by
  rw [show mixedCheck b1514 = true from (numericMixedCheck_eq b1514).symm.trans (by decide +kernel : numericMixedCheck b1514 = true), Bool.true_or]

def b1515 : Bucket := ([1462, 250, 650], [[10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1515 : b1515.2.all (fun w => decide (numericShortKey w = b1515.1)) = true := by decide +kernel

private theorem pass1515 : (mixedCheck b1515 || distinguishes numericPairs b1515) = true := by
  rw [show mixedCheck b1515 = true from (numericMixedCheck_eq b1515).symm.trans (by decide +kernel : numericMixedCheck b1515 = true), Bool.true_or]

def b1516 : Bucket := ([1462, 253, 690], [[11, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1516 : b1516.2.all (fun w => decide (numericShortKey w = b1516.1)) = true := by decide +kernel

private theorem pass1516 : (mixedCheck b1516 || distinguishes numericPairs b1516) = true := by
  rw [show mixedCheck b1516 = true from (numericMixedCheck_eq b1516).symm.trans (by decide +kernel : numericMixedCheck b1516 = true), Bool.true_or]

def b1517 : Bucket := ([1463, 234, 604], [[6, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1517 : b1517.2.all (fun w => decide (numericShortKey w = b1517.1)) = true := by decide +kernel

private theorem pass1517 : (mixedCheck b1517 || distinguishes numericPairs b1517) = true := by
  rw [show mixedCheck b1517 = true from (numericMixedCheck_eq b1517).symm.trans (by decide +kernel : numericMixedCheck b1517 = true), Bool.true_or]

def b1518 : Bucket := ([1463, 234, 610], [[7, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1518 : b1518.2.all (fun w => decide (numericShortKey w = b1518.1)) = true := by decide +kernel

private theorem pass1518 : (mixedCheck b1518 || distinguishes numericPairs b1518) = true := by
  rw [show mixedCheck b1518 = true from (numericMixedCheck_eq b1518).symm.trans (by decide +kernel : numericMixedCheck b1518 = true), Bool.true_or]

def b1519 : Bucket := ([1463, 243, 609], [[7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1519 : b1519.2.all (fun w => decide (numericShortKey w = b1519.1)) = true := by decide +kernel

private theorem pass1519 : (mixedCheck b1519 || distinguishes numericPairs b1519) = true := by
  rw [show mixedCheck b1519 = true from (numericMixedCheck_eq b1519).symm.trans (by decide +kernel : numericMixedCheck b1519 = true), Bool.true_or]

def b1520 : Bucket := ([1464, 228, 575], [[7, 7, 7, 2, 2, 2, 1, 1, 1]])

private theorem hs1520 : b1520.2.all (fun w => decide (numericShortKey w = b1520.1)) = true := by decide +kernel

private theorem pass1520 : (mixedCheck b1520 || distinguishes numericPairs b1520) = true := by
  rw [show mixedCheck b1520 = true from (numericMixedCheck_eq b1520).symm.trans (by decide +kernel : numericMixedCheck b1520 = true), Bool.true_or]

def b1521 : Bucket := ([1464, 243, 670], [[8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1521 : b1521.2.all (fun w => decide (numericShortKey w = b1521.1)) = true := by decide +kernel

private theorem pass1521 : (mixedCheck b1521 || distinguishes numericPairs b1521) = true := by
  rw [show mixedCheck b1521 = true from (numericMixedCheck_eq b1521).symm.trans (by decide +kernel : numericMixedCheck b1521 = true), Bool.true_or]

def b1522 : Bucket := ([1464, 255, 684], [[11, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1522 : b1522.2.all (fun w => decide (numericShortKey w = b1522.1)) = true := by decide +kernel

private theorem pass1522 : (mixedCheck b1522 || distinguishes numericPairs b1522) = true := by
  rw [show mixedCheck b1522 = true from (numericMixedCheck_eq b1522).symm.trans (by decide +kernel : numericMixedCheck b1522 = true), Bool.true_or]

def b1523 : Bucket := ([1465, 249, 678], [[10, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1523 : b1523.2.all (fun w => decide (numericShortKey w = b1523.1)) = true := by decide +kernel

private theorem pass1523 : (mixedCheck b1523 || distinguishes numericPairs b1523) = true := by
  rw [show mixedCheck b1523 = true from (numericMixedCheck_eq b1523).symm.trans (by decide +kernel : numericMixedCheck b1523 = true), Bool.true_or]

def b1524 : Bucket := ([1467, 231, 588], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1524 : b1524.2.all (fun w => decide (numericShortKey w = b1524.1)) = true := by decide +kernel

private theorem pass1524 : (mixedCheck b1524 || distinguishes numericPairs b1524) = true := by
  rw [show mixedCheck b1524 = true from (numericMixedCheck_eq b1524).symm.trans (by decide +kernel : numericMixedCheck b1524 = true), Bool.true_or]

def b1525 : Bucket := ([1467, 232, 602], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1525 : b1525.2.all (fun w => decide (numericShortKey w = b1525.1)) = true := by decide +kernel

private theorem pass1525 : (mixedCheck b1525 || distinguishes numericPairs b1525) = true := by
  rw [show mixedCheck b1525 = true from (numericMixedCheck_eq b1525).symm.trans (by decide +kernel : numericMixedCheck b1525 = true), Bool.true_or]

def b1526 : Bucket := ([1468, 241, 622], [[7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1526 : b1526.2.all (fun w => decide (numericShortKey w = b1526.1)) = true := by decide +kernel

private theorem pass1526 : (mixedCheck b1526 || distinguishes numericPairs b1526) = true := by
  rw [show mixedCheck b1526 = true from (numericMixedCheck_eq b1526).symm.trans (by decide +kernel : numericMixedCheck b1526 = true), Bool.true_or]

def b1527 : Bucket := ([1469, 236, 616], [[6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1527 : b1527.2.all (fun w => decide (numericShortKey w = b1527.1)) = true := by decide +kernel

private theorem pass1527 : (mixedCheck b1527 || distinguishes numericPairs b1527) = true := by
  rw [show mixedCheck b1527 = true from (numericMixedCheck_eq b1527).symm.trans (by decide +kernel : numericMixedCheck b1527 = true), Bool.true_or]

def b1528 : Bucket := ([1470, 234, 603], [[7, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1528 : b1528.2.all (fun w => decide (numericShortKey w = b1528.1)) = true := by decide +kernel

private theorem pass1528 : (mixedCheck b1528 || distinguishes numericPairs b1528) = true := by
  rw [show mixedCheck b1528 = true from (numericMixedCheck_eq b1528).symm.trans (by decide +kernel : numericMixedCheck b1528 = true), Bool.true_or]

def b1529 : Bucket := ([1470, 242, 622], [[7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1529 : b1529.2.all (fun w => decide (numericShortKey w = b1529.1)) = true := by decide +kernel

private theorem pass1529 : (mixedCheck b1529 || distinguishes numericPairs b1529) = true := by
  rw [show mixedCheck b1529 = true from (numericMixedCheck_eq b1529).symm.trans (by decide +kernel : numericMixedCheck b1529 = true), Bool.true_or]

def b1530 : Bucket := ([1470, 242, 667], [[8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1530 : b1530.2.all (fun w => decide (numericShortKey w = b1530.1)) = true := by decide +kernel

private theorem pass1530 : (mixedCheck b1530 || distinguishes numericPairs b1530) = true := by
  rw [show mixedCheck b1530 = true from (numericMixedCheck_eq b1530).symm.trans (by decide +kernel : numericMixedCheck b1530 = true), Bool.true_or]

def b1531 : Bucket := ([1470, 246, 618], [[8, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1531 : b1531.2.all (fun w => decide (numericShortKey w = b1531.1)) = true := by decide +kernel

private theorem pass1531 : (mixedCheck b1531 || distinguishes numericPairs b1531) = true := by
  rw [show mixedCheck b1531 = true from (numericMixedCheck_eq b1531).symm.trans (by decide +kernel : numericMixedCheck b1531 = true), Bool.true_or]

def b1532 : Bucket := ([1470, 251, 698], [[10, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1532 : b1532.2.all (fun w => decide (numericShortKey w = b1532.1)) = true := by decide +kernel

private theorem pass1532 : (mixedCheck b1532 || distinguishes numericPairs b1532) = true := by
  rw [show mixedCheck b1532 = true from (numericMixedCheck_eq b1532).symm.trans (by decide +kernel : numericMixedCheck b1532 = true), Bool.true_or]

def b1533 : Bucket := ([1472, 216, 539], [[6, 6, 5, 4, 4, 3, 1, 1]])

private theorem hs1533 : b1533.2.all (fun w => decide (numericShortKey w = b1533.1)) = true := by decide +kernel

private theorem pass1533 : (mixedCheck b1533 || distinguishes numericPairs b1533) = true := by
  rw [show mixedCheck b1533 = true from (numericMixedCheck_eq b1533).symm.trans (by decide +kernel : numericMixedCheck b1533 = true), Bool.true_or]

def b1534 : Bucket := ([1472, 228, 582], [[5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1534 : b1534.2.all (fun w => decide (numericShortKey w = b1534.1)) = true := by decide +kernel

private theorem pass1534 : (mixedCheck b1534 || distinguishes numericPairs b1534) = true := by
  rw [show mixedCheck b1534 = true from (numericMixedCheck_eq b1534).symm.trans (by decide +kernel : numericMixedCheck b1534 = true), Bool.true_or]

def b1535 : Bucket := ([1472, 243, 670], [[9, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1535 : b1535.2.all (fun w => decide (numericShortKey w = b1535.1)) = true := by decide +kernel

private theorem pass1535 : (mixedCheck b1535 || distinguishes numericPairs b1535) = true := by
  rw [show mixedCheck b1535 = true from (numericMixedCheck_eq b1535).symm.trans (by decide +kernel : numericMixedCheck b1535 = true), Bool.true_or]

def chunk23 : List Bucket := [b1472, b1473, b1474, b1475, b1476, b1477, b1478, b1479, b1480, b1481, b1482, b1483, b1484, b1485, b1486, b1487, b1488, b1489, b1490, b1491, b1492, b1493, b1494, b1495, b1496, b1497, b1498, b1499, b1500, b1501, b1502, b1503, b1504, b1505, b1506, b1507, b1508, b1509, b1510, b1511, b1512, b1513, b1514, b1515, b1516, b1517, b1518, b1519, b1520, b1521, b1522, b1523, b1524, b1525, b1526, b1527, b1528, b1529, b1530, b1531, b1532, b1533, b1534, b1535]

theorem chunk23_checks : chunk23.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, pass1472, pass1473, pass1474, pass1475, pass1476, pass1477, pass1478, pass1479, pass1480, pass1481, pass1482, pass1483, pass1484, pass1485, pass1486, pass1487, pass1488, pass1489, pass1490, pass1491, pass1492, pass1493, pass1494, pass1495, pass1496, pass1497, pass1498, pass1499, pass1500, pass1501, pass1502, pass1503, pass1504, pass1505, pass1506, pass1507, pass1508, pass1509, pass1510, pass1511, pass1512, pass1513, pass1514, pass1515, pass1516, pass1517, pass1518, pass1519, pass1520, pass1521, pass1522, pass1523, pass1524, pass1525, pass1526, pass1527, pass1528, pass1529, pass1530, pass1531, pass1532, pass1533, pass1534, pass1535]

theorem chunk23_keys : chunk23.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, hs1472, hs1473, hs1474, hs1475, hs1476, hs1477, hs1478, hs1479, hs1480, hs1481, hs1482, hs1483, hs1484, hs1485, hs1486, hs1487, hs1488, hs1489, hs1490, hs1491, hs1492, hs1493, hs1494, hs1495, hs1496, hs1497, hs1498, hs1499, hs1500, hs1501, hs1502, hs1503, hs1504, hs1505, hs1506, hs1507, hs1508, hs1509, hs1510, hs1511, hs1512, hs1513, hs1514, hs1515, hs1516, hs1517, hs1518, hs1519, hs1520, hs1521, hs1522, hs1523, hs1524, hs1525, hs1526, hs1527, hs1528, hs1529, hs1530, hs1531, hs1532, hs1533, hs1534, hs1535]

end AllDiagrams.NumericCompact30
