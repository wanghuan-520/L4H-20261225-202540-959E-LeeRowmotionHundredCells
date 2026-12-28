import NumericEmptyPairs

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1472 : Bucket := ([1440, 197, 522], [[8, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1472 : b1472.2.all (fun w => decide (numericShortKey w = b1472.1)) = true := by decide +kernel

private theorem pass1472 : (mixedCheck b1472 || distinguishes numericPairs b1472) = true :=
  by rw [show mixedCheck b1472 = true from (numericMixedCheck_eq b1472).symm.trans (by decide +kernel : numericMixedCheck b1472 = true), Bool.true_or]

def b1473 : Bucket := ([1442, 208, 563], [[10, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1473 : b1473.2.all (fun w => decide (numericShortKey w = b1473.1)) = true := by decide +kernel

private theorem pass1473 : (mixedCheck b1473 || distinguishes numericPairs b1473) = true :=
  by rw [show mixedCheck b1473 = true from (numericMixedCheck_eq b1473).symm.trans (by decide +kernel : numericMixedCheck b1473 = true), Bool.true_or]

def b1474 : Bucket := ([1443, 194, 509], [[8, 5, 4, 4, 2, 2, 1, 1], [8, 6, 4, 4, 2, 1, 1, 1]])

private theorem hs1474 : b1474.2.all (fun w => decide (numericShortKey w = b1474.1)) = true := by decide +kernel

private theorem pass1474 : (mixedCheck b1474 || distinguishes numericPairs b1474) = true :=
  by rw [show mixedCheck b1474 = true from (numericMixedCheck_eq b1474).symm.trans (by decide +kernel : numericMixedCheck b1474 = true), Bool.true_or]

def b1475 : Bucket := ([1443, 203, 544], [[8, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1475 : b1475.2.all (fun w => decide (numericShortKey w = b1475.1)) = true := by decide +kernel

private theorem pass1475 : (mixedCheck b1475 || distinguishes numericPairs b1475) = true :=
  by rw [show mixedCheck b1475 = true from (numericMixedCheck_eq b1475).symm.trans (by decide +kernel : numericMixedCheck b1475 = true), Bool.true_or]

def b1476 : Bucket := ([1444, 199, 529], [[8, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1476 : b1476.2.all (fun w => decide (numericShortKey w = b1476.1)) = true := by decide +kernel

private theorem pass1476 : (mixedCheck b1476 || distinguishes numericPairs b1476) = true :=
  by rw [show mixedCheck b1476 = true from (numericMixedCheck_eq b1476).symm.trans (by decide +kernel : numericMixedCheck b1476 = true), Bool.true_or]

def b1477 : Bucket := ([1453, 199, 523], [[7, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1477 : b1477.2.all (fun w => decide (numericShortKey w = b1477.1)) = true := by decide +kernel

private theorem pass1477 : (mixedCheck b1477 || distinguishes numericPairs b1477) = true :=
  by rw [show mixedCheck b1477 = true from (numericMixedCheck_eq b1477).symm.trans (by decide +kernel : numericMixedCheck b1477 = true), Bool.true_or]

def b1478 : Bucket := ([1453, 206, 556], [[9, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1478 : b1478.2.all (fun w => decide (numericShortKey w = b1478.1)) = true := by decide +kernel

private theorem pass1478 : (mixedCheck b1478 || distinguishes numericPairs b1478) = true :=
  by rw [show mixedCheck b1478 = true from (numericMixedCheck_eq b1478).symm.trans (by decide +kernel : numericMixedCheck b1478 = true), Bool.true_or]

def b1479 : Bucket := ([1455, 195, 513], [[8, 5, 5, 3, 2, 2, 1, 1], [8, 6, 4, 3, 3, 1, 1, 1]])

private theorem hs1479 : b1479.2.all (fun w => decide (numericShortKey w = b1479.1)) = true := by decide +kernel

private theorem pass1479 : (mixedCheck b1479 || distinguishes numericPairs b1479) = true :=
  by rw [show mixedCheck b1479 = true from (numericMixedCheck_eq b1479).symm.trans (by decide +kernel : numericMixedCheck b1479 = true), Bool.true_or]

def b1480 : Bucket := ([1457, 198, 527], [[8, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs1480 : b1480.2.all (fun w => decide (numericShortKey w = b1480.1)) = true := by decide +kernel

private theorem pass1480 : (mixedCheck b1480 || distinguishes numericPairs b1480) = true :=
  by rw [show mixedCheck b1480 = true from (numericMixedCheck_eq b1480).symm.trans (by decide +kernel : numericMixedCheck b1480 = true), Bool.true_or]

def b1481 : Bucket := ([1461, 198, 529], [[8, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1481 : b1481.2.all (fun w => decide (numericShortKey w = b1481.1)) = true := by decide +kernel

private theorem pass1481 : (mixedCheck b1481 || distinguishes numericPairs b1481) = true :=
  by rw [show mixedCheck b1481 = true from (numericMixedCheck_eq b1481).symm.trans (by decide +kernel : numericMixedCheck b1481 = true), Bool.true_or]

def b1482 : Bucket := ([1461, 203, 544], [[8, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1482 : b1482.2.all (fun w => decide (numericShortKey w = b1482.1)) = true := by decide +kernel

private theorem pass1482 : (mixedCheck b1482 || distinguishes numericPairs b1482) = true :=
  by rw [show mixedCheck b1482 = true from (numericMixedCheck_eq b1482).symm.trans (by decide +kernel : numericMixedCheck b1482 = true), Bool.true_or]

def b1483 : Bucket := ([1466, 204, 550], [[9, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1483 : b1483.2.all (fun w => decide (numericShortKey w = b1483.1)) = true := by decide +kernel

private theorem pass1483 : (mixedCheck b1483 || distinguishes numericPairs b1483) = true :=
  by rw [show mixedCheck b1483 = true from (numericMixedCheck_eq b1483).symm.trans (by decide +kernel : numericMixedCheck b1483 = true), Bool.true_or]

def b1484 : Bucket := ([1469, 206, 560], [[9, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1484 : b1484.2.all (fun w => decide (numericShortKey w = b1484.1)) = true := by decide +kernel

private theorem pass1484 : (mixedCheck b1484 || distinguishes numericPairs b1484) = true :=
  by rw [show mixedCheck b1484 = true from (numericMixedCheck_eq b1484).symm.trans (by decide +kernel : numericMixedCheck b1484 = true), Bool.true_or]

def b1485 : Bucket := ([1475, 195, 512], [[7, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs1485 : b1485.2.all (fun w => decide (numericShortKey w = b1485.1)) = true := by decide +kernel

private theorem pass1485 : (mixedCheck b1485 || distinguishes numericPairs b1485) = true :=
  by rw [show mixedCheck b1485 = true from (numericMixedCheck_eq b1485).symm.trans (by decide +kernel : numericMixedCheck b1485 = true), Bool.true_or]

def b1486 : Bucket := ([1475, 196, 515], [[8, 5, 4, 3, 2, 2, 2, 1], [8, 7, 4, 3, 2, 1, 1, 1]])

private theorem hs1486 : b1486.2.all (fun w => decide (numericShortKey w = b1486.1)) = true := by decide +kernel

private theorem pass1486 : (mixedCheck b1486 || distinguishes numericPairs b1486) = true :=
  by rw [show mixedCheck b1486 = true from (numericMixedCheck_eq b1486).symm.trans (by decide +kernel : numericMixedCheck b1486 = true), Bool.true_or]

def b1487 : Bucket := ([1475, 203, 550], [[8, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1487 : b1487.2.all (fun w => decide (numericShortKey w = b1487.1)) = true := by decide +kernel

private theorem pass1487 : (mixedCheck b1487 || distinguishes numericPairs b1487) = true :=
  by rw [show mixedCheck b1487 = true from (numericMixedCheck_eq b1487).symm.trans (by decide +kernel : numericMixedCheck b1487 = true), Bool.true_or]

def b1488 : Bucket := ([1478, 194, 511], [[7, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1488 : b1488.2.all (fun w => decide (numericShortKey w = b1488.1)) = true := by decide +kernel

private theorem pass1488 : (mixedCheck b1488 || distinguishes numericPairs b1488) = true :=
  by rw [show mixedCheck b1488 = true from (numericMixedCheck_eq b1488).symm.trans (by decide +kernel : numericMixedCheck b1488 = true), Bool.true_or]

def b1489 : Bucket := ([1480, 206, 562], [[9, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1489 : b1489.2.all (fun w => decide (numericShortKey w = b1489.1)) = true := by decide +kernel

private theorem pass1489 : (mixedCheck b1489 || distinguishes numericPairs b1489) = true :=
  by rw [show mixedCheck b1489 = true from (numericMixedCheck_eq b1489).symm.trans (by decide +kernel : numericMixedCheck b1489 = true), Bool.true_or]

def b1490 : Bucket := ([1483, 201, 540], [[8, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs1490 : b1490.2.all (fun w => decide (numericShortKey w = b1490.1)) = true := by decide +kernel

private theorem pass1490 : (mixedCheck b1490 || distinguishes numericPairs b1490) = true :=
  by rw [show mixedCheck b1490 = true from (numericMixedCheck_eq b1490).symm.trans (by decide +kernel : numericMixedCheck b1490 = true), Bool.true_or]

def b1491 : Bucket := ([1483, 206, 563], [[9, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1491 : b1491.2.all (fun w => decide (numericShortKey w = b1491.1)) = true := by decide +kernel

private theorem pass1491 : (mixedCheck b1491 || distinguishes numericPairs b1491) = true :=
  by rw [show mixedCheck b1491 = true from (numericMixedCheck_eq b1491).symm.trans (by decide +kernel : numericMixedCheck b1491 = true), Bool.true_or]

def b1492 : Bucket := ([1489, 201, 541], [[8, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1492 : b1492.2.all (fun w => decide (numericShortKey w = b1492.1)) = true := by decide +kernel

private theorem pass1492 : (mixedCheck b1492 || distinguishes numericPairs b1492) = true :=
  by rw [show mixedCheck b1492 = true from (numericMixedCheck_eq b1492).symm.trans (by decide +kernel : numericMixedCheck b1492 = true), Bool.true_or]

def b1493 : Bucket := ([1500, 204, 557], [[9, 5, 4, 2, 2, 2, 1, 1, 1], [9, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1493 : b1493.2.all (fun w => decide (numericShortKey w = b1493.1)) = true := by decide +kernel

private theorem pass1493 : (mixedCheck b1493 || distinguishes numericPairs b1493) = true :=
  by rw [show mixedCheck b1493 = true from (numericMixedCheck_eq b1493).symm.trans (by decide +kernel : numericMixedCheck b1493 = true), Bool.true_or]

def b1494 : Bucket := ([1503, 195, 517], [[8, 5, 4, 3, 3, 2, 1, 1], [8, 6, 5, 3, 2, 1, 1, 1]])

private theorem hs1494 : b1494.2.all (fun w => decide (numericShortKey w = b1494.1)) = true := by decide +kernel

private theorem pass1494 : (mixedCheck b1494 || distinguishes numericPairs b1494) = true :=
  by rw [show mixedCheck b1494 = true from (numericMixedCheck_eq b1494).symm.trans (by decide +kernel : numericMixedCheck b1494 = true), Bool.true_or]

def b1495 : Bucket := ([1511, 203, 554], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1495 : b1495.2.all (fun w => decide (numericShortKey w = b1495.1)) = true := by decide +kernel

private theorem pass1495 : (mixedCheck b1495 || distinguishes numericPairs b1495) = true :=
  by rw [show mixedCheck b1495 = true from (numericMixedCheck_eq b1495).symm.trans (by decide +kernel : numericMixedCheck b1495 = true), Bool.true_or]

def b1496 : Bucket := ([1515, 197, 522], [[7, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1496 : b1496.2.all (fun w => decide (numericShortKey w = b1496.1)) = true := by decide +kernel

private theorem pass1496 : (mixedCheck b1496 || distinguishes numericPairs b1496) = true :=
  by rw [show mixedCheck b1496 = true from (numericMixedCheck_eq b1496).symm.trans (by decide +kernel : numericMixedCheck b1496 = true), Bool.true_or]

def b1497 : Bucket := ([1528, 204, 559], [[9, 5, 3, 3, 2, 2, 1, 1, 1], [9, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1497 : b1497.2.all (fun w => decide (numericShortKey w = b1497.1)) = true := by decide +kernel

private theorem pass1497 : (mixedCheck b1497 || distinguishes numericPairs b1497) = true :=
  by rw [show mixedCheck b1497 = true from (numericMixedCheck_eq b1497).symm.trans (by decide +kernel : numericMixedCheck b1497 = true), Bool.true_or]

def b1498 : Bucket := ([1537, 199, 535], [[7, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1498 : b1498.2.all (fun w => decide (numericShortKey w = b1498.1)) = true := by decide +kernel

private theorem pass1498 : (mixedCheck b1498 || distinguishes numericPairs b1498) = true :=
  by rw [show mixedCheck b1498 = true from (numericMixedCheck_eq b1498).symm.trans (by decide +kernel : numericMixedCheck b1498 = true), Bool.true_or]

def b1499 : Bucket := ([1557, 203, 555], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1499 : b1499.2.all (fun w => decide (numericShortKey w = b1499.1)) = true := by decide +kernel

private theorem pass1499 : (mixedCheck b1499 || distinguishes numericPairs b1499) = true :=
  by rw [show mixedCheck b1499 = true from (numericMixedCheck_eq b1499).symm.trans (by decide +kernel : numericMixedCheck b1499 = true), Bool.true_or]

def b1500 : Bucket := ([1590, 198, 534], [[8, 6, 4, 3, 2, 2, 1, 1]])

private theorem hs1500 : b1500.2.all (fun w => decide (numericShortKey w = b1500.1)) = true := by decide +kernel

private theorem pass1500 : (mixedCheck b1500 || distinguishes numericPairs b1500) = true :=
  by rw [show mixedCheck b1500 = true from (numericMixedCheck_eq b1500).symm.trans (by decide +kernel : numericMixedCheck b1500 = true), Bool.true_or]

def b1501 : Bucket := ([1593, 201, 549], [[8, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs1501 : b1501.2.all (fun w => decide (numericShortKey w = b1501.1)) = true := by decide +kernel

private theorem pass1501 : (mixedCheck b1501 || distinguishes numericPairs b1501) = true :=
  by rw [show mixedCheck b1501 = true from (numericMixedCheck_eq b1501).symm.trans (by decide +kernel : numericMixedCheck b1501 = true), Bool.true_or]

def b1502 : Bucket := ([1599, 204, 565], [[9, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs1502 : b1502.2.all (fun w => decide (numericShortKey w = b1502.1)) = true := by decide +kernel

private theorem pass1502 : (mixedCheck b1502 || distinguishes numericPairs b1502) = true :=
  by rw [show mixedCheck b1502 = true from (numericMixedCheck_eq b1502).symm.trans (by decide +kernel : numericMixedCheck b1502 = true), Bool.true_or]

def b1503 : Bucket := ([1621, 201, 553], [[8, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1503 : b1503.2.all (fun w => decide (numericShortKey w = b1503.1)) = true := by decide +kernel

private theorem pass1503 : (mixedCheck b1503 || distinguishes numericPairs b1503) = true :=
  by rw [show mixedCheck b1503 = true from (numericMixedCheck_eq b1503).symm.trans (by decide +kernel : numericMixedCheck b1503 = true), Bool.true_or]

def chunk23 : List Bucket := [b1472, b1473, b1474, b1475, b1476, b1477, b1478, b1479, b1480, b1481, b1482, b1483, b1484, b1485, b1486, b1487, b1488, b1489, b1490, b1491, b1492, b1493, b1494, b1495, b1496, b1497, b1498, b1499, b1500, b1501, b1502, b1503]

theorem chunk23_checks : chunk23.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, pass1472, pass1473, pass1474, pass1475, pass1476, pass1477, pass1478, pass1479, pass1480, pass1481, pass1482, pass1483, pass1484, pass1485, pass1486, pass1487, pass1488, pass1489, pass1490, pass1491, pass1492, pass1493, pass1494, pass1495, pass1496, pass1497, pass1498, pass1499, pass1500, pass1501, pass1502, pass1503]

theorem chunk23_keys : chunk23.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, hs1472, hs1473, hs1474, hs1475, hs1476, hs1477, hs1478, hs1479, hs1480, hs1481, hs1482, hs1483, hs1484, hs1485, hs1486, hs1487, hs1488, hs1489, hs1490, hs1491, hs1492, hs1493, hs1494, hs1495, hs1496, hs1497, hs1498, hs1499, hs1500, hs1501, hs1502, hs1503]

end AllDiagrams.NumericCompact27
