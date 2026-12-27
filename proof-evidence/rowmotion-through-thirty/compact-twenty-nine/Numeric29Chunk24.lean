import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1536 : Bucket := ([1428, 218, 547], [[7, 6, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs1536 : b1536.2.all (fun w => decide (numericShortKey w = b1536.1)) = true := by decide +kernel

private theorem baseline1536 : (mixedCheck b1536 || distinguishes numericPairs b1536) = true := by
  rw [show mixedCheck b1536 = true from (numericMixedCheck_eq b1536).symm.trans (by decide +kernel : numericMixedCheck b1536 = true), Bool.true_or]

private theorem pass1536 : (mixedCheck b1536 || distinguishes numericPairs b1536 || distinguishes (singletonReturnKey 10) b1536) = true := by
  rw [baseline1536, Bool.true_or]

def b1537 : Bucket := ([1428, 221, 556], [[6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1537 : b1537.2.all (fun w => decide (numericShortKey w = b1537.1)) = true := by decide +kernel

private theorem baseline1537 : (mixedCheck b1537 || distinguishes numericPairs b1537) = true := by
  rw [show mixedCheck b1537 = true from (numericMixedCheck_eq b1537).symm.trans (by decide +kernel : numericMixedCheck b1537 = true), Bool.true_or]

private theorem pass1537 : (mixedCheck b1537 || distinguishes numericPairs b1537 || distinguishes (singletonReturnKey 10) b1537) = true := by
  rw [baseline1537, Bool.true_or]

def b1538 : Bucket := ([1430, 216, 559], [[8, 4, 4, 4, 3, 2, 2, 2], [8, 8, 5, 4, 1, 1, 1, 1]])

private theorem hs1538 : b1538.2.all (fun w => decide (numericShortKey w = b1538.1)) = true := by decide +kernel

private theorem baseline1538 : (mixedCheck b1538 || distinguishes numericPairs b1538) = true := by
  rw [show mixedCheck b1538 = true from (numericMixedCheck_eq b1538).symm.trans (by decide +kernel : numericMixedCheck b1538 = true), Bool.true_or]

private theorem pass1538 : (mixedCheck b1538 || distinguishes numericPairs b1538 || distinguishes (singletonReturnKey 10) b1538) = true := by
  rw [baseline1538, Bool.true_or]

def b1539 : Bucket := ([1430, 224, 581], [[7, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1539 : b1539.2.all (fun w => decide (numericShortKey w = b1539.1)) = true := by decide +kernel

private theorem baseline1539 : (mixedCheck b1539 || distinguishes numericPairs b1539) = true := by
  rw [show mixedCheck b1539 = true from (numericMixedCheck_eq b1539).symm.trans (by decide +kernel : numericMixedCheck b1539 = true), Bool.true_or]

private theorem pass1539 : (mixedCheck b1539 || distinguishes numericPairs b1539 || distinguishes (singletonReturnKey 10) b1539) = true := by
  rw [baseline1539, Bool.true_or]

def b1540 : Bucket := ([1431, 224, 589], [[7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1540 : b1540.2.all (fun w => decide (numericShortKey w = b1540.1)) = true := by decide +kernel

private theorem baseline1540 : (mixedCheck b1540 || distinguishes numericPairs b1540) = true := by
  rw [show mixedCheck b1540 = true from (numericMixedCheck_eq b1540).symm.trans (by decide +kernel : numericMixedCheck b1540 = true), Bool.true_or]

private theorem pass1540 : (mixedCheck b1540 || distinguishes numericPairs b1540 || distinguishes (singletonReturnKey 10) b1540) = true := by
  rw [baseline1540, Bool.true_or]

def b1541 : Bucket := ([1433, 218, 556], [[6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1541 : b1541.2.all (fun w => decide (numericShortKey w = b1541.1)) = true := by decide +kernel

private theorem baseline1541 : (mixedCheck b1541 || distinguishes numericPairs b1541) = true := by
  rw [show mixedCheck b1541 = true from (numericMixedCheck_eq b1541).symm.trans (by decide +kernel : numericMixedCheck b1541 = true), Bool.true_or]

private theorem pass1541 : (mixedCheck b1541 || distinguishes numericPairs b1541 || distinguishes (singletonReturnKey 10) b1541) = true := by
  rw [baseline1541, Bool.true_or]

def b1542 : Bucket := ([1433, 222, 583], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1542 : b1542.2.all (fun w => decide (numericShortKey w = b1542.1)) = true := by decide +kernel

private theorem baseline1542 : (mixedCheck b1542 || distinguishes numericPairs b1542) = true := by
  rw [show mixedCheck b1542 = true from (numericMixedCheck_eq b1542).symm.trans (by decide +kernel : numericMixedCheck b1542 = true), Bool.true_or]

private theorem pass1542 : (mixedCheck b1542 || distinguishes numericPairs b1542 || distinguishes (singletonReturnKey 10) b1542) = true := by
  rw [baseline1542, Bool.true_or]

def b1543 : Bucket := ([1435, 216, 556], [[6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1543 : b1543.2.all (fun w => decide (numericShortKey w = b1543.1)) = true := by decide +kernel

private theorem baseline1543 : (mixedCheck b1543 || distinguishes numericPairs b1543) = true := by
  rw [show mixedCheck b1543 = true from (numericMixedCheck_eq b1543).symm.trans (by decide +kernel : numericMixedCheck b1543 = true), Bool.true_or]

private theorem pass1543 : (mixedCheck b1543 || distinguishes numericPairs b1543 || distinguishes (singletonReturnKey 10) b1543) = true := by
  rw [baseline1543, Bool.true_or]

def b1544 : Bucket := ([1435, 222, 580], [[8, 8, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs1544 : b1544.2.all (fun w => decide (numericShortKey w = b1544.1)) = true := by decide +kernel

private theorem baseline1544 : (mixedCheck b1544 || distinguishes numericPairs b1544) = true := by
  rw [show mixedCheck b1544 = true from (numericMixedCheck_eq b1544).symm.trans (by decide +kernel : numericMixedCheck b1544 = true), Bool.true_or]

private theorem pass1544 : (mixedCheck b1544 || distinguishes numericPairs b1544 || distinguishes (singletonReturnKey 10) b1544) = true := by
  rw [baseline1544, Bool.true_or]

def b1545 : Bucket := ([1435, 226, 587], [[7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1545 : b1545.2.all (fun w => decide (numericShortKey w = b1545.1)) = true := by decide +kernel

private theorem baseline1545 : (mixedCheck b1545 || distinguishes numericPairs b1545) = true := by
  rw [show mixedCheck b1545 = true from (numericMixedCheck_eq b1545).symm.trans (by decide +kernel : numericMixedCheck b1545 = true), Bool.true_or]

private theorem pass1545 : (mixedCheck b1545 || distinguishes numericPairs b1545 || distinguishes (singletonReturnKey 10) b1545) = true := by
  rw [baseline1545, Bool.true_or]

def b1546 : Bucket := ([1435, 235, 645], [[9, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1546 : b1546.2.all (fun w => decide (numericShortKey w = b1546.1)) = true := by decide +kernel

private theorem baseline1546 : (mixedCheck b1546 || distinguishes numericPairs b1546) = true := by
  rw [show mixedCheck b1546 = true from (numericMixedCheck_eq b1546).symm.trans (by decide +kernel : numericMixedCheck b1546 = true), Bool.true_or]

private theorem pass1546 : (mixedCheck b1546 || distinguishes numericPairs b1546 || distinguishes (singletonReturnKey 10) b1546) = true := by
  rw [baseline1546, Bool.true_or]

def b1547 : Bucket := ([1436, 213, 545], [[7, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs1547 : b1547.2.all (fun w => decide (numericShortKey w = b1547.1)) = true := by decide +kernel

private theorem baseline1547 : (mixedCheck b1547 || distinguishes numericPairs b1547) = true := by
  rw [show mixedCheck b1547 = true from (numericMixedCheck_eq b1547).symm.trans (by decide +kernel : numericMixedCheck b1547 = true), Bool.true_or]

private theorem pass1547 : (mixedCheck b1547 || distinguishes numericPairs b1547 || distinguishes (singletonReturnKey 10) b1547) = true := by
  rw [baseline1547, Bool.true_or]

def b1548 : Bucket := ([1437, 212, 529], [[6, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs1548 : b1548.2.all (fun w => decide (numericShortKey w = b1548.1)) = true := by decide +kernel

private theorem baseline1548 : (mixedCheck b1548 || distinguishes numericPairs b1548) = true := by
  rw [show mixedCheck b1548 = true from (numericMixedCheck_eq b1548).symm.trans (by decide +kernel : numericMixedCheck b1548 = true), Bool.true_or]

private theorem pass1548 : (mixedCheck b1548 || distinguishes numericPairs b1548 || distinguishes (singletonReturnKey 10) b1548) = true := by
  rw [baseline1548, Bool.true_or]

def b1549 : Bucket := ([1437, 222, 567], [[6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1549 : b1549.2.all (fun w => decide (numericShortKey w = b1549.1)) = true := by decide +kernel

private theorem baseline1549 : (mixedCheck b1549 || distinguishes numericPairs b1549) = true := by
  rw [show mixedCheck b1549 = true from (numericMixedCheck_eq b1549).symm.trans (by decide +kernel : numericMixedCheck b1549 = true), Bool.true_or]

private theorem pass1549 : (mixedCheck b1549 || distinguishes numericPairs b1549 || distinguishes (singletonReturnKey 10) b1549) = true := by
  rw [baseline1549, Bool.true_or]

def b1550 : Bucket := ([1437, 227, 588], [[6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1550 : b1550.2.all (fun w => decide (numericShortKey w = b1550.1)) = true := by decide +kernel

private theorem baseline1550 : (mixedCheck b1550 || distinguishes numericPairs b1550) = true := by
  rw [show mixedCheck b1550 = true from (numericMixedCheck_eq b1550).symm.trans (by decide +kernel : numericMixedCheck b1550 = true), Bool.true_or]

private theorem pass1550 : (mixedCheck b1550 || distinguishes numericPairs b1550 || distinguishes (singletonReturnKey 10) b1550) = true := by
  rw [baseline1550, Bool.true_or]

def b1551 : Bucket := ([1437, 237, 645], [[10, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1551 : b1551.2.all (fun w => decide (numericShortKey w = b1551.1)) = true := by decide +kernel

private theorem baseline1551 : (mixedCheck b1551 || distinguishes numericPairs b1551) = true := by
  rw [show mixedCheck b1551 = true from (numericMixedCheck_eq b1551).symm.trans (by decide +kernel : numericMixedCheck b1551 = true), Bool.true_or]

private theorem pass1551 : (mixedCheck b1551 || distinguishes numericPairs b1551 || distinguishes (singletonReturnKey 10) b1551) = true := by
  rw [baseline1551, Bool.true_or]

def b1552 : Bucket := ([1438, 210, 538], [[7, 5, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1552 : b1552.2.all (fun w => decide (numericShortKey w = b1552.1)) = true := by decide +kernel

private theorem baseline1552 : (mixedCheck b1552 || distinguishes numericPairs b1552) = true := by
  rw [show mixedCheck b1552 = true from (numericMixedCheck_eq b1552).symm.trans (by decide +kernel : numericMixedCheck b1552 = true), Bool.true_or]

private theorem pass1552 : (mixedCheck b1552 || distinguishes numericPairs b1552 || distinguishes (singletonReturnKey 10) b1552) = true := by
  rw [baseline1552, Bool.true_or]

def b1553 : Bucket := ([1438, 227, 583], [[7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1553 : b1553.2.all (fun w => decide (numericShortKey w = b1553.1)) = true := by decide +kernel

private theorem baseline1553 : (mixedCheck b1553 || distinguishes numericPairs b1553) = true := by
  rw [show mixedCheck b1553 = true from (numericMixedCheck_eq b1553).symm.trans (by decide +kernel : numericMixedCheck b1553 = true), Bool.true_or]

private theorem pass1553 : (mixedCheck b1553 || distinguishes numericPairs b1553 || distinguishes (singletonReturnKey 10) b1553) = true := by
  rw [baseline1553, Bool.true_or]

def b1554 : Bucket := ([1439, 210, 533], [[6, 6, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs1554 : b1554.2.all (fun w => decide (numericShortKey w = b1554.1)) = true := by decide +kernel

private theorem baseline1554 : (mixedCheck b1554 || distinguishes numericPairs b1554) = true := by
  rw [show mixedCheck b1554 = true from (numericMixedCheck_eq b1554).symm.trans (by decide +kernel : numericMixedCheck b1554 = true), Bool.true_or]

private theorem pass1554 : (mixedCheck b1554 || distinguishes numericPairs b1554 || distinguishes (singletonReturnKey 10) b1554) = true := by
  rw [baseline1554, Bool.true_or]

def b1555 : Bucket := ([1441, 212, 545], [[6, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1555 : b1555.2.all (fun w => decide (numericShortKey w = b1555.1)) = true := by decide +kernel

private theorem baseline1555 : (mixedCheck b1555 || distinguishes numericPairs b1555) = true := by
  rw [show mixedCheck b1555 = true from (numericMixedCheck_eq b1555).symm.trans (by decide +kernel : numericMixedCheck b1555 = true), Bool.true_or]

private theorem pass1555 : (mixedCheck b1555 || distinguishes numericPairs b1555 || distinguishes (singletonReturnKey 10) b1555) = true := by
  rw [baseline1555, Bool.true_or]

def b1556 : Bucket := ([1441, 214, 550], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1556 : b1556.2.all (fun w => decide (numericShortKey w = b1556.1)) = true := by decide +kernel

private theorem baseline1556 : (mixedCheck b1556 || distinguishes numericPairs b1556) = true := by
  rw [show mixedCheck b1556 = true from (numericMixedCheck_eq b1556).symm.trans (by decide +kernel : numericMixedCheck b1556 = true), Bool.true_or]

private theorem pass1556 : (mixedCheck b1556 || distinguishes numericPairs b1556 || distinguishes (singletonReturnKey 10) b1556) = true := by
  rw [baseline1556, Bool.true_or]

def b1557 : Bucket := ([1441, 220, 560], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1557 : b1557.2.all (fun w => decide (numericShortKey w = b1557.1)) = true := by decide +kernel

private theorem baseline1557 : (mixedCheck b1557 || distinguishes numericPairs b1557) = true := by
  rw [show mixedCheck b1557 = true from (numericMixedCheck_eq b1557).symm.trans (by decide +kernel : numericMixedCheck b1557 = true), Bool.true_or]

private theorem pass1557 : (mixedCheck b1557 || distinguishes numericPairs b1557 || distinguishes (singletonReturnKey 10) b1557) = true := by
  rw [baseline1557, Bool.true_or]

def b1558 : Bucket := ([1442, 207, 520], [[6, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs1558 : b1558.2.all (fun w => decide (numericShortKey w = b1558.1)) = true := by decide +kernel

private theorem baseline1558 : (mixedCheck b1558 || distinguishes numericPairs b1558) = true := by
  rw [show mixedCheck b1558 = true from (numericMixedCheck_eq b1558).symm.trans (by decide +kernel : numericMixedCheck b1558 = true), Bool.true_or]

private theorem pass1558 : (mixedCheck b1558 || distinguishes numericPairs b1558 || distinguishes (singletonReturnKey 10) b1558) = true := by
  rw [baseline1558, Bool.true_or]

def b1559 : Bucket := ([1442, 211, 545], [[7, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs1559 : b1559.2.all (fun w => decide (numericShortKey w = b1559.1)) = true := by decide +kernel

private theorem baseline1559 : (mixedCheck b1559 || distinguishes numericPairs b1559) = true := by
  rw [show mixedCheck b1559 = true from (numericMixedCheck_eq b1559).symm.trans (by decide +kernel : numericMixedCheck b1559 = true), Bool.true_or]

private theorem pass1559 : (mixedCheck b1559 || distinguishes numericPairs b1559 || distinguishes (singletonReturnKey 10) b1559) = true := by
  rw [baseline1559, Bool.true_or]

def b1560 : Bucket := ([1442, 217, 559], [[6, 6, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs1560 : b1560.2.all (fun w => decide (numericShortKey w = b1560.1)) = true := by decide +kernel

private theorem baseline1560 : (mixedCheck b1560 || distinguishes numericPairs b1560) = true := by
  rw [show mixedCheck b1560 = true from (numericMixedCheck_eq b1560).symm.trans (by decide +kernel : numericMixedCheck b1560 = true), Bool.true_or]

private theorem pass1560 : (mixedCheck b1560 || distinguishes numericPairs b1560 || distinguishes (singletonReturnKey 10) b1560) = true := by
  rw [baseline1560, Bool.true_or]

def b1561 : Bucket := ([1442, 219, 563], [[7, 7, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs1561 : b1561.2.all (fun w => decide (numericShortKey w = b1561.1)) = true := by decide +kernel

private theorem baseline1561 : (mixedCheck b1561 || distinguishes numericPairs b1561) = true := by
  rw [show mixedCheck b1561 = true from (numericMixedCheck_eq b1561).symm.trans (by decide +kernel : numericMixedCheck b1561 = true), Bool.true_or]

private theorem pass1561 : (mixedCheck b1561 || distinguishes numericPairs b1561 || distinguishes (singletonReturnKey 10) b1561) = true := by
  rw [baseline1561, Bool.true_or]

def b1562 : Bucket := ([1443, 225, 580], [[6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1562 : b1562.2.all (fun w => decide (numericShortKey w = b1562.1)) = true := by decide +kernel

private theorem baseline1562 : (mixedCheck b1562 || distinguishes numericPairs b1562) = true := by
  rw [show mixedCheck b1562 = true from (numericMixedCheck_eq b1562).symm.trans (by decide +kernel : numericMixedCheck b1562 = true), Bool.true_or]

private theorem pass1562 : (mixedCheck b1562 || distinguishes numericPairs b1562 || distinguishes (singletonReturnKey 10) b1562) = true := by
  rw [baseline1562, Bool.true_or]

def b1563 : Bucket := ([1443, 225, 583], [[8, 8, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1563 : b1563.2.all (fun w => decide (numericShortKey w = b1563.1)) = true := by decide +kernel

private theorem baseline1563 : (mixedCheck b1563 || distinguishes numericPairs b1563) = true := by
  rw [show mixedCheck b1563 = true from (numericMixedCheck_eq b1563).symm.trans (by decide +kernel : numericMixedCheck b1563 = true), Bool.true_or]

private theorem pass1563 : (mixedCheck b1563 || distinguishes numericPairs b1563 || distinguishes (singletonReturnKey 10) b1563) = true := by
  rw [baseline1563, Bool.true_or]

def b1564 : Bucket := ([1444, 219, 563], [[7, 7, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1564 : b1564.2.all (fun w => decide (numericShortKey w = b1564.1)) = true := by decide +kernel

private theorem baseline1564 : (mixedCheck b1564 || distinguishes numericPairs b1564) = true := by
  rw [show mixedCheck b1564 = true from (numericMixedCheck_eq b1564).symm.trans (by decide +kernel : numericMixedCheck b1564 = true), Bool.true_or]

private theorem pass1564 : (mixedCheck b1564 || distinguishes numericPairs b1564 || distinguishes (singletonReturnKey 10) b1564) = true := by
  rw [baseline1564, Bool.true_or]

def b1565 : Bucket := ([1444, 226, 582], [[8, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1565 : b1565.2.all (fun w => decide (numericShortKey w = b1565.1)) = true := by decide +kernel

private theorem baseline1565 : (mixedCheck b1565 || distinguishes numericPairs b1565) = true := by
  rw [show mixedCheck b1565 = true from (numericMixedCheck_eq b1565).symm.trans (by decide +kernel : numericMixedCheck b1565 = true), Bool.true_or]

private theorem pass1565 : (mixedCheck b1565 || distinguishes numericPairs b1565 || distinguishes (singletonReturnKey 10) b1565) = true := by
  rw [baseline1565, Bool.true_or]

def b1566 : Bucket := ([1445, 210, 538], [[6, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1566 : b1566.2.all (fun w => decide (numericShortKey w = b1566.1)) = true := by decide +kernel

private theorem baseline1566 : (mixedCheck b1566 || distinguishes numericPairs b1566) = true := by
  rw [show mixedCheck b1566 = true from (numericMixedCheck_eq b1566).symm.trans (by decide +kernel : numericMixedCheck b1566 = true), Bool.true_or]

private theorem pass1566 : (mixedCheck b1566 || distinguishes numericPairs b1566 || distinguishes (singletonReturnKey 10) b1566) = true := by
  rw [baseline1566, Bool.true_or]

def b1567 : Bucket := ([1445, 221, 573], [[6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1567 : b1567.2.all (fun w => decide (numericShortKey w = b1567.1)) = true := by decide +kernel

private theorem baseline1567 : (mixedCheck b1567 || distinguishes numericPairs b1567) = true := by
  rw [show mixedCheck b1567 = true from (numericMixedCheck_eq b1567).symm.trans (by decide +kernel : numericMixedCheck b1567 = true), Bool.true_or]

private theorem pass1567 : (mixedCheck b1567 || distinguishes numericPairs b1567 || distinguishes (singletonReturnKey 10) b1567) = true := by
  rw [baseline1567, Bool.true_or]

def b1568 : Bucket := ([1448, 223, 564], [[6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1568 : b1568.2.all (fun w => decide (numericShortKey w = b1568.1)) = true := by decide +kernel

private theorem baseline1568 : (mixedCheck b1568 || distinguishes numericPairs b1568) = true := by
  rw [show mixedCheck b1568 = true from (numericMixedCheck_eq b1568).symm.trans (by decide +kernel : numericMixedCheck b1568 = true), Bool.true_or]

private theorem pass1568 : (mixedCheck b1568 || distinguishes numericPairs b1568 || distinguishes (singletonReturnKey 10) b1568) = true := by
  rw [baseline1568, Bool.true_or]

def b1569 : Bucket := ([1448, 224, 572], [[7, 7, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1569 : b1569.2.all (fun w => decide (numericShortKey w = b1569.1)) = true := by decide +kernel

private theorem baseline1569 : (mixedCheck b1569 || distinguishes numericPairs b1569) = true := by
  rw [show mixedCheck b1569 = true from (numericMixedCheck_eq b1569).symm.trans (by decide +kernel : numericMixedCheck b1569 = true), Bool.true_or]

private theorem pass1569 : (mixedCheck b1569 || distinguishes numericPairs b1569 || distinguishes (singletonReturnKey 10) b1569) = true := by
  rw [baseline1569, Bool.true_or]

def b1570 : Bucket := ([1449, 223, 577], [[8, 7, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1570 : b1570.2.all (fun w => decide (numericShortKey w = b1570.1)) = true := by decide +kernel

private theorem baseline1570 : (mixedCheck b1570 || distinguishes numericPairs b1570) = true := by
  rw [show mixedCheck b1570 = true from (numericMixedCheck_eq b1570).symm.trans (by decide +kernel : numericMixedCheck b1570 = true), Bool.true_or]

private theorem pass1570 : (mixedCheck b1570 || distinguishes numericPairs b1570 || distinguishes (singletonReturnKey 10) b1570) = true := by
  rw [baseline1570, Bool.true_or]

def b1571 : Bucket := ([1449, 224, 575], [[6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1571 : b1571.2.all (fun w => decide (numericShortKey w = b1571.1)) = true := by decide +kernel

private theorem baseline1571 : (mixedCheck b1571 || distinguishes numericPairs b1571) = true := by
  rw [show mixedCheck b1571 = true from (numericMixedCheck_eq b1571).symm.trans (by decide +kernel : numericMixedCheck b1571 = true), Bool.true_or]

private theorem pass1571 : (mixedCheck b1571 || distinguishes numericPairs b1571 || distinguishes (singletonReturnKey 10) b1571) = true := by
  rw [baseline1571, Bool.true_or]

def b1572 : Bucket := ([1450, 235, 645], [[9, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1572 : b1572.2.all (fun w => decide (numericShortKey w = b1572.1)) = true := by decide +kernel

private theorem baseline1572 : (mixedCheck b1572 || distinguishes numericPairs b1572) = true := by
  rw [show mixedCheck b1572 = true from (numericMixedCheck_eq b1572).symm.trans (by decide +kernel : numericMixedCheck b1572 = true), Bool.true_or]

private theorem pass1572 : (mixedCheck b1572 || distinguishes numericPairs b1572 || distinguishes (singletonReturnKey 10) b1572) = true := by
  rw [baseline1572, Bool.true_or]

def b1573 : Bucket := ([1451, 218, 564], [[6, 6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1573 : b1573.2.all (fun w => decide (numericShortKey w = b1573.1)) = true := by decide +kernel

private theorem baseline1573 : (mixedCheck b1573 || distinguishes numericPairs b1573) = true := by
  rw [show mixedCheck b1573 = true from (numericMixedCheck_eq b1573).symm.trans (by decide +kernel : numericMixedCheck b1573 = true), Bool.true_or]

private theorem pass1573 : (mixedCheck b1573 || distinguishes numericPairs b1573 || distinguishes (singletonReturnKey 10) b1573) = true := by
  rw [baseline1573, Bool.true_or]

def b1574 : Bucket := ([1451, 222, 575], [[6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1574 : b1574.2.all (fun w => decide (numericShortKey w = b1574.1)) = true := by decide +kernel

private theorem baseline1574 : (mixedCheck b1574 || distinguishes numericPairs b1574) = true := by
  rw [show mixedCheck b1574 = true from (numericMixedCheck_eq b1574).symm.trans (by decide +kernel : numericMixedCheck b1574 = true), Bool.true_or]

private theorem pass1574 : (mixedCheck b1574 || distinguishes numericPairs b1574 || distinguishes (singletonReturnKey 10) b1574) = true := by
  rw [baseline1574, Bool.true_or]

def b1575 : Bucket := ([1451, 224, 565], [[6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1575 : b1575.2.all (fun w => decide (numericShortKey w = b1575.1)) = true := by decide +kernel

private theorem baseline1575 : (mixedCheck b1575 || distinguishes numericPairs b1575) = true := by
  rw [show mixedCheck b1575 = true from (numericMixedCheck_eq b1575).symm.trans (by decide +kernel : numericMixedCheck b1575 = true), Bool.true_or]

private theorem pass1575 : (mixedCheck b1575 || distinguishes numericPairs b1575 || distinguishes (singletonReturnKey 10) b1575) = true := by
  rw [baseline1575, Bool.true_or]

def b1576 : Bucket := ([1451, 239, 654], [[10, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1576 : b1576.2.all (fun w => decide (numericShortKey w = b1576.1)) = true := by decide +kernel

private theorem baseline1576 : (mixedCheck b1576 || distinguishes numericPairs b1576) = true := by
  rw [show mixedCheck b1576 = true from (numericMixedCheck_eq b1576).symm.trans (by decide +kernel : numericMixedCheck b1576 = true), Bool.true_or]

private theorem pass1576 : (mixedCheck b1576 || distinguishes numericPairs b1576 || distinguishes (singletonReturnKey 10) b1576) = true := by
  rw [baseline1576, Bool.true_or]

def b1577 : Bucket := ([1452, 213, 533], [[7, 7, 5, 3, 3, 2, 2]])

private theorem hs1577 : b1577.2.all (fun w => decide (numericShortKey w = b1577.1)) = true := by decide +kernel

private theorem baseline1577 : (mixedCheck b1577 || distinguishes numericPairs b1577) = true := by
  rw [show mixedCheck b1577 = true from (numericMixedCheck_eq b1577).symm.trans (by decide +kernel : numericMixedCheck b1577 = true), Bool.true_or]

private theorem pass1577 : (mixedCheck b1577 || distinguishes numericPairs b1577 || distinguishes (singletonReturnKey 10) b1577) = true := by
  rw [baseline1577, Bool.true_or]

def b1578 : Bucket := ([1452, 215, 545], [[6, 6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs1578 : b1578.2.all (fun w => decide (numericShortKey w = b1578.1)) = true := by decide +kernel

private theorem baseline1578 : (mixedCheck b1578 || distinguishes numericPairs b1578) = true := by
  rw [show mixedCheck b1578 = true from (numericMixedCheck_eq b1578).symm.trans (by decide +kernel : numericMixedCheck b1578 = true), Bool.true_or]

private theorem pass1578 : (mixedCheck b1578 || distinguishes numericPairs b1578 || distinguishes (singletonReturnKey 10) b1578) = true := by
  rw [baseline1578, Bool.true_or]

def b1579 : Bucket := ([1453, 221, 567], [[6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1579 : b1579.2.all (fun w => decide (numericShortKey w = b1579.1)) = true := by decide +kernel

private theorem baseline1579 : (mixedCheck b1579 || distinguishes numericPairs b1579) = true := by
  rw [show mixedCheck b1579 = true from (numericMixedCheck_eq b1579).symm.trans (by decide +kernel : numericMixedCheck b1579 = true), Bool.true_or]

private theorem pass1579 : (mixedCheck b1579 || distinguishes numericPairs b1579 || distinguishes (singletonReturnKey 10) b1579) = true := by
  rw [baseline1579, Bool.true_or]

def b1580 : Bucket := ([1454, 212, 543], [[6, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs1580 : b1580.2.all (fun w => decide (numericShortKey w = b1580.1)) = true := by decide +kernel

private theorem baseline1580 : (mixedCheck b1580 || distinguishes numericPairs b1580) = true := by
  rw [show mixedCheck b1580 = true from (numericMixedCheck_eq b1580).symm.trans (by decide +kernel : numericMixedCheck b1580 = true), Bool.true_or]

private theorem pass1580 : (mixedCheck b1580 || distinguishes numericPairs b1580 || distinguishes (singletonReturnKey 10) b1580) = true := by
  rw [baseline1580, Bool.true_or]

def b1581 : Bucket := ([1455, 210, 525], [[6, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs1581 : b1581.2.all (fun w => decide (numericShortKey w = b1581.1)) = true := by decide +kernel

private theorem baseline1581 : (mixedCheck b1581 || distinguishes numericPairs b1581) = true := by
  rw [show mixedCheck b1581 = true from (numericMixedCheck_eq b1581).symm.trans (by decide +kernel : numericMixedCheck b1581 = true), Bool.true_or]

private theorem pass1581 : (mixedCheck b1581 || distinguishes numericPairs b1581 || distinguishes (singletonReturnKey 10) b1581) = true := by
  rw [baseline1581, Bool.true_or]

def b1582 : Bucket := ([1455, 213, 543], [[6, 6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs1582 : b1582.2.all (fun w => decide (numericShortKey w = b1582.1)) = true := by decide +kernel

private theorem baseline1582 : (mixedCheck b1582 || distinguishes numericPairs b1582) = true := by
  rw [show mixedCheck b1582 = true from (numericMixedCheck_eq b1582).symm.trans (by decide +kernel : numericMixedCheck b1582 = true), Bool.true_or]

private theorem pass1582 : (mixedCheck b1582 || distinguishes numericPairs b1582 || distinguishes (singletonReturnKey 10) b1582) = true := by
  rw [baseline1582, Bool.true_or]

def b1583 : Bucket := ([1457, 217, 570], [[8, 6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs1583 : b1583.2.all (fun w => decide (numericShortKey w = b1583.1)) = true := by decide +kernel

private theorem baseline1583 : (mixedCheck b1583 || distinguishes numericPairs b1583) = true := by
  rw [show mixedCheck b1583 = true from (numericMixedCheck_eq b1583).symm.trans (by decide +kernel : numericMixedCheck b1583 = true), Bool.true_or]

private theorem pass1583 : (mixedCheck b1583 || distinguishes numericPairs b1583 || distinguishes (singletonReturnKey 10) b1583) = true := by
  rw [baseline1583, Bool.true_or]

def b1584 : Bucket := ([1457, 221, 577], [[6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1584 : b1584.2.all (fun w => decide (numericShortKey w = b1584.1)) = true := by decide +kernel

private theorem baseline1584 : (mixedCheck b1584 || distinguishes numericPairs b1584) = true := by
  rw [show mixedCheck b1584 = true from (numericMixedCheck_eq b1584).symm.trans (by decide +kernel : numericMixedCheck b1584 = true), Bool.true_or]

private theorem pass1584 : (mixedCheck b1584 || distinguishes numericPairs b1584 || distinguishes (singletonReturnKey 10) b1584) = true := by
  rw [baseline1584, Bool.true_or]

def b1585 : Bucket := ([1457, 229, 591], [[8, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1585 : b1585.2.all (fun w => decide (numericShortKey w = b1585.1)) = true := by decide +kernel

private theorem baseline1585 : (mixedCheck b1585 || distinguishes numericPairs b1585) = true := by
  rw [show mixedCheck b1585 = true from (numericMixedCheck_eq b1585).symm.trans (by decide +kernel : numericMixedCheck b1585 = true), Bool.true_or]

private theorem pass1585 : (mixedCheck b1585 || distinguishes numericPairs b1585 || distinguishes (singletonReturnKey 10) b1585) = true := by
  rw [baseline1585, Bool.true_or]

def b1586 : Bucket := ([1457, 232, 603], [[8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1586 : b1586.2.all (fun w => decide (numericShortKey w = b1586.1)) = true := by decide +kernel

private theorem baseline1586 : (mixedCheck b1586 || distinguishes numericPairs b1586) = true := by
  rw [show mixedCheck b1586 = true from (numericMixedCheck_eq b1586).symm.trans (by decide +kernel : numericMixedCheck b1586 = true), Bool.true_or]

private theorem pass1586 : (mixedCheck b1586 || distinguishes numericPairs b1586 || distinguishes (singletonReturnKey 10) b1586) = true := by
  rw [baseline1586, Bool.true_or]

def b1587 : Bucket := ([1457, 238, 652], [[10, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1587 : b1587.2.all (fun w => decide (numericShortKey w = b1587.1)) = true := by decide +kernel

private theorem baseline1587 : (mixedCheck b1587 || distinguishes numericPairs b1587) = true := by
  rw [show mixedCheck b1587 = true from (numericMixedCheck_eq b1587).symm.trans (by decide +kernel : numericMixedCheck b1587 = true), Bool.true_or]

private theorem pass1587 : (mixedCheck b1587 || distinguishes numericPairs b1587 || distinguishes (singletonReturnKey 10) b1587) = true := by
  rw [baseline1587, Bool.true_or]

def b1588 : Bucket := ([1458, 221, 568], [[6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1588 : b1588.2.all (fun w => decide (numericShortKey w = b1588.1)) = true := by decide +kernel

private theorem baseline1588 : (mixedCheck b1588 || distinguishes numericPairs b1588) = true := by
  rw [show mixedCheck b1588 = true from (numericMixedCheck_eq b1588).symm.trans (by decide +kernel : numericMixedCheck b1588 = true), Bool.true_or]

private theorem pass1588 : (mixedCheck b1588 || distinguishes numericPairs b1588 || distinguishes (singletonReturnKey 10) b1588) = true := by
  rw [baseline1588, Bool.true_or]

def b1589 : Bucket := ([1459, 214, 558], [[8, 4, 4, 4, 3, 3, 2, 1], [8, 7, 6, 4, 1, 1, 1, 1]])

private theorem hs1589 : b1589.2.all (fun w => decide (numericShortKey w = b1589.1)) = true := by decide +kernel

private theorem baseline1589 : (mixedCheck b1589 || distinguishes numericPairs b1589) = true := by
  rw [show mixedCheck b1589 = true from (numericMixedCheck_eq b1589).symm.trans (by decide +kernel : numericMixedCheck b1589 = true), Bool.true_or]

private theorem pass1589 : (mixedCheck b1589 || distinguishes numericPairs b1589 || distinguishes (singletonReturnKey 10) b1589) = true := by
  rw [baseline1589, Bool.true_or]

def b1590 : Bucket := ([1459, 237, 652], [[9, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1590 : b1590.2.all (fun w => decide (numericShortKey w = b1590.1)) = true := by decide +kernel

private theorem baseline1590 : (mixedCheck b1590 || distinguishes numericPairs b1590) = true := by
  rw [show mixedCheck b1590 = true from (numericMixedCheck_eq b1590).symm.trans (by decide +kernel : numericMixedCheck b1590 = true), Bool.true_or]

private theorem pass1590 : (mixedCheck b1590 || distinguishes numericPairs b1590 || distinguishes (singletonReturnKey 10) b1590) = true := by
  rw [baseline1590, Bool.true_or]

def b1591 : Bucket := ([1460, 219, 566], [[6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1591 : b1591.2.all (fun w => decide (numericShortKey w = b1591.1)) = true := by decide +kernel

private theorem baseline1591 : (mixedCheck b1591 || distinguishes numericPairs b1591) = true := by
  rw [show mixedCheck b1591 = true from (numericMixedCheck_eq b1591).symm.trans (by decide +kernel : numericMixedCheck b1591 = true), Bool.true_or]

private theorem pass1591 : (mixedCheck b1591 || distinguishes numericPairs b1591 || distinguishes (singletonReturnKey 10) b1591) = true := by
  rw [baseline1591, Bool.true_or]

def b1592 : Bucket := ([1461, 210, 535], [[7, 7, 5, 5, 2, 1, 1, 1]])

private theorem hs1592 : b1592.2.all (fun w => decide (numericShortKey w = b1592.1)) = true := by decide +kernel

private theorem baseline1592 : (mixedCheck b1592 || distinguishes numericPairs b1592) = true := by
  rw [show mixedCheck b1592 = true from (numericMixedCheck_eq b1592).symm.trans (by decide +kernel : numericMixedCheck b1592 = true), Bool.true_or]

private theorem pass1592 : (mixedCheck b1592 || distinguishes numericPairs b1592 || distinguishes (singletonReturnKey 10) b1592) = true := by
  rw [baseline1592, Bool.true_or]

def b1593 : Bucket := ([1461, 216, 559], [[8, 5, 3, 3, 3, 3, 2, 2], [8, 8, 6, 2, 2, 1, 1, 1]])

private theorem hs1593 : b1593.2.all (fun w => decide (numericShortKey w = b1593.1)) = true := by decide +kernel

private theorem baseline1593 : (mixedCheck b1593 || distinguishes numericPairs b1593) = true := by
  rw [show mixedCheck b1593 = true from (numericMixedCheck_eq b1593).symm.trans (by decide +kernel : numericMixedCheck b1593 = true), Bool.true_or]

private theorem pass1593 : (mixedCheck b1593 || distinguishes numericPairs b1593 || distinguishes (singletonReturnKey 10) b1593) = true := by
  rw [baseline1593, Bool.true_or]

def b1594 : Bucket := ([1461, 237, 654], [[10, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1594 : b1594.2.all (fun w => decide (numericShortKey w = b1594.1)) = true := by decide +kernel

private theorem baseline1594 : (mixedCheck b1594 || distinguishes numericPairs b1594) = true := by
  rw [show mixedCheck b1594 = true from (numericMixedCheck_eq b1594).symm.trans (by decide +kernel : numericMixedCheck b1594 = true), Bool.true_or]

private theorem pass1594 : (mixedCheck b1594 || distinguishes numericPairs b1594 || distinguishes (singletonReturnKey 10) b1594) = true := by
  rw [baseline1594, Bool.true_or]

def b1595 : Bucket := ([1465, 223, 577], [[6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1595 : b1595.2.all (fun w => decide (numericShortKey w = b1595.1)) = true := by decide +kernel

private theorem baseline1595 : (mixedCheck b1595 || distinguishes numericPairs b1595) = true := by
  rw [show mixedCheck b1595 = true from (numericMixedCheck_eq b1595).symm.trans (by decide +kernel : numericMixedCheck b1595 = true), Bool.true_or]

private theorem pass1595 : (mixedCheck b1595 || distinguishes numericPairs b1595 || distinguishes (singletonReturnKey 10) b1595) = true := by
  rw [baseline1595, Bool.true_or]

def b1596 : Bucket := ([1465, 230, 598], [[7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1596 : b1596.2.all (fun w => decide (numericShortKey w = b1596.1)) = true := by decide +kernel

private theorem baseline1596 : (mixedCheck b1596 || distinguishes numericPairs b1596) = true := by
  rw [show mixedCheck b1596 = true from (numericMixedCheck_eq b1596).symm.trans (by decide +kernel : numericMixedCheck b1596 = true), Bool.true_or]

private theorem pass1596 : (mixedCheck b1596 || distinguishes numericPairs b1596 || distinguishes (singletonReturnKey 10) b1596) = true := by
  rw [baseline1596, Bool.true_or]

def b1597 : Bucket := ([1466, 218, 554], [[6, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1597 : b1597.2.all (fun w => decide (numericShortKey w = b1597.1)) = true := by decide +kernel

private theorem baseline1597 : (mixedCheck b1597 || distinguishes numericPairs b1597) = true := by
  rw [show mixedCheck b1597 = true from (numericMixedCheck_eq b1597).symm.trans (by decide +kernel : numericMixedCheck b1597 = true), Bool.true_or]

private theorem pass1597 : (mixedCheck b1597 || distinguishes numericPairs b1597 || distinguishes (singletonReturnKey 10) b1597) = true := by
  rw [baseline1597, Bool.true_or]

def b1598 : Bucket := ([1466, 236, 650], [[10, 6, 2, 2, 2, 2, 2, 1, 1, 1], [10, 7, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1598 : b1598.2.all (fun w => decide (numericShortKey w = b1598.1)) = true := by decide +kernel

private theorem baseline1598 : (mixedCheck b1598 || distinguishes numericPairs b1598) = true := by
  rw [show mixedCheck b1598 = true from (numericMixedCheck_eq b1598).symm.trans (by decide +kernel : numericMixedCheck b1598 = true), Bool.true_or]

private theorem pass1598 : (mixedCheck b1598 || distinguishes numericPairs b1598 || distinguishes (singletonReturnKey 10) b1598) = true := by
  rw [baseline1598, Bool.true_or]

def b1599 : Bucket := ([1467, 233, 617], [[8, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1599 : b1599.2.all (fun w => decide (numericShortKey w = b1599.1)) = true := by decide +kernel

private theorem baseline1599 : (mixedCheck b1599 || distinguishes numericPairs b1599) = true := by
  rw [show mixedCheck b1599 = true from (numericMixedCheck_eq b1599).symm.trans (by decide +kernel : numericMixedCheck b1599 = true), Bool.true_or]

private theorem pass1599 : (mixedCheck b1599 || distinguishes numericPairs b1599 || distinguishes (singletonReturnKey 10) b1599) = true := by
  rw [baseline1599, Bool.true_or]

def chunk24 : List Bucket := [b1536, b1537, b1538, b1539, b1540, b1541, b1542, b1543, b1544, b1545, b1546, b1547, b1548, b1549, b1550, b1551, b1552, b1553, b1554, b1555, b1556, b1557, b1558, b1559, b1560, b1561, b1562, b1563, b1564, b1565, b1566, b1567, b1568, b1569, b1570, b1571, b1572, b1573, b1574, b1575, b1576, b1577, b1578, b1579, b1580, b1581, b1582, b1583, b1584, b1585, b1586, b1587, b1588, b1589, b1590, b1591, b1592, b1593, b1594, b1595, b1596, b1597, b1598, b1599]

theorem chunk24_checks : chunk24.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk24, List.all_cons, List.all_nil, Bool.true_and, pass1536, pass1537, pass1538, pass1539, pass1540, pass1541, pass1542, pass1543, pass1544, pass1545, pass1546, pass1547, pass1548, pass1549, pass1550, pass1551, pass1552, pass1553, pass1554, pass1555, pass1556, pass1557, pass1558, pass1559, pass1560, pass1561, pass1562, pass1563, pass1564, pass1565, pass1566, pass1567, pass1568, pass1569, pass1570, pass1571, pass1572, pass1573, pass1574, pass1575, pass1576, pass1577, pass1578, pass1579, pass1580, pass1581, pass1582, pass1583, pass1584, pass1585, pass1586, pass1587, pass1588, pass1589, pass1590, pass1591, pass1592, pass1593, pass1594, pass1595, pass1596, pass1597, pass1598, pass1599]

theorem chunk24_keys : chunk24.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk24, List.all_cons, List.all_nil, Bool.true_and, hs1536, hs1537, hs1538, hs1539, hs1540, hs1541, hs1542, hs1543, hs1544, hs1545, hs1546, hs1547, hs1548, hs1549, hs1550, hs1551, hs1552, hs1553, hs1554, hs1555, hs1556, hs1557, hs1558, hs1559, hs1560, hs1561, hs1562, hs1563, hs1564, hs1565, hs1566, hs1567, hs1568, hs1569, hs1570, hs1571, hs1572, hs1573, hs1574, hs1575, hs1576, hs1577, hs1578, hs1579, hs1580, hs1581, hs1582, hs1583, hs1584, hs1585, hs1586, hs1587, hs1588, hs1589, hs1590, hs1591, hs1592, hs1593, hs1594, hs1595, hs1596, hs1597, hs1598, hs1599]

end AllDiagrams.NumericCompact29
