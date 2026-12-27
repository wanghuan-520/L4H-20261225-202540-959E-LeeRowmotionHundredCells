import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1600 : Bucket := ([1469, 215, 561], [[7, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1600 : b1600.2.all (fun w => decide (numericShortKey w = b1600.1)) = true := by decide +kernel

private theorem baseline1600 : (mixedCheck b1600 || distinguishes numericPairs b1600) = true := by
  rw [show mixedCheck b1600 = true from (numericMixedCheck_eq b1600).symm.trans (by decide +kernel : numericMixedCheck b1600 = true), Bool.true_or]

private theorem pass1600 : (mixedCheck b1600 || distinguishes numericPairs b1600 || distinguishes (singletonReturnKey 10) b1600) = true := by
  rw [baseline1600, Bool.true_or]

def b1601 : Bucket := ([1469, 228, 593], [[7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1601 : b1601.2.all (fun w => decide (numericShortKey w = b1601.1)) = true := by decide +kernel

private theorem baseline1601 : (mixedCheck b1601 || distinguishes numericPairs b1601) = true := by
  rw [show mixedCheck b1601 = true from (numericMixedCheck_eq b1601).symm.trans (by decide +kernel : numericMixedCheck b1601 = true), Bool.true_or]

private theorem pass1601 : (mixedCheck b1601 || distinguishes numericPairs b1601 || distinguishes (singletonReturnKey 10) b1601) = true := by
  rw [baseline1601, Bool.true_or]

def b1602 : Bucket := ([1469, 232, 619], [[8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1602 : b1602.2.all (fun w => decide (numericShortKey w = b1602.1)) = true := by decide +kernel

private theorem baseline1602 : (mixedCheck b1602 || distinguishes numericPairs b1602) = true := by
  rw [show mixedCheck b1602 = true from (numericMixedCheck_eq b1602).symm.trans (by decide +kernel : numericMixedCheck b1602 = true), Bool.true_or]

private theorem pass1602 : (mixedCheck b1602 || distinguishes numericPairs b1602 || distinguishes (singletonReturnKey 10) b1602) = true := by
  rw [baseline1602, Bool.true_or]

def b1603 : Bucket := ([1470, 216, 560], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1603 : b1603.2.all (fun w => decide (numericShortKey w = b1603.1)) = true := by decide +kernel

private theorem baseline1603 : (mixedCheck b1603 || distinguishes numericPairs b1603) = true := by
  rw [show mixedCheck b1603 = true from (numericMixedCheck_eq b1603).symm.trans (by decide +kernel : numericMixedCheck b1603 = true), Bool.true_or]

private theorem pass1603 : (mixedCheck b1603 || distinguishes numericPairs b1603 || distinguishes (singletonReturnKey 10) b1603) = true := by
  rw [baseline1603, Bool.true_or]

def b1604 : Bucket := ([1470, 218, 555], [[7, 6, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1604 : b1604.2.all (fun w => decide (numericShortKey w = b1604.1)) = true := by decide +kernel

private theorem baseline1604 : (mixedCheck b1604 || distinguishes numericPairs b1604) = true := by
  rw [show mixedCheck b1604 = true from (numericMixedCheck_eq b1604).symm.trans (by decide +kernel : numericMixedCheck b1604 = true), Bool.true_or]

private theorem pass1604 : (mixedCheck b1604 || distinguishes numericPairs b1604 || distinguishes (singletonReturnKey 10) b1604) = true := by
  rw [baseline1604, Bool.true_or]

def b1605 : Bucket := ([1470, 225, 590], [[9, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1605 : b1605.2.all (fun w => decide (numericShortKey w = b1605.1)) = true := by decide +kernel

private theorem baseline1605 : (mixedCheck b1605 || distinguishes numericPairs b1605) = true := by
  rw [show mixedCheck b1605 = true from (numericMixedCheck_eq b1605).symm.trans (by decide +kernel : numericMixedCheck b1605 = true), Bool.true_or]

private theorem pass1605 : (mixedCheck b1605 || distinguishes numericPairs b1605 || distinguishes (singletonReturnKey 10) b1605) = true := by
  rw [baseline1605, Bool.true_or]

def b1606 : Bucket := ([1470, 228, 607], [[7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1606 : b1606.2.all (fun w => decide (numericShortKey w = b1606.1)) = true := by decide +kernel

private theorem baseline1606 : (mixedCheck b1606 || distinguishes numericPairs b1606) = true := by
  rw [show mixedCheck b1606 = true from (numericMixedCheck_eq b1606).symm.trans (by decide +kernel : numericMixedCheck b1606 = true), Bool.true_or]

private theorem pass1606 : (mixedCheck b1606 || distinguishes numericPairs b1606 || distinguishes (singletonReturnKey 10) b1606) = true := by
  rw [baseline1606, Bool.true_or]

def b1607 : Bucket := ([1471, 209, 530], [[6, 5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs1607 : b1607.2.all (fun w => decide (numericShortKey w = b1607.1)) = true := by decide +kernel

private theorem baseline1607 : (mixedCheck b1607 || distinguishes numericPairs b1607) = true := by
  rw [show mixedCheck b1607 = true from (numericMixedCheck_eq b1607).symm.trans (by decide +kernel : numericMixedCheck b1607 = true), Bool.true_or]

private theorem pass1607 : (mixedCheck b1607 || distinguishes numericPairs b1607 || distinguishes (singletonReturnKey 10) b1607) = true := by
  rw [baseline1607, Bool.true_or]

def b1608 : Bucket := ([1471, 213, 545], [[7, 7, 6, 3, 3, 1, 1, 1]])

private theorem hs1608 : b1608.2.all (fun w => decide (numericShortKey w = b1608.1)) = true := by decide +kernel

private theorem baseline1608 : (mixedCheck b1608 || distinguishes numericPairs b1608) = true := by
  rw [show mixedCheck b1608 = true from (numericMixedCheck_eq b1608).symm.trans (by decide +kernel : numericMixedCheck b1608 = true), Bool.true_or]

private theorem pass1608 : (mixedCheck b1608 || distinguishes numericPairs b1608 || distinguishes (singletonReturnKey 10) b1608) = true := by
  rw [baseline1608, Bool.true_or]

def b1609 : Bucket := ([1471, 215, 564], [[7, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1609 : b1609.2.all (fun w => decide (numericShortKey w = b1609.1)) = true := by decide +kernel

private theorem baseline1609 : (mixedCheck b1609 || distinguishes numericPairs b1609) = true := by
  rw [show mixedCheck b1609 = true from (numericMixedCheck_eq b1609).symm.trans (by decide +kernel : numericMixedCheck b1609 = true), Bool.true_or]

private theorem pass1609 : (mixedCheck b1609 || distinguishes numericPairs b1609 || distinguishes (singletonReturnKey 10) b1609) = true := by
  rw [baseline1609, Bool.true_or]

def b1610 : Bucket := ([1471, 239, 662], [[10, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1610 : b1610.2.all (fun w => decide (numericShortKey w = b1610.1)) = true := by decide +kernel

private theorem baseline1610 : (mixedCheck b1610 || distinguishes numericPairs b1610) = true := by
  rw [show mixedCheck b1610 = true from (numericMixedCheck_eq b1610).symm.trans (by decide +kernel : numericMixedCheck b1610 = true), Bool.true_or]

private theorem pass1610 : (mixedCheck b1610 || distinguishes numericPairs b1610 || distinguishes (singletonReturnKey 10) b1610) = true := by
  rw [baseline1610, Bool.true_or]

def b1611 : Bucket := ([1472, 219, 576], [[6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1611 : b1611.2.all (fun w => decide (numericShortKey w = b1611.1)) = true := by decide +kernel

private theorem baseline1611 : (mixedCheck b1611 || distinguishes numericPairs b1611) = true := by
  rw [show mixedCheck b1611 = true from (numericMixedCheck_eq b1611).symm.trans (by decide +kernel : numericMixedCheck b1611 = true), Bool.true_or]

private theorem pass1611 : (mixedCheck b1611 || distinguishes numericPairs b1611 || distinguishes (singletonReturnKey 10) b1611) = true := by
  rw [baseline1611, Bool.true_or]

def b1612 : Bucket := ([1473, 210, 532], [[7, 5, 5, 5, 2, 2, 2, 1]])

private theorem hs1612 : b1612.2.all (fun w => decide (numericShortKey w = b1612.1)) = true := by decide +kernel

private theorem baseline1612 : (mixedCheck b1612 || distinguishes numericPairs b1612) = true := by
  rw [show mixedCheck b1612 = true from (numericMixedCheck_eq b1612).symm.trans (by decide +kernel : numericMixedCheck b1612 = true), Bool.true_or]

private theorem pass1612 : (mixedCheck b1612 || distinguishes numericPairs b1612 || distinguishes (singletonReturnKey 10) b1612) = true := by
  rw [baseline1612, Bool.true_or]

def b1613 : Bucket := ([1473, 212, 544], [[6, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs1613 : b1613.2.all (fun w => decide (numericShortKey w = b1613.1)) = true := by decide +kernel

private theorem baseline1613 : (mixedCheck b1613 || distinguishes numericPairs b1613) = true := by
  rw [show mixedCheck b1613 = true from (numericMixedCheck_eq b1613).symm.trans (by decide +kernel : numericMixedCheck b1613 = true), Bool.true_or]

private theorem pass1613 : (mixedCheck b1613 || distinguishes numericPairs b1613 || distinguishes (singletonReturnKey 10) b1613) = true := by
  rw [baseline1613, Bool.true_or]

def b1614 : Bucket := ([1473, 216, 546], [[6, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs1614 : b1614.2.all (fun w => decide (numericShortKey w = b1614.1)) = true := by decide +kernel

private theorem baseline1614 : (mixedCheck b1614 || distinguishes numericPairs b1614) = true := by
  rw [show mixedCheck b1614 = true from (numericMixedCheck_eq b1614).symm.trans (by decide +kernel : numericMixedCheck b1614 = true), Bool.true_or]

private theorem pass1614 : (mixedCheck b1614 || distinguishes numericPairs b1614 || distinguishes (singletonReturnKey 10) b1614) = true := by
  rw [baseline1614, Bool.true_or]

def b1615 : Bucket := ([1473, 217, 569], [[8, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1615 : b1615.2.all (fun w => decide (numericShortKey w = b1615.1)) = true := by decide +kernel

private theorem baseline1615 : (mixedCheck b1615 || distinguishes numericPairs b1615) = true := by
  rw [show mixedCheck b1615 = true from (numericMixedCheck_eq b1615).symm.trans (by decide +kernel : numericMixedCheck b1615 = true), Bool.true_or]

private theorem pass1615 : (mixedCheck b1615 || distinguishes numericPairs b1615 || distinguishes (singletonReturnKey 10) b1615) = true := by
  rw [baseline1615, Bool.true_or]

def b1616 : Bucket := ([1474, 219, 561], [[7, 6, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs1616 : b1616.2.all (fun w => decide (numericShortKey w = b1616.1)) = true := by decide +kernel

private theorem baseline1616 : (mixedCheck b1616 || distinguishes numericPairs b1616) = true := by
  rw [show mixedCheck b1616 = true from (numericMixedCheck_eq b1616).symm.trans (by decide +kernel : numericMixedCheck b1616 = true), Bool.true_or]

private theorem pass1616 : (mixedCheck b1616 || distinguishes numericPairs b1616 || distinguishes (singletonReturnKey 10) b1616) = true := by
  rw [baseline1616, Bool.true_or]

def b1617 : Bucket := ([1474, 222, 568], [[7, 7, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs1617 : b1617.2.all (fun w => decide (numericShortKey w = b1617.1)) = true := by decide +kernel

private theorem baseline1617 : (mixedCheck b1617 || distinguishes numericPairs b1617) = true := by
  rw [show mixedCheck b1617 = true from (numericMixedCheck_eq b1617).symm.trans (by decide +kernel : numericMixedCheck b1617 = true), Bool.true_or]

private theorem pass1617 : (mixedCheck b1617 || distinguishes numericPairs b1617 || distinguishes (singletonReturnKey 10) b1617) = true := by
  rw [baseline1617, Bool.true_or]

def b1618 : Bucket := ([1475, 220, 574], [[6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1618 : b1618.2.all (fun w => decide (numericShortKey w = b1618.1)) = true := by decide +kernel

private theorem baseline1618 : (mixedCheck b1618 || distinguishes numericPairs b1618) = true := by
  rw [show mixedCheck b1618 = true from (numericMixedCheck_eq b1618).symm.trans (by decide +kernel : numericMixedCheck b1618 = true), Bool.true_or]

private theorem pass1618 : (mixedCheck b1618 || distinguishes numericPairs b1618 || distinguishes (singletonReturnKey 10) b1618) = true := by
  rw [baseline1618, Bool.true_or]

def b1619 : Bucket := ([1475, 223, 581], [[9, 4, 3, 3, 2, 2, 2, 2, 2], [9, 9, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs1619 : b1619.2.all (fun w => decide (numericShortKey w = b1619.1)) = true := by decide +kernel

private theorem baseline1619 : (mixedCheck b1619 || distinguishes numericPairs b1619) = true := by
  rw [show mixedCheck b1619 = true from (numericMixedCheck_eq b1619).symm.trans (by decide +kernel : numericMixedCheck b1619 = true), Bool.true_or]

private theorem pass1619 : (mixedCheck b1619 || distinguishes numericPairs b1619 || distinguishes (singletonReturnKey 10) b1619) = true := by
  rw [baseline1619, Bool.true_or]

def b1620 : Bucket := ([1475, 225, 587], [[6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1620 : b1620.2.all (fun w => decide (numericShortKey w = b1620.1)) = true := by decide +kernel

private theorem baseline1620 : (mixedCheck b1620 || distinguishes numericPairs b1620) = true := by
  rw [show mixedCheck b1620 = true from (numericMixedCheck_eq b1620).symm.trans (by decide +kernel : numericMixedCheck b1620 = true), Bool.true_or]

private theorem pass1620 : (mixedCheck b1620 || distinguishes numericPairs b1620 || distinguishes (singletonReturnKey 10) b1620) = true := by
  rw [baseline1620, Bool.true_or]

def b1621 : Bucket := ([1476, 227, 603], [[7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1621 : b1621.2.all (fun w => decide (numericShortKey w = b1621.1)) = true := by decide +kernel

private theorem baseline1621 : (mixedCheck b1621 || distinguishes numericPairs b1621) = true := by
  rw [show mixedCheck b1621 = true from (numericMixedCheck_eq b1621).symm.trans (by decide +kernel : numericMixedCheck b1621 = true), Bool.true_or]

private theorem pass1621 : (mixedCheck b1621 || distinguishes numericPairs b1621 || distinguishes (singletonReturnKey 10) b1621) = true := by
  rw [baseline1621, Bool.true_or]

def b1622 : Bucket := ([1476, 239, 660], [[11, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1622 : b1622.2.all (fun w => decide (numericShortKey w = b1622.1)) = true := by decide +kernel

private theorem baseline1622 : (mixedCheck b1622 || distinguishes numericPairs b1622) = true := by
  rw [show mixedCheck b1622 = true from (numericMixedCheck_eq b1622).symm.trans (by decide +kernel : numericMixedCheck b1622 = true), Bool.true_or]

private theorem pass1622 : (mixedCheck b1622 || distinguishes numericPairs b1622 || distinguishes (singletonReturnKey 10) b1622) = true := by
  rw [baseline1622, Bool.true_or]

def b1623 : Bucket := ([1477, 222, 568], [[8, 6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1623 : b1623.2.all (fun w => decide (numericShortKey w = b1623.1)) = true := by decide +kernel

private theorem baseline1623 : (mixedCheck b1623 || distinguishes numericPairs b1623) = true := by
  rw [show mixedCheck b1623 = true from (numericMixedCheck_eq b1623).symm.trans (by decide +kernel : numericMixedCheck b1623 = true), Bool.true_or]

private theorem pass1623 : (mixedCheck b1623 || distinguishes numericPairs b1623 || distinguishes (singletonReturnKey 10) b1623) = true := by
  rw [baseline1623, Bool.true_or]

def b1624 : Bucket := ([1477, 235, 619], [[9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1624 : b1624.2.all (fun w => decide (numericShortKey w = b1624.1)) = true := by decide +kernel

private theorem baseline1624 : (mixedCheck b1624 || distinguishes numericPairs b1624) = true := by
  rw [show mixedCheck b1624 = true from (numericMixedCheck_eq b1624).symm.trans (by decide +kernel : numericMixedCheck b1624 = true), Bool.true_or]

private theorem pass1624 : (mixedCheck b1624 || distinguishes numericPairs b1624 || distinguishes (singletonReturnKey 10) b1624) = true := by
  rw [baseline1624, Bool.true_or]

def b1625 : Bucket := ([1478, 210, 529], [[6, 6, 5, 4, 3, 2, 2, 1]])

private theorem hs1625 : b1625.2.all (fun w => decide (numericShortKey w = b1625.1)) = true := by decide +kernel

private theorem baseline1625 : (mixedCheck b1625 || distinguishes numericPairs b1625) = true := by
  rw [show mixedCheck b1625 = true from (numericMixedCheck_eq b1625).symm.trans (by decide +kernel : numericMixedCheck b1625 = true), Bool.true_or]

private theorem pass1625 : (mixedCheck b1625 || distinguishes numericPairs b1625 || distinguishes (singletonReturnKey 10) b1625) = true := by
  rw [baseline1625, Bool.true_or]

def b1626 : Bucket := ([1478, 224, 576], [[7, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1626 : b1626.2.all (fun w => decide (numericShortKey w = b1626.1)) = true := by decide +kernel

private theorem baseline1626 : (mixedCheck b1626 || distinguishes numericPairs b1626) = true := by
  rw [show mixedCheck b1626 = true from (numericMixedCheck_eq b1626).symm.trans (by decide +kernel : numericMixedCheck b1626 = true), Bool.true_or]

private theorem pass1626 : (mixedCheck b1626 || distinguishes numericPairs b1626 || distinguishes (singletonReturnKey 10) b1626) = true := by
  rw [baseline1626, Bool.true_or]

def b1627 : Bucket := ([1478, 225, 593], [[6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1627 : b1627.2.all (fun w => decide (numericShortKey w = b1627.1)) = true := by decide +kernel

private theorem baseline1627 : (mixedCheck b1627 || distinguishes numericPairs b1627) = true := by
  rw [show mixedCheck b1627 = true from (numericMixedCheck_eq b1627).symm.trans (by decide +kernel : numericMixedCheck b1627 = true), Bool.true_or]

private theorem pass1627 : (mixedCheck b1627 || distinguishes numericPairs b1627 || distinguishes (singletonReturnKey 10) b1627) = true := by
  rw [baseline1627, Bool.true_or]

def b1628 : Bucket := ([1478, 226, 596], [[6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1628 : b1628.2.all (fun w => decide (numericShortKey w = b1628.1)) = true := by decide +kernel

private theorem baseline1628 : (mixedCheck b1628 || distinguishes numericPairs b1628) = true := by
  rw [show mixedCheck b1628 = true from (numericMixedCheck_eq b1628).symm.trans (by decide +kernel : numericMixedCheck b1628 = true), Bool.true_or]

private theorem pass1628 : (mixedCheck b1628 || distinguishes numericPairs b1628 || distinguishes (singletonReturnKey 10) b1628) = true := by
  rw [baseline1628, Bool.true_or]

def b1629 : Bucket := ([1479, 224, 579], [[6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1629 : b1629.2.all (fun w => decide (numericShortKey w = b1629.1)) = true := by decide +kernel

private theorem baseline1629 : (mixedCheck b1629 || distinguishes numericPairs b1629) = true := by
  rw [show mixedCheck b1629 = true from (numericMixedCheck_eq b1629).symm.trans (by decide +kernel : numericMixedCheck b1629 = true), Bool.true_or]

private theorem pass1629 : (mixedCheck b1629 || distinguishes numericPairs b1629 || distinguishes (singletonReturnKey 10) b1629) = true := by
  rw [baseline1629, Bool.true_or]

def b1630 : Bucket := ([1479, 225, 579], [[6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1630 : b1630.2.all (fun w => decide (numericShortKey w = b1630.1)) = true := by decide +kernel

private theorem baseline1630 : (mixedCheck b1630 || distinguishes numericPairs b1630) = true := by
  rw [show mixedCheck b1630 = true from (numericMixedCheck_eq b1630).symm.trans (by decide +kernel : numericMixedCheck b1630 = true), Bool.true_or]

private theorem pass1630 : (mixedCheck b1630 || distinguishes numericPairs b1630 || distinguishes (singletonReturnKey 10) b1630) = true := by
  rw [baseline1630, Bool.true_or]

def b1631 : Bucket := ([1479, 227, 595], [[6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1631 : b1631.2.all (fun w => decide (numericShortKey w = b1631.1)) = true := by decide +kernel

private theorem baseline1631 : (mixedCheck b1631 || distinguishes numericPairs b1631) = true := by
  rw [show mixedCheck b1631 = true from (numericMixedCheck_eq b1631).symm.trans (by decide +kernel : numericMixedCheck b1631 = true), Bool.true_or]

private theorem pass1631 : (mixedCheck b1631 || distinguishes numericPairs b1631 || distinguishes (singletonReturnKey 10) b1631) = true := by
  rw [baseline1631, Bool.true_or]

def b1632 : Bucket := ([1480, 215, 555], [[7, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs1632 : b1632.2.all (fun w => decide (numericShortKey w = b1632.1)) = true := by decide +kernel

private theorem baseline1632 : (mixedCheck b1632 || distinguishes numericPairs b1632) = true := by
  rw [show mixedCheck b1632 = true from (numericMixedCheck_eq b1632).symm.trans (by decide +kernel : numericMixedCheck b1632 = true), Bool.true_or]

private theorem pass1632 : (mixedCheck b1632 || distinguishes numericPairs b1632 || distinguishes (singletonReturnKey 10) b1632) = true := by
  rw [baseline1632, Bool.true_or]

def b1633 : Bucket := ([1480, 222, 590], [[7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1633 : b1633.2.all (fun w => decide (numericShortKey w = b1633.1)) = true := by decide +kernel

private theorem baseline1633 : (mixedCheck b1633 || distinguishes numericPairs b1633) = true := by
  rw [show mixedCheck b1633 = true from (numericMixedCheck_eq b1633).symm.trans (by decide +kernel : numericMixedCheck b1633 = true), Bool.true_or]

private theorem pass1633 : (mixedCheck b1633 || distinguishes numericPairs b1633 || distinguishes (singletonReturnKey 10) b1633) = true := by
  rw [baseline1633, Bool.true_or]

def b1634 : Bucket := ([1481, 230, 596], [[7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1634 : b1634.2.all (fun w => decide (numericShortKey w = b1634.1)) = true := by decide +kernel

private theorem baseline1634 : (mixedCheck b1634 || distinguishes numericPairs b1634) = true := by
  rw [show mixedCheck b1634 = true from (numericMixedCheck_eq b1634).symm.trans (by decide +kernel : numericMixedCheck b1634 = true), Bool.true_or]

private theorem pass1634 : (mixedCheck b1634 || distinguishes numericPairs b1634 || distinguishes (singletonReturnKey 10) b1634) = true := by
  rw [baseline1634, Bool.true_or]

def b1635 : Bucket := ([1482, 228, 604], [[7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1635 : b1635.2.all (fun w => decide (numericShortKey w = b1635.1)) = true := by decide +kernel

private theorem baseline1635 : (mixedCheck b1635 || distinguishes numericPairs b1635) = true := by
  rw [show mixedCheck b1635 = true from (numericMixedCheck_eq b1635).symm.trans (by decide +kernel : numericMixedCheck b1635 = true), Bool.true_or]

private theorem pass1635 : (mixedCheck b1635 || distinguishes numericPairs b1635 || distinguishes (singletonReturnKey 10) b1635) = true := by
  rw [baseline1635, Bool.true_or]

def b1636 : Bucket := ([1482, 240, 666], [[11, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1], [11, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1636 : b1636.2.all (fun w => decide (numericShortKey w = b1636.1)) = true := by decide +kernel

private theorem baseline1636 : (mixedCheck b1636 || distinguishes numericPairs b1636) = true := by
  rw [show mixedCheck b1636 = true from (numericMixedCheck_eq b1636).symm.trans (by decide +kernel : numericMixedCheck b1636 = true), Bool.true_or]

private theorem pass1636 : (mixedCheck b1636 || distinguishes numericPairs b1636 || distinguishes (singletonReturnKey 10) b1636) = true := by
  rw [baseline1636, Bool.true_or]

def b1637 : Bucket := ([1484, 220, 578], [[6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1637 : b1637.2.all (fun w => decide (numericShortKey w = b1637.1)) = true := by decide +kernel

private theorem baseline1637 : (mixedCheck b1637 || distinguishes numericPairs b1637) = true := by
  rw [show mixedCheck b1637 = true from (numericMixedCheck_eq b1637).symm.trans (by decide +kernel : numericMixedCheck b1637 = true), Bool.true_or]

private theorem pass1637 : (mixedCheck b1637 || distinguishes numericPairs b1637 || distinguishes (singletonReturnKey 10) b1637) = true := by
  rw [baseline1637, Bool.true_or]

def b1638 : Bucket := ([1485, 225, 575], [[6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1638 : b1638.2.all (fun w => decide (numericShortKey w = b1638.1)) = true := by decide +kernel

private theorem baseline1638 : (mixedCheck b1638 || distinguishes numericPairs b1638) = true := by
  rw [show mixedCheck b1638 = true from (numericMixedCheck_eq b1638).symm.trans (by decide +kernel : numericMixedCheck b1638 = true), Bool.true_or]

private theorem pass1638 : (mixedCheck b1638 || distinguishes numericPairs b1638 || distinguishes (singletonReturnKey 10) b1638) = true := by
  rw [baseline1638, Bool.true_or]

def b1639 : Bucket := ([1487, 217, 571], [[6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1639 : b1639.2.all (fun w => decide (numericShortKey w = b1639.1)) = true := by decide +kernel

private theorem baseline1639 : (mixedCheck b1639 || distinguishes numericPairs b1639) = true := by
  rw [show mixedCheck b1639 = true from (numericMixedCheck_eq b1639).symm.trans (by decide +kernel : numericMixedCheck b1639 = true), Bool.true_or]

private theorem pass1639 : (mixedCheck b1639 || distinguishes numericPairs b1639 || distinguishes (singletonReturnKey 10) b1639) = true := by
  rw [baseline1639, Bool.true_or]

def b1640 : Bucket := ([1487, 222, 585], [[6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1640 : b1640.2.all (fun w => decide (numericShortKey w = b1640.1)) = true := by decide +kernel

private theorem baseline1640 : (mixedCheck b1640 || distinguishes numericPairs b1640) = true := by
  rw [show mixedCheck b1640 = true from (numericMixedCheck_eq b1640).symm.trans (by decide +kernel : numericMixedCheck b1640 = true), Bool.true_or]

private theorem pass1640 : (mixedCheck b1640 || distinguishes numericPairs b1640 || distinguishes (singletonReturnKey 10) b1640) = true := by
  rw [baseline1640, Bool.true_or]

def b1641 : Bucket := ([1487, 223, 593], [[8, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1641 : b1641.2.all (fun w => decide (numericShortKey w = b1641.1)) = true := by decide +kernel

private theorem baseline1641 : (mixedCheck b1641 || distinguishes numericPairs b1641) = true := by
  rw [show mixedCheck b1641 = true from (numericMixedCheck_eq b1641).symm.trans (by decide +kernel : numericMixedCheck b1641 = true), Bool.true_or]

private theorem pass1641 : (mixedCheck b1641 || distinguishes numericPairs b1641 || distinguishes (singletonReturnKey 10) b1641) = true := by
  rw [baseline1641, Bool.true_or]

def b1642 : Bucket := ([1487, 228, 613], [[8, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1642 : b1642.2.all (fun w => decide (numericShortKey w = b1642.1)) = true := by decide +kernel

private theorem baseline1642 : (mixedCheck b1642 || distinguishes numericPairs b1642) = true := by
  rw [show mixedCheck b1642 = true from (numericMixedCheck_eq b1642).symm.trans (by decide +kernel : numericMixedCheck b1642 = true), Bool.true_or]

private theorem pass1642 : (mixedCheck b1642 || distinguishes numericPairs b1642 || distinguishes (singletonReturnKey 10) b1642) = true := by
  rw [baseline1642, Bool.true_or]

def b1643 : Bucket := ([1488, 212, 550], [[7, 5, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs1643 : b1643.2.all (fun w => decide (numericShortKey w = b1643.1)) = true := by decide +kernel

private theorem baseline1643 : (mixedCheck b1643 || distinguishes numericPairs b1643) = true := by
  rw [show mixedCheck b1643 = true from (numericMixedCheck_eq b1643).symm.trans (by decide +kernel : numericMixedCheck b1643 = true), Bool.true_or]

private theorem pass1643 : (mixedCheck b1643 || distinguishes numericPairs b1643 || distinguishes (singletonReturnKey 10) b1643) = true := by
  rw [baseline1643, Bool.true_or]

def b1644 : Bucket := ([1488, 234, 625], [[8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1644 : b1644.2.all (fun w => decide (numericShortKey w = b1644.1)) = true := by decide +kernel

private theorem baseline1644 : (mixedCheck b1644 || distinguishes numericPairs b1644) = true := by
  rw [show mixedCheck b1644 = true from (numericMixedCheck_eq b1644).symm.trans (by decide +kernel : numericMixedCheck b1644 = true), Bool.true_or]

private theorem pass1644 : (mixedCheck b1644 || distinguishes numericPairs b1644 || distinguishes (singletonReturnKey 10) b1644) = true := by
  rw [baseline1644, Bool.true_or]

def b1645 : Bucket := ([1490, 212, 552], [[7, 5, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs1645 : b1645.2.all (fun w => decide (numericShortKey w = b1645.1)) = true := by decide +kernel

private theorem baseline1645 : (mixedCheck b1645 || distinguishes numericPairs b1645) = true := by
  rw [show mixedCheck b1645 = true from (numericMixedCheck_eq b1645).symm.trans (by decide +kernel : numericMixedCheck b1645 = true), Bool.true_or]

private theorem pass1645 : (mixedCheck b1645 || distinguishes numericPairs b1645 || distinguishes (singletonReturnKey 10) b1645) = true := by
  rw [baseline1645, Bool.true_or]

def b1646 : Bucket := ([1490, 219, 581], [[8, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs1646 : b1646.2.all (fun w => decide (numericShortKey w = b1646.1)) = true := by decide +kernel

private theorem baseline1646 : (mixedCheck b1646 || distinguishes numericPairs b1646) = true := by
  rw [show mixedCheck b1646 = true from (numericMixedCheck_eq b1646).symm.trans (by decide +kernel : numericMixedCheck b1646 = true), Bool.true_or]

private theorem pass1646 : (mixedCheck b1646 || distinguishes numericPairs b1646 || distinguishes (singletonReturnKey 10) b1646) = true := by
  rw [baseline1646, Bool.true_or]

def b1647 : Bucket := ([1491, 206, 526], [[7, 5, 4, 4, 4, 3, 1, 1]])

private theorem hs1647 : b1647.2.all (fun w => decide (numericShortKey w = b1647.1)) = true := by decide +kernel

private theorem baseline1647 : (mixedCheck b1647 || distinguishes numericPairs b1647) = true := by
  rw [show mixedCheck b1647 = true from (numericMixedCheck_eq b1647).symm.trans (by decide +kernel : numericMixedCheck b1647 = true), Bool.true_or]

private theorem pass1647 : (mixedCheck b1647 || distinguishes numericPairs b1647 || distinguishes (singletonReturnKey 10) b1647) = true := by
  rw [baseline1647, Bool.true_or]

def b1648 : Bucket := ([1491, 228, 601], [[7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1648 : b1648.2.all (fun w => decide (numericShortKey w = b1648.1)) = true := by decide +kernel

private theorem baseline1648 : (mixedCheck b1648 || distinguishes numericPairs b1648) = true := by
  rw [show mixedCheck b1648 = true from (numericMixedCheck_eq b1648).symm.trans (by decide +kernel : numericMixedCheck b1648 = true), Bool.true_or]

private theorem pass1648 : (mixedCheck b1648 || distinguishes numericPairs b1648 || distinguishes (singletonReturnKey 10) b1648) = true := by
  rw [baseline1648, Bool.true_or]

def b1649 : Bucket := ([1492, 222, 583], [[6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1649 : b1649.2.all (fun w => decide (numericShortKey w = b1649.1)) = true := by decide +kernel

private theorem baseline1649 : (mixedCheck b1649 || distinguishes numericPairs b1649) = true := by
  rw [show mixedCheck b1649 = true from (numericMixedCheck_eq b1649).symm.trans (by decide +kernel : numericMixedCheck b1649 = true), Bool.true_or]

private theorem pass1649 : (mixedCheck b1649 || distinguishes numericPairs b1649 || distinguishes (singletonReturnKey 10) b1649) = true := by
  rw [baseline1649, Bool.true_or]

def b1650 : Bucket := ([1493, 207, 524], [[7, 5, 4, 3, 3, 3, 3, 1]])

private theorem hs1650 : b1650.2.all (fun w => decide (numericShortKey w = b1650.1)) = true := by decide +kernel

private theorem baseline1650 : (mixedCheck b1650 || distinguishes numericPairs b1650) = true := by
  rw [show mixedCheck b1650 = true from (numericMixedCheck_eq b1650).symm.trans (by decide +kernel : numericMixedCheck b1650 = true), Bool.true_or]

private theorem pass1650 : (mixedCheck b1650 || distinguishes numericPairs b1650 || distinguishes (singletonReturnKey 10) b1650) = true := by
  rw [baseline1650, Bool.true_or]

def b1651 : Bucket := ([1493, 215, 567], [[7, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1651 : b1651.2.all (fun w => decide (numericShortKey w = b1651.1)) = true := by decide +kernel

private theorem baseline1651 : (mixedCheck b1651 || distinguishes numericPairs b1651) = true := by
  rw [show mixedCheck b1651 = true from (numericMixedCheck_eq b1651).symm.trans (by decide +kernel : numericMixedCheck b1651 = true), Bool.true_or]

private theorem pass1651 : (mixedCheck b1651 || distinguishes numericPairs b1651 || distinguishes (singletonReturnKey 10) b1651) = true := by
  rw [baseline1651, Bool.true_or]

def b1652 : Bucket := ([1493, 227, 587], [[6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1652 : b1652.2.all (fun w => decide (numericShortKey w = b1652.1)) = true := by decide +kernel

private theorem baseline1652 : (mixedCheck b1652 || distinguishes numericPairs b1652) = true := by
  rw [show mixedCheck b1652 = true from (numericMixedCheck_eq b1652).symm.trans (by decide +kernel : numericMixedCheck b1652 = true), Bool.true_or]

private theorem pass1652 : (mixedCheck b1652 || distinguishes numericPairs b1652 || distinguishes (singletonReturnKey 10) b1652) = true := by
  rw [baseline1652, Bool.true_or]

def b1653 : Bucket := ([1494, 226, 606], [[7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1653 : b1653.2.all (fun w => decide (numericShortKey w = b1653.1)) = true := by decide +kernel

private theorem baseline1653 : (mixedCheck b1653 || distinguishes numericPairs b1653) = true := by
  rw [show mixedCheck b1653 = true from (numericMixedCheck_eq b1653).symm.trans (by decide +kernel : numericMixedCheck b1653 = true), Bool.true_or]

private theorem pass1653 : (mixedCheck b1653 || distinguishes numericPairs b1653 || distinguishes (singletonReturnKey 10) b1653) = true := by
  rw [baseline1653, Bool.true_or]

def b1654 : Bucket := ([1496, 224, 602], [[7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1654 : b1654.2.all (fun w => decide (numericShortKey w = b1654.1)) = true := by decide +kernel

private theorem baseline1654 : (mixedCheck b1654 || distinguishes numericPairs b1654) = true := by
  rw [show mixedCheck b1654 = true from (numericMixedCheck_eq b1654).symm.trans (by decide +kernel : numericMixedCheck b1654 = true), Bool.true_or]

private theorem pass1654 : (mixedCheck b1654 || distinguishes numericPairs b1654 || distinguishes (singletonReturnKey 10) b1654) = true := by
  rw [baseline1654, Bool.true_or]

def b1655 : Bucket := ([1497, 208, 529], [[6, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs1655 : b1655.2.all (fun w => decide (numericShortKey w = b1655.1)) = true := by decide +kernel

private theorem baseline1655 : (mixedCheck b1655 || distinguishes numericPairs b1655) = true := by
  rw [show mixedCheck b1655 = true from (numericMixedCheck_eq b1655).symm.trans (by decide +kernel : numericMixedCheck b1655 = true), Bool.true_or]

private theorem pass1655 : (mixedCheck b1655 || distinguishes numericPairs b1655 || distinguishes (singletonReturnKey 10) b1655) = true := by
  rw [baseline1655, Bool.true_or]

def b1656 : Bucket := ([1499, 213, 557], [[7, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs1656 : b1656.2.all (fun w => decide (numericShortKey w = b1656.1)) = true := by decide +kernel

private theorem baseline1656 : (mixedCheck b1656 || distinguishes numericPairs b1656) = true := by
  rw [show mixedCheck b1656 = true from (numericMixedCheck_eq b1656).symm.trans (by decide +kernel : numericMixedCheck b1656 = true), Bool.true_or]

private theorem pass1656 : (mixedCheck b1656 || distinguishes numericPairs b1656 || distinguishes (singletonReturnKey 10) b1656) = true := by
  rw [baseline1656, Bool.true_or]

def b1657 : Bucket := ([1499, 222, 581], [[6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1657 : b1657.2.all (fun w => decide (numericShortKey w = b1657.1)) = true := by decide +kernel

private theorem baseline1657 : (mixedCheck b1657 || distinguishes numericPairs b1657) = true := by
  rw [show mixedCheck b1657 = true from (numericMixedCheck_eq b1657).symm.trans (by decide +kernel : numericMixedCheck b1657 = true), Bool.true_or]

private theorem pass1657 : (mixedCheck b1657 || distinguishes numericPairs b1657 || distinguishes (singletonReturnKey 10) b1657) = true := by
  rw [baseline1657, Bool.true_or]

def b1658 : Bucket := ([1499, 231, 625], [[8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1658 : b1658.2.all (fun w => decide (numericShortKey w = b1658.1)) = true := by decide +kernel

private theorem baseline1658 : (mixedCheck b1658 || distinguishes numericPairs b1658) = true := by
  rw [show mixedCheck b1658 = true from (numericMixedCheck_eq b1658).symm.trans (by decide +kernel : numericMixedCheck b1658 = true), Bool.true_or]

private theorem pass1658 : (mixedCheck b1658 || distinguishes numericPairs b1658 || distinguishes (singletonReturnKey 10) b1658) = true := by
  rw [baseline1658, Bool.true_or]

def b1659 : Bucket := ([1500, 205, 515], [[7, 6, 5, 4, 4, 2, 1], [7, 6, 5, 5, 3, 2, 1]])

private theorem hs1659 : b1659.2.all (fun w => decide (numericShortKey w = b1659.1)) = true := by decide +kernel

private theorem baseline1659 : (mixedCheck b1659 || distinguishes numericPairs b1659) = true := by
  rw [show mixedCheck b1659 = true from (numericMixedCheck_eq b1659).symm.trans (by decide +kernel : numericMixedCheck b1659 = true), Bool.true_or]

private theorem pass1659 : (mixedCheck b1659 || distinguishes numericPairs b1659 || distinguishes (singletonReturnKey 10) b1659) = true := by
  rw [baseline1659, Bool.true_or]

def b1660 : Bucket := ([1503, 214, 546], [[7, 5, 5, 4, 2, 2, 2, 2]])

private theorem hs1660 : b1660.2.all (fun w => decide (numericShortKey w = b1660.1)) = true := by decide +kernel

private theorem baseline1660 : (mixedCheck b1660 || distinguishes numericPairs b1660) = true := by
  rw [show mixedCheck b1660 = true from (numericMixedCheck_eq b1660).symm.trans (by decide +kernel : numericMixedCheck b1660 = true), Bool.true_or]

private theorem pass1660 : (mixedCheck b1660 || distinguishes numericPairs b1660 || distinguishes (singletonReturnKey 10) b1660) = true := by
  rw [baseline1660, Bool.true_or]

def b1661 : Bucket := ([1503, 225, 590], [[6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1661 : b1661.2.all (fun w => decide (numericShortKey w = b1661.1)) = true := by decide +kernel

private theorem baseline1661 : (mixedCheck b1661 || distinguishes numericPairs b1661) = true := by
  rw [show mixedCheck b1661 = true from (numericMixedCheck_eq b1661).symm.trans (by decide +kernel : numericMixedCheck b1661 = true), Bool.true_or]

private theorem pass1661 : (mixedCheck b1661 || distinguishes numericPairs b1661 || distinguishes (singletonReturnKey 10) b1661) = true := by
  rw [baseline1661, Bool.true_or]

def b1662 : Bucket := ([1504, 222, 572], [[7, 7, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1662 : b1662.2.all (fun w => decide (numericShortKey w = b1662.1)) = true := by decide +kernel

private theorem baseline1662 : (mixedCheck b1662 || distinguishes numericPairs b1662) = true := by
  rw [show mixedCheck b1662 = true from (numericMixedCheck_eq b1662).symm.trans (by decide +kernel : numericMixedCheck b1662 = true), Bool.true_or]

private theorem pass1662 : (mixedCheck b1662 || distinguishes numericPairs b1662 || distinguishes (singletonReturnKey 10) b1662) = true := by
  rw [baseline1662, Bool.true_or]

def b1663 : Bucket := ([1504, 232, 610], [[9, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1663 : b1663.2.all (fun w => decide (numericShortKey w = b1663.1)) = true := by decide +kernel

private theorem baseline1663 : (mixedCheck b1663 || distinguishes numericPairs b1663) = true := by
  rw [show mixedCheck b1663 = true from (numericMixedCheck_eq b1663).symm.trans (by decide +kernel : numericMixedCheck b1663 = true), Bool.true_or]

private theorem pass1663 : (mixedCheck b1663 || distinguishes numericPairs b1663 || distinguishes (singletonReturnKey 10) b1663) = true := by
  rw [baseline1663, Bool.true_or]

def chunk25 : List Bucket := [b1600, b1601, b1602, b1603, b1604, b1605, b1606, b1607, b1608, b1609, b1610, b1611, b1612, b1613, b1614, b1615, b1616, b1617, b1618, b1619, b1620, b1621, b1622, b1623, b1624, b1625, b1626, b1627, b1628, b1629, b1630, b1631, b1632, b1633, b1634, b1635, b1636, b1637, b1638, b1639, b1640, b1641, b1642, b1643, b1644, b1645, b1646, b1647, b1648, b1649, b1650, b1651, b1652, b1653, b1654, b1655, b1656, b1657, b1658, b1659, b1660, b1661, b1662, b1663]

theorem chunk25_checks : chunk25.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk25, List.all_cons, List.all_nil, Bool.true_and, pass1600, pass1601, pass1602, pass1603, pass1604, pass1605, pass1606, pass1607, pass1608, pass1609, pass1610, pass1611, pass1612, pass1613, pass1614, pass1615, pass1616, pass1617, pass1618, pass1619, pass1620, pass1621, pass1622, pass1623, pass1624, pass1625, pass1626, pass1627, pass1628, pass1629, pass1630, pass1631, pass1632, pass1633, pass1634, pass1635, pass1636, pass1637, pass1638, pass1639, pass1640, pass1641, pass1642, pass1643, pass1644, pass1645, pass1646, pass1647, pass1648, pass1649, pass1650, pass1651, pass1652, pass1653, pass1654, pass1655, pass1656, pass1657, pass1658, pass1659, pass1660, pass1661, pass1662, pass1663]

theorem chunk25_keys : chunk25.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk25, List.all_cons, List.all_nil, Bool.true_and, hs1600, hs1601, hs1602, hs1603, hs1604, hs1605, hs1606, hs1607, hs1608, hs1609, hs1610, hs1611, hs1612, hs1613, hs1614, hs1615, hs1616, hs1617, hs1618, hs1619, hs1620, hs1621, hs1622, hs1623, hs1624, hs1625, hs1626, hs1627, hs1628, hs1629, hs1630, hs1631, hs1632, hs1633, hs1634, hs1635, hs1636, hs1637, hs1638, hs1639, hs1640, hs1641, hs1642, hs1643, hs1644, hs1645, hs1646, hs1647, hs1648, hs1649, hs1650, hs1651, hs1652, hs1653, hs1654, hs1655, hs1656, hs1657, hs1658, hs1659, hs1660, hs1661, hs1662, hs1663]

end AllDiagrams.NumericCompact29
