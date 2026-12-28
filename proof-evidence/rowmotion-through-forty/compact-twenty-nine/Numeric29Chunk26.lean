import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1664 : Bucket := ([1505, 220, 578], [[8, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs1664 : b1664.2.all (fun w => decide (numericShortKey w = b1664.1)) = true := by decide +kernel

private theorem baseline1664 : (mixedCheck b1664 || distinguishes numericPairs b1664) = true := by
  rw [show mixedCheck b1664 = true from (numericMixedCheck_eq b1664).symm.trans (by decide +kernel : numericMixedCheck b1664 = true), Bool.true_or]

private theorem pass1664 : (mixedCheck b1664 || distinguishes numericPairs b1664 || distinguishes (singletonReturnKey 10) b1664) = true := by
  rw [baseline1664, Bool.true_or]

def b1665 : Bucket := ([1506, 212, 546], [[7, 7, 6, 4, 2, 1, 1, 1]])

private theorem hs1665 : b1665.2.all (fun w => decide (numericShortKey w = b1665.1)) = true := by decide +kernel

private theorem baseline1665 : (mixedCheck b1665 || distinguishes numericPairs b1665) = true := by
  rw [show mixedCheck b1665 = true from (numericMixedCheck_eq b1665).symm.trans (by decide +kernel : numericMixedCheck b1665 = true), Bool.true_or]

private theorem pass1665 : (mixedCheck b1665 || distinguishes numericPairs b1665 || distinguishes (singletonReturnKey 10) b1665) = true := by
  rw [baseline1665, Bool.true_or]

def b1666 : Bucket := ([1507, 215, 564], [[6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1666 : b1666.2.all (fun w => decide (numericShortKey w = b1666.1)) = true := by decide +kernel

private theorem baseline1666 : (mixedCheck b1666 || distinguishes numericPairs b1666) = true := by
  rw [show mixedCheck b1666 = true from (numericMixedCheck_eq b1666).symm.trans (by decide +kernel : numericMixedCheck b1666 = true), Bool.true_or]

private theorem pass1666 : (mixedCheck b1666 || distinguishes numericPairs b1666 || distinguishes (singletonReturnKey 10) b1666) = true := by
  rw [baseline1666, Bool.true_or]

def b1667 : Bucket := ([1507, 217, 572], [[6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1667 : b1667.2.all (fun w => decide (numericShortKey w = b1667.1)) = true := by decide +kernel

private theorem baseline1667 : (mixedCheck b1667 || distinguishes numericPairs b1667) = true := by
  rw [show mixedCheck b1667 = true from (numericMixedCheck_eq b1667).symm.trans (by decide +kernel : numericMixedCheck b1667 = true), Bool.true_or]

private theorem pass1667 : (mixedCheck b1667 || distinguishes numericPairs b1667 || distinguishes (singletonReturnKey 10) b1667) = true := by
  rw [baseline1667, Bool.true_or]

def b1668 : Bucket := ([1507, 225, 596], [[6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1668 : b1668.2.all (fun w => decide (numericShortKey w = b1668.1)) = true := by decide +kernel

private theorem baseline1668 : (mixedCheck b1668 || distinguishes numericPairs b1668) = true := by
  rw [show mixedCheck b1668 = true from (numericMixedCheck_eq b1668).symm.trans (by decide +kernel : numericMixedCheck b1668 = true), Bool.true_or]

private theorem pass1668 : (mixedCheck b1668 || distinguishes numericPairs b1668 || distinguishes (singletonReturnKey 10) b1668) = true := by
  rw [baseline1668, Bool.true_or]

def b1669 : Bucket := ([1508, 229, 599], [[7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1669 : b1669.2.all (fun w => decide (numericShortKey w = b1669.1)) = true := by decide +kernel

private theorem baseline1669 : (mixedCheck b1669 || distinguishes numericPairs b1669) = true := by
  rw [show mixedCheck b1669 = true from (numericMixedCheck_eq b1669).symm.trans (by decide +kernel : numericMixedCheck b1669 = true), Bool.true_or]

private theorem pass1669 : (mixedCheck b1669 || distinguishes numericPairs b1669 || distinguishes (singletonReturnKey 10) b1669) = true := by
  rw [baseline1669, Bool.true_or]

def b1670 : Bucket := ([1509, 211, 539], [[6, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs1670 : b1670.2.all (fun w => decide (numericShortKey w = b1670.1)) = true := by decide +kernel

private theorem baseline1670 : (mixedCheck b1670 || distinguishes numericPairs b1670) = true := by
  rw [show mixedCheck b1670 = true from (numericMixedCheck_eq b1670).symm.trans (by decide +kernel : numericMixedCheck b1670 = true), Bool.true_or]

private theorem pass1670 : (mixedCheck b1670 || distinguishes numericPairs b1670 || distinguishes (singletonReturnKey 10) b1670) = true := by
  rw [baseline1670, Bool.true_or]

def b1671 : Bucket := ([1510, 225, 610], [[7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1671 : b1671.2.all (fun w => decide (numericShortKey w = b1671.1)) = true := by decide +kernel

private theorem baseline1671 : (mixedCheck b1671 || distinguishes numericPairs b1671) = true := by
  rw [show mixedCheck b1671 = true from (numericMixedCheck_eq b1671).symm.trans (by decide +kernel : numericMixedCheck b1671 = true), Bool.true_or]

private theorem pass1671 : (mixedCheck b1671 || distinguishes numericPairs b1671 || distinguishes (singletonReturnKey 10) b1671) = true := by
  rw [baseline1671, Bool.true_or]

def b1672 : Bucket := ([1510, 231, 622], [[8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1672 : b1672.2.all (fun w => decide (numericShortKey w = b1672.1)) = true := by decide +kernel

private theorem baseline1672 : (mixedCheck b1672 || distinguishes numericPairs b1672) = true := by
  rw [show mixedCheck b1672 = true from (numericMixedCheck_eq b1672).symm.trans (by decide +kernel : numericMixedCheck b1672 = true), Bool.true_or]

private theorem pass1672 : (mixedCheck b1672 || distinguishes numericPairs b1672 || distinguishes (singletonReturnKey 10) b1672) = true := by
  rw [baseline1672, Bool.true_or]

def b1673 : Bucket := ([1511, 215, 557], [[6, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1673 : b1673.2.all (fun w => decide (numericShortKey w = b1673.1)) = true := by decide +kernel

private theorem baseline1673 : (mixedCheck b1673 || distinguishes numericPairs b1673) = true := by
  rw [show mixedCheck b1673 = true from (numericMixedCheck_eq b1673).symm.trans (by decide +kernel : numericMixedCheck b1673 = true), Bool.true_or]

private theorem pass1673 : (mixedCheck b1673 || distinguishes numericPairs b1673 || distinguishes (singletonReturnKey 10) b1673) = true := by
  rw [baseline1673, Bool.true_or]

def b1674 : Bucket := ([1511, 239, 670], [[10, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1674 : b1674.2.all (fun w => decide (numericShortKey w = b1674.1)) = true := by decide +kernel

private theorem baseline1674 : (mixedCheck b1674 || distinguishes numericPairs b1674) = true := by
  rw [show mixedCheck b1674 = true from (numericMixedCheck_eq b1674).symm.trans (by decide +kernel : numericMixedCheck b1674 = true), Bool.true_or]

private theorem pass1674 : (mixedCheck b1674 || distinguishes numericPairs b1674 || distinguishes (singletonReturnKey 10) b1674) = true := by
  rw [baseline1674, Bool.true_or]

def b1675 : Bucket := ([1512, 217, 579], [[7, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1675 : b1675.2.all (fun w => decide (numericShortKey w = b1675.1)) = true := by decide +kernel

private theorem baseline1675 : (mixedCheck b1675 || distinguishes numericPairs b1675) = true := by
  rw [show mixedCheck b1675 = true from (numericMixedCheck_eq b1675).symm.trans (by decide +kernel : numericMixedCheck b1675 = true), Bool.true_or]

private theorem pass1675 : (mixedCheck b1675 || distinguishes numericPairs b1675 || distinguishes (singletonReturnKey 10) b1675) = true := by
  rw [baseline1675, Bool.true_or]

def b1676 : Bucket := ([1513, 213, 561], [[7, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs1676 : b1676.2.all (fun w => decide (numericShortKey w = b1676.1)) = true := by decide +kernel

private theorem baseline1676 : (mixedCheck b1676 || distinguishes numericPairs b1676) = true := by
  rw [show mixedCheck b1676 = true from (numericMixedCheck_eq b1676).symm.trans (by decide +kernel : numericMixedCheck b1676 = true), Bool.true_or]

private theorem pass1676 : (mixedCheck b1676 || distinguishes numericPairs b1676 || distinguishes (singletonReturnKey 10) b1676) = true := by
  rw [baseline1676, Bool.true_or]

def b1677 : Bucket := ([1514, 207, 520], [[7, 6, 5, 4, 3, 3, 1], [7, 6, 6, 4, 3, 2, 1]])

private theorem hs1677 : b1677.2.all (fun w => decide (numericShortKey w = b1677.1)) = true := by decide +kernel

private theorem baseline1677 : (mixedCheck b1677 || distinguishes numericPairs b1677) = true := by
  rw [show mixedCheck b1677 = true from (numericMixedCheck_eq b1677).symm.trans (by decide +kernel : numericMixedCheck b1677 = true), Bool.true_or]

private theorem pass1677 : (mixedCheck b1677 || distinguishes numericPairs b1677 || distinguishes (singletonReturnKey 10) b1677) = true := by
  rw [baseline1677, Bool.true_or]

def b1678 : Bucket := ([1514, 217, 580], [[8, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs1678 : b1678.2.all (fun w => decide (numericShortKey w = b1678.1)) = true := by decide +kernel

private theorem baseline1678 : (mixedCheck b1678 || distinguishes numericPairs b1678) = true := by
  rw [show mixedCheck b1678 = true from (numericMixedCheck_eq b1678).symm.trans (by decide +kernel : numericMixedCheck b1678 = true), Bool.true_or]

private theorem pass1678 : (mixedCheck b1678 || distinguishes numericPairs b1678 || distinguishes (singletonReturnKey 10) b1678) = true := by
  rw [baseline1678, Bool.true_or]

def b1679 : Bucket := ([1515, 225, 595], [[8, 8, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1679 : b1679.2.all (fun w => decide (numericShortKey w = b1679.1)) = true := by decide +kernel

private theorem baseline1679 : (mixedCheck b1679 || distinguishes numericPairs b1679) = true := by
  rw [show mixedCheck b1679 = true from (numericMixedCheck_eq b1679).symm.trans (by decide +kernel : numericMixedCheck b1679 = true), Bool.true_or]

private theorem pass1679 : (mixedCheck b1679 || distinguishes numericPairs b1679 || distinguishes (singletonReturnKey 10) b1679) = true := by
  rw [baseline1679, Bool.true_or]

def b1680 : Bucket := ([1517, 224, 592], [[6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1680 : b1680.2.all (fun w => decide (numericShortKey w = b1680.1)) = true := by decide +kernel

private theorem baseline1680 : (mixedCheck b1680 || distinguishes numericPairs b1680) = true := by
  rw [show mixedCheck b1680 = true from (numericMixedCheck_eq b1680).symm.trans (by decide +kernel : numericMixedCheck b1680 = true), Bool.true_or]

private theorem pass1680 : (mixedCheck b1680 || distinguishes numericPairs b1680 || distinguishes (singletonReturnKey 10) b1680) = true := by
  rw [baseline1680, Bool.true_or]

def b1681 : Bucket := ([1518, 215, 565], [[7, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs1681 : b1681.2.all (fun w => decide (numericShortKey w = b1681.1)) = true := by decide +kernel

private theorem baseline1681 : (mixedCheck b1681 || distinguishes numericPairs b1681) = true := by
  rw [show mixedCheck b1681 = true from (numericMixedCheck_eq b1681).symm.trans (by decide +kernel : numericMixedCheck b1681 = true), Bool.true_or]

private theorem pass1681 : (mixedCheck b1681 || distinguishes numericPairs b1681 || distinguishes (singletonReturnKey 10) b1681) = true := by
  rw [baseline1681, Bool.true_or]

def b1682 : Bucket := ([1518, 221, 585], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1682 : b1682.2.all (fun w => decide (numericShortKey w = b1682.1)) = true := by decide +kernel

private theorem baseline1682 : (mixedCheck b1682 || distinguishes numericPairs b1682) = true := by
  rw [show mixedCheck b1682 = true from (numericMixedCheck_eq b1682).symm.trans (by decide +kernel : numericMixedCheck b1682 = true), Bool.true_or]

private theorem pass1682 : (mixedCheck b1682 || distinguishes numericPairs b1682 || distinguishes (singletonReturnKey 10) b1682) = true := by
  rw [baseline1682, Bool.true_or]

def b1683 : Bucket := ([1519, 209, 539], [[7, 6, 5, 4, 4, 1, 1, 1]])

private theorem hs1683 : b1683.2.all (fun w => decide (numericShortKey w = b1683.1)) = true := by decide +kernel

private theorem baseline1683 : (mixedCheck b1683 || distinguishes numericPairs b1683) = true := by
  rw [show mixedCheck b1683 = true from (numericMixedCheck_eq b1683).symm.trans (by decide +kernel : numericMixedCheck b1683 = true), Bool.true_or]

private theorem pass1683 : (mixedCheck b1683 || distinguishes numericPairs b1683 || distinguishes (singletonReturnKey 10) b1683) = true := by
  rw [baseline1683, Bool.true_or]

def b1684 : Bucket := ([1520, 221, 574], [[7, 6, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs1684 : b1684.2.all (fun w => decide (numericShortKey w = b1684.1)) = true := by decide +kernel

private theorem baseline1684 : (mixedCheck b1684 || distinguishes numericPairs b1684) = true := by
  rw [show mixedCheck b1684 = true from (numericMixedCheck_eq b1684).symm.trans (by decide +kernel : numericMixedCheck b1684 = true), Bool.true_or]

private theorem pass1684 : (mixedCheck b1684 || distinguishes numericPairs b1684 || distinguishes (singletonReturnKey 10) b1684) = true := by
  rw [baseline1684, Bool.true_or]

def b1685 : Bucket := ([1521, 212, 547], [[6, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1685 : b1685.2.all (fun w => decide (numericShortKey w = b1685.1)) = true := by decide +kernel

private theorem baseline1685 : (mixedCheck b1685 || distinguishes numericPairs b1685) = true := by
  rw [show mixedCheck b1685 = true from (numericMixedCheck_eq b1685).symm.trans (by decide +kernel : numericMixedCheck b1685 = true), Bool.true_or]

private theorem pass1685 : (mixedCheck b1685 || distinguishes numericPairs b1685 || distinguishes (singletonReturnKey 10) b1685) = true := by
  rw [baseline1685, Bool.true_or]

def b1686 : Bucket := ([1521, 213, 543], [[6, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs1686 : b1686.2.all (fun w => decide (numericShortKey w = b1686.1)) = true := by decide +kernel

private theorem baseline1686 : (mixedCheck b1686 || distinguishes numericPairs b1686) = true := by
  rw [show mixedCheck b1686 = true from (numericMixedCheck_eq b1686).symm.trans (by decide +kernel : numericMixedCheck b1686 = true), Bool.true_or]

private theorem pass1686 : (mixedCheck b1686 || distinguishes numericPairs b1686 || distinguishes (singletonReturnKey 10) b1686) = true := by
  rw [baseline1686, Bool.true_or]

def b1687 : Bucket := ([1522, 225, 589], [[9, 5, 3, 2, 2, 2, 2, 2, 2], [9, 9, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1687 : b1687.2.all (fun w => decide (numericShortKey w = b1687.1)) = true := by decide +kernel

private theorem baseline1687 : (mixedCheck b1687 || distinguishes numericPairs b1687) = true := by
  rw [show mixedCheck b1687 = true from (numericMixedCheck_eq b1687).symm.trans (by decide +kernel : numericMixedCheck b1687 = true), Bool.true_or]

private theorem pass1687 : (mixedCheck b1687 || distinguishes numericPairs b1687 || distinguishes (singletonReturnKey 10) b1687) = true := by
  rw [baseline1687, Bool.true_or]

def b1688 : Bucket := ([1522, 226, 586], [[8, 8, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1688 : b1688.2.all (fun w => decide (numericShortKey w = b1688.1)) = true := by decide +kernel

private theorem baseline1688 : (mixedCheck b1688 || distinguishes numericPairs b1688) = true := by
  rw [show mixedCheck b1688 = true from (numericMixedCheck_eq b1688).symm.trans (by decide +kernel : numericMixedCheck b1688 = true), Bool.true_or]

private theorem pass1688 : (mixedCheck b1688 || distinguishes numericPairs b1688 || distinguishes (singletonReturnKey 10) b1688) = true := by
  rw [baseline1688, Bool.true_or]

def b1689 : Bucket := ([1522, 235, 634], [[9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1689 : b1689.2.all (fun w => decide (numericShortKey w = b1689.1)) = true := by decide +kernel

private theorem baseline1689 : (mixedCheck b1689 || distinguishes numericPairs b1689) = true := by
  rw [show mixedCheck b1689 = true from (numericMixedCheck_eq b1689).symm.trans (by decide +kernel : numericMixedCheck b1689 = true), Bool.true_or]

private theorem pass1689 : (mixedCheck b1689 || distinguishes numericPairs b1689 || distinguishes (singletonReturnKey 10) b1689) = true := by
  rw [baseline1689, Bool.true_or]

def b1690 : Bucket := ([1525, 210, 538], [[6, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs1690 : b1690.2.all (fun w => decide (numericShortKey w = b1690.1)) = true := by decide +kernel

private theorem baseline1690 : (mixedCheck b1690 || distinguishes numericPairs b1690) = true := by
  rw [show mixedCheck b1690 = true from (numericMixedCheck_eq b1690).symm.trans (by decide +kernel : numericMixedCheck b1690 = true), Bool.true_or]

private theorem pass1690 : (mixedCheck b1690 || distinguishes numericPairs b1690 || distinguishes (singletonReturnKey 10) b1690) = true := by
  rw [baseline1690, Bool.true_or]

def b1691 : Bucket := ([1525, 231, 625], [[9, 8, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1691 : b1691.2.all (fun w => decide (numericShortKey w = b1691.1)) = true := by decide +kernel

private theorem baseline1691 : (mixedCheck b1691 || distinguishes numericPairs b1691) = true := by
  rw [show mixedCheck b1691 = true from (numericMixedCheck_eq b1691).symm.trans (by decide +kernel : numericMixedCheck b1691 = true), Bool.true_or]

private theorem pass1691 : (mixedCheck b1691 || distinguishes numericPairs b1691 || distinguishes (singletonReturnKey 10) b1691) = true := by
  rw [baseline1691, Bool.true_or]

def b1692 : Bucket := ([1528, 209, 540], [[7, 6, 5, 5, 3, 1, 1, 1]])

private theorem hs1692 : b1692.2.all (fun w => decide (numericShortKey w = b1692.1)) = true := by decide +kernel

private theorem baseline1692 : (mixedCheck b1692 || distinguishes numericPairs b1692) = true := by
  rw [show mixedCheck b1692 = true from (numericMixedCheck_eq b1692).symm.trans (by decide +kernel : numericMixedCheck b1692 = true), Bool.true_or]

private theorem pass1692 : (mixedCheck b1692 || distinguishes numericPairs b1692 || distinguishes (singletonReturnKey 10) b1692) = true := by
  rw [baseline1692, Bool.true_or]

def b1693 : Bucket := ([1528, 217, 566], [[7, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs1693 : b1693.2.all (fun w => decide (numericShortKey w = b1693.1)) = true := by decide +kernel

private theorem baseline1693 : (mixedCheck b1693 || distinguishes numericPairs b1693) = true := by
  rw [show mixedCheck b1693 = true from (numericMixedCheck_eq b1693).symm.trans (by decide +kernel : numericMixedCheck b1693 = true), Bool.true_or]

private theorem pass1693 : (mixedCheck b1693 || distinguishes numericPairs b1693 || distinguishes (singletonReturnKey 10) b1693) = true := by
  rw [baseline1693, Bool.true_or]

def b1694 : Bucket := ([1528, 220, 578], [[7, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1694 : b1694.2.all (fun w => decide (numericShortKey w = b1694.1)) = true := by decide +kernel

private theorem baseline1694 : (mixedCheck b1694 || distinguishes numericPairs b1694) = true := by
  rw [show mixedCheck b1694 = true from (numericMixedCheck_eq b1694).symm.trans (by decide +kernel : numericMixedCheck b1694 = true), Bool.true_or]

private theorem pass1694 : (mixedCheck b1694 || distinguishes numericPairs b1694 || distinguishes (singletonReturnKey 10) b1694) = true := by
  rw [baseline1694, Bool.true_or]

def b1695 : Bucket := ([1529, 216, 560], [[6, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs1695 : b1695.2.all (fun w => decide (numericShortKey w = b1695.1)) = true := by decide +kernel

private theorem baseline1695 : (mixedCheck b1695 || distinguishes numericPairs b1695) = true := by
  rw [show mixedCheck b1695 = true from (numericMixedCheck_eq b1695).symm.trans (by decide +kernel : numericMixedCheck b1695 = true), Bool.true_or]

private theorem pass1695 : (mixedCheck b1695 || distinguishes numericPairs b1695 || distinguishes (singletonReturnKey 10) b1695) = true := by
  rw [baseline1695, Bool.true_or]

def b1696 : Bucket := ([1529, 217, 571], [[6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1696 : b1696.2.all (fun w => decide (numericShortKey w = b1696.1)) = true := by decide +kernel

private theorem baseline1696 : (mixedCheck b1696 || distinguishes numericPairs b1696) = true := by
  rw [show mixedCheck b1696 = true from (numericMixedCheck_eq b1696).symm.trans (by decide +kernel : numericMixedCheck b1696 = true), Bool.true_or]

private theorem pass1696 : (mixedCheck b1696 || distinguishes numericPairs b1696 || distinguishes (singletonReturnKey 10) b1696) = true := by
  rw [baseline1696, Bool.true_or]

def b1697 : Bucket := ([1532, 223, 587], [[7, 7, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs1697 : b1697.2.all (fun w => decide (numericShortKey w = b1697.1)) = true := by decide +kernel

private theorem baseline1697 : (mixedCheck b1697 || distinguishes numericPairs b1697) = true := by
  rw [show mixedCheck b1697 = true from (numericMixedCheck_eq b1697).symm.trans (by decide +kernel : numericMixedCheck b1697 = true), Bool.true_or]

private theorem pass1697 : (mixedCheck b1697 || distinguishes numericPairs b1697 || distinguishes (singletonReturnKey 10) b1697) = true := by
  rw [baseline1697, Bool.true_or]

def b1698 : Bucket := ([1532, 223, 595], [[6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1698 : b1698.2.all (fun w => decide (numericShortKey w = b1698.1)) = true := by decide +kernel

private theorem baseline1698 : (mixedCheck b1698 || distinguishes numericPairs b1698) = true := by
  rw [show mixedCheck b1698 = true from (numericMixedCheck_eq b1698).symm.trans (by decide +kernel : numericMixedCheck b1698 = true), Bool.true_or]

private theorem pass1698 : (mixedCheck b1698 || distinguishes numericPairs b1698 || distinguishes (singletonReturnKey 10) b1698) = true := by
  rw [baseline1698, Bool.true_or]

def b1699 : Bucket := ([1532, 228, 622], [[7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1699 : b1699.2.all (fun w => decide (numericShortKey w = b1699.1)) = true := by decide +kernel

private theorem baseline1699 : (mixedCheck b1699 || distinguishes numericPairs b1699) = true := by
  rw [show mixedCheck b1699 = true from (numericMixedCheck_eq b1699).symm.trans (by decide +kernel : numericMixedCheck b1699 = true), Bool.true_or]

private theorem pass1699 : (mixedCheck b1699 || distinguishes numericPairs b1699 || distinguishes (singletonReturnKey 10) b1699) = true := by
  rw [baseline1699, Bool.true_or]

def b1700 : Bucket := ([1533, 219, 585], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1700 : b1700.2.all (fun w => decide (numericShortKey w = b1700.1)) = true := by decide +kernel

private theorem baseline1700 : (mixedCheck b1700 || distinguishes numericPairs b1700) = true := by
  rw [show mixedCheck b1700 = true from (numericMixedCheck_eq b1700).symm.trans (by decide +kernel : numericMixedCheck b1700 = true), Bool.true_or]

private theorem pass1700 : (mixedCheck b1700 || distinguishes numericPairs b1700 || distinguishes (singletonReturnKey 10) b1700) = true := by
  rw [baseline1700, Bool.true_or]

def b1701 : Bucket := ([1534, 215, 566], [[7, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1701 : b1701.2.all (fun w => decide (numericShortKey w = b1701.1)) = true := by decide +kernel

private theorem baseline1701 : (mixedCheck b1701 || distinguishes numericPairs b1701) = true := by
  rw [show mixedCheck b1701 = true from (numericMixedCheck_eq b1701).symm.trans (by decide +kernel : numericMixedCheck b1701 = true), Bool.true_or]

private theorem pass1701 : (mixedCheck b1701 || distinguishes numericPairs b1701 || distinguishes (singletonReturnKey 10) b1701) = true := by
  rw [baseline1701, Bool.true_or]

def b1702 : Bucket := ([1534, 237, 649], [[9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1702 : b1702.2.all (fun w => decide (numericShortKey w = b1702.1)) = true := by decide +kernel

private theorem baseline1702 : (mixedCheck b1702 || distinguishes numericPairs b1702) = true := by
  rw [show mixedCheck b1702 = true from (numericMixedCheck_eq b1702).symm.trans (by decide +kernel : numericMixedCheck b1702 = true), Bool.true_or]

private theorem pass1702 : (mixedCheck b1702 || distinguishes numericPairs b1702 || distinguishes (singletonReturnKey 10) b1702) = true := by
  rw [baseline1702, Bool.true_or]

def b1703 : Bucket := ([1535, 223, 577], [[8, 7, 4, 2, 2, 2, 2, 2], [8, 8, 3, 3, 2, 2, 2, 1]])

private theorem hs1703 : b1703.2.all (fun w => decide (numericShortKey w = b1703.1)) = true := by decide +kernel

private theorem baseline1703 : (mixedCheck b1703 || distinguishes numericPairs b1703) = true := by
  rw [show mixedCheck b1703 = true from (numericMixedCheck_eq b1703).symm.trans (by decide +kernel : numericMixedCheck b1703 = true), Bool.true_or]

private theorem pass1703 : (mixedCheck b1703 || distinguishes numericPairs b1703 || distinguishes (singletonReturnKey 10) b1703) = true := by
  rw [baseline1703, Bool.true_or]

def b1704 : Bucket := ([1535, 223, 595], [[8, 8, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs1704 : b1704.2.all (fun w => decide (numericShortKey w = b1704.1)) = true := by decide +kernel

private theorem baseline1704 : (mixedCheck b1704 || distinguishes numericPairs b1704) = true := by
  rw [show mixedCheck b1704 = true from (numericMixedCheck_eq b1704).symm.trans (by decide +kernel : numericMixedCheck b1704 = true), Bool.true_or]

private theorem pass1704 : (mixedCheck b1704 || distinguishes numericPairs b1704 || distinguishes (singletonReturnKey 10) b1704) = true := by
  rw [baseline1704, Bool.true_or]

def b1705 : Bucket := ([1535, 232, 627], [[8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1705 : b1705.2.all (fun w => decide (numericShortKey w = b1705.1)) = true := by decide +kernel

private theorem baseline1705 : (mixedCheck b1705 || distinguishes numericPairs b1705) = true := by
  rw [show mixedCheck b1705 = true from (numericMixedCheck_eq b1705).symm.trans (by decide +kernel : numericMixedCheck b1705 = true), Bool.true_or]

private theorem pass1705 : (mixedCheck b1705 || distinguishes numericPairs b1705 || distinguishes (singletonReturnKey 10) b1705) = true := by
  rw [baseline1705, Bool.true_or]

def b1706 : Bucket := ([1535, 235, 637], [[9, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1706 : b1706.2.all (fun w => decide (numericShortKey w = b1706.1)) = true := by decide +kernel

private theorem baseline1706 : (mixedCheck b1706 || distinguishes numericPairs b1706) = true := by
  rw [show mixedCheck b1706 = true from (numericMixedCheck_eq b1706).symm.trans (by decide +kernel : numericMixedCheck b1706 = true), Bool.true_or]

private theorem pass1706 : (mixedCheck b1706 || distinguishes numericPairs b1706 || distinguishes (singletonReturnKey 10) b1706) = true := by
  rw [baseline1706, Bool.true_or]

def b1707 : Bucket := ([1536, 228, 604], [[7, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1707 : b1707.2.all (fun w => decide (numericShortKey w = b1707.1)) = true := by decide +kernel

private theorem baseline1707 : (mixedCheck b1707 || distinguishes numericPairs b1707) = true := by
  rw [show mixedCheck b1707 = true from (numericMixedCheck_eq b1707).symm.trans (by decide +kernel : numericMixedCheck b1707 = true), Bool.true_or]

private theorem pass1707 : (mixedCheck b1707 || distinguishes numericPairs b1707 || distinguishes (singletonReturnKey 10) b1707) = true := by
  rw [baseline1707, Bool.true_or]

def b1708 : Bucket := ([1537, 218, 577], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1708 : b1708.2.all (fun w => decide (numericShortKey w = b1708.1)) = true := by decide +kernel

private theorem baseline1708 : (mixedCheck b1708 || distinguishes numericPairs b1708) = true := by
  rw [show mixedCheck b1708 = true from (numericMixedCheck_eq b1708).symm.trans (by decide +kernel : numericMixedCheck b1708 = true), Bool.true_or]

private theorem pass1708 : (mixedCheck b1708 || distinguishes numericPairs b1708 || distinguishes (singletonReturnKey 10) b1708) = true := by
  rw [baseline1708, Bool.true_or]

def b1709 : Bucket := ([1537, 222, 583], [[8, 5, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs1709 : b1709.2.all (fun w => decide (numericShortKey w = b1709.1)) = true := by decide +kernel

private theorem baseline1709 : (mixedCheck b1709 || distinguishes numericPairs b1709) = true := by
  rw [show mixedCheck b1709 = true from (numericMixedCheck_eq b1709).symm.trans (by decide +kernel : numericMixedCheck b1709 = true), Bool.true_or]

private theorem pass1709 : (mixedCheck b1709 || distinguishes numericPairs b1709 || distinguishes (singletonReturnKey 10) b1709) = true := by
  rw [baseline1709, Bool.true_or]

def b1710 : Bucket := ([1538, 226, 604], [[6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1710 : b1710.2.all (fun w => decide (numericShortKey w = b1710.1)) = true := by decide +kernel

private theorem baseline1710 : (mixedCheck b1710 || distinguishes numericPairs b1710) = true := by
  rw [show mixedCheck b1710 = true from (numericMixedCheck_eq b1710).symm.trans (by decide +kernel : numericMixedCheck b1710 = true), Bool.true_or]

private theorem pass1710 : (mixedCheck b1710 || distinguishes numericPairs b1710 || distinguishes (singletonReturnKey 10) b1710) = true := by
  rw [baseline1710, Bool.true_or]

def b1711 : Bucket := ([1540, 220, 576], [[8, 6, 6, 2, 2, 2, 2, 1], [8, 7, 3, 3, 3, 3, 1, 1]])

private theorem hs1711 : b1711.2.all (fun w => decide (numericShortKey w = b1711.1)) = true := by decide +kernel

private theorem baseline1711 : (mixedCheck b1711 || distinguishes numericPairs b1711) = true := by
  rw [show mixedCheck b1711 = true from (numericMixedCheck_eq b1711).symm.trans (by decide +kernel : numericMixedCheck b1711 = true), Bool.true_or]

private theorem pass1711 : (mixedCheck b1711 || distinguishes numericPairs b1711 || distinguishes (singletonReturnKey 10) b1711) = true := by
  rw [baseline1711, Bool.true_or]

def b1712 : Bucket := ([1540, 231, 613], [[7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1712 : b1712.2.all (fun w => decide (numericShortKey w = b1712.1)) = true := by decide +kernel

private theorem baseline1712 : (mixedCheck b1712 || distinguishes numericPairs b1712) = true := by
  rw [show mixedCheck b1712 = true from (numericMixedCheck_eq b1712).symm.trans (by decide +kernel : numericMixedCheck b1712 = true), Bool.true_or]

private theorem pass1712 : (mixedCheck b1712 || distinguishes numericPairs b1712 || distinguishes (singletonReturnKey 10) b1712) = true := by
  rw [baseline1712, Bool.true_or]

def b1713 : Bucket := ([1541, 223, 579], [[8, 7, 3, 3, 2, 2, 2, 2], [8, 8, 4, 2, 2, 2, 2, 1]])

private theorem hs1713 : b1713.2.all (fun w => decide (numericShortKey w = b1713.1)) = true := by decide +kernel

private theorem baseline1713 : (mixedCheck b1713 || distinguishes numericPairs b1713) = true := by
  rw [show mixedCheck b1713 = true from (numericMixedCheck_eq b1713).symm.trans (by decide +kernel : numericMixedCheck b1713 = true), Bool.true_or]

private theorem pass1713 : (mixedCheck b1713 || distinguishes numericPairs b1713 || distinguishes (singletonReturnKey 10) b1713) = true := by
  rw [baseline1713, Bool.true_or]

def b1714 : Bucket := ([1541, 232, 628], [[8, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1714 : b1714.2.all (fun w => decide (numericShortKey w = b1714.1)) = true := by decide +kernel

private theorem baseline1714 : (mixedCheck b1714 || distinguishes numericPairs b1714) = true := by
  rw [show mixedCheck b1714 = true from (numericMixedCheck_eq b1714).symm.trans (by decide +kernel : numericMixedCheck b1714 = true), Bool.true_or]

private theorem pass1714 : (mixedCheck b1714 || distinguishes numericPairs b1714 || distinguishes (singletonReturnKey 10) b1714) = true := by
  rw [baseline1714, Bool.true_or]

def b1715 : Bucket := ([1542, 214, 555], [[6, 6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs1715 : b1715.2.all (fun w => decide (numericShortKey w = b1715.1)) = true := by decide +kernel

private theorem baseline1715 : (mixedCheck b1715 || distinguishes numericPairs b1715) = true := by
  rw [show mixedCheck b1715 = true from (numericMixedCheck_eq b1715).symm.trans (by decide +kernel : numericMixedCheck b1715 = true), Bool.true_or]

private theorem pass1715 : (mixedCheck b1715 || distinguishes numericPairs b1715 || distinguishes (singletonReturnKey 10) b1715) = true := by
  rw [baseline1715, Bool.true_or]

def b1716 : Bucket := ([1542, 222, 580], [[8, 6, 5, 2, 2, 2, 2, 2], [8, 8, 3, 3, 3, 2, 1, 1]])

private theorem hs1716 : b1716.2.all (fun w => decide (numericShortKey w = b1716.1)) = true := by decide +kernel

private theorem baseline1716 : (mixedCheck b1716 || distinguishes numericPairs b1716) = true := by
  rw [show mixedCheck b1716 = true from (numericMixedCheck_eq b1716).symm.trans (by decide +kernel : numericMixedCheck b1716 = true), Bool.true_or]

private theorem pass1716 : (mixedCheck b1716 || distinguishes numericPairs b1716 || distinguishes (singletonReturnKey 10) b1716) = true := by
  rw [baseline1716, Bool.true_or]

def b1717 : Bucket := ([1543, 231, 614], [[7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1717 : b1717.2.all (fun w => decide (numericShortKey w = b1717.1)) = true := by decide +kernel

private theorem baseline1717 : (mixedCheck b1717 || distinguishes numericPairs b1717) = true := by
  rw [show mixedCheck b1717 = true from (numericMixedCheck_eq b1717).symm.trans (by decide +kernel : numericMixedCheck b1717 = true), Bool.true_or]

private theorem pass1717 : (mixedCheck b1717 || distinguishes numericPairs b1717 || distinguishes (singletonReturnKey 10) b1717) = true := by
  rw [baseline1717, Bool.true_or]

def b1718 : Bucket := ([1544, 229, 617], [[7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1718 : b1718.2.all (fun w => decide (numericShortKey w = b1718.1)) = true := by decide +kernel

private theorem baseline1718 : (mixedCheck b1718 || distinguishes numericPairs b1718) = true := by
  rw [show mixedCheck b1718 = true from (numericMixedCheck_eq b1718).symm.trans (by decide +kernel : numericMixedCheck b1718 = true), Bool.true_or]

private theorem pass1718 : (mixedCheck b1718 || distinguishes numericPairs b1718 || distinguishes (singletonReturnKey 10) b1718) = true := by
  rw [baseline1718, Bool.true_or]

def b1719 : Bucket := ([1545, 211, 546], [[7, 6, 6, 4, 3, 1, 1, 1]])

private theorem hs1719 : b1719.2.all (fun w => decide (numericShortKey w = b1719.1)) = true := by decide +kernel

private theorem baseline1719 : (mixedCheck b1719 || distinguishes numericPairs b1719) = true := by
  rw [show mixedCheck b1719 = true from (numericMixedCheck_eq b1719).symm.trans (by decide +kernel : numericMixedCheck b1719 = true), Bool.true_or]

private theorem pass1719 : (mixedCheck b1719 || distinguishes numericPairs b1719 || distinguishes (singletonReturnKey 10) b1719) = true := by
  rw [baseline1719, Bool.true_or]

def b1720 : Bucket := ([1545, 215, 555], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1720 : b1720.2.all (fun w => decide (numericShortKey w = b1720.1)) = true := by decide +kernel

private theorem baseline1720 : (mixedCheck b1720 || distinguishes numericPairs b1720) = true := by
  rw [show mixedCheck b1720 = true from (numericMixedCheck_eq b1720).symm.trans (by decide +kernel : numericMixedCheck b1720 = true), Bool.true_or]

private theorem pass1720 : (mixedCheck b1720 || distinguishes numericPairs b1720 || distinguishes (singletonReturnKey 10) b1720) = true := by
  rw [baseline1720, Bool.true_or]

def b1721 : Bucket := ([1545, 219, 559], [[7, 7, 4, 3, 2, 2, 2, 2]])

private theorem hs1721 : b1721.2.all (fun w => decide (numericShortKey w = b1721.1)) = true := by decide +kernel

private theorem baseline1721 : (mixedCheck b1721 || distinguishes numericPairs b1721) = true := by
  rw [show mixedCheck b1721 = true from (numericMixedCheck_eq b1721).symm.trans (by decide +kernel : numericMixedCheck b1721 = true), Bool.true_or]

private theorem pass1721 : (mixedCheck b1721 || distinguishes numericPairs b1721 || distinguishes (singletonReturnKey 10) b1721) = true := by
  rw [baseline1721, Bool.true_or]

def b1722 : Bucket := ([1545, 220, 586], [[6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1722 : b1722.2.all (fun w => decide (numericShortKey w = b1722.1)) = true := by decide +kernel

private theorem baseline1722 : (mixedCheck b1722 || distinguishes numericPairs b1722) = true := by
  rw [show mixedCheck b1722 = true from (numericMixedCheck_eq b1722).symm.trans (by decide +kernel : numericMixedCheck b1722 = true), Bool.true_or]

private theorem pass1722 : (mixedCheck b1722 || distinguishes numericPairs b1722 || distinguishes (singletonReturnKey 10) b1722) = true := by
  rw [baseline1722, Bool.true_or]

def b1723 : Bucket := ([1545, 228, 610], [[8, 8, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1723 : b1723.2.all (fun w => decide (numericShortKey w = b1723.1)) = true := by decide +kernel

private theorem baseline1723 : (mixedCheck b1723 || distinguishes numericPairs b1723) = true := by
  rw [show mixedCheck b1723 = true from (numericMixedCheck_eq b1723).symm.trans (by decide +kernel : numericMixedCheck b1723 = true), Bool.true_or]

private theorem pass1723 : (mixedCheck b1723 || distinguishes numericPairs b1723 || distinguishes (singletonReturnKey 10) b1723) = true := by
  rw [baseline1723, Bool.true_or]

def b1724 : Bucket := ([1545, 231, 609], [[8, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1724 : b1724.2.all (fun w => decide (numericShortKey w = b1724.1)) = true := by decide +kernel

private theorem baseline1724 : (mixedCheck b1724 || distinguishes numericPairs b1724) = true := by
  rw [show mixedCheck b1724 = true from (numericMixedCheck_eq b1724).symm.trans (by decide +kernel : numericMixedCheck b1724 = true), Bool.true_or]

private theorem pass1724 : (mixedCheck b1724 || distinguishes numericPairs b1724 || distinguishes (singletonReturnKey 10) b1724) = true := by
  rw [baseline1724, Bool.true_or]

def b1725 : Bucket := ([1546, 217, 575], [[7, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs1725 : b1725.2.all (fun w => decide (numericShortKey w = b1725.1)) = true := by decide +kernel

private theorem baseline1725 : (mixedCheck b1725 || distinguishes numericPairs b1725) = true := by
  rw [show mixedCheck b1725 = true from (numericMixedCheck_eq b1725).symm.trans (by decide +kernel : numericMixedCheck b1725 = true), Bool.true_or]

private theorem pass1725 : (mixedCheck b1725 || distinguishes numericPairs b1725 || distinguishes (singletonReturnKey 10) b1725) = true := by
  rw [baseline1725, Bool.true_or]

def b1726 : Bucket := ([1546, 218, 574], [[6, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1726 : b1726.2.all (fun w => decide (numericShortKey w = b1726.1)) = true := by decide +kernel

private theorem baseline1726 : (mixedCheck b1726 || distinguishes numericPairs b1726) = true := by
  rw [show mixedCheck b1726 = true from (numericMixedCheck_eq b1726).symm.trans (by decide +kernel : numericMixedCheck b1726 = true), Bool.true_or]

private theorem pass1726 : (mixedCheck b1726 || distinguishes numericPairs b1726 || distinguishes (singletonReturnKey 10) b1726) = true := by
  rw [baseline1726, Bool.true_or]

def b1727 : Bucket := ([1547, 228, 628], [[8, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1727 : b1727.2.all (fun w => decide (numericShortKey w = b1727.1)) = true := by decide +kernel

private theorem baseline1727 : (mixedCheck b1727 || distinguishes numericPairs b1727) = true := by
  rw [show mixedCheck b1727 = true from (numericMixedCheck_eq b1727).symm.trans (by decide +kernel : numericMixedCheck b1727 = true), Bool.true_or]

private theorem pass1727 : (mixedCheck b1727 || distinguishes numericPairs b1727 || distinguishes (singletonReturnKey 10) b1727) = true := by
  rw [baseline1727, Bool.true_or]

def chunk26 : List Bucket := [b1664, b1665, b1666, b1667, b1668, b1669, b1670, b1671, b1672, b1673, b1674, b1675, b1676, b1677, b1678, b1679, b1680, b1681, b1682, b1683, b1684, b1685, b1686, b1687, b1688, b1689, b1690, b1691, b1692, b1693, b1694, b1695, b1696, b1697, b1698, b1699, b1700, b1701, b1702, b1703, b1704, b1705, b1706, b1707, b1708, b1709, b1710, b1711, b1712, b1713, b1714, b1715, b1716, b1717, b1718, b1719, b1720, b1721, b1722, b1723, b1724, b1725, b1726, b1727]

theorem chunk26_checks : chunk26.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, Bool.true_and, pass1664, pass1665, pass1666, pass1667, pass1668, pass1669, pass1670, pass1671, pass1672, pass1673, pass1674, pass1675, pass1676, pass1677, pass1678, pass1679, pass1680, pass1681, pass1682, pass1683, pass1684, pass1685, pass1686, pass1687, pass1688, pass1689, pass1690, pass1691, pass1692, pass1693, pass1694, pass1695, pass1696, pass1697, pass1698, pass1699, pass1700, pass1701, pass1702, pass1703, pass1704, pass1705, pass1706, pass1707, pass1708, pass1709, pass1710, pass1711, pass1712, pass1713, pass1714, pass1715, pass1716, pass1717, pass1718, pass1719, pass1720, pass1721, pass1722, pass1723, pass1724, pass1725, pass1726, pass1727]

theorem chunk26_keys : chunk26.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk26, List.all_cons, List.all_nil, Bool.true_and, hs1664, hs1665, hs1666, hs1667, hs1668, hs1669, hs1670, hs1671, hs1672, hs1673, hs1674, hs1675, hs1676, hs1677, hs1678, hs1679, hs1680, hs1681, hs1682, hs1683, hs1684, hs1685, hs1686, hs1687, hs1688, hs1689, hs1690, hs1691, hs1692, hs1693, hs1694, hs1695, hs1696, hs1697, hs1698, hs1699, hs1700, hs1701, hs1702, hs1703, hs1704, hs1705, hs1706, hs1707, hs1708, hs1709, hs1710, hs1711, hs1712, hs1713, hs1714, hs1715, hs1716, hs1717, hs1718, hs1719, hs1720, hs1721, hs1722, hs1723, hs1724, hs1725, hs1726, hs1727]

end AllDiagrams.NumericCompact29
