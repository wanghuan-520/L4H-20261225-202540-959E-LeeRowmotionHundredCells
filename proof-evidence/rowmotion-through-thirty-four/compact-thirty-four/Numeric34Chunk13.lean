import PeriodPrefix

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1664 : Bucket := ([1916, 274, 733], [[5, 5, 5, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs1664 : b1664.2.all (fun w => decide (numericShortKey w = b1664.1)) = true := by decide +kernel

private theorem pass1664 : (mixedCheck b1664 || distinguishes numericPairs b1664) = true := by
  rw [show mixedCheck b1664 = true from (numericMixedCheck_eq b1664).symm.trans (by decide +kernel : numericMixedCheck b1664 = true), Bool.true_or]

def b1665 : Bucket := ([1916, 313, 902], [[10, 10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1665 : b1665.2.all (fun w => decide (numericShortKey w = b1665.1)) = true := by decide +kernel

private theorem pass1665 : (mixedCheck b1665 || distinguishes numericPairs b1665) = true := by
  rw [show mixedCheck b1665 = true from (numericMixedCheck_eq b1665).symm.trans (by decide +kernel : numericMixedCheck b1665 = true), Bool.true_or]

def b1666 : Bucket := ([1916, 321, 916], [[10, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1666 : b1666.2.all (fun w => decide (numericShortKey w = b1666.1)) = true := by decide +kernel

private theorem pass1666 : (mixedCheck b1666 || distinguishes numericPairs b1666) = true := by
  rw [show mixedCheck b1666 = true from (numericMixedCheck_eq b1666).symm.trans (by decide +kernel : numericMixedCheck b1666 = true), Bool.true_or]

def b1667 : Bucket := ([1918, 303, 880], [[10, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1667 : b1667.2.all (fun w => decide (numericShortKey w = b1667.1)) = true := by decide +kernel

private theorem pass1667 : (mixedCheck b1667 || distinguishes numericPairs b1667) = true := by
  rw [show mixedCheck b1667 = true from (numericMixedCheck_eq b1667).symm.trans (by decide +kernel : numericMixedCheck b1667 = true), Bool.true_or]

def b1668 : Bucket := ([1918, 306, 820], [[7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1668 : b1668.2.all (fun w => decide (numericShortKey w = b1668.1)) = true := by decide +kernel

private theorem pass1668 : (mixedCheck b1668 || distinguishes numericPairs b1668) = true := by
  rw [show mixedCheck b1668 = true from (numericMixedCheck_eq b1668).symm.trans (by decide +kernel : numericMixedCheck b1668 = true), Bool.true_or]

def b1669 : Bucket := ([1919, 271, 713], [[6, 6, 6, 5, 5, 2, 2, 2]])

private theorem hs1669 : b1669.2.all (fun w => decide (numericShortKey w = b1669.1)) = true := by decide +kernel

private theorem pass1669 : (mixedCheck b1669 || distinguishes numericPairs b1669) = true := by
  rw [show mixedCheck b1669 = true from (numericMixedCheck_eq b1669).symm.trans (by decide +kernel : numericMixedCheck b1669 = true), Bool.true_or]

def b1670 : Bucket := ([1919, 304, 833], [[6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1670 : b1670.2.all (fun w => decide (numericShortKey w = b1670.1)) = true := by decide +kernel

private theorem pass1670 : (mixedCheck b1670 || distinguishes numericPairs b1670) = true := by
  rw [show mixedCheck b1670 = true from (numericMixedCheck_eq b1670).symm.trans (by decide +kernel : numericMixedCheck b1670 = true), Bool.true_or]

def b1671 : Bucket := ([1920, 267, 720], [[7, 4, 4, 4, 3, 3, 3, 3, 3]])

private theorem hs1671 : b1671.2.all (fun w => decide (numericShortKey w = b1671.1)) = true := by decide +kernel

private theorem pass1671 : (mixedCheck b1671 || distinguishes numericPairs b1671) = true := by
  rw [show mixedCheck b1671 = true from (numericMixedCheck_eq b1671).symm.trans (by decide +kernel : numericMixedCheck b1671 = true), Bool.true_or]

def b1672 : Bucket := ([1920, 272, 743], [[8, 7, 7, 7, 1, 1, 1, 1, 1]])

private theorem hs1672 : b1672.2.all (fun w => decide (numericShortKey w = b1672.1)) = true := by decide +kernel

private theorem pass1672 : (mixedCheck b1672 || distinguishes numericPairs b1672) = true := by
  rw [show mixedCheck b1672 = true from (numericMixedCheck_eq b1672).symm.trans (by decide +kernel : numericMixedCheck b1672 = true), Bool.true_or]

def b1673 : Bucket := ([1920, 286, 800], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1673 : b1673.2.all (fun w => decide (numericShortKey w = b1673.1)) = true := by decide +kernel

private theorem pass1673 : (mixedCheck b1673 || distinguishes numericPairs b1673) = true := by
  rw [show mixedCheck b1673 = true from (numericMixedCheck_eq b1673).symm.trans (by decide +kernel : numericMixedCheck b1673 = true), Bool.true_or]

def b1674 : Bucket := ([1920, 301, 889], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1674 : b1674.2.all (fun w => decide (numericShortKey w = b1674.1)) = true := by decide +kernel

private theorem pass1674 : (mixedCheck b1674 || distinguishes numericPairs b1674) = true := by
  rw [show mixedCheck b1674 = true from (numericMixedCheck_eq b1674).symm.trans (by decide +kernel : numericMixedCheck b1674 = true), Bool.true_or]

def b1675 : Bucket := ([1920, 303, 889], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1675 : b1675.2.all (fun w => decide (numericShortKey w = b1675.1)) = true := by decide +kernel

private theorem pass1675 : (mixedCheck b1675 || distinguishes numericPairs b1675) = true := by
  rw [show mixedCheck b1675 = true from (numericMixedCheck_eq b1675).symm.trans (by decide +kernel : numericMixedCheck b1675 = true), Bool.true_or]

def b1676 : Bucket := ([1920, 315, 919], [[10, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1676 : b1676.2.all (fun w => decide (numericShortKey w = b1676.1)) = true := by decide +kernel

private theorem pass1676 : (mixedCheck b1676 || distinguishes numericPairs b1676) = true := by
  rw [show mixedCheck b1676 = true from (numericMixedCheck_eq b1676).symm.trans (by decide +kernel : numericMixedCheck b1676 = true), Bool.true_or]

def b1677 : Bucket := ([1925, 321, 894], [[10, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1677 : b1677.2.all (fun w => decide (numericShortKey w = b1677.1)) = true := by decide +kernel

private theorem pass1677 : (mixedCheck b1677 || distinguishes numericPairs b1677) = true := by
  rw [show mixedCheck b1677 = true from (numericMixedCheck_eq b1677).symm.trans (by decide +kernel : numericMixedCheck b1677 = true), Bool.true_or]

def b1678 : Bucket := ([1926, 265, 710], [[6, 4, 4, 4, 4, 4, 3, 3, 1, 1]])

private theorem hs1678 : b1678.2.all (fun w => decide (numericShortKey w = b1678.1)) = true := by decide +kernel

private theorem pass1678 : (mixedCheck b1678 || distinguishes numericPairs b1678) = true := by
  rw [show mixedCheck b1678 = true from (numericMixedCheck_eq b1678).symm.trans (by decide +kernel : numericMixedCheck b1678 = true), Bool.true_or]

def b1679 : Bucket := ([1926, 277, 739], [[5, 5, 5, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs1679 : b1679.2.all (fun w => decide (numericShortKey w = b1679.1)) = true := by decide +kernel

private theorem pass1679 : (mixedCheck b1679 || distinguishes numericPairs b1679) = true := by
  rw [show mixedCheck b1679 = true from (numericMixedCheck_eq b1679).symm.trans (by decide +kernel : numericMixedCheck b1679 = true), Bool.true_or]

def b1680 : Bucket := ([1926, 279, 760], [[5, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1680 : b1680.2.all (fun w => decide (numericShortKey w = b1680.1)) = true := by decide +kernel

private theorem pass1680 : (mixedCheck b1680 || distinguishes numericPairs b1680) = true := by
  rw [show mixedCheck b1680 = true from (numericMixedCheck_eq b1680).symm.trans (by decide +kernel : numericMixedCheck b1680 = true), Bool.true_or]

def b1681 : Bucket := ([1926, 317, 890], [[11, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1681 : b1681.2.all (fun w => decide (numericShortKey w = b1681.1)) = true := by decide +kernel

private theorem pass1681 : (mixedCheck b1681 || distinguishes numericPairs b1681) = true := by
  rw [show mixedCheck b1681 = true from (numericMixedCheck_eq b1681).symm.trans (by decide +kernel : numericMixedCheck b1681 = true), Bool.true_or]

def b1682 : Bucket := ([1926, 320, 896], [[10, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1682 : b1682.2.all (fun w => decide (numericShortKey w = b1682.1)) = true := by decide +kernel

private theorem pass1682 : (mixedCheck b1682 || distinguishes numericPairs b1682) = true := by
  rw [show mixedCheck b1682 = true from (numericMixedCheck_eq b1682).symm.trans (by decide +kernel : numericMixedCheck b1682 = true), Bool.true_or]

def b1683 : Bucket := ([1928, 297, 868], [[7, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1683 : b1683.2.all (fun w => decide (numericShortKey w = b1683.1)) = true := by decide +kernel

private theorem pass1683 : (mixedCheck b1683 || distinguishes numericPairs b1683) = true := by
  rw [show mixedCheck b1683 = true from (numericMixedCheck_eq b1683).symm.trans (by decide +kernel : numericMixedCheck b1683 = true), Bool.true_or]

def b1684 : Bucket := ([1929, 298, 882], [[9, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1684 : b1684.2.all (fun w => decide (numericShortKey w = b1684.1)) = true := by decide +kernel

private theorem pass1684 : (mixedCheck b1684 || distinguishes numericPairs b1684) = true := by
  rw [show mixedCheck b1684 = true from (numericMixedCheck_eq b1684).symm.trans (by decide +kernel : numericMixedCheck b1684 = true), Bool.true_or]

def b1685 : Bucket := ([1929, 330, 992], [[13, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1685 : b1685.2.all (fun w => decide (numericShortKey w = b1685.1)) = true := by decide +kernel

private theorem pass1685 : (mixedCheck b1685 || distinguishes numericPairs b1685) = true := by
  rw [show mixedCheck b1685 = true from (numericMixedCheck_eq b1685).symm.trans (by decide +kernel : numericMixedCheck b1685 = true), Bool.true_or]

def b1686 : Bucket := ([1930, 278, 756], [[9, 4, 3, 3, 3, 3, 3, 3, 3], [9, 9, 9, 2, 1, 1, 1, 1, 1]])

private theorem hs1686 : b1686.2.all (fun w => decide (numericShortKey w = b1686.1)) = true := by decide +kernel

private theorem pass1686 : (mixedCheck b1686 || distinguishes numericPairs b1686) = true := by
  rw [show mixedCheck b1686 = true from (numericMixedCheck_eq b1686).symm.trans (by decide +kernel : numericMixedCheck b1686 = true), Bool.true_or]

def b1687 : Bucket := ([1931, 283, 776], [[6, 6, 6, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs1687 : b1687.2.all (fun w => decide (numericShortKey w = b1687.1)) = true := by decide +kernel

private theorem pass1687 : (mixedCheck b1687 || distinguishes numericPairs b1687) = true := by
  rw [show mixedCheck b1687 = true from (numericMixedCheck_eq b1687).symm.trans (by decide +kernel : numericMixedCheck b1687 = true), Bool.true_or]

def b1688 : Bucket := ([1931, 300, 824], [[5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1688 : b1688.2.all (fun w => decide (numericShortKey w = b1688.1)) = true := by decide +kernel

private theorem pass1688 : (mixedCheck b1688 || distinguishes numericPairs b1688) = true := by
  rw [show mixedCheck b1688 = true from (numericMixedCheck_eq b1688).symm.trans (by decide +kernel : numericMixedCheck b1688 = true), Bool.true_or]

def b1689 : Bucket := ([1931, 306, 888], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1689 : b1689.2.all (fun w => decide (numericShortKey w = b1689.1)) = true := by decide +kernel

private theorem pass1689 : (mixedCheck b1689 || distinguishes numericPairs b1689) = true := by
  rw [show mixedCheck b1689 = true from (numericMixedCheck_eq b1689).symm.trans (by decide +kernel : numericMixedCheck b1689 = true), Bool.true_or]

def b1690 : Bucket := ([1931, 328, 992], [[12, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1690 : b1690.2.all (fun w => decide (numericShortKey w = b1690.1)) = true := by decide +kernel

private theorem pass1690 : (mixedCheck b1690 || distinguishes numericPairs b1690) = true := by
  rw [show mixedCheck b1690 = true from (numericMixedCheck_eq b1690).symm.trans (by decide +kernel : numericMixedCheck b1690 = true), Bool.true_or]

def b1691 : Bucket := ([1932, 284, 776], [[6, 6, 6, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1691 : b1691.2.all (fun w => decide (numericShortKey w = b1691.1)) = true := by decide +kernel

private theorem pass1691 : (mixedCheck b1691 || distinguishes numericPairs b1691) = true := by
  rw [show mixedCheck b1691 = true from (numericMixedCheck_eq b1691).symm.trans (by decide +kernel : numericMixedCheck b1691 = true), Bool.true_or]

def b1692 : Bucket := ([1932, 297, 800], [[7, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1692 : b1692.2.all (fun w => decide (numericShortKey w = b1692.1)) = true := by decide +kernel

private theorem pass1692 : (mixedCheck b1692 || distinguishes numericPairs b1692) = true := by
  rw [show mixedCheck b1692 = true from (numericMixedCheck_eq b1692).symm.trans (by decide +kernel : numericMixedCheck b1692 = true), Bool.true_or]

def b1693 : Bucket := ([1935, 300, 817], [[6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1693 : b1693.2.all (fun w => decide (numericShortKey w = b1693.1)) = true := by decide +kernel

private theorem pass1693 : (mixedCheck b1693 || distinguishes numericPairs b1693) = true := by
  rw [show mixedCheck b1693 = true from (numericMixedCheck_eq b1693).symm.trans (by decide +kernel : numericMixedCheck b1693 = true), Bool.true_or]

def b1694 : Bucket := ([1935, 300, 876], [[7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1694 : b1694.2.all (fun w => decide (numericShortKey w = b1694.1)) = true := by decide +kernel

private theorem pass1694 : (mixedCheck b1694 || distinguishes numericPairs b1694) = true := by
  rw [show mixedCheck b1694 = true from (numericMixedCheck_eq b1694).symm.trans (by decide +kernel : numericMixedCheck b1694 = true), Bool.true_or]

def b1695 : Bucket := ([1936, 278, 762], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1695 : b1695.2.all (fun w => decide (numericShortKey w = b1695.1)) = true := by decide +kernel

private theorem pass1695 : (mixedCheck b1695 || distinguishes numericPairs b1695) = true := by
  rw [show mixedCheck b1695 = true from (numericMixedCheck_eq b1695).symm.trans (by decide +kernel : numericMixedCheck b1695 = true), Bool.true_or]

def b1696 : Bucket := ([1936, 293, 863], [[8, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1696 : b1696.2.all (fun w => decide (numericShortKey w = b1696.1)) = true := by decide +kernel

private theorem pass1696 : (mixedCheck b1696 || distinguishes numericPairs b1696) = true := by
  rw [show mixedCheck b1696 = true from (numericMixedCheck_eq b1696).symm.trans (by decide +kernel : numericMixedCheck b1696 = true), Bool.true_or]

def b1697 : Bucket := ([1936, 319, 889], [[9, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1697 : b1697.2.all (fun w => decide (numericShortKey w = b1697.1)) = true := by decide +kernel

private theorem pass1697 : (mixedCheck b1697 || distinguishes numericPairs b1697) = true := by
  rw [show mixedCheck b1697 = true from (numericMixedCheck_eq b1697).symm.trans (by decide +kernel : numericMixedCheck b1697 = true), Bool.true_or]

def b1698 : Bucket := ([1937, 272, 736], [[5, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1698 : b1698.2.all (fun w => decide (numericShortKey w = b1698.1)) = true := by decide +kernel

private theorem pass1698 : (mixedCheck b1698 || distinguishes numericPairs b1698) = true := by
  rw [show mixedCheck b1698 = true from (numericMixedCheck_eq b1698).symm.trans (by decide +kernel : numericMixedCheck b1698 = true), Bool.true_or]

def b1699 : Bucket := ([1937, 305, 904], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1699 : b1699.2.all (fun w => decide (numericShortKey w = b1699.1)) = true := by decide +kernel

private theorem pass1699 : (mixedCheck b1699 || distinguishes numericPairs b1699) = true := by
  rw [show mixedCheck b1699 = true from (numericMixedCheck_eq b1699).symm.trans (by decide +kernel : numericMixedCheck b1699 = true), Bool.true_or]

def b1700 : Bucket := ([1939, 268, 706], [[6, 6, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs1700 : b1700.2.all (fun w => decide (numericShortKey w = b1700.1)) = true := by decide +kernel

private theorem pass1700 : (mixedCheck b1700 || distinguishes numericPairs b1700) = true := by
  rw [show mixedCheck b1700 = true from (numericMixedCheck_eq b1700).symm.trans (by decide +kernel : numericMixedCheck b1700 = true), Bool.true_or]

def b1701 : Bucket := ([1939, 273, 708], [[6, 6, 6, 4, 3, 3, 3, 3]])

private theorem hs1701 : b1701.2.all (fun w => decide (numericShortKey w = b1701.1)) = true := by decide +kernel

private theorem pass1701 : (mixedCheck b1701 || distinguishes numericPairs b1701) = true := by
  rw [show mixedCheck b1701 = true from (numericMixedCheck_eq b1701).symm.trans (by decide +kernel : numericMixedCheck b1701 = true), Bool.true_or]

def b1702 : Bucket := ([1939, 290, 784], [[6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1702 : b1702.2.all (fun w => decide (numericShortKey w = b1702.1)) = true := by decide +kernel

private theorem pass1702 : (mixedCheck b1702 || distinguishes numericPairs b1702) = true := by
  rw [show mixedCheck b1702 = true from (numericMixedCheck_eq b1702).symm.trans (by decide +kernel : numericMixedCheck b1702 = true), Bool.true_or]

def b1703 : Bucket := ([1939, 291, 853], [[7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1703 : b1703.2.all (fun w => decide (numericShortKey w = b1703.1)) = true := by decide +kernel

private theorem pass1703 : (mixedCheck b1703 || distinguishes numericPairs b1703) = true := by
  rw [show mixedCheck b1703 = true from (numericMixedCheck_eq b1703).symm.trans (by decide +kernel : numericMixedCheck b1703 = true), Bool.true_or]

def b1704 : Bucket := ([1939, 296, 817], [[5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1704 : b1704.2.all (fun w => decide (numericShortKey w = b1704.1)) = true := by decide +kernel

private theorem pass1704 : (mixedCheck b1704 || distinguishes numericPairs b1704) = true := by
  rw [show mixedCheck b1704 = true from (numericMixedCheck_eq b1704).symm.trans (by decide +kernel : numericMixedCheck b1704 = true), Bool.true_or]

def b1705 : Bucket := ([1940, 260, 675], [[7, 6, 5, 4, 4, 4, 4], [7, 7, 7, 7, 3, 2, 1]])

private theorem hs1705 : b1705.2.all (fun w => decide (numericShortKey w = b1705.1)) = true := by decide +kernel

private theorem pass1705 : (mixedCheck b1705 || distinguishes numericPairs b1705) = true := by
  rw [show mixedCheck b1705 = true from (numericMixedCheck_eq b1705).symm.trans (by decide +kernel : numericMixedCheck b1705 = true), Bool.true_or]

def b1706 : Bucket := ([1940, 264, 708], [[6, 4, 4, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs1706 : b1706.2.all (fun w => decide (numericShortKey w = b1706.1)) = true := by decide +kernel

private theorem pass1706 : (mixedCheck b1706 || distinguishes numericPairs b1706) = true := by
  rw [show mixedCheck b1706 = true from (numericMixedCheck_eq b1706).symm.trans (by decide +kernel : numericMixedCheck b1706 = true), Bool.true_or]

def b1707 : Bucket := ([1940, 296, 819], [[5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1707 : b1707.2.all (fun w => decide (numericShortKey w = b1707.1)) = true := by decide +kernel

private theorem pass1707 : (mixedCheck b1707 || distinguishes numericPairs b1707) = true := by
  rw [show mixedCheck b1707 = true from (numericMixedCheck_eq b1707).symm.trans (by decide +kernel : numericMixedCheck b1707 = true), Bool.true_or]

def b1708 : Bucket := ([1940, 309, 906], [[7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1708 : b1708.2.all (fun w => decide (numericShortKey w = b1708.1)) = true := by decide +kernel

private theorem pass1708 : (mixedCheck b1708 || distinguishes numericPairs b1708) = true := by
  rw [show mixedCheck b1708 = true from (numericMixedCheck_eq b1708).symm.trans (by decide +kernel : numericMixedCheck b1708 = true), Bool.true_or]

def b1709 : Bucket := ([1941, 304, 902], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1709 : b1709.2.all (fun w => decide (numericShortKey w = b1709.1)) = true := by decide +kernel

private theorem pass1709 : (mixedCheck b1709 || distinguishes numericPairs b1709) = true := by
  rw [show mixedCheck b1709 = true from (numericMixedCheck_eq b1709).symm.trans (by decide +kernel : numericMixedCheck b1709 = true), Bool.true_or]

def b1710 : Bucket := ([1943, 286, 776], [[6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1710 : b1710.2.all (fun w => decide (numericShortKey w = b1710.1)) = true := by decide +kernel

private theorem pass1710 : (mixedCheck b1710 || distinguishes numericPairs b1710) = true := by
  rw [show mixedCheck b1710 = true from (numericMixedCheck_eq b1710).symm.trans (by decide +kernel : numericMixedCheck b1710 = true), Bool.true_or]

def b1711 : Bucket := ([1944, 264, 718], [[7, 4, 4, 4, 4, 4, 4, 2, 1]])

private theorem hs1711 : b1711.2.all (fun w => decide (numericShortKey w = b1711.1)) = true := by decide +kernel

private theorem pass1711 : (mixedCheck b1711 || distinguishes numericPairs b1711) = true := by
  rw [show mixedCheck b1711 = true from (numericMixedCheck_eq b1711).symm.trans (by decide +kernel : numericMixedCheck b1711 = true), Bool.true_or]

def b1712 : Bucket := ([1945, 277, 746], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1712 : b1712.2.all (fun w => decide (numericShortKey w = b1712.1)) = true := by decide +kernel

private theorem pass1712 : (mixedCheck b1712 || distinguishes numericPairs b1712) = true := by
  rw [show mixedCheck b1712 = true from (numericMixedCheck_eq b1712).symm.trans (by decide +kernel : numericMixedCheck b1712 = true), Bool.true_or]

def b1713 : Bucket := ([1945, 323, 924], [[12, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1713 : b1713.2.all (fun w => decide (numericShortKey w = b1713.1)) = true := by decide +kernel

private theorem pass1713 : (mixedCheck b1713 || distinguishes numericPairs b1713) = true := by
  rw [show mixedCheck b1713 = true from (numericMixedCheck_eq b1713).symm.trans (by decide +kernel : numericMixedCheck b1713 = true), Bool.true_or]

def b1714 : Bucket := ([1945, 330, 1000], [[13, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1714 : b1714.2.all (fun w => decide (numericShortKey w = b1714.1)) = true := by decide +kernel

private theorem pass1714 : (mixedCheck b1714 || distinguishes numericPairs b1714) = true := by
  rw [show mixedCheck b1714 = true from (numericMixedCheck_eq b1714).symm.trans (by decide +kernel : numericMixedCheck b1714 = true), Bool.true_or]

def b1715 : Bucket := ([1946, 272, 724], [[6, 4, 4, 4, 4, 4, 2, 2, 2, 2]])

private theorem hs1715 : b1715.2.all (fun w => decide (numericShortKey w = b1715.1)) = true := by decide +kernel

private theorem pass1715 : (mixedCheck b1715 || distinguishes numericPairs b1715) = true := by
  rw [show mixedCheck b1715 = true from (numericMixedCheck_eq b1715).symm.trans (by decide +kernel : numericMixedCheck b1715 = true), Bool.true_or]

def b1716 : Bucket := ([1946, 277, 756], [[5, 5, 5, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1716 : b1716.2.all (fun w => decide (numericShortKey w = b1716.1)) = true := by decide +kernel

private theorem pass1716 : (mixedCheck b1716 || distinguishes numericPairs b1716) = true := by
  rw [show mixedCheck b1716 = true from (numericMixedCheck_eq b1716).symm.trans (by decide +kernel : numericMixedCheck b1716 = true), Bool.true_or]

def b1717 : Bucket := ([1946, 288, 768], [[6, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1717 : b1717.2.all (fun w => decide (numericShortKey w = b1717.1)) = true := by decide +kernel

private theorem pass1717 : (mixedCheck b1717 || distinguishes numericPairs b1717) = true := by
  rw [show mixedCheck b1717 = true from (numericMixedCheck_eq b1717).symm.trans (by decide +kernel : numericMixedCheck b1717 = true), Bool.true_or]

def b1718 : Bucket := ([1946, 290, 785], [[5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1718 : b1718.2.all (fun w => decide (numericShortKey w = b1718.1)) = true := by decide +kernel

private theorem pass1718 : (mixedCheck b1718 || distinguishes numericPairs b1718) = true := by
  rw [show mixedCheck b1718 = true from (numericMixedCheck_eq b1718).symm.trans (by decide +kernel : numericMixedCheck b1718 = true), Bool.true_or]

def b1719 : Bucket := ([1946, 296, 820], [[7, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1719 : b1719.2.all (fun w => decide (numericShortKey w = b1719.1)) = true := by decide +kernel

private theorem pass1719 : (mixedCheck b1719 || distinguishes numericPairs b1719) = true := by
  rw [show mixedCheck b1719 = true from (numericMixedCheck_eq b1719).symm.trans (by decide +kernel : numericMixedCheck b1719 = true), Bool.true_or]

def b1720 : Bucket := ([1946, 298, 803], [[5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1720 : b1720.2.all (fun w => decide (numericShortKey w = b1720.1)) = true := by decide +kernel

private theorem pass1720 : (mixedCheck b1720 || distinguishes numericPairs b1720) = true := by
  rw [show mixedCheck b1720 = true from (numericMixedCheck_eq b1720).symm.trans (by decide +kernel : numericMixedCheck b1720 = true), Bool.true_or]

def b1721 : Bucket := ([1946, 299, 814], [[5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1721 : b1721.2.all (fun w => decide (numericShortKey w = b1721.1)) = true := by decide +kernel

private theorem pass1721 : (mixedCheck b1721 || distinguishes numericPairs b1721) = true := by
  rw [show mixedCheck b1721 = true from (numericMixedCheck_eq b1721).symm.trans (by decide +kernel : numericMixedCheck b1721 = true), Bool.true_or]

def b1722 : Bucket := ([1946, 323, 938], [[10, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1722 : b1722.2.all (fun w => decide (numericShortKey w = b1722.1)) = true := by decide +kernel

private theorem pass1722 : (mixedCheck b1722 || distinguishes numericPairs b1722) = true := by
  rw [show mixedCheck b1722 = true from (numericMixedCheck_eq b1722).symm.trans (by decide +kernel : numericMixedCheck b1722 = true), Bool.true_or]

def b1723 : Bucket := ([1947, 295, 805], [[7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1723 : b1723.2.all (fun w => decide (numericShortKey w = b1723.1)) = true := by decide +kernel

private theorem pass1723 : (mixedCheck b1723 || distinguishes numericPairs b1723) = true := by
  rw [show mixedCheck b1723 = true from (numericMixedCheck_eq b1723).symm.trans (by decide +kernel : numericMixedCheck b1723 = true), Bool.true_or]

def b1724 : Bucket := ([1947, 295, 824], [[5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1724 : b1724.2.all (fun w => decide (numericShortKey w = b1724.1)) = true := by decide +kernel

private theorem pass1724 : (mixedCheck b1724 || distinguishes numericPairs b1724) = true := by
  rw [show mixedCheck b1724 = true from (numericMixedCheck_eq b1724).symm.trans (by decide +kernel : numericMixedCheck b1724 = true), Bool.true_or]

def b1725 : Bucket := ([1948, 278, 760], [[5, 5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs1725 : b1725.2.all (fun w => decide (numericShortKey w = b1725.1)) = true := by decide +kernel

private theorem pass1725 : (mixedCheck b1725 || distinguishes numericPairs b1725) = true := by
  rw [show mixedCheck b1725 = true from (numericMixedCheck_eq b1725).symm.trans (by decide +kernel : numericMixedCheck b1725 = true), Bool.true_or]

def b1726 : Bucket := ([1948, 305, 908], [[8, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1726 : b1726.2.all (fun w => decide (numericShortKey w = b1726.1)) = true := by decide +kernel

private theorem pass1726 : (mixedCheck b1726 || distinguishes numericPairs b1726) = true := by
  rw [show mixedCheck b1726 = true from (numericMixedCheck_eq b1726).symm.trans (by decide +kernel : numericMixedCheck b1726 = true), Bool.true_or]

def b1727 : Bucket := ([1949, 318, 906], [[8, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1727 : b1727.2.all (fun w => decide (numericShortKey w = b1727.1)) = true := by decide +kernel

private theorem pass1727 : (mixedCheck b1727 || distinguishes numericPairs b1727) = true := by
  rw [show mixedCheck b1727 = true from (numericMixedCheck_eq b1727).symm.trans (by decide +kernel : numericMixedCheck b1727 = true), Bool.true_or]

def b1728 : Bucket := ([1950, 279, 766], [[5, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1728 : b1728.2.all (fun w => decide (numericShortKey w = b1728.1)) = true := by decide +kernel

private theorem pass1728 : (mixedCheck b1728 || distinguishes numericPairs b1728) = true := by
  rw [show mixedCheck b1728 = true from (numericMixedCheck_eq b1728).symm.trans (by decide +kernel : numericMixedCheck b1728 = true), Bool.true_or]

def b1729 : Bucket := ([1951, 295, 806], [[5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1729 : b1729.2.all (fun w => decide (numericShortKey w = b1729.1)) = true := by decide +kernel

private theorem pass1729 : (mixedCheck b1729 || distinguishes numericPairs b1729) = true := by
  rw [show mixedCheck b1729 = true from (numericMixedCheck_eq b1729).symm.trans (by decide +kernel : numericMixedCheck b1729 = true), Bool.true_or]

def b1730 : Bucket := ([1952, 282, 754], [[5, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1730 : b1730.2.all (fun w => decide (numericShortKey w = b1730.1)) = true := by decide +kernel

private theorem pass1730 : (mixedCheck b1730 || distinguishes numericPairs b1730) = true := by
  rw [show mixedCheck b1730 = true from (numericMixedCheck_eq b1730).symm.trans (by decide +kernel : numericMixedCheck b1730 = true), Bool.true_or]

def b1731 : Bucket := ([1953, 271, 708], [[6, 6, 5, 5, 3, 3, 3, 3]])

private theorem hs1731 : b1731.2.all (fun w => decide (numericShortKey w = b1731.1)) = true := by decide +kernel

private theorem pass1731 : (mixedCheck b1731 || distinguishes numericPairs b1731) = true := by
  rw [show mixedCheck b1731 = true from (numericMixedCheck_eq b1731).symm.trans (by decide +kernel : numericMixedCheck b1731 = true), Bool.true_or]

def b1732 : Bucket := ([1953, 280, 753], [[5, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1732 : b1732.2.all (fun w => decide (numericShortKey w = b1732.1)) = true := by decide +kernel

private theorem pass1732 : (mixedCheck b1732 || distinguishes numericPairs b1732) = true := by
  rw [show mixedCheck b1732 = true from (numericMixedCheck_eq b1732).symm.trans (by decide +kernel : numericMixedCheck b1732 = true), Bool.true_or]

def b1733 : Bucket := ([1953, 290, 793], [[5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1733 : b1733.2.all (fun w => decide (numericShortKey w = b1733.1)) = true := by decide +kernel

private theorem pass1733 : (mixedCheck b1733 || distinguishes numericPairs b1733) = true := by
  rw [show mixedCheck b1733 = true from (numericMixedCheck_eq b1733).symm.trans (by decide +kernel : numericMixedCheck b1733 = true), Bool.true_or]

def b1734 : Bucket := ([1953, 293, 783], [[5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1734 : b1734.2.all (fun w => decide (numericShortKey w = b1734.1)) = true := by decide +kernel

private theorem pass1734 : (mixedCheck b1734 || distinguishes numericPairs b1734) = true := by
  rw [show mixedCheck b1734 = true from (numericMixedCheck_eq b1734).symm.trans (by decide +kernel : numericMixedCheck b1734 = true), Bool.true_or]

def b1735 : Bucket := ([1953, 308, 910], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1735 : b1735.2.all (fun w => decide (numericShortKey w = b1735.1)) = true := by decide +kernel

private theorem pass1735 : (mixedCheck b1735 || distinguishes numericPairs b1735) = true := by
  rw [show mixedCheck b1735 = true from (numericMixedCheck_eq b1735).symm.trans (by decide +kernel : numericMixedCheck b1735 = true), Bool.true_or]

def b1736 : Bucket := ([1953, 312, 913], [[10, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1736 : b1736.2.all (fun w => decide (numericShortKey w = b1736.1)) = true := by decide +kernel

private theorem pass1736 : (mixedCheck b1736 || distinguishes numericPairs b1736) = true := by
  rw [show mixedCheck b1736 = true from (numericMixedCheck_eq b1736).symm.trans (by decide +kernel : numericMixedCheck b1736 = true), Bool.true_or]

def b1737 : Bucket := ([1954, 264, 704], [[7, 7, 7, 7, 3, 1, 1, 1]])

private theorem hs1737 : b1737.2.all (fun w => decide (numericShortKey w = b1737.1)) = true := by decide +kernel

private theorem pass1737 : (mixedCheck b1737 || distinguishes numericPairs b1737) = true := by
  rw [show mixedCheck b1737 = true from (numericMixedCheck_eq b1737).symm.trans (by decide +kernel : numericMixedCheck b1737 = true), Bool.true_or]

def b1738 : Bucket := ([1955, 307, 813], [[7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1738 : b1738.2.all (fun w => decide (numericShortKey w = b1738.1)) = true := by decide +kernel

private theorem pass1738 : (mixedCheck b1738 || distinguishes numericPairs b1738) = true := by
  rw [show mixedCheck b1738 = true from (numericMixedCheck_eq b1738).symm.trans (by decide +kernel : numericMixedCheck b1738 = true), Bool.true_or]

def b1739 : Bucket := ([1956, 281, 778], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1739 : b1739.2.all (fun w => decide (numericShortKey w = b1739.1)) = true := by decide +kernel

private theorem pass1739 : (mixedCheck b1739 || distinguishes numericPairs b1739) = true := by
  rw [show mixedCheck b1739 = true from (numericMixedCheck_eq b1739).symm.trans (by decide +kernel : numericMixedCheck b1739 = true), Bool.true_or]

def b1740 : Bucket := ([1956, 282, 787], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1740 : b1740.2.all (fun w => decide (numericShortKey w = b1740.1)) = true := by decide +kernel

private theorem pass1740 : (mixedCheck b1740 || distinguishes numericPairs b1740) = true := by
  rw [show mixedCheck b1740 = true from (numericMixedCheck_eq b1740).symm.trans (by decide +kernel : numericMixedCheck b1740 = true), Bool.true_or]

def b1741 : Bucket := ([1956, 298, 815], [[5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1741 : b1741.2.all (fun w => decide (numericShortKey w = b1741.1)) = true := by decide +kernel

private theorem pass1741 : (mixedCheck b1741 || distinguishes numericPairs b1741) = true := by
  rw [show mixedCheck b1741 = true from (numericMixedCheck_eq b1741).symm.trans (by decide +kernel : numericMixedCheck b1741 = true), Bool.true_or]

def b1742 : Bucket := ([1958, 297, 799], [[5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1742 : b1742.2.all (fun w => decide (numericShortKey w = b1742.1)) = true := by decide +kernel

private theorem pass1742 : (mixedCheck b1742 || distinguishes numericPairs b1742) = true := by
  rw [show mixedCheck b1742 = true from (numericMixedCheck_eq b1742).symm.trans (by decide +kernel : numericMixedCheck b1742 = true), Bool.true_or]

def b1743 : Bucket := ([1958, 311, 922], [[9, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1743 : b1743.2.all (fun w => decide (numericShortKey w = b1743.1)) = true := by decide +kernel

private theorem pass1743 : (mixedCheck b1743 || distinguishes numericPairs b1743) = true := by
  rw [show mixedCheck b1743 = true from (numericMixedCheck_eq b1743).symm.trans (by decide +kernel : numericMixedCheck b1743 = true), Bool.true_or]

def b1744 : Bucket := ([1959, 322, 920], [[11, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1744 : b1744.2.all (fun w => decide (numericShortKey w = b1744.1)) = true := by decide +kernel

private theorem pass1744 : (mixedCheck b1744 || distinguishes numericPairs b1744) = true := by
  rw [show mixedCheck b1744 = true from (numericMixedCheck_eq b1744).symm.trans (by decide +kernel : numericMixedCheck b1744 = true), Bool.true_or]

def b1745 : Bucket := ([1960, 273, 735], [[7, 6, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1745 : b1745.2.all (fun w => decide (numericShortKey w = b1745.1)) = true := by decide +kernel

private theorem pass1745 : (mixedCheck b1745 || distinguishes numericPairs b1745) = true := by
  rw [show mixedCheck b1745 = true from (numericMixedCheck_eq b1745).symm.trans (by decide +kernel : numericMixedCheck b1745 = true), Bool.true_or]

def b1746 : Bucket := ([1960, 294, 867], [[7, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1746 : b1746.2.all (fun w => decide (numericShortKey w = b1746.1)) = true := by decide +kernel

private theorem pass1746 : (mixedCheck b1746 || distinguishes numericPairs b1746) = true := by
  rw [show mixedCheck b1746 = true from (numericMixedCheck_eq b1746).symm.trans (by decide +kernel : numericMixedCheck b1746 = true), Bool.true_or]

def b1747 : Bucket := ([1960, 315, 950], [[9, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1747 : b1747.2.all (fun w => decide (numericShortKey w = b1747.1)) = true := by decide +kernel

private theorem pass1747 : (mixedCheck b1747 || distinguishes numericPairs b1747) = true := by
  rw [show mixedCheck b1747 = true from (numericMixedCheck_eq b1747).symm.trans (by decide +kernel : numericMixedCheck b1747 = true), Bool.true_or]

def b1748 : Bucket := ([1964, 311, 834], [[7, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1748 : b1748.2.all (fun w => decide (numericShortKey w = b1748.1)) = true := by decide +kernel

private theorem pass1748 : (mixedCheck b1748 || distinguishes numericPairs b1748) = true := by
  rw [show mixedCheck b1748 = true from (numericMixedCheck_eq b1748).symm.trans (by decide +kernel : numericMixedCheck b1748 = true), Bool.true_or]

def b1749 : Bucket := ([1965, 268, 717], [[6, 6, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs1749 : b1749.2.all (fun w => decide (numericShortKey w = b1749.1)) = true := by decide +kernel

private theorem pass1749 : (mixedCheck b1749 || distinguishes numericPairs b1749) = true := by
  rw [show mixedCheck b1749 = true from (numericMixedCheck_eq b1749).symm.trans (by decide +kernel : numericMixedCheck b1749 = true), Bool.true_or]

def b1750 : Bucket := ([1965, 295, 818], [[5, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1750 : b1750.2.all (fun w => decide (numericShortKey w = b1750.1)) = true := by decide +kernel

private theorem pass1750 : (mixedCheck b1750 || distinguishes numericPairs b1750) = true := by
  rw [show mixedCheck b1750 = true from (numericMixedCheck_eq b1750).symm.trans (by decide +kernel : numericMixedCheck b1750 = true), Bool.true_or]

def b1751 : Bucket := ([1965, 299, 836], [[7, 7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1751 : b1751.2.all (fun w => decide (numericShortKey w = b1751.1)) = true := by decide +kernel

private theorem pass1751 : (mixedCheck b1751 || distinguishes numericPairs b1751) = true := by
  rw [show mixedCheck b1751 = true from (numericMixedCheck_eq b1751).symm.trans (by decide +kernel : numericMixedCheck b1751 = true), Bool.true_or]

def b1752 : Bucket := ([1966, 284, 761], [[5, 5, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1752 : b1752.2.all (fun w => decide (numericShortKey w = b1752.1)) = true := by decide +kernel

private theorem pass1752 : (mixedCheck b1752 || distinguishes numericPairs b1752) = true := by
  rw [show mixedCheck b1752 = true from (numericMixedCheck_eq b1752).symm.trans (by decide +kernel : numericMixedCheck b1752 = true), Bool.true_or]

def b1753 : Bucket := ([1966, 288, 792], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1753 : b1753.2.all (fun w => decide (numericShortKey w = b1753.1)) = true := by decide +kernel

private theorem pass1753 : (mixedCheck b1753 || distinguishes numericPairs b1753) = true := by
  rw [show mixedCheck b1753 = true from (numericMixedCheck_eq b1753).symm.trans (by decide +kernel : numericMixedCheck b1753 = true), Bool.true_or]

def b1754 : Bucket := ([1966, 301, 821], [[5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1754 : b1754.2.all (fun w => decide (numericShortKey w = b1754.1)) = true := by decide +kernel

private theorem pass1754 : (mixedCheck b1754 || distinguishes numericPairs b1754) = true := by
  rw [show mixedCheck b1754 = true from (numericMixedCheck_eq b1754).symm.trans (by decide +kernel : numericMixedCheck b1754 = true), Bool.true_or]

def b1755 : Bucket := ([1967, 327, 975], [[12, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1755 : b1755.2.all (fun w => decide (numericShortKey w = b1755.1)) = true := by decide +kernel

private theorem pass1755 : (mixedCheck b1755 || distinguishes numericPairs b1755) = true := by
  rw [show mixedCheck b1755 = true from (numericMixedCheck_eq b1755).symm.trans (by decide +kernel : numericMixedCheck b1755 = true), Bool.true_or]

def b1756 : Bucket := ([1967, 330, 978], [[13, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1756 : b1756.2.all (fun w => decide (numericShortKey w = b1756.1)) = true := by decide +kernel

private theorem pass1756 : (mixedCheck b1756 || distinguishes numericPairs b1756) = true := by
  rw [show mixedCheck b1756 = true from (numericMixedCheck_eq b1756).symm.trans (by decide +kernel : numericMixedCheck b1756 = true), Bool.true_or]

def b1757 : Bucket := ([1969, 269, 741], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1757 : b1757.2.all (fun w => decide (numericShortKey w = b1757.1)) = true := by decide +kernel

private theorem pass1757 : (mixedCheck b1757 || distinguishes numericPairs b1757) = true := by
  rw [show mixedCheck b1757 = true from (numericMixedCheck_eq b1757).symm.trans (by decide +kernel : numericMixedCheck b1757 = true), Bool.true_or]

def b1758 : Bucket := ([1970, 295, 811], [[5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1758 : b1758.2.all (fun w => decide (numericShortKey w = b1758.1)) = true := by decide +kernel

private theorem pass1758 : (mixedCheck b1758 || distinguishes numericPairs b1758) = true := by
  rw [show mixedCheck b1758 = true from (numericMixedCheck_eq b1758).symm.trans (by decide +kernel : numericMixedCheck b1758 = true), Bool.true_or]

def b1759 : Bucket := ([1970, 300, 832], [[7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1759 : b1759.2.all (fun w => decide (numericShortKey w = b1759.1)) = true := by decide +kernel

private theorem pass1759 : (mixedCheck b1759 || distinguishes numericPairs b1759) = true := by
  rw [show mixedCheck b1759 = true from (numericMixedCheck_eq b1759).symm.trans (by decide +kernel : numericMixedCheck b1759 = true), Bool.true_or]

def b1760 : Bucket := ([1970, 306, 834], [[7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1760 : b1760.2.all (fun w => decide (numericShortKey w = b1760.1)) = true := by decide +kernel

private theorem pass1760 : (mixedCheck b1760 || distinguishes numericPairs b1760) = true := by
  rw [show mixedCheck b1760 = true from (numericMixedCheck_eq b1760).symm.trans (by decide +kernel : numericMixedCheck b1760 = true), Bool.true_or]

def b1761 : Bucket := ([1972, 297, 880], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1761 : b1761.2.all (fun w => decide (numericShortKey w = b1761.1)) = true := by decide +kernel

private theorem pass1761 : (mixedCheck b1761 || distinguishes numericPairs b1761) = true := by
  rw [show mixedCheck b1761 = true from (numericMixedCheck_eq b1761).symm.trans (by decide +kernel : numericMixedCheck b1761 = true), Bool.true_or]

def b1762 : Bucket := ([1972, 313, 889], [[9, 9, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1762 : b1762.2.all (fun w => decide (numericShortKey w = b1762.1)) = true := by decide +kernel

private theorem pass1762 : (mixedCheck b1762 || distinguishes numericPairs b1762) = true := by
  rw [show mixedCheck b1762 = true from (numericMixedCheck_eq b1762).symm.trans (by decide +kernel : numericMixedCheck b1762 = true), Bool.true_or]

def b1763 : Bucket := ([1972, 325, 936], [[11, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1763 : b1763.2.all (fun w => decide (numericShortKey w = b1763.1)) = true := by decide +kernel

private theorem pass1763 : (mixedCheck b1763 || distinguishes numericPairs b1763) = true := by
  rw [show mixedCheck b1763 = true from (numericMixedCheck_eq b1763).symm.trans (by decide +kernel : numericMixedCheck b1763 = true), Bool.true_or]

def b1764 : Bucket := ([1973, 327, 936], [[13, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1764 : b1764.2.all (fun w => decide (numericShortKey w = b1764.1)) = true := by decide +kernel

private theorem pass1764 : (mixedCheck b1764 || distinguishes numericPairs b1764) = true := by
  rw [show mixedCheck b1764 = true from (numericMixedCheck_eq b1764).symm.trans (by decide +kernel : numericMixedCheck b1764 = true), Bool.true_or]

def b1765 : Bucket := ([1974, 268, 732], [[7, 4, 4, 4, 4, 4, 3, 3, 1]])

private theorem hs1765 : b1765.2.all (fun w => decide (numericShortKey w = b1765.1)) = true := by decide +kernel

private theorem pass1765 : (mixedCheck b1765 || distinguishes numericPairs b1765) = true := by
  rw [show mixedCheck b1765 = true from (numericMixedCheck_eq b1765).symm.trans (by decide +kernel : numericMixedCheck b1765 = true), Bool.true_or]

def b1766 : Bucket := ([1974, 274, 720], [[6, 6, 6, 6, 3, 3, 2, 2]])

private theorem hs1766 : b1766.2.all (fun w => decide (numericShortKey w = b1766.1)) = true := by decide +kernel

private theorem pass1766 : (mixedCheck b1766 || distinguishes numericPairs b1766) = true := by
  rw [show mixedCheck b1766 = true from (numericMixedCheck_eq b1766).symm.trans (by decide +kernel : numericMixedCheck b1766 = true), Bool.true_or]

def b1767 : Bucket := ([1974, 284, 789], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1767 : b1767.2.all (fun w => decide (numericShortKey w = b1767.1)) = true := by decide +kernel

private theorem pass1767 : (mixedCheck b1767 || distinguishes numericPairs b1767) = true := by
  rw [show mixedCheck b1767 = true from (numericMixedCheck_eq b1767).symm.trans (by decide +kernel : numericMixedCheck b1767 = true), Bool.true_or]

def b1768 : Bucket := ([1974, 294, 784], [[6, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1768 : b1768.2.all (fun w => decide (numericShortKey w = b1768.1)) = true := by decide +kernel

private theorem pass1768 : (mixedCheck b1768 || distinguishes numericPairs b1768) = true := by
  rw [show mixedCheck b1768 = true from (numericMixedCheck_eq b1768).symm.trans (by decide +kernel : numericMixedCheck b1768 = true), Bool.true_or]

def b1769 : Bucket := ([1974, 327, 949], [[12, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1769 : b1769.2.all (fun w => decide (numericShortKey w = b1769.1)) = true := by decide +kernel

private theorem pass1769 : (mixedCheck b1769 || distinguishes numericPairs b1769) = true := by
  rw [show mixedCheck b1769 = true from (numericMixedCheck_eq b1769).symm.trans (by decide +kernel : numericMixedCheck b1769 = true), Bool.true_or]

def b1770 : Bucket := ([1975, 261, 675], [[7, 6, 6, 6, 4, 4, 1]])

private theorem hs1770 : b1770.2.all (fun w => decide (numericShortKey w = b1770.1)) = true := by decide +kernel

private theorem pass1770 : (mixedCheck b1770 || distinguishes numericPairs b1770) = true := by
  rw [show mixedCheck b1770 = true from (numericMixedCheck_eq b1770).symm.trans (by decide +kernel : numericMixedCheck b1770 = true), Bool.true_or]

def b1771 : Bucket := ([1975, 281, 770], [[5, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1771 : b1771.2.all (fun w => decide (numericShortKey w = b1771.1)) = true := by decide +kernel

private theorem pass1771 : (mixedCheck b1771 || distinguishes numericPairs b1771) = true := by
  rw [show mixedCheck b1771 = true from (numericMixedCheck_eq b1771).symm.trans (by decide +kernel : numericMixedCheck b1771 = true), Bool.true_or]

def b1772 : Bucket := ([1975, 290, 795], [[5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1772 : b1772.2.all (fun w => decide (numericShortKey w = b1772.1)) = true := by decide +kernel

private theorem pass1772 : (mixedCheck b1772 || distinguishes numericPairs b1772) = true := by
  rw [show mixedCheck b1772 = true from (numericMixedCheck_eq b1772).symm.trans (by decide +kernel : numericMixedCheck b1772 = true), Bool.true_or]

def b1773 : Bucket := ([1976, 298, 815], [[5, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1773 : b1773.2.all (fun w => decide (numericShortKey w = b1773.1)) = true := by decide +kernel

private theorem pass1773 : (mixedCheck b1773 || distinguishes numericPairs b1773) = true := by
  rw [show mixedCheck b1773 = true from (numericMixedCheck_eq b1773).symm.trans (by decide +kernel : numericMixedCheck b1773 = true), Bool.true_or]

def b1774 : Bucket := ([1978, 277, 748], [[5, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1774 : b1774.2.all (fun w => decide (numericShortKey w = b1774.1)) = true := by decide +kernel

private theorem pass1774 : (mixedCheck b1774 || distinguishes numericPairs b1774) = true := by
  rw [show mixedCheck b1774 = true from (numericMixedCheck_eq b1774).symm.trans (by decide +kernel : numericMixedCheck b1774 = true), Bool.true_or]

def b1775 : Bucket := ([1979, 274, 747], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1775 : b1775.2.all (fun w => decide (numericShortKey w = b1775.1)) = true := by decide +kernel

private theorem pass1775 : (mixedCheck b1775 || distinguishes numericPairs b1775) = true := by
  rw [show mixedCheck b1775 = true from (numericMixedCheck_eq b1775).symm.trans (by decide +kernel : numericMixedCheck b1775 = true), Bool.true_or]

def b1776 : Bucket := ([1980, 279, 765], [[5, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1776 : b1776.2.all (fun w => decide (numericShortKey w = b1776.1)) = true := by decide +kernel

private theorem pass1776 : (mixedCheck b1776 || distinguishes numericPairs b1776) = true := by
  rw [show mixedCheck b1776 = true from (numericMixedCheck_eq b1776).symm.trans (by decide +kernel : numericMixedCheck b1776 = true), Bool.true_or]

def b1777 : Bucket := ([1980, 303, 886], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1777 : b1777.2.all (fun w => decide (numericShortKey w = b1777.1)) = true := by decide +kernel

private theorem pass1777 : (mixedCheck b1777 || distinguishes numericPairs b1777) = true := by
  rw [show mixedCheck b1777 = true from (numericMixedCheck_eq b1777).symm.trans (by decide +kernel : numericMixedCheck b1777 = true), Bool.true_or]

def b1778 : Bucket := ([1981, 294, 814], [[5, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1778 : b1778.2.all (fun w => decide (numericShortKey w = b1778.1)) = true := by decide +kernel

private theorem pass1778 : (mixedCheck b1778 || distinguishes numericPairs b1778) = true := by
  rw [show mixedCheck b1778 = true from (numericMixedCheck_eq b1778).symm.trans (by decide +kernel : numericMixedCheck b1778 = true), Bool.true_or]

def b1779 : Bucket := ([1981, 296, 828], [[6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1779 : b1779.2.all (fun w => decide (numericShortKey w = b1779.1)) = true := by decide +kernel

private theorem pass1779 : (mixedCheck b1779 || distinguishes numericPairs b1779) = true := by
  rw [show mixedCheck b1779 = true from (numericMixedCheck_eq b1779).symm.trans (by decide +kernel : numericMixedCheck b1779 = true), Bool.true_or]

def b1780 : Bucket := ([1981, 316, 928], [[10, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1780 : b1780.2.all (fun w => decide (numericShortKey w = b1780.1)) = true := by decide +kernel

private theorem pass1780 : (mixedCheck b1780 || distinguishes numericPairs b1780) = true := by
  rw [show mixedCheck b1780 = true from (numericMixedCheck_eq b1780).symm.trans (by decide +kernel : numericMixedCheck b1780 = true), Bool.true_or]

def b1781 : Bucket := ([1982, 284, 784], [[5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1781 : b1781.2.all (fun w => decide (numericShortKey w = b1781.1)) = true := by decide +kernel

private theorem pass1781 : (mixedCheck b1781 || distinguishes numericPairs b1781) = true := by
  rw [show mixedCheck b1781 = true from (numericMixedCheck_eq b1781).symm.trans (by decide +kernel : numericMixedCheck b1781 = true), Bool.true_or]

def b1782 : Bucket := ([1982, 290, 794], [[5, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1782 : b1782.2.all (fun w => decide (numericShortKey w = b1782.1)) = true := by decide +kernel

private theorem pass1782 : (mixedCheck b1782 || distinguishes numericPairs b1782) = true := by
  rw [show mixedCheck b1782 = true from (numericMixedCheck_eq b1782).symm.trans (by decide +kernel : numericMixedCheck b1782 = true), Bool.true_or]

def b1783 : Bucket := ([1982, 299, 830], [[8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1783 : b1783.2.all (fun w => decide (numericShortKey w = b1783.1)) = true := by decide +kernel

private theorem pass1783 : (mixedCheck b1783 || distinguishes numericPairs b1783) = true := by
  rw [show mixedCheck b1783 = true from (numericMixedCheck_eq b1783).symm.trans (by decide +kernel : numericMixedCheck b1783 = true), Bool.true_or]

def b1784 : Bucket := ([1983, 301, 891], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1784 : b1784.2.all (fun w => decide (numericShortKey w = b1784.1)) = true := by decide +kernel

private theorem pass1784 : (mixedCheck b1784 || distinguishes numericPairs b1784) = true := by
  rw [show mixedCheck b1784 = true from (numericMixedCheck_eq b1784).symm.trans (by decide +kernel : numericMixedCheck b1784 = true), Bool.true_or]

def b1785 : Bucket := ([1983, 303, 825], [[7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1785 : b1785.2.all (fun w => decide (numericShortKey w = b1785.1)) = true := by decide +kernel

private theorem pass1785 : (mixedCheck b1785 || distinguishes numericPairs b1785) = true := by
  rw [show mixedCheck b1785 = true from (numericMixedCheck_eq b1785).symm.trans (by decide +kernel : numericMixedCheck b1785 = true), Bool.true_or]

def b1786 : Bucket := ([1984, 269, 711], [[6, 6, 6, 4, 4, 4, 3, 1]])

private theorem hs1786 : b1786.2.all (fun w => decide (numericShortKey w = b1786.1)) = true := by decide +kernel

private theorem pass1786 : (mixedCheck b1786 || distinguishes numericPairs b1786) = true := by
  rw [show mixedCheck b1786 = true from (numericMixedCheck_eq b1786).symm.trans (by decide +kernel : numericMixedCheck b1786 = true), Bool.true_or]

def b1787 : Bucket := ([1984, 292, 820], [[6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1787 : b1787.2.all (fun w => decide (numericShortKey w = b1787.1)) = true := by decide +kernel

private theorem pass1787 : (mixedCheck b1787 || distinguishes numericPairs b1787) = true := by
  rw [show mixedCheck b1787 = true from (numericMixedCheck_eq b1787).symm.trans (by decide +kernel : numericMixedCheck b1787 = true), Bool.true_or]

def b1788 : Bucket := ([1984, 298, 812], [[5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1788 : b1788.2.all (fun w => decide (numericShortKey w = b1788.1)) = true := by decide +kernel

private theorem pass1788 : (mixedCheck b1788 || distinguishes numericPairs b1788) = true := by
  rw [show mixedCheck b1788 = true from (numericMixedCheck_eq b1788).symm.trans (by decide +kernel : numericMixedCheck b1788 = true), Bool.true_or]

def b1789 : Bucket := ([1985, 290, 808], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1789 : b1789.2.all (fun w => decide (numericShortKey w = b1789.1)) = true := by decide +kernel

private theorem pass1789 : (mixedCheck b1789 || distinguishes numericPairs b1789) = true := by
  rw [show mixedCheck b1789 = true from (numericMixedCheck_eq b1789).symm.trans (by decide +kernel : numericMixedCheck b1789 = true), Bool.true_or]

def b1790 : Bucket := ([1985, 300, 890], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1790 : b1790.2.all (fun w => decide (numericShortKey w = b1790.1)) = true := by decide +kernel

private theorem pass1790 : (mixedCheck b1790 || distinguishes numericPairs b1790) = true := by
  rw [show mixedCheck b1790 = true from (numericMixedCheck_eq b1790).symm.trans (by decide +kernel : numericMixedCheck b1790 = true), Bool.true_or]

def b1791 : Bucket := ([1985, 321, 925], [[10, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1791 : b1791.2.all (fun w => decide (numericShortKey w = b1791.1)) = true := by decide +kernel

private theorem pass1791 : (mixedCheck b1791 || distinguishes numericPairs b1791) = true := by
  rw [show mixedCheck b1791 = true from (numericMixedCheck_eq b1791).symm.trans (by decide +kernel : numericMixedCheck b1791 = true), Bool.true_or]

def chunk13 : List Bucket := [b1664, b1665, b1666, b1667, b1668, b1669, b1670, b1671, b1672, b1673, b1674, b1675, b1676, b1677, b1678, b1679, b1680, b1681, b1682, b1683, b1684, b1685, b1686, b1687, b1688, b1689, b1690, b1691, b1692, b1693, b1694, b1695, b1696, b1697, b1698, b1699, b1700, b1701, b1702, b1703, b1704, b1705, b1706, b1707, b1708, b1709, b1710, b1711, b1712, b1713, b1714, b1715, b1716, b1717, b1718, b1719, b1720, b1721, b1722, b1723, b1724, b1725, b1726, b1727, b1728, b1729, b1730, b1731, b1732, b1733, b1734, b1735, b1736, b1737, b1738, b1739, b1740, b1741, b1742, b1743, b1744, b1745, b1746, b1747, b1748, b1749, b1750, b1751, b1752, b1753, b1754, b1755, b1756, b1757, b1758, b1759, b1760, b1761, b1762, b1763, b1764, b1765, b1766, b1767, b1768, b1769, b1770, b1771, b1772, b1773, b1774, b1775, b1776, b1777, b1778, b1779, b1780, b1781, b1782, b1783, b1784, b1785, b1786, b1787, b1788, b1789, b1790, b1791]

theorem chunk13_checks : chunk13.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, pass1664, pass1665, pass1666, pass1667, pass1668, pass1669, pass1670, pass1671, pass1672, pass1673, pass1674, pass1675, pass1676, pass1677, pass1678, pass1679, pass1680, pass1681, pass1682, pass1683, pass1684, pass1685, pass1686, pass1687, pass1688, pass1689, pass1690, pass1691, pass1692, pass1693, pass1694, pass1695, pass1696, pass1697, pass1698, pass1699, pass1700, pass1701, pass1702, pass1703, pass1704, pass1705, pass1706, pass1707, pass1708, pass1709, pass1710, pass1711, pass1712, pass1713, pass1714, pass1715, pass1716, pass1717, pass1718, pass1719, pass1720, pass1721, pass1722, pass1723, pass1724, pass1725, pass1726, pass1727, pass1728, pass1729, pass1730, pass1731, pass1732, pass1733, pass1734, pass1735, pass1736, pass1737, pass1738, pass1739, pass1740, pass1741, pass1742, pass1743, pass1744, pass1745, pass1746, pass1747, pass1748, pass1749, pass1750, pass1751, pass1752, pass1753, pass1754, pass1755, pass1756, pass1757, pass1758, pass1759, pass1760, pass1761, pass1762, pass1763, pass1764, pass1765, pass1766, pass1767, pass1768, pass1769, pass1770, pass1771, pass1772, pass1773, pass1774, pass1775, pass1776, pass1777, pass1778, pass1779, pass1780, pass1781, pass1782, pass1783, pass1784, pass1785, pass1786, pass1787, pass1788, pass1789, pass1790, pass1791]

theorem chunk13_keys : chunk13.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, hs1664, hs1665, hs1666, hs1667, hs1668, hs1669, hs1670, hs1671, hs1672, hs1673, hs1674, hs1675, hs1676, hs1677, hs1678, hs1679, hs1680, hs1681, hs1682, hs1683, hs1684, hs1685, hs1686, hs1687, hs1688, hs1689, hs1690, hs1691, hs1692, hs1693, hs1694, hs1695, hs1696, hs1697, hs1698, hs1699, hs1700, hs1701, hs1702, hs1703, hs1704, hs1705, hs1706, hs1707, hs1708, hs1709, hs1710, hs1711, hs1712, hs1713, hs1714, hs1715, hs1716, hs1717, hs1718, hs1719, hs1720, hs1721, hs1722, hs1723, hs1724, hs1725, hs1726, hs1727, hs1728, hs1729, hs1730, hs1731, hs1732, hs1733, hs1734, hs1735, hs1736, hs1737, hs1738, hs1739, hs1740, hs1741, hs1742, hs1743, hs1744, hs1745, hs1746, hs1747, hs1748, hs1749, hs1750, hs1751, hs1752, hs1753, hs1754, hs1755, hs1756, hs1757, hs1758, hs1759, hs1760, hs1761, hs1762, hs1763, hs1764, hs1765, hs1766, hs1767, hs1768, hs1769, hs1770, hs1771, hs1772, hs1773, hs1774, hs1775, hs1776, hs1777, hs1778, hs1779, hs1780, hs1781, hs1782, hs1783, hs1784, hs1785, hs1786, hs1787, hs1788, hs1789, hs1790, hs1791]

end AllDiagrams.NumericCompact34
