import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1728 : Bucket := ([1548, 229, 609], [[7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1728 : b1728.2.all (fun w => decide (numericShortKey w = b1728.1)) = true := by decide +kernel

private theorem baseline1728 : (mixedCheck b1728 || distinguishes numericPairs b1728) = true := by
  rw [show mixedCheck b1728 = true from (numericMixedCheck_eq b1728).symm.trans (by decide +kernel : numericMixedCheck b1728 = true), Bool.true_or]

private theorem pass1728 : (mixedCheck b1728 || distinguishes numericPairs b1728 || distinguishes (singletonReturnKey 10) b1728) = true := by
  rw [baseline1728, Bool.true_or]

def b1729 : Bucket := ([1549, 212, 548], [[7, 5, 4, 3, 3, 3, 2, 2]])

private theorem hs1729 : b1729.2.all (fun w => decide (numericShortKey w = b1729.1)) = true := by decide +kernel

private theorem baseline1729 : (mixedCheck b1729 || distinguishes numericPairs b1729) = true := by
  rw [show mixedCheck b1729 = true from (numericMixedCheck_eq b1729).symm.trans (by decide +kernel : numericMixedCheck b1729 = true), Bool.true_or]

private theorem pass1729 : (mixedCheck b1729 || distinguishes numericPairs b1729 || distinguishes (singletonReturnKey 10) b1729) = true := by
  rw [baseline1729, Bool.true_or]

def b1730 : Bucket := ([1549, 230, 613], [[8, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1730 : b1730.2.all (fun w => decide (numericShortKey w = b1730.1)) = true := by decide +kernel

private theorem baseline1730 : (mixedCheck b1730 || distinguishes numericPairs b1730) = true := by
  rw [show mixedCheck b1730 = true from (numericMixedCheck_eq b1730).symm.trans (by decide +kernel : numericMixedCheck b1730 = true), Bool.true_or]

private theorem pass1730 : (mixedCheck b1730 || distinguishes numericPairs b1730 || distinguishes (singletonReturnKey 10) b1730) = true := by
  rw [baseline1730, Bool.true_or]

def b1731 : Bucket := ([1550, 232, 618], [[8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1731 : b1731.2.all (fun w => decide (numericShortKey w = b1731.1)) = true := by decide +kernel

private theorem baseline1731 : (mixedCheck b1731 || distinguishes numericPairs b1731) = true := by
  rw [show mixedCheck b1731 = true from (numericMixedCheck_eq b1731).symm.trans (by decide +kernel : numericMixedCheck b1731 = true), Bool.true_or]

private theorem pass1731 : (mixedCheck b1731 || distinguishes numericPairs b1731 || distinguishes (singletonReturnKey 10) b1731) = true := by
  rw [baseline1731, Bool.true_or]

def b1732 : Bucket := ([1551, 223, 588], [[7, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1732 : b1732.2.all (fun w => decide (numericShortKey w = b1732.1)) = true := by decide +kernel

private theorem baseline1732 : (mixedCheck b1732 || distinguishes numericPairs b1732) = true := by
  rw [show mixedCheck b1732 = true from (numericMixedCheck_eq b1732).symm.trans (by decide +kernel : numericMixedCheck b1732 = true), Bool.true_or]

private theorem pass1732 : (mixedCheck b1732 || distinguishes numericPairs b1732 || distinguishes (singletonReturnKey 10) b1732) = true := by
  rw [baseline1732, Bool.true_or]

def b1733 : Bucket := ([1552, 221, 591], [[8, 7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs1733 : b1733.2.all (fun w => decide (numericShortKey w = b1733.1)) = true := by decide +kernel

private theorem baseline1733 : (mixedCheck b1733 || distinguishes numericPairs b1733) = true := by
  rw [show mixedCheck b1733 = true from (numericMixedCheck_eq b1733).symm.trans (by decide +kernel : numericMixedCheck b1733 = true), Bool.true_or]

private theorem pass1733 : (mixedCheck b1733 || distinguishes numericPairs b1733 || distinguishes (singletonReturnKey 10) b1733) = true := by
  rw [baseline1733, Bool.true_or]

def b1734 : Bucket := ([1553, 219, 593], [[8, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs1734 : b1734.2.all (fun w => decide (numericShortKey w = b1734.1)) = true := by decide +kernel

private theorem baseline1734 : (mixedCheck b1734 || distinguishes numericPairs b1734) = true := by
  rw [show mixedCheck b1734 = true from (numericMixedCheck_eq b1734).symm.trans (by decide +kernel : numericMixedCheck b1734 = true), Bool.true_or]

private theorem pass1734 : (mixedCheck b1734 || distinguishes numericPairs b1734 || distinguishes (singletonReturnKey 10) b1734) = true := by
  rw [baseline1734, Bool.true_or]

def b1735 : Bucket := ([1553, 223, 593], [[7, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1735 : b1735.2.all (fun w => decide (numericShortKey w = b1735.1)) = true := by decide +kernel

private theorem baseline1735 : (mixedCheck b1735 || distinguishes numericPairs b1735) = true := by
  rw [show mixedCheck b1735 = true from (numericMixedCheck_eq b1735).symm.trans (by decide +kernel : numericMixedCheck b1735 = true), Bool.true_or]

private theorem pass1735 : (mixedCheck b1735 || distinguishes numericPairs b1735 || distinguishes (singletonReturnKey 10) b1735) = true := by
  rw [baseline1735, Bool.true_or]

def b1736 : Bucket := ([1553, 223, 595], [[6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1736 : b1736.2.all (fun w => decide (numericShortKey w = b1736.1)) = true := by decide +kernel

private theorem baseline1736 : (mixedCheck b1736 || distinguishes numericPairs b1736) = true := by
  rw [show mixedCheck b1736 = true from (numericMixedCheck_eq b1736).symm.trans (by decide +kernel : numericMixedCheck b1736 = true), Bool.true_or]

private theorem pass1736 : (mixedCheck b1736 || distinguishes numericPairs b1736 || distinguishes (singletonReturnKey 10) b1736) = true := by
  rw [baseline1736, Bool.true_or]

def b1737 : Bucket := ([1553, 233, 619], [[8, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1737 : b1737.2.all (fun w => decide (numericShortKey w = b1737.1)) = true := by decide +kernel

private theorem baseline1737 : (mixedCheck b1737 || distinguishes numericPairs b1737) = true := by
  rw [show mixedCheck b1737 = true from (numericMixedCheck_eq b1737).symm.trans (by decide +kernel : numericMixedCheck b1737 = true), Bool.true_or]

private theorem pass1737 : (mixedCheck b1737 || distinguishes numericPairs b1737 || distinguishes (singletonReturnKey 10) b1737) = true := by
  rw [baseline1737, Bool.true_or]

def b1738 : Bucket := ([1554, 213, 565], [[8, 5, 5, 4, 4, 1, 1, 1], [8, 5, 5, 5, 3, 1, 1, 1]])

private theorem hs1738 : b1738.2.all (fun w => decide (numericShortKey w = b1738.1)) = true := by decide +kernel

private theorem baseline1738 : (mixedCheck b1738 || distinguishes numericPairs b1738) = true := by
  rw [show mixedCheck b1738 = true from (numericMixedCheck_eq b1738).symm.trans (by decide +kernel : numericMixedCheck b1738 = true), Bool.true_or]

private theorem pass1738 : (mixedCheck b1738 || distinguishes numericPairs b1738 || distinguishes (singletonReturnKey 10) b1738) = true := by
  rw [baseline1738, Bool.true_or]

def b1739 : Bucket := ([1554, 230, 610], [[7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1739 : b1739.2.all (fun w => decide (numericShortKey w = b1739.1)) = true := by decide +kernel

private theorem baseline1739 : (mixedCheck b1739 || distinguishes numericPairs b1739) = true := by
  rw [show mixedCheck b1739 = true from (numericMixedCheck_eq b1739).symm.trans (by decide +kernel : numericMixedCheck b1739 = true), Bool.true_or]

private theorem pass1739 : (mixedCheck b1739 || distinguishes numericPairs b1739 || distinguishes (singletonReturnKey 10) b1739) = true := by
  rw [baseline1739, Bool.true_or]

def b1740 : Bucket := ([1555, 215, 568], [[7, 6, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs1740 : b1740.2.all (fun w => decide (numericShortKey w = b1740.1)) = true := by decide +kernel

private theorem baseline1740 : (mixedCheck b1740 || distinguishes numericPairs b1740) = true := by
  rw [show mixedCheck b1740 = true from (numericMixedCheck_eq b1740).symm.trans (by decide +kernel : numericMixedCheck b1740 = true), Bool.true_or]

private theorem pass1740 : (mixedCheck b1740 || distinguishes numericPairs b1740 || distinguishes (singletonReturnKey 10) b1740) = true := by
  rw [baseline1740, Bool.true_or]

def b1741 : Bucket := ([1555, 220, 590], [[7, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs1741 : b1741.2.all (fun w => decide (numericShortKey w = b1741.1)) = true := by decide +kernel

private theorem baseline1741 : (mixedCheck b1741 || distinguishes numericPairs b1741) = true := by
  rw [show mixedCheck b1741 = true from (numericMixedCheck_eq b1741).symm.trans (by decide +kernel : numericMixedCheck b1741 = true), Bool.true_or]

private theorem pass1741 : (mixedCheck b1741 || distinguishes numericPairs b1741 || distinguishes (singletonReturnKey 10) b1741) = true := by
  rw [baseline1741, Bool.true_or]

def b1742 : Bucket := ([1555, 222, 595], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1742 : b1742.2.all (fun w => decide (numericShortKey w = b1742.1)) = true := by decide +kernel

private theorem baseline1742 : (mixedCheck b1742 || distinguishes numericPairs b1742) = true := by
  rw [show mixedCheck b1742 = true from (numericMixedCheck_eq b1742).symm.trans (by decide +kernel : numericMixedCheck b1742 = true), Bool.true_or]

private theorem pass1742 : (mixedCheck b1742 || distinguishes numericPairs b1742 || distinguishes (singletonReturnKey 10) b1742) = true := by
  rw [baseline1742, Bool.true_or]

def b1743 : Bucket := ([1555, 222, 598], [[8, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs1743 : b1743.2.all (fun w => decide (numericShortKey w = b1743.1)) = true := by decide +kernel

private theorem baseline1743 : (mixedCheck b1743 || distinguishes numericPairs b1743) = true := by
  rw [show mixedCheck b1743 = true from (numericMixedCheck_eq b1743).symm.trans (by decide +kernel : numericMixedCheck b1743 = true), Bool.true_or]

private theorem pass1743 : (mixedCheck b1743 || distinguishes numericPairs b1743 || distinguishes (singletonReturnKey 10) b1743) = true := by
  rw [baseline1743, Bool.true_or]

def b1744 : Bucket := ([1556, 216, 560], [[6, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs1744 : b1744.2.all (fun w => decide (numericShortKey w = b1744.1)) = true := by decide +kernel

private theorem baseline1744 : (mixedCheck b1744 || distinguishes numericPairs b1744) = true := by
  rw [show mixedCheck b1744 = true from (numericMixedCheck_eq b1744).symm.trans (by decide +kernel : numericMixedCheck b1744 = true), Bool.true_or]

private theorem pass1744 : (mixedCheck b1744 || distinguishes numericPairs b1744 || distinguishes (singletonReturnKey 10) b1744) = true := by
  rw [baseline1744, Bool.true_or]

def b1745 : Bucket := ([1558, 226, 592], [[8, 7, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1745 : b1745.2.all (fun w => decide (numericShortKey w = b1745.1)) = true := by decide +kernel

private theorem baseline1745 : (mixedCheck b1745 || distinguishes numericPairs b1745) = true := by
  rw [show mixedCheck b1745 = true from (numericMixedCheck_eq b1745).symm.trans (by decide +kernel : numericMixedCheck b1745 = true), Bool.true_or]

private theorem pass1745 : (mixedCheck b1745 || distinguishes numericPairs b1745 || distinguishes (singletonReturnKey 10) b1745) = true := by
  rw [baseline1745, Bool.true_or]

def b1746 : Bucket := ([1558, 231, 613], [[7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1746 : b1746.2.all (fun w => decide (numericShortKey w = b1746.1)) = true := by decide +kernel

private theorem baseline1746 : (mixedCheck b1746 || distinguishes numericPairs b1746) = true := by
  rw [show mixedCheck b1746 = true from (numericMixedCheck_eq b1746).symm.trans (by decide +kernel : numericMixedCheck b1746 = true), Bool.true_or]

private theorem pass1746 : (mixedCheck b1746 || distinguishes numericPairs b1746 || distinguishes (singletonReturnKey 10) b1746) = true := by
  rw [baseline1746, Bool.true_or]

def b1747 : Bucket := ([1560, 234, 624], [[8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1747 : b1747.2.all (fun w => decide (numericShortKey w = b1747.1)) = true := by decide +kernel

private theorem baseline1747 : (mixedCheck b1747 || distinguishes numericPairs b1747) = true := by
  rw [show mixedCheck b1747 = true from (numericMixedCheck_eq b1747).symm.trans (by decide +kernel : numericMixedCheck b1747 = true), Bool.true_or]

private theorem pass1747 : (mixedCheck b1747 || distinguishes numericPairs b1747 || distinguishes (singletonReturnKey 10) b1747) = true := by
  rw [baseline1747, Bool.true_or]

def b1748 : Bucket := ([1561, 214, 561], [[6, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1748 : b1748.2.all (fun w => decide (numericShortKey w = b1748.1)) = true := by decide +kernel

private theorem baseline1748 : (mixedCheck b1748 || distinguishes numericPairs b1748) = true := by
  rw [show mixedCheck b1748 = true from (numericMixedCheck_eq b1748).symm.trans (by decide +kernel : numericMixedCheck b1748 = true), Bool.true_or]

private theorem pass1748 : (mixedCheck b1748 || distinguishes numericPairs b1748 || distinguishes (singletonReturnKey 10) b1748) = true := by
  rw [baseline1748, Bool.true_or]

def b1749 : Bucket := ([1561, 225, 605], [[8, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1749 : b1749.2.all (fun w => decide (numericShortKey w = b1749.1)) = true := by decide +kernel

private theorem baseline1749 : (mixedCheck b1749 || distinguishes numericPairs b1749) = true := by
  rw [show mixedCheck b1749 = true from (numericMixedCheck_eq b1749).symm.trans (by decide +kernel : numericMixedCheck b1749 = true), Bool.true_or]

private theorem pass1749 : (mixedCheck b1749 || distinguishes numericPairs b1749 || distinguishes (singletonReturnKey 10) b1749) = true := by
  rw [baseline1749, Bool.true_or]

def b1750 : Bucket := ([1561, 228, 617], [[9, 6, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1750 : b1750.2.all (fun w => decide (numericShortKey w = b1750.1)) = true := by decide +kernel

private theorem baseline1750 : (mixedCheck b1750 || distinguishes numericPairs b1750) = true := by
  rw [show mixedCheck b1750 = true from (numericMixedCheck_eq b1750).symm.trans (by decide +kernel : numericMixedCheck b1750 = true), Bool.true_or]

private theorem pass1750 : (mixedCheck b1750 || distinguishes numericPairs b1750 || distinguishes (singletonReturnKey 10) b1750) = true := by
  rw [baseline1750, Bool.true_or]

def b1751 : Bucket := ([1562, 211, 540], [[7, 6, 5, 4, 3, 2, 2], [7, 7, 5, 4, 3, 2, 1]])

private theorem hs1751 : b1751.2.all (fun w => decide (numericShortKey w = b1751.1)) = true := by decide +kernel

private theorem baseline1751 : (mixedCheck b1751 || distinguishes numericPairs b1751) = true := by
  rw [show mixedCheck b1751 = true from (numericMixedCheck_eq b1751).symm.trans (by decide +kernel : numericMixedCheck b1751 = true), Bool.true_or]

private theorem pass1751 : (mixedCheck b1751 || distinguishes numericPairs b1751 || distinguishes (singletonReturnKey 10) b1751) = true := by
  rw [baseline1751, Bool.true_or]

def b1752 : Bucket := ([1562, 239, 650], [[10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1752 : b1752.2.all (fun w => decide (numericShortKey w = b1752.1)) = true := by decide +kernel

private theorem baseline1752 : (mixedCheck b1752 || distinguishes numericPairs b1752) = true := by
  rw [show mixedCheck b1752 = true from (numericMixedCheck_eq b1752).symm.trans (by decide +kernel : numericMixedCheck b1752 = true), Bool.true_or]

private theorem pass1752 : (mixedCheck b1752 || distinguishes numericPairs b1752 || distinguishes (singletonReturnKey 10) b1752) = true := by
  rw [baseline1752, Bool.true_or]

def b1753 : Bucket := ([1563, 220, 595], [[7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1753 : b1753.2.all (fun w => decide (numericShortKey w = b1753.1)) = true := by decide +kernel

private theorem baseline1753 : (mixedCheck b1753 || distinguishes numericPairs b1753) = true := by
  rw [show mixedCheck b1753 = true from (numericMixedCheck_eq b1753).symm.trans (by decide +kernel : numericMixedCheck b1753 = true), Bool.true_or]

private theorem pass1753 : (mixedCheck b1753 || distinguishes numericPairs b1753 || distinguishes (singletonReturnKey 10) b1753) = true := by
  rw [baseline1753, Bool.true_or]

def b1754 : Bucket := ([1565, 217, 577], [[6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1754 : b1754.2.all (fun w => decide (numericShortKey w = b1754.1)) = true := by decide +kernel

private theorem baseline1754 : (mixedCheck b1754 || distinguishes numericPairs b1754) = true := by
  rw [show mixedCheck b1754 = true from (numericMixedCheck_eq b1754).symm.trans (by decide +kernel : numericMixedCheck b1754 = true), Bool.true_or]

private theorem pass1754 : (mixedCheck b1754 || distinguishes numericPairs b1754 || distinguishes (singletonReturnKey 10) b1754) = true := by
  rw [baseline1754, Bool.true_or]

def b1755 : Bucket := ([1565, 232, 635], [[8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1755 : b1755.2.all (fun w => decide (numericShortKey w = b1755.1)) = true := by decide +kernel

private theorem baseline1755 : (mixedCheck b1755 || distinguishes numericPairs b1755) = true := by
  rw [show mixedCheck b1755 = true from (numericMixedCheck_eq b1755).symm.trans (by decide +kernel : numericMixedCheck b1755 = true), Bool.true_or]

private theorem pass1755 : (mixedCheck b1755 || distinguishes numericPairs b1755 || distinguishes (singletonReturnKey 10) b1755) = true := by
  rw [baseline1755, Bool.true_or]

def b1756 : Bucket := ([1568, 209, 542], [[7, 5, 5, 5, 3, 2, 1, 1]])

private theorem hs1756 : b1756.2.all (fun w => decide (numericShortKey w = b1756.1)) = true := by decide +kernel

private theorem baseline1756 : (mixedCheck b1756 || distinguishes numericPairs b1756) = true := by
  rw [show mixedCheck b1756 = true from (numericMixedCheck_eq b1756).symm.trans (by decide +kernel : numericMixedCheck b1756 = true), Bool.true_or]

private theorem pass1756 : (mixedCheck b1756 || distinguishes numericPairs b1756 || distinguishes (singletonReturnKey 10) b1756) = true := by
  rw [baseline1756, Bool.true_or]

def b1757 : Bucket := ([1569, 212, 547], [[6, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs1757 : b1757.2.all (fun w => decide (numericShortKey w = b1757.1)) = true := by decide +kernel

private theorem baseline1757 : (mixedCheck b1757 || distinguishes numericPairs b1757) = true := by
  rw [show mixedCheck b1757 = true from (numericMixedCheck_eq b1757).symm.trans (by decide +kernel : numericMixedCheck b1757 = true), Bool.true_or]

private theorem pass1757 : (mixedCheck b1757 || distinguishes numericPairs b1757 || distinguishes (singletonReturnKey 10) b1757) = true := by
  rw [baseline1757, Bool.true_or]

def b1758 : Bucket := ([1570, 210, 544], [[6, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs1758 : b1758.2.all (fun w => decide (numericShortKey w = b1758.1)) = true := by decide +kernel

private theorem baseline1758 : (mixedCheck b1758 || distinguishes numericPairs b1758) = true := by
  rw [show mixedCheck b1758 = true from (numericMixedCheck_eq b1758).symm.trans (by decide +kernel : numericMixedCheck b1758 = true), Bool.true_or]

private theorem pass1758 : (mixedCheck b1758 || distinguishes numericPairs b1758 || distinguishes (singletonReturnKey 10) b1758) = true := by
  rw [baseline1758, Bool.true_or]

def b1759 : Bucket := ([1570, 231, 634], [[8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1759 : b1759.2.all (fun w => decide (numericShortKey w = b1759.1)) = true := by decide +kernel

private theorem baseline1759 : (mixedCheck b1759 || distinguishes numericPairs b1759) = true := by
  rw [show mixedCheck b1759 = true from (numericMixedCheck_eq b1759).symm.trans (by decide +kernel : numericMixedCheck b1759 = true), Bool.true_or]

private theorem pass1759 : (mixedCheck b1759 || distinguishes numericPairs b1759 || distinguishes (singletonReturnKey 10) b1759) = true := by
  rw [baseline1759, Bool.true_or]

def b1760 : Bucket := ([1570, 237, 640], [[9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1760 : b1760.2.all (fun w => decide (numericShortKey w = b1760.1)) = true := by decide +kernel

private theorem baseline1760 : (mixedCheck b1760 || distinguishes numericPairs b1760) = true := by
  rw [show mixedCheck b1760 = true from (numericMixedCheck_eq b1760).symm.trans (by decide +kernel : numericMixedCheck b1760 = true), Bool.true_or]

private theorem pass1760 : (mixedCheck b1760 || distinguishes numericPairs b1760 || distinguishes (singletonReturnKey 10) b1760) = true := by
  rw [baseline1760, Bool.true_or]

def b1761 : Bucket := ([1570, 237, 657], [[9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1761 : b1761.2.all (fun w => decide (numericShortKey w = b1761.1)) = true := by decide +kernel

private theorem baseline1761 : (mixedCheck b1761 || distinguishes numericPairs b1761) = true := by
  rw [show mixedCheck b1761 = true from (numericMixedCheck_eq b1761).symm.trans (by decide +kernel : numericMixedCheck b1761 = true), Bool.true_or]

private theorem pass1761 : (mixedCheck b1761 || distinguishes numericPairs b1761 || distinguishes (singletonReturnKey 10) b1761) = true := by
  rw [baseline1761, Bool.true_or]

def b1762 : Bucket := ([1572, 219, 586], [[6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1762 : b1762.2.all (fun w => decide (numericShortKey w = b1762.1)) = true := by decide +kernel

private theorem baseline1762 : (mixedCheck b1762 || distinguishes numericPairs b1762) = true := by
  rw [show mixedCheck b1762 = true from (numericMixedCheck_eq b1762).symm.trans (by decide +kernel : numericMixedCheck b1762 = true), Bool.true_or]

private theorem pass1762 : (mixedCheck b1762 || distinguishes numericPairs b1762 || distinguishes (singletonReturnKey 10) b1762) = true := by
  rw [baseline1762, Bool.true_or]

def b1763 : Bucket := ([1572, 228, 618], [[7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1763 : b1763.2.all (fun w => decide (numericShortKey w = b1763.1)) = true := by decide +kernel

private theorem baseline1763 : (mixedCheck b1763 || distinguishes numericPairs b1763) = true := by
  rw [show mixedCheck b1763 = true from (numericMixedCheck_eq b1763).symm.trans (by decide +kernel : numericMixedCheck b1763 = true), Bool.true_or]

private theorem pass1763 : (mixedCheck b1763 || distinguishes numericPairs b1763 || distinguishes (singletonReturnKey 10) b1763) = true := by
  rw [baseline1763, Bool.true_or]

def b1764 : Bucket := ([1573, 215, 558], [[7, 5, 5, 3, 3, 2, 2, 2]])

private theorem hs1764 : b1764.2.all (fun w => decide (numericShortKey w = b1764.1)) = true := by decide +kernel

private theorem baseline1764 : (mixedCheck b1764 || distinguishes numericPairs b1764) = true := by
  rw [show mixedCheck b1764 = true from (numericMixedCheck_eq b1764).symm.trans (by decide +kernel : numericMixedCheck b1764 = true), Bool.true_or]

private theorem pass1764 : (mixedCheck b1764 || distinguishes numericPairs b1764 || distinguishes (singletonReturnKey 10) b1764) = true := by
  rw [baseline1764, Bool.true_or]

def b1765 : Bucket := ([1573, 230, 625], [[7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1765 : b1765.2.all (fun w => decide (numericShortKey w = b1765.1)) = true := by decide +kernel

private theorem baseline1765 : (mixedCheck b1765 || distinguishes numericPairs b1765) = true := by
  rw [show mixedCheck b1765 = true from (numericMixedCheck_eq b1765).symm.trans (by decide +kernel : numericMixedCheck b1765 = true), Bool.true_or]

private theorem pass1765 : (mixedCheck b1765 || distinguishes numericPairs b1765 || distinguishes (singletonReturnKey 10) b1765) = true := by
  rw [baseline1765, Bool.true_or]

def b1766 : Bucket := ([1574, 224, 599], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1766 : b1766.2.all (fun w => decide (numericShortKey w = b1766.1)) = true := by decide +kernel

private theorem baseline1766 : (mixedCheck b1766 || distinguishes numericPairs b1766) = true := by
  rw [show mixedCheck b1766 = true from (numericMixedCheck_eq b1766).symm.trans (by decide +kernel : numericMixedCheck b1766 = true), Bool.true_or]

private theorem pass1766 : (mixedCheck b1766 || distinguishes numericPairs b1766 || distinguishes (singletonReturnKey 10) b1766) = true := by
  rw [baseline1766, Bool.true_or]

def b1767 : Bucket := ([1574, 236, 636], [[9, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1767 : b1767.2.all (fun w => decide (numericShortKey w = b1767.1)) = true := by decide +kernel

private theorem baseline1767 : (mixedCheck b1767 || distinguishes numericPairs b1767) = true := by
  rw [show mixedCheck b1767 = true from (numericMixedCheck_eq b1767).symm.trans (by decide +kernel : numericMixedCheck b1767 = true), Bool.true_or]

private theorem pass1767 : (mixedCheck b1767 || distinguishes numericPairs b1767 || distinguishes (singletonReturnKey 10) b1767) = true := by
  rw [baseline1767, Bool.true_or]

def b1768 : Bucket := ([1575, 228, 622], [[8, 7, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1768 : b1768.2.all (fun w => decide (numericShortKey w = b1768.1)) = true := by decide +kernel

private theorem baseline1768 : (mixedCheck b1768 || distinguishes numericPairs b1768) = true := by
  rw [show mixedCheck b1768 = true from (numericMixedCheck_eq b1768).symm.trans (by decide +kernel : numericMixedCheck b1768 = true), Bool.true_or]

private theorem pass1768 : (mixedCheck b1768 || distinguishes numericPairs b1768 || distinguishes (singletonReturnKey 10) b1768) = true := by
  rw [baseline1768, Bool.true_or]

def b1769 : Bucket := ([1575, 230, 617], [[7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1769 : b1769.2.all (fun w => decide (numericShortKey w = b1769.1)) = true := by decide +kernel

private theorem baseline1769 : (mixedCheck b1769 || distinguishes numericPairs b1769) = true := by
  rw [show mixedCheck b1769 = true from (numericMixedCheck_eq b1769).symm.trans (by decide +kernel : numericMixedCheck b1769 = true), Bool.true_or]

private theorem pass1769 : (mixedCheck b1769 || distinguishes numericPairs b1769 || distinguishes (singletonReturnKey 10) b1769) = true := by
  rw [baseline1769, Bool.true_or]

def b1770 : Bucket := ([1575, 230, 640], [[9, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1770 : b1770.2.all (fun w => decide (numericShortKey w = b1770.1)) = true := by decide +kernel

private theorem baseline1770 : (mixedCheck b1770 || distinguishes numericPairs b1770) = true := by
  rw [show mixedCheck b1770 = true from (numericMixedCheck_eq b1770).symm.trans (by decide +kernel : numericMixedCheck b1770 = true), Bool.true_or]

private theorem pass1770 : (mixedCheck b1770 || distinguishes numericPairs b1770 || distinguishes (singletonReturnKey 10) b1770) = true := by
  rw [baseline1770, Bool.true_or]

def b1771 : Bucket := ([1575, 234, 637], [[8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1771 : b1771.2.all (fun w => decide (numericShortKey w = b1771.1)) = true := by decide +kernel

private theorem baseline1771 : (mixedCheck b1771 || distinguishes numericPairs b1771) = true := by
  rw [show mixedCheck b1771 = true from (numericMixedCheck_eq b1771).symm.trans (by decide +kernel : numericMixedCheck b1771 = true), Bool.true_or]

private theorem pass1771 : (mixedCheck b1771 || distinguishes numericPairs b1771 || distinguishes (singletonReturnKey 10) b1771) = true := by
  rw [baseline1771, Bool.true_or]

def b1772 : Bucket := ([1577, 218, 568], [[6, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1772 : b1772.2.all (fun w => decide (numericShortKey w = b1772.1)) = true := by decide +kernel

private theorem baseline1772 : (mixedCheck b1772 || distinguishes numericPairs b1772) = true := by
  rw [show mixedCheck b1772 = true from (numericMixedCheck_eq b1772).symm.trans (by decide +kernel : numericMixedCheck b1772 = true), Bool.true_or]

private theorem pass1772 : (mixedCheck b1772 || distinguishes numericPairs b1772 || distinguishes (singletonReturnKey 10) b1772) = true := by
  rw [baseline1772, Bool.true_or]

def b1773 : Bucket := ([1577, 222, 597], [[6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1773 : b1773.2.all (fun w => decide (numericShortKey w = b1773.1)) = true := by decide +kernel

private theorem baseline1773 : (mixedCheck b1773 || distinguishes numericPairs b1773) = true := by
  rw [show mixedCheck b1773 = true from (numericMixedCheck_eq b1773).symm.trans (by decide +kernel : numericMixedCheck b1773 = true), Bool.true_or]

private theorem pass1773 : (mixedCheck b1773 || distinguishes numericPairs b1773 || distinguishes (singletonReturnKey 10) b1773) = true := by
  rw [baseline1773, Bool.true_or]

def b1774 : Bucket := ([1579, 226, 621], [[8, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1774 : b1774.2.all (fun w => decide (numericShortKey w = b1774.1)) = true := by decide +kernel

private theorem baseline1774 : (mixedCheck b1774 || distinguishes numericPairs b1774) = true := by
  rw [show mixedCheck b1774 = true from (numericMixedCheck_eq b1774).symm.trans (by decide +kernel : numericMixedCheck b1774 = true), Bool.true_or]

private theorem pass1774 : (mixedCheck b1774 || distinguishes numericPairs b1774 || distinguishes (singletonReturnKey 10) b1774) = true := by
  rw [baseline1774, Bool.true_or]

def b1775 : Bucket := ([1580, 217, 564], [[7, 6, 4, 4, 2, 2, 2, 2]])

private theorem hs1775 : b1775.2.all (fun w => decide (numericShortKey w = b1775.1)) = true := by decide +kernel

private theorem baseline1775 : (mixedCheck b1775 || distinguishes numericPairs b1775) = true := by
  rw [show mixedCheck b1775 = true from (numericMixedCheck_eq b1775).symm.trans (by decide +kernel : numericMixedCheck b1775 = true), Bool.true_or]

private theorem pass1775 : (mixedCheck b1775 || distinguishes numericPairs b1775 || distinguishes (singletonReturnKey 10) b1775) = true := by
  rw [baseline1775, Bool.true_or]

def b1776 : Bucket := ([1580, 227, 618], [[7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1776 : b1776.2.all (fun w => decide (numericShortKey w = b1776.1)) = true := by decide +kernel

private theorem baseline1776 : (mixedCheck b1776 || distinguishes numericPairs b1776) = true := by
  rw [show mixedCheck b1776 = true from (numericMixedCheck_eq b1776).symm.trans (by decide +kernel : numericMixedCheck b1776 = true), Bool.true_or]

private theorem pass1776 : (mixedCheck b1776 || distinguishes numericPairs b1776 || distinguishes (singletonReturnKey 10) b1776) = true := by
  rw [baseline1776, Bool.true_or]

def b1777 : Bucket := ([1581, 209, 545], [[7, 5, 5, 4, 4, 2, 1, 1]])

private theorem hs1777 : b1777.2.all (fun w => decide (numericShortKey w = b1777.1)) = true := by decide +kernel

private theorem baseline1777 : (mixedCheck b1777 || distinguishes numericPairs b1777) = true := by
  rw [show mixedCheck b1777 = true from (numericMixedCheck_eq b1777).symm.trans (by decide +kernel : numericMixedCheck b1777 = true), Bool.true_or]

private theorem pass1777 : (mixedCheck b1777 || distinguishes numericPairs b1777 || distinguishes (singletonReturnKey 10) b1777) = true := by
  rw [baseline1777, Bool.true_or]

def b1778 : Bucket := ([1581, 224, 607], [[9, 4, 3, 3, 3, 3, 2, 1, 1], [9, 7, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs1778 : b1778.2.all (fun w => decide (numericShortKey w = b1778.1)) = true := by decide +kernel

private theorem baseline1778 : (mixedCheck b1778 || distinguishes numericPairs b1778) = true := by
  rw [show mixedCheck b1778 = true from (numericMixedCheck_eq b1778).symm.trans (by decide +kernel : numericMixedCheck b1778 = true), Bool.true_or]

private theorem pass1778 : (mixedCheck b1778 || distinguishes numericPairs b1778 || distinguishes (singletonReturnKey 10) b1778) = true := by
  rw [baseline1778, Bool.true_or]

def b1779 : Bucket := ([1582, 216, 560], [[7, 7, 4, 3, 3, 3, 1, 1]])

private theorem hs1779 : b1779.2.all (fun w => decide (numericShortKey w = b1779.1)) = true := by decide +kernel

private theorem baseline1779 : (mixedCheck b1779 || distinguishes numericPairs b1779) = true := by
  rw [show mixedCheck b1779 = true from (numericMixedCheck_eq b1779).symm.trans (by decide +kernel : numericMixedCheck b1779 = true), Bool.true_or]

private theorem pass1779 : (mixedCheck b1779 || distinguishes numericPairs b1779 || distinguishes (singletonReturnKey 10) b1779) = true := by
  rw [baseline1779, Bool.true_or]

def b1780 : Bucket := ([1582, 223, 593], [[7, 7, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1780 : b1780.2.all (fun w => decide (numericShortKey w = b1780.1)) = true := by decide +kernel

private theorem baseline1780 : (mixedCheck b1780 || distinguishes numericPairs b1780) = true := by
  rw [show mixedCheck b1780 = true from (numericMixedCheck_eq b1780).symm.trans (by decide +kernel : numericMixedCheck b1780 = true), Bool.true_or]

private theorem pass1780 : (mixedCheck b1780 || distinguishes numericPairs b1780 || distinguishes (singletonReturnKey 10) b1780) = true := by
  rw [baseline1780, Bool.true_or]

def b1781 : Bucket := ([1583, 235, 655], [[9, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1781 : b1781.2.all (fun w => decide (numericShortKey w = b1781.1)) = true := by decide +kernel

private theorem baseline1781 : (mixedCheck b1781 || distinguishes numericPairs b1781) = true := by
  rw [show mixedCheck b1781 = true from (numericMixedCheck_eq b1781).symm.trans (by decide +kernel : numericMixedCheck b1781 = true), Bool.true_or]

private theorem pass1781 : (mixedCheck b1781 || distinguishes numericPairs b1781 || distinguishes (singletonReturnKey 10) b1781) = true := by
  rw [baseline1781, Bool.true_or]

def b1782 : Bucket := ([1584, 210, 547], [[7, 5, 4, 4, 4, 2, 2, 1]])

private theorem hs1782 : b1782.2.all (fun w => decide (numericShortKey w = b1782.1)) = true := by decide +kernel

private theorem baseline1782 : (mixedCheck b1782 || distinguishes numericPairs b1782) = true := by
  rw [show mixedCheck b1782 = true from (numericMixedCheck_eq b1782).symm.trans (by decide +kernel : numericMixedCheck b1782 = true), Bool.true_or]

private theorem pass1782 : (mixedCheck b1782 || distinguishes numericPairs b1782 || distinguishes (singletonReturnKey 10) b1782) = true := by
  rw [baseline1782, Bool.true_or]

def b1783 : Bucket := ([1584, 220, 583], [[6, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1783 : b1783.2.all (fun w => decide (numericShortKey w = b1783.1)) = true := by decide +kernel

private theorem baseline1783 : (mixedCheck b1783 || distinguishes numericPairs b1783) = true := by
  rw [show mixedCheck b1783 = true from (numericMixedCheck_eq b1783).symm.trans (by decide +kernel : numericMixedCheck b1783 = true), Bool.true_or]

private theorem pass1783 : (mixedCheck b1783 || distinguishes numericPairs b1783 || distinguishes (singletonReturnKey 10) b1783) = true := by
  rw [baseline1783, Bool.true_or]

def b1784 : Bucket := ([1585, 237, 647], [[9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1784 : b1784.2.all (fun w => decide (numericShortKey w = b1784.1)) = true := by decide +kernel

private theorem baseline1784 : (mixedCheck b1784 || distinguishes numericPairs b1784) = true := by
  rw [show mixedCheck b1784 = true from (numericMixedCheck_eq b1784).symm.trans (by decide +kernel : numericMixedCheck b1784 = true), Bool.true_or]

private theorem pass1784 : (mixedCheck b1784 || distinguishes numericPairs b1784 || distinguishes (singletonReturnKey 10) b1784) = true := by
  rw [baseline1784, Bool.true_or]

def b1785 : Bucket := ([1586, 217, 570], [[6, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs1785 : b1785.2.all (fun w => decide (numericShortKey w = b1785.1)) = true := by decide +kernel

private theorem baseline1785 : (mixedCheck b1785 || distinguishes numericPairs b1785) = true := by
  rw [show mixedCheck b1785 = true from (numericMixedCheck_eq b1785).symm.trans (by decide +kernel : numericMixedCheck b1785 = true), Bool.true_or]

private theorem pass1785 : (mixedCheck b1785 || distinguishes numericPairs b1785 || distinguishes (singletonReturnKey 10) b1785) = true := by
  rw [baseline1785, Bool.true_or]

def b1786 : Bucket := ([1588, 222, 605], [[7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1786 : b1786.2.all (fun w => decide (numericShortKey w = b1786.1)) = true := by decide +kernel

private theorem baseline1786 : (mixedCheck b1786 || distinguishes numericPairs b1786) = true := by
  rw [show mixedCheck b1786 = true from (numericMixedCheck_eq b1786).symm.trans (by decide +kernel : numericMixedCheck b1786 = true), Bool.true_or]

private theorem pass1786 : (mixedCheck b1786 || distinguishes numericPairs b1786 || distinguishes (singletonReturnKey 10) b1786) = true := by
  rw [baseline1786, Bool.true_or]

def b1787 : Bucket := ([1588, 225, 607], [[6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1787 : b1787.2.all (fun w => decide (numericShortKey w = b1787.1)) = true := by decide +kernel

private theorem baseline1787 : (mixedCheck b1787 || distinguishes numericPairs b1787) = true := by
  rw [show mixedCheck b1787 = true from (numericMixedCheck_eq b1787).symm.trans (by decide +kernel : numericMixedCheck b1787 = true), Bool.true_or]

private theorem pass1787 : (mixedCheck b1787 || distinguishes numericPairs b1787 || distinguishes (singletonReturnKey 10) b1787) = true := by
  rw [baseline1787, Bool.true_or]

def b1788 : Bucket := ([1589, 239, 659], [[10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1788 : b1788.2.all (fun w => decide (numericShortKey w = b1788.1)) = true := by decide +kernel

private theorem baseline1788 : (mixedCheck b1788 || distinguishes numericPairs b1788) = true := by
  rw [show mixedCheck b1788 = true from (numericMixedCheck_eq b1788).symm.trans (by decide +kernel : numericMixedCheck b1788 = true), Bool.true_or]

private theorem pass1788 : (mixedCheck b1788 || distinguishes numericPairs b1788 || distinguishes (singletonReturnKey 10) b1788) = true := by
  rw [baseline1788, Bool.true_or]

def b1789 : Bucket := ([1590, 221, 583], [[6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1789 : b1789.2.all (fun w => decide (numericShortKey w = b1789.1)) = true := by decide +kernel

private theorem baseline1789 : (mixedCheck b1789 || distinguishes numericPairs b1789) = true := by
  rw [show mixedCheck b1789 = true from (numericMixedCheck_eq b1789).symm.trans (by decide +kernel : numericMixedCheck b1789 = true), Bool.true_or]

private theorem pass1789 : (mixedCheck b1789 || distinguishes numericPairs b1789 || distinguishes (singletonReturnKey 10) b1789) = true := by
  rw [baseline1789, Bool.true_or]

def b1790 : Bucket := ([1592, 219, 585], [[7, 6, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1790 : b1790.2.all (fun w => decide (numericShortKey w = b1790.1)) = true := by decide +kernel

private theorem baseline1790 : (mixedCheck b1790 || distinguishes numericPairs b1790) = true := by
  rw [show mixedCheck b1790 = true from (numericMixedCheck_eq b1790).symm.trans (by decide +kernel : numericMixedCheck b1790 = true), Bool.true_or]

private theorem pass1790 : (mixedCheck b1790 || distinguishes numericPairs b1790 || distinguishes (singletonReturnKey 10) b1790) = true := by
  rw [baseline1790, Bool.true_or]

def b1791 : Bucket := ([1593, 218, 574], [[6, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs1791 : b1791.2.all (fun w => decide (numericShortKey w = b1791.1)) = true := by decide +kernel

private theorem baseline1791 : (mixedCheck b1791 || distinguishes numericPairs b1791) = true := by
  rw [show mixedCheck b1791 = true from (numericMixedCheck_eq b1791).symm.trans (by decide +kernel : numericMixedCheck b1791 = true), Bool.true_or]

private theorem pass1791 : (mixedCheck b1791 || distinguishes numericPairs b1791 || distinguishes (singletonReturnKey 10) b1791) = true := by
  rw [baseline1791, Bool.true_or]

def chunk27 : List Bucket := [b1728, b1729, b1730, b1731, b1732, b1733, b1734, b1735, b1736, b1737, b1738, b1739, b1740, b1741, b1742, b1743, b1744, b1745, b1746, b1747, b1748, b1749, b1750, b1751, b1752, b1753, b1754, b1755, b1756, b1757, b1758, b1759, b1760, b1761, b1762, b1763, b1764, b1765, b1766, b1767, b1768, b1769, b1770, b1771, b1772, b1773, b1774, b1775, b1776, b1777, b1778, b1779, b1780, b1781, b1782, b1783, b1784, b1785, b1786, b1787, b1788, b1789, b1790, b1791]

theorem chunk27_checks : chunk27.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk27, List.all_cons, List.all_nil, Bool.true_and, pass1728, pass1729, pass1730, pass1731, pass1732, pass1733, pass1734, pass1735, pass1736, pass1737, pass1738, pass1739, pass1740, pass1741, pass1742, pass1743, pass1744, pass1745, pass1746, pass1747, pass1748, pass1749, pass1750, pass1751, pass1752, pass1753, pass1754, pass1755, pass1756, pass1757, pass1758, pass1759, pass1760, pass1761, pass1762, pass1763, pass1764, pass1765, pass1766, pass1767, pass1768, pass1769, pass1770, pass1771, pass1772, pass1773, pass1774, pass1775, pass1776, pass1777, pass1778, pass1779, pass1780, pass1781, pass1782, pass1783, pass1784, pass1785, pass1786, pass1787, pass1788, pass1789, pass1790, pass1791]

theorem chunk27_keys : chunk27.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk27, List.all_cons, List.all_nil, Bool.true_and, hs1728, hs1729, hs1730, hs1731, hs1732, hs1733, hs1734, hs1735, hs1736, hs1737, hs1738, hs1739, hs1740, hs1741, hs1742, hs1743, hs1744, hs1745, hs1746, hs1747, hs1748, hs1749, hs1750, hs1751, hs1752, hs1753, hs1754, hs1755, hs1756, hs1757, hs1758, hs1759, hs1760, hs1761, hs1762, hs1763, hs1764, hs1765, hs1766, hs1767, hs1768, hs1769, hs1770, hs1771, hs1772, hs1773, hs1774, hs1775, hs1776, hs1777, hs1778, hs1779, hs1780, hs1781, hs1782, hs1783, hs1784, hs1785, hs1786, hs1787, hs1788, hs1789, hs1790, hs1791]

end AllDiagrams.NumericCompact29
