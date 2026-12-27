import PeriodPrefix

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1792 : Bucket := ([1648, 223, 625], [[9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1792 : b1792.2.all (fun w => decide (numericShortKey w = b1792.1)) = true := by decide +kernel

private theorem pass1792 : (mixedCheck b1792 || distinguishes numericPairs b1792) = true := by
  rw [show mixedCheck b1792 = true from (numericMixedCheck_eq b1792).symm.trans (by decide +kernel : numericMixedCheck b1792 = true), Bool.true_or]

def b1793 : Bucket := ([1650, 209, 567], [[7, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs1793 : b1793.2.all (fun w => decide (numericShortKey w = b1793.1)) = true := by decide +kernel

private theorem pass1793 : (mixedCheck b1793 || distinguishes numericPairs b1793) = true := by
  rw [show mixedCheck b1793 = true from (numericMixedCheck_eq b1793).symm.trans (by decide +kernel : numericMixedCheck b1793 = true), Bool.true_or]

def b1794 : Bucket := ([1651, 208, 566], [[8, 5, 5, 3, 3, 2, 1, 1], [8, 6, 5, 3, 3, 1, 1, 1]])

private theorem hs1794 : b1794.2.all (fun w => decide (numericShortKey w = b1794.1)) = true := by decide +kernel

private theorem pass1794 : (mixedCheck b1794 || distinguishes numericPairs b1794) = true := by
  rw [show mixedCheck b1794 = true from (numericMixedCheck_eq b1794).symm.trans (by decide +kernel : numericMixedCheck b1794 = true), Bool.true_or]

def b1795 : Bucket := ([1651, 214, 593], [[8, 6, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1795 : b1795.2.all (fun w => decide (numericShortKey w = b1795.1)) = true := by decide +kernel

private theorem pass1795 : (mixedCheck b1795 || distinguishes numericPairs b1795) = true := by
  rw [show mixedCheck b1795 = true from (numericMixedCheck_eq b1795).symm.trans (by decide +kernel : numericMixedCheck b1795 = true), Bool.true_or]

def b1796 : Bucket := ([1655, 216, 590], [[7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1796 : b1796.2.all (fun w => decide (numericShortKey w = b1796.1)) = true := by decide +kernel

private theorem pass1796 : (mixedCheck b1796 || distinguishes numericPairs b1796) = true := by
  rw [show mixedCheck b1796 = true from (numericMixedCheck_eq b1796).symm.trans (by decide +kernel : numericMixedCheck b1796 = true), Bool.true_or]

def b1797 : Bucket := ([1659, 217, 607], [[8, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1797 : b1797.2.all (fun w => decide (numericShortKey w = b1797.1)) = true := by decide +kernel

private theorem pass1797 : (mixedCheck b1797 || distinguishes numericPairs b1797) = true := by
  rw [show mixedCheck b1797 = true from (numericMixedCheck_eq b1797).symm.trans (by decide +kernel : numericMixedCheck b1797 = true), Bool.true_or]

def b1798 : Bucket := ([1659, 220, 612], [[8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1798 : b1798.2.all (fun w => decide (numericShortKey w = b1798.1)) = true := by decide +kernel

private theorem pass1798 : (mixedCheck b1798 || distinguishes numericPairs b1798) = true := by
  rw [show mixedCheck b1798 = true from (numericMixedCheck_eq b1798).symm.trans (by decide +kernel : numericMixedCheck b1798 = true), Bool.true_or]

def b1799 : Bucket := ([1662, 220, 624], [[9, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1799 : b1799.2.all (fun w => decide (numericShortKey w = b1799.1)) = true := by decide +kernel

private theorem pass1799 : (mixedCheck b1799 || distinguishes numericPairs b1799) = true := by
  rw [show mixedCheck b1799 = true from (numericMixedCheck_eq b1799).symm.trans (by decide +kernel : numericMixedCheck b1799 = true), Bool.true_or]

def b1800 : Bucket := ([1663, 211, 578], [[7, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1800 : b1800.2.all (fun w => decide (numericShortKey w = b1800.1)) = true := by decide +kernel

private theorem pass1800 : (mixedCheck b1800 || distinguishes numericPairs b1800) = true := by
  rw [show mixedCheck b1800 = true from (numericMixedCheck_eq b1800).symm.trans (by decide +kernel : numericMixedCheck b1800 = true), Bool.true_or]

def b1801 : Bucket := ([1665, 218, 610], [[9, 5, 4, 2, 2, 2, 2, 1, 1], [9, 7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1801 : b1801.2.all (fun w => decide (numericShortKey w = b1801.1)) = true := by decide +kernel

private theorem pass1801 : (mixedCheck b1801 || distinguishes numericPairs b1801) = true := by
  rw [show mixedCheck b1801 = true from (numericMixedCheck_eq b1801).symm.trans (by decide +kernel : numericMixedCheck b1801 = true), Bool.true_or]

def b1802 : Bucket := ([1669, 212, 580], [[7, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1802 : b1802.2.all (fun w => decide (numericShortKey w = b1802.1)) = true := by decide +kernel

private theorem pass1802 : (mixedCheck b1802 || distinguishes numericPairs b1802) = true := by
  rw [show mixedCheck b1802 = true from (numericMixedCheck_eq b1802).symm.trans (by decide +kernel : numericMixedCheck b1802 = true), Bool.true_or]

def b1803 : Bucket := ([1672, 215, 595], [[8, 6, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1803 : b1803.2.all (fun w => decide (numericShortKey w = b1803.1)) = true := by decide +kernel

private theorem pass1803 : (mixedCheck b1803 || distinguishes numericPairs b1803) = true := by
  rw [show mixedCheck b1803 = true from (numericMixedCheck_eq b1803).symm.trans (by decide +kernel : numericMixedCheck b1803 = true), Bool.true_or]

def b1804 : Bucket := ([1674, 207, 564], [[8, 5, 4, 4, 3, 2, 1, 1], [8, 6, 5, 4, 2, 1, 1, 1]])

private theorem hs1804 : b1804.2.all (fun w => decide (numericShortKey w = b1804.1)) = true := by decide +kernel

private theorem pass1804 : (mixedCheck b1804 || distinguishes numericPairs b1804) = true := by
  rw [show mixedCheck b1804 = true from (numericMixedCheck_eq b1804).symm.trans (by decide +kernel : numericMixedCheck b1804 = true), Bool.true_or]

def b1805 : Bucket := ([1674, 215, 598], [[8, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs1805 : b1805.2.all (fun w => decide (numericShortKey w = b1805.1)) = true := by decide +kernel

private theorem pass1805 : (mixedCheck b1805 || distinguishes numericPairs b1805) = true := by
  rw [show mixedCheck b1805 = true from (numericMixedCheck_eq b1805).symm.trans (by decide +kernel : numericMixedCheck b1805 = true), Bool.true_or]

def b1806 : Bucket := ([1676, 216, 607], [[8, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1806 : b1806.2.all (fun w => decide (numericShortKey w = b1806.1)) = true := by decide +kernel

private theorem pass1806 : (mixedCheck b1806 || distinguishes numericPairs b1806) = true := by
  rw [show mixedCheck b1806 = true from (numericMixedCheck_eq b1806).symm.trans (by decide +kernel : numericMixedCheck b1806 = true), Bool.true_or]

def b1807 : Bucket := ([1680, 223, 632], [[9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1807 : b1807.2.all (fun w => decide (numericShortKey w = b1807.1)) = true := by decide +kernel

private theorem pass1807 : (mixedCheck b1807 || distinguishes numericPairs b1807) = true := by
  rw [show mixedCheck b1807 = true from (numericMixedCheck_eq b1807).symm.trans (by decide +kernel : numericMixedCheck b1807 = true), Bool.true_or]

def b1808 : Bucket := ([1680, 223, 633], [[9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1808 : b1808.2.all (fun w => decide (numericShortKey w = b1808.1)) = true := by decide +kernel

private theorem pass1808 : (mixedCheck b1808 || distinguishes numericPairs b1808) = true := by
  rw [show mixedCheck b1808 = true from (numericMixedCheck_eq b1808).symm.trans (by decide +kernel : numericMixedCheck b1808 = true), Bool.true_or]

def b1809 : Bucket := ([1686, 223, 634], [[9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1809 : b1809.2.all (fun w => decide (numericShortKey w = b1809.1)) = true := by decide +kernel

private theorem pass1809 : (mixedCheck b1809 || distinguishes numericPairs b1809) = true := by
  rw [show mixedCheck b1809 = true from (numericMixedCheck_eq b1809).symm.trans (by decide +kernel : numericMixedCheck b1809 = true), Bool.true_or]

def b1810 : Bucket := ([1689, 220, 622], [[8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1810 : b1810.2.all (fun w => decide (numericShortKey w = b1810.1)) = true := by decide +kernel

private theorem pass1810 : (mixedCheck b1810 || distinguishes numericPairs b1810) = true := by
  rw [show mixedCheck b1810 = true from (numericMixedCheck_eq b1810).symm.trans (by decide +kernel : numericMixedCheck b1810 = true), Bool.true_or]

def b1811 : Bucket := ([1690, 217, 611], [[9, 5, 3, 3, 3, 2, 1, 1, 1], [9, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs1811 : b1811.2.all (fun w => decide (numericShortKey w = b1811.1)) = true := by decide +kernel

private theorem pass1811 : (mixedCheck b1811 || distinguishes numericPairs b1811) = true := by
  rw [show mixedCheck b1811 = true from (numericMixedCheck_eq b1811).symm.trans (by decide +kernel : numericMixedCheck b1811 = true), Bool.true_or]

def b1812 : Bucket := ([1691, 209, 570], [[8, 5, 4, 3, 3, 2, 2, 1], [8, 7, 5, 3, 2, 1, 1, 1]])

private theorem hs1812 : b1812.2.all (fun w => decide (numericShortKey w = b1812.1)) = true := by decide +kernel

private theorem pass1812 : (mixedCheck b1812 || distinguishes numericPairs b1812) = true := by
  rw [show mixedCheck b1812 = true from (numericMixedCheck_eq b1812).symm.trans (by decide +kernel : numericMixedCheck b1812 = true), Bool.true_or]

def b1813 : Bucket := ([1693, 216, 603], [[8, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1813 : b1813.2.all (fun w => decide (numericShortKey w = b1813.1)) = true := by decide +kernel

private theorem pass1813 : (mixedCheck b1813 || distinguishes numericPairs b1813) = true := by
  rw [show mixedCheck b1813 = true from (numericMixedCheck_eq b1813).symm.trans (by decide +kernel : numericMixedCheck b1813 = true), Bool.true_or]

def b1814 : Bucket := ([1697, 224, 638], [[10, 5, 3, 2, 2, 2, 1, 1, 1, 1], [10, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1814 : b1814.2.all (fun w => decide (numericShortKey w = b1814.1)) = true := by decide +kernel

private theorem pass1814 : (mixedCheck b1814 || distinguishes numericPairs b1814) = true := by
  rw [show mixedCheck b1814 = true from (numericMixedCheck_eq b1814).symm.trans (by decide +kernel : numericMixedCheck b1814 = true), Bool.true_or]

def b1815 : Bucket := ([1700, 210, 572], [[7, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs1815 : b1815.2.all (fun w => decide (numericShortKey w = b1815.1)) = true := by decide +kernel

private theorem pass1815 : (mixedCheck b1815 || distinguishes numericPairs b1815) = true := by
  rw [show mixedCheck b1815 = true from (numericMixedCheck_eq b1815).symm.trans (by decide +kernel : numericMixedCheck b1815 = true), Bool.true_or]

def b1816 : Bucket := ([1701, 216, 607], [[8, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1816 : b1816.2.all (fun w => decide (numericShortKey w = b1816.1)) = true := by decide +kernel

private theorem pass1816 : (mixedCheck b1816 || distinguishes numericPairs b1816) = true := by
  rw [show mixedCheck b1816 = true from (numericMixedCheck_eq b1816).symm.trans (by decide +kernel : numericMixedCheck b1816 = true), Bool.true_or]

def b1817 : Bucket := ([1703, 208, 568], [[7, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs1817 : b1817.2.all (fun w => decide (numericShortKey w = b1817.1)) = true := by decide +kernel

private theorem pass1817 : (mixedCheck b1817 || distinguishes numericPairs b1817) = true := by
  rw [show mixedCheck b1817 = true from (numericMixedCheck_eq b1817).symm.trans (by decide +kernel : numericMixedCheck b1817 = true), Bool.true_or]

def b1818 : Bucket := ([1713, 211, 576], [[7, 6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs1818 : b1818.2.all (fun w => decide (numericShortKey w = b1818.1)) = true := by decide +kernel

private theorem pass1818 : (mixedCheck b1818 || distinguishes numericPairs b1818) = true := by
  rw [show mixedCheck b1818 = true from (numericMixedCheck_eq b1818).symm.trans (by decide +kernel : numericMixedCheck b1818 = true), Bool.true_or]

def b1819 : Bucket := ([1713, 222, 631], [[9, 6, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1819 : b1819.2.all (fun w => decide (numericShortKey w = b1819.1)) = true := by decide +kernel

private theorem pass1819 : (mixedCheck b1819 || distinguishes numericPairs b1819) = true := by
  rw [show mixedCheck b1819 = true from (numericMixedCheck_eq b1819).symm.trans (by decide +kernel : numericMixedCheck b1819 = true), Bool.true_or]

def b1820 : Bucket := ([1714, 218, 614], [[9, 5, 3, 3, 2, 2, 2, 1, 1], [9, 7, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1820 : b1820.2.all (fun w => decide (numericShortKey w = b1820.1)) = true := by decide +kernel

private theorem pass1820 : (mixedCheck b1820 || distinguishes numericPairs b1820) = true := by
  rw [show mixedCheck b1820 = true from (numericMixedCheck_eq b1820).symm.trans (by decide +kernel : numericMixedCheck b1820 = true), Bool.true_or]

def b1821 : Bucket := ([1715, 224, 642], [[10, 5, 3, 3, 2, 1, 1, 1, 1, 1], [10, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1821 : b1821.2.all (fun w => decide (numericShortKey w = b1821.1)) = true := by decide +kernel

private theorem pass1821 : (mixedCheck b1821 || distinguishes numericPairs b1821) = true := by
  rw [show mixedCheck b1821 = true from (numericMixedCheck_eq b1821).symm.trans (by decide +kernel : numericMixedCheck b1821 = true), Bool.true_or]

def b1822 : Bucket := ([1719, 217, 613], [[8, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1822 : b1822.2.all (fun w => decide (numericShortKey w = b1822.1)) = true := by decide +kernel

private theorem pass1822 : (mixedCheck b1822 || distinguishes numericPairs b1822) = true := by
  rw [show mixedCheck b1822 = true from (numericMixedCheck_eq b1822).symm.trans (by decide +kernel : numericMixedCheck b1822 = true), Bool.true_or]

def b1823 : Bucket := ([1720, 216, 609], [[9, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1823 : b1823.2.all (fun w => decide (numericShortKey w = b1823.1)) = true := by decide +kernel

private theorem pass1823 : (mixedCheck b1823 || distinguishes numericPairs b1823) = true := by
  rw [show mixedCheck b1823 = true from (numericMixedCheck_eq b1823).symm.trans (by decide +kernel : numericMixedCheck b1823 = true), Bool.true_or]

def b1824 : Bucket := ([1722, 210, 576], [[7, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1824 : b1824.2.all (fun w => decide (numericShortKey w = b1824.1)) = true := by decide +kernel

private theorem pass1824 : (mixedCheck b1824 || distinguishes numericPairs b1824) = true := by
  rw [show mixedCheck b1824 = true from (numericMixedCheck_eq b1824).symm.trans (by decide +kernel : numericMixedCheck b1824 = true), Bool.true_or]

def b1825 : Bucket := ([1725, 213, 594], [[8, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1825 : b1825.2.all (fun w => decide (numericShortKey w = b1825.1)) = true := by decide +kernel

private theorem pass1825 : (mixedCheck b1825 || distinguishes numericPairs b1825) = true := by
  rw [show mixedCheck b1825 = true from (numericMixedCheck_eq b1825).symm.trans (by decide +kernel : numericMixedCheck b1825 = true), Bool.true_or]

def b1826 : Bucket := ([1734, 210, 580], [[8, 6, 4, 4, 2, 2, 1, 1]])

private theorem hs1826 : b1826.2.all (fun w => decide (numericShortKey w = b1826.1)) = true := by decide +kernel

private theorem pass1826 : (mixedCheck b1826 || distinguishes numericPairs b1826) = true := by
  rw [show mixedCheck b1826 = true from (numericMixedCheck_eq b1826).symm.trans (by decide +kernel : numericMixedCheck b1826 = true), Bool.true_or]

def b1827 : Bucket := ([1734, 220, 627], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1827 : b1827.2.all (fun w => decide (numericShortKey w = b1827.1)) = true := by decide +kernel

private theorem pass1827 : (mixedCheck b1827 || distinguishes numericPairs b1827) = true := by
  rw [show mixedCheck b1827 = true from (numericMixedCheck_eq b1827).symm.trans (by decide +kernel : numericMixedCheck b1827 = true), Bool.true_or]

def b1828 : Bucket := ([1736, 219, 620], [[8, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1828 : b1828.2.all (fun w => decide (numericShortKey w = b1828.1)) = true := by decide +kernel

private theorem pass1828 : (mixedCheck b1828 || distinguishes numericPairs b1828) = true := by
  rw [show mixedCheck b1828 = true from (numericMixedCheck_eq b1828).symm.trans (by decide +kernel : numericMixedCheck b1828 = true), Bool.true_or]

def b1829 : Bucket := ([1739, 222, 636], [[9, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1829 : b1829.2.all (fun w => decide (numericShortKey w = b1829.1)) = true := by decide +kernel

private theorem pass1829 : (mixedCheck b1829 || distinguishes numericPairs b1829) = true := by
  rw [show mixedCheck b1829 = true from (numericMixedCheck_eq b1829).symm.trans (by decide +kernel : numericMixedCheck b1829 = true), Bool.true_or]

def b1830 : Bucket := ([1743, 214, 600], [[8, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1830 : b1830.2.all (fun w => decide (numericShortKey w = b1830.1)) = true := by decide +kernel

private theorem pass1830 : (mixedCheck b1830 || distinguishes numericPairs b1830) = true := by
  rw [show mixedCheck b1830 = true from (numericMixedCheck_eq b1830).symm.trans (by decide +kernel : numericMixedCheck b1830 = true), Bool.true_or]

def b1831 : Bucket := ([1744, 217, 616], [[9, 5, 4, 3, 3, 1, 1, 1, 1], [9, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs1831 : b1831.2.all (fun w => decide (numericShortKey w = b1831.1)) = true := by decide +kernel

private theorem pass1831 : (mixedCheck b1831 || distinguishes numericPairs b1831) = true := by
  rw [show mixedCheck b1831 = true from (numericMixedCheck_eq b1831).symm.trans (by decide +kernel : numericMixedCheck b1831 = true), Bool.true_or]

def b1832 : Bucket := ([1746, 212, 590], [[7, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1832 : b1832.2.all (fun w => decide (numericShortKey w = b1832.1)) = true := by decide +kernel

private theorem pass1832 : (mixedCheck b1832 || distinguishes numericPairs b1832) = true := by
  rw [show mixedCheck b1832 = true from (numericMixedCheck_eq b1832).symm.trans (by decide +kernel : numericMixedCheck b1832 = true), Bool.true_or]

def b1833 : Bucket := ([1748, 219, 622], [[8, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1833 : b1833.2.all (fun w => decide (numericShortKey w = b1833.1)) = true := by decide +kernel

private theorem pass1833 : (mixedCheck b1833 || distinguishes numericPairs b1833) = true := by
  rw [show mixedCheck b1833 = true from (numericMixedCheck_eq b1833).symm.trans (by decide +kernel : numericMixedCheck b1833 = true), Bool.true_or]

def b1834 : Bucket := ([1755, 222, 639], [[9, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1834 : b1834.2.all (fun w => decide (numericShortKey w = b1834.1)) = true := by decide +kernel

private theorem pass1834 : (mixedCheck b1834 || distinguishes numericPairs b1834) = true := by
  rw [show mixedCheck b1834 = true from (numericMixedCheck_eq b1834).symm.trans (by decide +kernel : numericMixedCheck b1834 = true), Bool.true_or]

def b1835 : Bucket := ([1756, 213, 598], [[8, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs1835 : b1835.2.all (fun w => decide (numericShortKey w = b1835.1)) = true := by decide +kernel

private theorem pass1835 : (mixedCheck b1835 || distinguishes numericPairs b1835) = true := by
  rw [show mixedCheck b1835 = true from (numericMixedCheck_eq b1835).symm.trans (by decide +kernel : numericMixedCheck b1835 = true), Bool.true_or]

def b1836 : Bucket := ([1760, 212, 584], [[8, 6, 4, 3, 2, 2, 2, 1], [8, 7, 4, 3, 2, 2, 1, 1]])

private theorem hs1836 : b1836.2.all (fun w => decide (numericShortKey w = b1836.1)) = true := by decide +kernel

private theorem pass1836 : (mixedCheck b1836 || distinguishes numericPairs b1836) = true := by
  rw [show mixedCheck b1836 = true from (numericMixedCheck_eq b1836).symm.trans (by decide +kernel : numericMixedCheck b1836 = true), Bool.true_or]

def b1837 : Bucket := ([1761, 213, 594], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1837 : b1837.2.all (fun w => decide (numericShortKey w = b1837.1)) = true := by decide +kernel

private theorem pass1837 : (mixedCheck b1837 || distinguishes numericPairs b1837) = true := by
  rw [show mixedCheck b1837 = true from (numericMixedCheck_eq b1837).symm.trans (by decide +kernel : numericMixedCheck b1837 = true), Bool.true_or]

def b1838 : Bucket := ([1761, 215, 600], [[8, 7, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs1838 : b1838.2.all (fun w => decide (numericShortKey w = b1838.1)) = true := by decide +kernel

private theorem pass1838 : (mixedCheck b1838 || distinguishes numericPairs b1838) = true := by
  rw [show mixedCheck b1838 = true from (numericMixedCheck_eq b1838).symm.trans (by decide +kernel : numericMixedCheck b1838 = true), Bool.true_or]

def b1839 : Bucket := ([1767, 216, 606], [[7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1839 : b1839.2.all (fun w => decide (numericShortKey w = b1839.1)) = true := by decide +kernel

private theorem pass1839 : (mixedCheck b1839 || distinguishes numericPairs b1839) = true := by
  rw [show mixedCheck b1839 = true from (numericMixedCheck_eq b1839).symm.trans (by decide +kernel : numericMixedCheck b1839 = true), Bool.true_or]

def b1840 : Bucket := ([1768, 222, 637], [[9, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1840 : b1840.2.all (fun w => decide (numericShortKey w = b1840.1)) = true := by decide +kernel

private theorem pass1840 : (mixedCheck b1840 || distinguishes numericPairs b1840) = true := by
  rw [show mixedCheck b1840 = true from (numericMixedCheck_eq b1840).symm.trans (by decide +kernel : numericMixedCheck b1840 = true), Bool.true_or]

def b1841 : Bucket := ([1769, 214, 602], [[8, 5, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs1841 : b1841.2.all (fun w => decide (numericShortKey w = b1841.1)) = true := by decide +kernel

private theorem pass1841 : (mixedCheck b1841 || distinguishes numericPairs b1841) = true := by
  rw [show mixedCheck b1841 = true from (numericMixedCheck_eq b1841).symm.trans (by decide +kernel : numericMixedCheck b1841 = true), Bool.true_or]

def b1842 : Bucket := ([1773, 220, 625], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1842 : b1842.2.all (fun w => decide (numericShortKey w = b1842.1)) = true := by decide +kernel

private theorem pass1842 : (mixedCheck b1842 || distinguishes numericPairs b1842) = true := by
  rw [show mixedCheck b1842 = true from (numericMixedCheck_eq b1842).symm.trans (by decide +kernel : numericMixedCheck b1842 = true), Bool.true_or]

def b1843 : Bucket := ([1783, 215, 601], [[7, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1843 : b1843.2.all (fun w => decide (numericShortKey w = b1843.1)) = true := by decide +kernel

private theorem pass1843 : (mixedCheck b1843 || distinguishes numericPairs b1843) = true := by
  rw [show mixedCheck b1843 = true from (numericMixedCheck_eq b1843).symm.trans (by decide +kernel : numericMixedCheck b1843 = true), Bool.true_or]

def b1844 : Bucket := ([1793, 222, 642], [[9, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1844 : b1844.2.all (fun w => decide (numericShortKey w = b1844.1)) = true := by decide +kernel

private theorem pass1844 : (mixedCheck b1844 || distinguishes numericPairs b1844) = true := by
  rw [show mixedCheck b1844 = true from (numericMixedCheck_eq b1844).symm.trans (by decide +kernel : numericMixedCheck b1844 = true), Bool.true_or]

def b1845 : Bucket := ([1796, 214, 602], [[8, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs1845 : b1845.2.all (fun w => decide (numericShortKey w = b1845.1)) = true := by decide +kernel

private theorem pass1845 : (mixedCheck b1845 || distinguishes numericPairs b1845) = true := by
  rw [show mixedCheck b1845 = true from (numericMixedCheck_eq b1845).symm.trans (by decide +kernel : numericMixedCheck b1845 = true), Bool.true_or]

def b1846 : Bucket := ([1796, 220, 632], [[9, 6, 3, 3, 2, 2, 1, 1, 1], [9, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs1846 : b1846.2.all (fun w => decide (numericShortKey w = b1846.1)) = true := by decide +kernel

private theorem pass1846 : (mixedCheck b1846 || distinguishes numericPairs b1846) = true := by
  rw [show mixedCheck b1846 = true from (numericMixedCheck_eq b1846).symm.trans (by decide +kernel : numericMixedCheck b1846 = true), Bool.true_or]

def b1847 : Bucket := ([1800, 211, 587], [[8, 6, 4, 3, 3, 2, 1, 1], [8, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs1847 : b1847.2.all (fun w => decide (numericShortKey w = b1847.1)) = true := by decide +kernel

private theorem pass1847 : (mixedCheck b1847 || distinguishes numericPairs b1847) = true := by
  rw [show mixedCheck b1847 = true from (numericMixedCheck_eq b1847).symm.trans (by decide +kernel : numericMixedCheck b1847 = true), Bool.true_or]

def b1848 : Bucket := ([1831, 215, 609], [[8, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs1848 : b1848.2.all (fun w => decide (numericShortKey w = b1848.1)) = true := by decide +kernel

private theorem pass1848 : (mixedCheck b1848 || distinguishes numericPairs b1848) = true := by
  rw [show mixedCheck b1848 = true from (numericMixedCheck_eq b1848).symm.trans (by decide +kernel : numericMixedCheck b1848 = true), Bool.true_or]

def b1849 : Bucket := ([1837, 214, 608], [[8, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1849 : b1849.2.all (fun w => decide (numericShortKey w = b1849.1)) = true := by decide +kernel

private theorem pass1849 : (mixedCheck b1849 || distinguishes numericPairs b1849) = true := by
  rw [show mixedCheck b1849 = true from (numericMixedCheck_eq b1849).symm.trans (by decide +kernel : numericMixedCheck b1849 = true), Bool.true_or]

def b1850 : Bucket := ([1851, 219, 627], [[8, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1850 : b1850.2.all (fun w => decide (numericShortKey w = b1850.1)) = true := by decide +kernel

private theorem pass1850 : (mixedCheck b1850 || distinguishes numericPairs b1850) = true := by
  rw [show mixedCheck b1850 = true from (numericMixedCheck_eq b1850).symm.trans (by decide +kernel : numericMixedCheck b1850 = true), Bool.true_or]

def b1851 : Bucket := ([1857, 222, 645], [[9, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1851 : b1851.2.all (fun w => decide (numericShortKey w = b1851.1)) = true := by decide +kernel

private theorem pass1851 : (mixedCheck b1851 || distinguishes numericPairs b1851) = true := by
  rw [show mixedCheck b1851 = true from (numericMixedCheck_eq b1851).symm.trans (by decide +kernel : numericMixedCheck b1851 = true), Bool.true_or]

def b1852 : Bucket := ([1907, 219, 635], [[8, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1852 : b1852.2.all (fun w => decide (numericShortKey w = b1852.1)) = true := by decide +kernel

private theorem pass1852 : (mixedCheck b1852 || distinguishes numericPairs b1852) = true := by
  rw [show mixedCheck b1852 = true from (numericMixedCheck_eq b1852).symm.trans (by decide +kernel : numericMixedCheck b1852 = true), Bool.true_or]

def b1853 : Bucket := ([1933, 217, 625], [[8, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1853 : b1853.2.all (fun w => decide (numericShortKey w = b1853.1)) = true := by decide +kernel

private theorem pass1853 : (mixedCheck b1853 || distinguishes numericPairs b1853) = true := by
  rw [show mixedCheck b1853 = true from (numericMixedCheck_eq b1853).symm.trans (by decide +kernel : numericMixedCheck b1853 = true), Bool.true_or]

def b1854 : Bucket := ([1935, 220, 642], [[9, 5, 4, 3, 2, 2, 1, 1, 1], [9, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs1854 : b1854.2.all (fun w => decide (numericShortKey w = b1854.1)) = true := by decide +kernel

private theorem pass1854 : (mixedCheck b1854 || distinguishes numericPairs b1854) = true := by
  rw [show mixedCheck b1854 = true from (numericMixedCheck_eq b1854).symm.trans (by decide +kernel : numericMixedCheck b1854 = true), Bool.true_or]

def chunk28 : List Bucket := [b1792, b1793, b1794, b1795, b1796, b1797, b1798, b1799, b1800, b1801, b1802, b1803, b1804, b1805, b1806, b1807, b1808, b1809, b1810, b1811, b1812, b1813, b1814, b1815, b1816, b1817, b1818, b1819, b1820, b1821, b1822, b1823, b1824, b1825, b1826, b1827, b1828, b1829, b1830, b1831, b1832, b1833, b1834, b1835, b1836, b1837, b1838, b1839, b1840, b1841, b1842, b1843, b1844, b1845, b1846, b1847, b1848, b1849, b1850, b1851, b1852, b1853, b1854]

theorem chunk28_checks : chunk28.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk28, List.all_cons, List.all_nil, Bool.true_and, pass1792, pass1793, pass1794, pass1795, pass1796, pass1797, pass1798, pass1799, pass1800, pass1801, pass1802, pass1803, pass1804, pass1805, pass1806, pass1807, pass1808, pass1809, pass1810, pass1811, pass1812, pass1813, pass1814, pass1815, pass1816, pass1817, pass1818, pass1819, pass1820, pass1821, pass1822, pass1823, pass1824, pass1825, pass1826, pass1827, pass1828, pass1829, pass1830, pass1831, pass1832, pass1833, pass1834, pass1835, pass1836, pass1837, pass1838, pass1839, pass1840, pass1841, pass1842, pass1843, pass1844, pass1845, pass1846, pass1847, pass1848, pass1849, pass1850, pass1851, pass1852, pass1853, pass1854]

theorem chunk28_keys : chunk28.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk28, List.all_cons, List.all_nil, Bool.true_and, hs1792, hs1793, hs1794, hs1795, hs1796, hs1797, hs1798, hs1799, hs1800, hs1801, hs1802, hs1803, hs1804, hs1805, hs1806, hs1807, hs1808, hs1809, hs1810, hs1811, hs1812, hs1813, hs1814, hs1815, hs1816, hs1817, hs1818, hs1819, hs1820, hs1821, hs1822, hs1823, hs1824, hs1825, hs1826, hs1827, hs1828, hs1829, hs1830, hs1831, hs1832, hs1833, hs1834, hs1835, hs1836, hs1837, hs1838, hs1839, hs1840, hs1841, hs1842, hs1843, hs1844, hs1845, hs1846, hs1847, hs1848, hs1849, hs1850, hs1851, hs1852, hs1853, hs1854]

end AllDiagrams.NumericCompact28
