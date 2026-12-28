import SingletonReturn

namespace AllDiagrams.NumericCompact32

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1792 : Bucket := ([1784, 250, 676], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1792 : b1792.2.all (fun w => decide (numericShortKey w = b1792.1)) = true := by decide +kernel

private theorem baseline1792 : (mixedCheck b1792 || distinguishes numericPairs b1792) = true := by
  rw [show mixedCheck b1792 = true from (numericMixedCheck_eq b1792).symm.trans (by decide +kernel : numericMixedCheck b1792 = true), Bool.true_or]

private theorem pass1792 : (mixedCheck b1792 || distinguishes numericPairs b1792 || distinguishes (singletonReturnKey 26) b1792) = true := by
  rw [baseline1792, Bool.true_or]

def b1793 : Bucket := ([1784, 252, 687], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1793 : b1793.2.all (fun w => decide (numericShortKey w = b1793.1)) = true := by decide +kernel

private theorem baseline1793 : (mixedCheck b1793 || distinguishes numericPairs b1793) = true := by
  rw [show mixedCheck b1793 = true from (numericMixedCheck_eq b1793).symm.trans (by decide +kernel : numericMixedCheck b1793 = true), Bool.true_or]

private theorem pass1793 : (mixedCheck b1793 || distinguishes numericPairs b1793 || distinguishes (singletonReturnKey 26) b1793) = true := by
  rw [baseline1793, Bool.true_or]

def b1794 : Bucket := ([1784, 257, 710], [[7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1794 : b1794.2.all (fun w => decide (numericShortKey w = b1794.1)) = true := by decide +kernel

private theorem baseline1794 : (mixedCheck b1794 || distinguishes numericPairs b1794) = true := by
  rw [show mixedCheck b1794 = true from (numericMixedCheck_eq b1794).symm.trans (by decide +kernel : numericMixedCheck b1794 = true), Bool.true_or]

private theorem pass1794 : (mixedCheck b1794 || distinguishes numericPairs b1794 || distinguishes (singletonReturnKey 26) b1794) = true := by
  rw [baseline1794, Bool.true_or]

def b1795 : Bucket := ([1784, 277, 740], [[8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1795 : b1795.2.all (fun w => decide (numericShortKey w = b1795.1)) = true := by decide +kernel

private theorem baseline1795 : (mixedCheck b1795 || distinguishes numericPairs b1795) = true := by
  rw [show mixedCheck b1795 = true from (numericMixedCheck_eq b1795).symm.trans (by decide +kernel : numericMixedCheck b1795 = true), Bool.true_or]

private theorem pass1795 : (mixedCheck b1795 || distinguishes numericPairs b1795 || distinguishes (singletonReturnKey 26) b1795) = true := by
  rw [baseline1795, Bool.true_or]

def b1796 : Bucket := ([1785, 243, 646], [[7, 7, 5, 5, 5, 1, 1, 1]])

private theorem hs1796 : b1796.2.all (fun w => decide (numericShortKey w = b1796.1)) = true := by decide +kernel

private theorem baseline1796 : (mixedCheck b1796 || distinguishes numericPairs b1796) = true := by
  rw [show mixedCheck b1796 = true from (numericMixedCheck_eq b1796).symm.trans (by decide +kernel : numericMixedCheck b1796 = true), Bool.true_or]

private theorem pass1796 : (mixedCheck b1796 || distinguishes numericPairs b1796 || distinguishes (singletonReturnKey 26) b1796) = true := by
  rw [baseline1796, Bool.true_or]

def b1797 : Bucket := ([1785, 246, 645], [[6, 6, 6, 6, 3, 2, 1, 1, 1]])

private theorem hs1797 : b1797.2.all (fun w => decide (numericShortKey w = b1797.1)) = true := by decide +kernel

private theorem baseline1797 : (mixedCheck b1797 || distinguishes numericPairs b1797) = true := by
  rw [show mixedCheck b1797 = true from (numericMixedCheck_eq b1797).symm.trans (by decide +kernel : numericMixedCheck b1797 = true), Bool.true_or]

private theorem pass1797 : (mixedCheck b1797 || distinguishes numericPairs b1797 || distinguishes (singletonReturnKey 26) b1797) = true := by
  rw [baseline1797, Bool.true_or]

def b1798 : Bucket := ([1785, 257, 670], [[6, 6, 6, 4, 2, 2, 2, 2, 2]])

private theorem hs1798 : b1798.2.all (fun w => decide (numericShortKey w = b1798.1)) = true := by decide +kernel

private theorem baseline1798 : (mixedCheck b1798 || distinguishes numericPairs b1798) = true := by
  rw [show mixedCheck b1798 = true from (numericMixedCheck_eq b1798).symm.trans (by decide +kernel : numericMixedCheck b1798 = true), Bool.true_or]

private theorem pass1798 : (mixedCheck b1798 || distinguishes numericPairs b1798 || distinguishes (singletonReturnKey 26) b1798) = true := by
  rw [baseline1798, Bool.true_or]

def b1799 : Bucket := ([1785, 267, 724], [[5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1799 : b1799.2.all (fun w => decide (numericShortKey w = b1799.1)) = true := by decide +kernel

private theorem baseline1799 : (mixedCheck b1799 || distinguishes numericPairs b1799) = true := by
  rw [show mixedCheck b1799 = true from (numericMixedCheck_eq b1799).symm.trans (by decide +kernel : numericMixedCheck b1799 = true), Bool.true_or]

private theorem pass1799 : (mixedCheck b1799 || distinguishes numericPairs b1799 || distinguishes (singletonReturnKey 26) b1799) = true := by
  rw [baseline1799, Bool.true_or]

def b1800 : Bucket := ([1785, 270, 742], [[7, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1800 : b1800.2.all (fun w => decide (numericShortKey w = b1800.1)) = true := by decide +kernel

private theorem baseline1800 : (mixedCheck b1800 || distinguishes numericPairs b1800) = true := by
  rw [show mixedCheck b1800 = true from (numericMixedCheck_eq b1800).symm.trans (by decide +kernel : numericMixedCheck b1800 = true), Bool.true_or]

private theorem pass1800 : (mixedCheck b1800 || distinguishes numericPairs b1800 || distinguishes (singletonReturnKey 26) b1800) = true := by
  rw [baseline1800, Bool.true_or]

def b1801 : Bucket := ([1785, 273, 799], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1801 : b1801.2.all (fun w => decide (numericShortKey w = b1801.1)) = true := by decide +kernel

private theorem baseline1801 : (mixedCheck b1801 || distinguishes numericPairs b1801) = true := by
  rw [show mixedCheck b1801 = true from (numericMixedCheck_eq b1801).symm.trans (by decide +kernel : numericMixedCheck b1801 = true), Bool.true_or]

private theorem pass1801 : (mixedCheck b1801 || distinguishes numericPairs b1801 || distinguishes (singletonReturnKey 26) b1801) = true := by
  rw [baseline1801, Bool.true_or]

def b1802 : Bucket := ([1785, 276, 804], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1802 : b1802.2.all (fun w => decide (numericShortKey w = b1802.1)) = true := by decide +kernel

private theorem baseline1802 : (mixedCheck b1802 || distinguishes numericPairs b1802) = true := by
  rw [show mixedCheck b1802 = true from (numericMixedCheck_eq b1802).symm.trans (by decide +kernel : numericMixedCheck b1802 = true), Bool.true_or]

private theorem pass1802 : (mixedCheck b1802 || distinguishes numericPairs b1802 || distinguishes (singletonReturnKey 26) b1802) = true := by
  rw [baseline1802, Bool.true_or]

def b1803 : Bucket := ([1785, 282, 814], [[11, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1803 : b1803.2.all (fun w => decide (numericShortKey w = b1803.1)) = true := by decide +kernel

private theorem baseline1803 : (mixedCheck b1803 || distinguishes numericPairs b1803) = true := by
  rw [show mixedCheck b1803 = true from (numericMixedCheck_eq b1803).symm.trans (by decide +kernel : numericMixedCheck b1803 = true), Bool.true_or]

private theorem pass1803 : (mixedCheck b1803 || distinguishes numericPairs b1803 || distinguishes (singletonReturnKey 26) b1803) = true := by
  rw [baseline1803, Bool.true_or]

def b1804 : Bucket := ([1786, 239, 621], [[7, 6, 5, 5, 5, 2, 2], [7, 7, 5, 5, 5, 2, 1]])

private theorem hs1804 : b1804.2.all (fun w => decide (numericShortKey w = b1804.1)) = true := by decide +kernel

private theorem baseline1804 : (mixedCheck b1804 || distinguishes numericPairs b1804) = true := by
  rw [show mixedCheck b1804 = true from (numericMixedCheck_eq b1804).symm.trans (by decide +kernel : numericMixedCheck b1804 = true), Bool.true_or]

private theorem pass1804 : (mixedCheck b1804 || distinguishes numericPairs b1804 || distinguishes (singletonReturnKey 26) b1804) = true := by
  rw [baseline1804, Bool.true_or]

def b1805 : Bucket := ([1786, 286, 807], [[9, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1805 : b1805.2.all (fun w => decide (numericShortKey w = b1805.1)) = true := by decide +kernel

private theorem baseline1805 : (mixedCheck b1805 || distinguishes numericPairs b1805) = true := by
  rw [show mixedCheck b1805 = true from (numericMixedCheck_eq b1805).symm.trans (by decide +kernel : numericMixedCheck b1805 = true), Bool.true_or]

private theorem pass1805 : (mixedCheck b1805 || distinguishes numericPairs b1805 || distinguishes (singletonReturnKey 26) b1805) = true := by
  rw [baseline1805, Bool.true_or]

def b1806 : Bucket := ([1786, 289, 834], [[11, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1806 : b1806.2.all (fun w => decide (numericShortKey w = b1806.1)) = true := by decide +kernel

private theorem baseline1806 : (mixedCheck b1806 || distinguishes numericPairs b1806) = true := by
  rw [show mixedCheck b1806 = true from (numericMixedCheck_eq b1806).symm.trans (by decide +kernel : numericMixedCheck b1806 = true), Bool.true_or]

private theorem pass1806 : (mixedCheck b1806 || distinguishes numericPairs b1806 || distinguishes (singletonReturnKey 26) b1806) = true := by
  rw [baseline1806, Bool.true_or]

def b1807 : Bucket := ([1787, 238, 623], [[6, 5, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs1807 : b1807.2.all (fun w => decide (numericShortKey w = b1807.1)) = true := by decide +kernel

private theorem baseline1807 : (mixedCheck b1807 || distinguishes numericPairs b1807) = true := by
  rw [show mixedCheck b1807 = true from (numericMixedCheck_eq b1807).symm.trans (by decide +kernel : numericMixedCheck b1807 = true), Bool.true_or]

private theorem pass1807 : (mixedCheck b1807 || distinguishes numericPairs b1807 || distinguishes (singletonReturnKey 26) b1807) = true := by
  rw [baseline1807, Bool.true_or]

def b1808 : Bucket := ([1787, 261, 710], [[6, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1808 : b1808.2.all (fun w => decide (numericShortKey w = b1808.1)) = true := by decide +kernel

private theorem baseline1808 : (mixedCheck b1808 || distinguishes numericPairs b1808) = true := by
  rw [show mixedCheck b1808 = true from (numericMixedCheck_eq b1808).symm.trans (by decide +kernel : numericMixedCheck b1808 = true), Bool.true_or]

private theorem pass1808 : (mixedCheck b1808 || distinguishes numericPairs b1808 || distinguishes (singletonReturnKey 26) b1808) = true := by
  rw [baseline1808, Bool.true_or]

def b1809 : Bucket := ([1787, 262, 709], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1809 : b1809.2.all (fun w => decide (numericShortKey w = b1809.1)) = true := by decide +kernel

private theorem baseline1809 : (mixedCheck b1809 || distinguishes numericPairs b1809) = true := by
  rw [show mixedCheck b1809 = true from (numericMixedCheck_eq b1809).symm.trans (by decide +kernel : numericMixedCheck b1809 = true), Bool.true_or]

private theorem pass1809 : (mixedCheck b1809 || distinguishes numericPairs b1809 || distinguishes (singletonReturnKey 26) b1809) = true := by
  rw [baseline1809, Bool.true_or]

def b1810 : Bucket := ([1787, 283, 802], [[9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1810 : b1810.2.all (fun w => decide (numericShortKey w = b1810.1)) = true := by decide +kernel

private theorem baseline1810 : (mixedCheck b1810 || distinguishes numericPairs b1810) = true := by
  rw [show mixedCheck b1810 = true from (numericMixedCheck_eq b1810).symm.trans (by decide +kernel : numericMixedCheck b1810 = true), Bool.true_or]

private theorem pass1810 : (mixedCheck b1810 || distinguishes numericPairs b1810 || distinguishes (singletonReturnKey 26) b1810) = true := by
  rw [baseline1810, Bool.true_or]

def b1811 : Bucket := ([1787, 283, 831], [[11, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1811 : b1811.2.all (fun w => decide (numericShortKey w = b1811.1)) = true := by decide +kernel

private theorem baseline1811 : (mixedCheck b1811 || distinguishes numericPairs b1811) = true := by
  rw [show mixedCheck b1811 = true from (numericMixedCheck_eq b1811).symm.trans (by decide +kernel : numericMixedCheck b1811 = true), Bool.true_or]

private theorem pass1811 : (mixedCheck b1811 || distinguishes numericPairs b1811 || distinguishes (singletonReturnKey 26) b1811) = true := by
  rw [baseline1811, Bool.true_or]

def b1812 : Bucket := ([1787, 284, 833], [[10, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1812 : b1812.2.all (fun w => decide (numericShortKey w = b1812.1)) = true := by decide +kernel

private theorem baseline1812 : (mixedCheck b1812 || distinguishes numericPairs b1812) = true := by
  rw [show mixedCheck b1812 = true from (numericMixedCheck_eq b1812).symm.trans (by decide +kernel : numericMixedCheck b1812 = true), Bool.true_or]

private theorem pass1812 : (mixedCheck b1812 || distinguishes numericPairs b1812 || distinguishes (singletonReturnKey 26) b1812) = true := by
  rw [baseline1812, Bool.true_or]

def b1813 : Bucket := ([1789, 241, 629], [[6, 6, 5, 4, 4, 4, 2, 1]])

private theorem hs1813 : b1813.2.all (fun w => decide (numericShortKey w = b1813.1)) = true := by decide +kernel

private theorem baseline1813 : (mixedCheck b1813 || distinguishes numericPairs b1813) = true := by
  rw [show mixedCheck b1813 = true from (numericMixedCheck_eq b1813).symm.trans (by decide +kernel : numericMixedCheck b1813 = true), Bool.true_or]

private theorem pass1813 : (mixedCheck b1813 || distinguishes numericPairs b1813 || distinguishes (singletonReturnKey 26) b1813) = true := by
  rw [baseline1813, Bool.true_or]

def b1814 : Bucket := ([1789, 292, 834], [[12, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1814 : b1814.2.all (fun w => decide (numericShortKey w = b1814.1)) = true := by decide +kernel

private theorem baseline1814 : (mixedCheck b1814 || distinguishes numericPairs b1814) = true := by
  rw [show mixedCheck b1814 = true from (numericMixedCheck_eq b1814).symm.trans (by decide +kernel : numericMixedCheck b1814 = true), Bool.true_or]

private theorem pass1814 : (mixedCheck b1814 || distinguishes numericPairs b1814 || distinguishes (singletonReturnKey 26) b1814) = true := by
  rw [baseline1814, Bool.true_or]

def b1815 : Bucket := ([1790, 245, 659], [[7, 4, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs1815 : b1815.2.all (fun w => decide (numericShortKey w = b1815.1)) = true := by decide +kernel

private theorem baseline1815 : (mixedCheck b1815 || distinguishes numericPairs b1815) = true := by
  rw [show mixedCheck b1815 = true from (numericMixedCheck_eq b1815).symm.trans (by decide +kernel : numericMixedCheck b1815 = true), Bool.true_or]

private theorem pass1815 : (mixedCheck b1815 || distinguishes numericPairs b1815 || distinguishes (singletonReturnKey 26) b1815) = true := by
  rw [baseline1815, Bool.true_or]

def b1816 : Bucket := ([1790, 257, 692], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1816 : b1816.2.all (fun w => decide (numericShortKey w = b1816.1)) = true := by decide +kernel

private theorem baseline1816 : (mixedCheck b1816 || distinguishes numericPairs b1816) = true := by
  rw [show mixedCheck b1816 = true from (numericMixedCheck_eq b1816).symm.trans (by decide +kernel : numericMixedCheck b1816 = true), Bool.true_or]

private theorem pass1816 : (mixedCheck b1816 || distinguishes numericPairs b1816 || distinguishes (singletonReturnKey 26) b1816) = true := by
  rw [baseline1816, Bool.true_or]

def b1817 : Bucket := ([1790, 262, 717], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1817 : b1817.2.all (fun w => decide (numericShortKey w = b1817.1)) = true := by decide +kernel

private theorem baseline1817 : (mixedCheck b1817 || distinguishes numericPairs b1817) = true := by
  rw [show mixedCheck b1817 = true from (numericMixedCheck_eq b1817).symm.trans (by decide +kernel : numericMixedCheck b1817 = true), Bool.true_or]

private theorem pass1817 : (mixedCheck b1817 || distinguishes numericPairs b1817 || distinguishes (singletonReturnKey 26) b1817) = true := by
  rw [baseline1817, Bool.true_or]

def b1818 : Bucket := ([1791, 267, 730], [[5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1818 : b1818.2.all (fun w => decide (numericShortKey w = b1818.1)) = true := by decide +kernel

private theorem baseline1818 : (mixedCheck b1818 || distinguishes numericPairs b1818) = true := by
  rw [show mixedCheck b1818 = true from (numericMixedCheck_eq b1818).symm.trans (by decide +kernel : numericMixedCheck b1818 = true), Bool.true_or]

private theorem pass1818 : (mixedCheck b1818 || distinguishes numericPairs b1818 || distinguishes (singletonReturnKey 26) b1818) = true := by
  rw [baseline1818, Bool.true_or]

def b1819 : Bucket := ([1792, 248, 666], [[6, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs1819 : b1819.2.all (fun w => decide (numericShortKey w = b1819.1)) = true := by decide +kernel

private theorem baseline1819 : (mixedCheck b1819 || distinguishes numericPairs b1819) = true := by
  rw [show mixedCheck b1819 = true from (numericMixedCheck_eq b1819).symm.trans (by decide +kernel : numericMixedCheck b1819 = true), Bool.true_or]

private theorem pass1819 : (mixedCheck b1819 || distinguishes numericPairs b1819 || distinguishes (singletonReturnKey 26) b1819) = true := by
  rw [baseline1819, Bool.true_or]

def b1820 : Bucket := ([1792, 278, 816], [[10, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1820 : b1820.2.all (fun w => decide (numericShortKey w = b1820.1)) = true := by decide +kernel

private theorem baseline1820 : (mixedCheck b1820 || distinguishes numericPairs b1820) = true := by
  rw [show mixedCheck b1820 = true from (numericMixedCheck_eq b1820).symm.trans (by decide +kernel : numericMixedCheck b1820 = true), Bool.true_or]

private theorem pass1820 : (mixedCheck b1820 || distinguishes numericPairs b1820 || distinguishes (singletonReturnKey 26) b1820) = true := by
  rw [baseline1820, Bool.true_or]

def b1821 : Bucket := ([1793, 245, 640], [[7, 5, 5, 3, 3, 3, 3, 3]])

private theorem hs1821 : b1821.2.all (fun w => decide (numericShortKey w = b1821.1)) = true := by decide +kernel

private theorem baseline1821 : (mixedCheck b1821 || distinguishes numericPairs b1821) = true := by
  rw [show mixedCheck b1821 = true from (numericMixedCheck_eq b1821).symm.trans (by decide +kernel : numericMixedCheck b1821 = true), Bool.true_or]

private theorem pass1821 : (mixedCheck b1821 || distinguishes numericPairs b1821 || distinguishes (singletonReturnKey 26) b1821) = true := by
  rw [baseline1821, Bool.true_or]

def b1822 : Bucket := ([1793, 249, 662], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs1822 : b1822.2.all (fun w => decide (numericShortKey w = b1822.1)) = true := by decide +kernel

private theorem baseline1822 : (mixedCheck b1822 || distinguishes numericPairs b1822) = true := by
  rw [show mixedCheck b1822 = true from (numericMixedCheck_eq b1822).symm.trans (by decide +kernel : numericMixedCheck b1822 = true), Bool.true_or]

private theorem pass1822 : (mixedCheck b1822 || distinguishes numericPairs b1822 || distinguishes (singletonReturnKey 26) b1822) = true := by
  rw [baseline1822, Bool.true_or]

def b1823 : Bucket := ([1793, 284, 804], [[10, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1823 : b1823.2.all (fun w => decide (numericShortKey w = b1823.1)) = true := by decide +kernel

private theorem baseline1823 : (mixedCheck b1823 || distinguishes numericPairs b1823) = true := by
  rw [show mixedCheck b1823 = true from (numericMixedCheck_eq b1823).symm.trans (by decide +kernel : numericMixedCheck b1823 = true), Bool.true_or]

private theorem pass1823 : (mixedCheck b1823 || distinguishes numericPairs b1823 || distinguishes (singletonReturnKey 26) b1823) = true := by
  rw [baseline1823, Bool.true_or]

def b1824 : Bucket := ([1795, 267, 744], [[6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1824 : b1824.2.all (fun w => decide (numericShortKey w = b1824.1)) = true := by decide +kernel

private theorem baseline1824 : (mixedCheck b1824 || distinguishes numericPairs b1824) = true := by
  rw [show mixedCheck b1824 = true from (numericMixedCheck_eq b1824).symm.trans (by decide +kernel : numericMixedCheck b1824 = true), Bool.true_or]

private theorem pass1824 : (mixedCheck b1824 || distinguishes numericPairs b1824 || distinguishes (singletonReturnKey 26) b1824) = true := by
  rw [baseline1824, Bool.true_or]

def b1825 : Bucket := ([1795, 278, 812], [[10, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1825 : b1825.2.all (fun w => decide (numericShortKey w = b1825.1)) = true := by decide +kernel

private theorem baseline1825 : (mixedCheck b1825 || distinguishes numericPairs b1825) = true := by
  rw [show mixedCheck b1825 = true from (numericMixedCheck_eq b1825).symm.trans (by decide +kernel : numericMixedCheck b1825 = true), Bool.true_or]

private theorem pass1825 : (mixedCheck b1825 || distinguishes numericPairs b1825 || distinguishes (singletonReturnKey 26) b1825) = true := by
  rw [baseline1825, Bool.true_or]

def b1826 : Bucket := ([1799, 241, 628], [[6, 5, 5, 5, 5, 2, 2, 1, 1]])

private theorem hs1826 : b1826.2.all (fun w => decide (numericShortKey w = b1826.1)) = true := by decide +kernel

private theorem baseline1826 : (mixedCheck b1826 || distinguishes numericPairs b1826) = true := by
  rw [show mixedCheck b1826 = true from (numericMixedCheck_eq b1826).symm.trans (by decide +kernel : numericMixedCheck b1826 = true), Bool.true_or]

private theorem pass1826 : (mixedCheck b1826 || distinguishes numericPairs b1826 || distinguishes (singletonReturnKey 26) b1826) = true := by
  rw [baseline1826, Bool.true_or]

def b1827 : Bucket := ([1799, 246, 665], [[7, 4, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs1827 : b1827.2.all (fun w => decide (numericShortKey w = b1827.1)) = true := by decide +kernel

private theorem baseline1827 : (mixedCheck b1827 || distinguishes numericPairs b1827) = true := by
  rw [show mixedCheck b1827 = true from (numericMixedCheck_eq b1827).symm.trans (by decide +kernel : numericMixedCheck b1827 = true), Bool.true_or]

private theorem pass1827 : (mixedCheck b1827 || distinguishes numericPairs b1827 || distinguishes (singletonReturnKey 26) b1827) = true := by
  rw [baseline1827, Bool.true_or]

def b1828 : Bucket := ([1799, 259, 706], [[6, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1828 : b1828.2.all (fun w => decide (numericShortKey w = b1828.1)) = true := by decide +kernel

private theorem baseline1828 : (mixedCheck b1828 || distinguishes numericPairs b1828) = true := by
  rw [show mixedCheck b1828 = true from (numericMixedCheck_eq b1828).symm.trans (by decide +kernel : numericMixedCheck b1828 = true), Bool.true_or]

private theorem pass1828 : (mixedCheck b1828 || distinguishes numericPairs b1828 || distinguishes (singletonReturnKey 26) b1828) = true := by
  rw [baseline1828, Bool.true_or]

def b1829 : Bucket := ([1799, 262, 724], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1829 : b1829.2.all (fun w => decide (numericShortKey w = b1829.1)) = true := by decide +kernel

private theorem baseline1829 : (mixedCheck b1829 || distinguishes numericPairs b1829) = true := by
  rw [show mixedCheck b1829 = true from (numericMixedCheck_eq b1829).symm.trans (by decide +kernel : numericMixedCheck b1829 = true), Bool.true_or]

private theorem pass1829 : (mixedCheck b1829 || distinguishes numericPairs b1829 || distinguishes (singletonReturnKey 26) b1829) = true := by
  rw [baseline1829, Bool.true_or]

def b1830 : Bucket := ([1799, 265, 742], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1830 : b1830.2.all (fun w => decide (numericShortKey w = b1830.1)) = true := by decide +kernel

private theorem baseline1830 : (mixedCheck b1830 || distinguishes numericPairs b1830) = true := by
  rw [show mixedCheck b1830 = true from (numericMixedCheck_eq b1830).symm.trans (by decide +kernel : numericMixedCheck b1830 = true), Bool.true_or]

private theorem pass1830 : (mixedCheck b1830 || distinguishes numericPairs b1830 || distinguishes (singletonReturnKey 26) b1830) = true := by
  rw [baseline1830, Bool.true_or]

def b1831 : Bucket := ([1799, 279, 827], [[9, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1831 : b1831.2.all (fun w => decide (numericShortKey w = b1831.1)) = true := by decide +kernel

private theorem baseline1831 : (mixedCheck b1831 || distinguishes numericPairs b1831) = true := by
  rw [show mixedCheck b1831 = true from (numericMixedCheck_eq b1831).symm.trans (by decide +kernel : numericMixedCheck b1831 = true), Bool.true_or]

private theorem pass1831 : (mixedCheck b1831 || distinguishes numericPairs b1831 || distinguishes (singletonReturnKey 26) b1831) = true := by
  rw [baseline1831, Bool.true_or]

def b1832 : Bucket := ([1800, 242, 625], [[7, 6, 6, 6, 3, 2, 2], [7, 7, 5, 4, 4, 4, 1]])

private theorem hs1832 : b1832.2.all (fun w => decide (numericShortKey w = b1832.1)) = true := by decide +kernel

private theorem baseline1832 : (mixedCheck b1832 || distinguishes numericPairs b1832) = true := by
  rw [show mixedCheck b1832 = true from (numericMixedCheck_eq b1832).symm.trans (by decide +kernel : numericMixedCheck b1832 = true), Bool.true_or]

private theorem pass1832 : (mixedCheck b1832 || distinguishes numericPairs b1832 || distinguishes (singletonReturnKey 26) b1832) = true := by
  rw [baseline1832, Bool.true_or]

def b1833 : Bucket := ([1800, 255, 674], [[6, 6, 6, 5, 2, 2, 2, 2, 1]])

private theorem hs1833 : b1833.2.all (fun w => decide (numericShortKey w = b1833.1)) = true := by decide +kernel

private theorem baseline1833 : (mixedCheck b1833 || distinguishes numericPairs b1833) = true := by
  rw [show mixedCheck b1833 = true from (numericMixedCheck_eq b1833).symm.trans (by decide +kernel : numericMixedCheck b1833 = true), Bool.true_or]

private theorem pass1833 : (mixedCheck b1833 || distinguishes numericPairs b1833 || distinguishes (singletonReturnKey 26) b1833) = true := by
  rw [baseline1833, Bool.true_or]

def b1834 : Bucket := ([1800, 276, 811], [[8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1834 : b1834.2.all (fun w => decide (numericShortKey w = b1834.1)) = true := by decide +kernel

private theorem baseline1834 : (mixedCheck b1834 || distinguishes numericPairs b1834) = true := by
  rw [show mixedCheck b1834 = true from (numericMixedCheck_eq b1834).symm.trans (by decide +kernel : numericMixedCheck b1834 = true), Bool.true_or]

private theorem pass1834 : (mixedCheck b1834 || distinguishes numericPairs b1834 || distinguishes (singletonReturnKey 26) b1834) = true := by
  rw [baseline1834, Bool.true_or]

def b1835 : Bucket := ([1800, 287, 840], [[11, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1835 : b1835.2.all (fun w => decide (numericShortKey w = b1835.1)) = true := by decide +kernel

private theorem baseline1835 : (mixedCheck b1835 || distinguishes numericPairs b1835) = true := by
  rw [show mixedCheck b1835 = true from (numericMixedCheck_eq b1835).symm.trans (by decide +kernel : numericMixedCheck b1835 = true), Bool.true_or]

private theorem pass1835 : (mixedCheck b1835 || distinguishes numericPairs b1835 || distinguishes (singletonReturnKey 26) b1835) = true := by
  rw [baseline1835, Bool.true_or]

def b1836 : Bucket := ([1801, 256, 692], [[5, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1836 : b1836.2.all (fun w => decide (numericShortKey w = b1836.1)) = true := by decide +kernel

private theorem baseline1836 : (mixedCheck b1836 || distinguishes numericPairs b1836) = true := by
  rw [show mixedCheck b1836 = true from (numericMixedCheck_eq b1836).symm.trans (by decide +kernel : numericMixedCheck b1836 = true), Bool.true_or]

private theorem pass1836 : (mixedCheck b1836 || distinguishes numericPairs b1836 || distinguishes (singletonReturnKey 26) b1836) = true := by
  rw [baseline1836, Bool.true_or]

def b1837 : Bucket := ([1802, 243, 644], [[6, 6, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs1837 : b1837.2.all (fun w => decide (numericShortKey w = b1837.1)) = true := by decide +kernel

private theorem baseline1837 : (mixedCheck b1837 || distinguishes numericPairs b1837) = true := by
  rw [show mixedCheck b1837 = true from (numericMixedCheck_eq b1837).symm.trans (by decide +kernel : numericMixedCheck b1837 = true), Bool.true_or]

private theorem pass1837 : (mixedCheck b1837 || distinguishes numericPairs b1837 || distinguishes (singletonReturnKey 26) b1837) = true := by
  rw [baseline1837, Bool.true_or]

def b1838 : Bucket := ([1802, 289, 848], [[11, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1838 : b1838.2.all (fun w => decide (numericShortKey w = b1838.1)) = true := by decide +kernel

private theorem baseline1838 : (mixedCheck b1838 || distinguishes numericPairs b1838) = true := by
  rw [show mixedCheck b1838 = true from (numericMixedCheck_eq b1838).symm.trans (by decide +kernel : numericMixedCheck b1838 = true), Bool.true_or]

private theorem pass1838 : (mixedCheck b1838 || distinguishes numericPairs b1838 || distinguishes (singletonReturnKey 26) b1838) = true := by
  rw [baseline1838, Bool.true_or]

def b1839 : Bucket := ([1803, 280, 747], [[8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1839 : b1839.2.all (fun w => decide (numericShortKey w = b1839.1)) = true := by decide +kernel

private theorem baseline1839 : (mixedCheck b1839 || distinguishes numericPairs b1839) = true := by
  rw [show mixedCheck b1839 = true from (numericMixedCheck_eq b1839).symm.trans (by decide +kernel : numericMixedCheck b1839 = true), Bool.true_or]

private theorem pass1839 : (mixedCheck b1839 || distinguishes numericPairs b1839 || distinguishes (singletonReturnKey 26) b1839) = true := by
  rw [baseline1839, Bool.true_or]

def b1840 : Bucket := ([1803, 287, 846], [[10, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1840 : b1840.2.all (fun w => decide (numericShortKey w = b1840.1)) = true := by decide +kernel

private theorem baseline1840 : (mixedCheck b1840 || distinguishes numericPairs b1840) = true := by
  rw [show mixedCheck b1840 = true from (numericMixedCheck_eq b1840).symm.trans (by decide +kernel : numericMixedCheck b1840 = true), Bool.true_or]

private theorem pass1840 : (mixedCheck b1840 || distinguishes numericPairs b1840 || distinguishes (singletonReturnKey 26) b1840) = true := by
  rw [baseline1840, Bool.true_or]

def b1841 : Bucket := ([1804, 287, 854], [[10, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1841 : b1841.2.all (fun w => decide (numericShortKey w = b1841.1)) = true := by decide +kernel

private theorem baseline1841 : (mixedCheck b1841 || distinguishes numericPairs b1841) = true := by
  rw [show mixedCheck b1841 = true from (numericMixedCheck_eq b1841).symm.trans (by decide +kernel : numericMixedCheck b1841 = true), Bool.true_or]

private theorem pass1841 : (mixedCheck b1841 || distinguishes numericPairs b1841 || distinguishes (singletonReturnKey 26) b1841) = true := by
  rw [baseline1841, Bool.true_or]

def b1842 : Bucket := ([1804, 291, 850], [[12, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1842 : b1842.2.all (fun w => decide (numericShortKey w = b1842.1)) = true := by decide +kernel

private theorem baseline1842 : (mixedCheck b1842 || distinguishes numericPairs b1842) = true := by
  rw [show mixedCheck b1842 = true from (numericMixedCheck_eq b1842).symm.trans (by decide +kernel : numericMixedCheck b1842 = true), Bool.true_or]

private theorem pass1842 : (mixedCheck b1842 || distinguishes numericPairs b1842 || distinguishes (singletonReturnKey 26) b1842) = true := by
  rw [baseline1842, Bool.true_or]

def b1843 : Bucket := ([1805, 261, 710], [[6, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1843 : b1843.2.all (fun w => decide (numericShortKey w = b1843.1)) = true := by decide +kernel

private theorem baseline1843 : (mixedCheck b1843 || distinguishes numericPairs b1843) = true := by
  rw [show mixedCheck b1843 = true from (numericMixedCheck_eq b1843).symm.trans (by decide +kernel : numericMixedCheck b1843 = true), Bool.true_or]

private theorem pass1843 : (mixedCheck b1843 || distinguishes numericPairs b1843 || distinguishes (singletonReturnKey 26) b1843) = true := by
  rw [baseline1843, Bool.true_or]

def b1844 : Bucket := ([1805, 272, 800], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1844 : b1844.2.all (fun w => decide (numericShortKey w = b1844.1)) = true := by decide +kernel

private theorem baseline1844 : (mixedCheck b1844 || distinguishes numericPairs b1844) = true := by
  rw [show mixedCheck b1844 = true from (numericMixedCheck_eq b1844).symm.trans (by decide +kernel : numericMixedCheck b1844 = true), Bool.true_or]

private theorem pass1844 : (mixedCheck b1844 || distinguishes numericPairs b1844 || distinguishes (singletonReturnKey 26) b1844) = true := by
  rw [baseline1844, Bool.true_or]

def b1845 : Bucket := ([1805, 278, 808], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1845 : b1845.2.all (fun w => decide (numericShortKey w = b1845.1)) = true := by decide +kernel

private theorem baseline1845 : (mixedCheck b1845 || distinguishes numericPairs b1845) = true := by
  rw [show mixedCheck b1845 = true from (numericMixedCheck_eq b1845).symm.trans (by decide +kernel : numericMixedCheck b1845 = true), Bool.true_or]

private theorem pass1845 : (mixedCheck b1845 || distinguishes numericPairs b1845 || distinguishes (singletonReturnKey 26) b1845) = true := by
  rw [baseline1845, Bool.true_or]

def b1846 : Bucket := ([1806, 247, 646], [[6, 6, 6, 5, 3, 3, 2, 1]])

private theorem hs1846 : b1846.2.all (fun w => decide (numericShortKey w = b1846.1)) = true := by decide +kernel

private theorem baseline1846 : (mixedCheck b1846 || distinguishes numericPairs b1846) = true := by
  rw [show mixedCheck b1846 = true from (numericMixedCheck_eq b1846).symm.trans (by decide +kernel : numericMixedCheck b1846 = true), Bool.true_or]

private theorem pass1846 : (mixedCheck b1846 || distinguishes numericPairs b1846 || distinguishes (singletonReturnKey 26) b1846) = true := by
  rw [baseline1846, Bool.true_or]

def b1847 : Bucket := ([1806, 258, 710], [[8, 6, 6, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs1847 : b1847.2.all (fun w => decide (numericShortKey w = b1847.1)) = true := by decide +kernel

private theorem baseline1847 : (mixedCheck b1847 || distinguishes numericPairs b1847) = true := by
  rw [show mixedCheck b1847 = true from (numericMixedCheck_eq b1847).symm.trans (by decide +kernel : numericMixedCheck b1847 = true), Bool.true_or]

private theorem pass1847 : (mixedCheck b1847 || distinguishes numericPairs b1847 || distinguishes (singletonReturnKey 26) b1847) = true := by
  rw [baseline1847, Bool.true_or]

def b1848 : Bucket := ([1806, 282, 816], [[8, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1848 : b1848.2.all (fun w => decide (numericShortKey w = b1848.1)) = true := by decide +kernel

private theorem baseline1848 : (mixedCheck b1848 || distinguishes numericPairs b1848) = true := by
  rw [show mixedCheck b1848 = true from (numericMixedCheck_eq b1848).symm.trans (by decide +kernel : numericMixedCheck b1848 = true), Bool.true_or]

private theorem pass1848 : (mixedCheck b1848 || distinguishes numericPairs b1848 || distinguishes (singletonReturnKey 26) b1848) = true := by
  rw [baseline1848, Bool.true_or]

def b1849 : Bucket := ([1807, 272, 733], [[6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1849 : b1849.2.all (fun w => decide (numericShortKey w = b1849.1)) = true := by decide +kernel

private theorem baseline1849 : (mixedCheck b1849 || distinguishes numericPairs b1849) = true := by
  rw [show mixedCheck b1849 = true from (numericMixedCheck_eq b1849).symm.trans (by decide +kernel : numericMixedCheck b1849 = true), Bool.true_or]

private theorem pass1849 : (mixedCheck b1849 || distinguishes numericPairs b1849 || distinguishes (singletonReturnKey 26) b1849) = true := by
  rw [baseline1849, Bool.true_or]

def b1850 : Bucket := ([1807, 286, 838], [[10, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1850 : b1850.2.all (fun w => decide (numericShortKey w = b1850.1)) = true := by decide +kernel

private theorem baseline1850 : (mixedCheck b1850 || distinguishes numericPairs b1850) = true := by
  rw [show mixedCheck b1850 = true from (numericMixedCheck_eq b1850).symm.trans (by decide +kernel : numericMixedCheck b1850 = true), Bool.true_or]

private theorem pass1850 : (mixedCheck b1850 || distinguishes numericPairs b1850 || distinguishes (singletonReturnKey 26) b1850) = true := by
  rw [baseline1850, Bool.true_or]

def b1851 : Bucket := ([1808, 257, 692], [[5, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1851 : b1851.2.all (fun w => decide (numericShortKey w = b1851.1)) = true := by decide +kernel

private theorem baseline1851 : (mixedCheck b1851 || distinguishes numericPairs b1851) = true := by
  rw [show mixedCheck b1851 = true from (numericMixedCheck_eq b1851).symm.trans (by decide +kernel : numericMixedCheck b1851 = true), Bool.true_or]

private theorem pass1851 : (mixedCheck b1851 || distinguishes numericPairs b1851 || distinguishes (singletonReturnKey 26) b1851) = true := by
  rw [baseline1851, Bool.true_or]

def b1852 : Bucket := ([1808, 260, 695], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1852 : b1852.2.all (fun w => decide (numericShortKey w = b1852.1)) = true := by decide +kernel

private theorem baseline1852 : (mixedCheck b1852 || distinguishes numericPairs b1852) = true := by
  rw [show mixedCheck b1852 = true from (numericMixedCheck_eq b1852).symm.trans (by decide +kernel : numericMixedCheck b1852 = true), Bool.true_or]

private theorem pass1852 : (mixedCheck b1852 || distinguishes numericPairs b1852 || distinguishes (singletonReturnKey 26) b1852) = true := by
  rw [baseline1852, Bool.true_or]

def b1853 : Bucket := ([1809, 251, 678], [[5, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1853 : b1853.2.all (fun w => decide (numericShortKey w = b1853.1)) = true := by decide +kernel

private theorem baseline1853 : (mixedCheck b1853 || distinguishes numericPairs b1853) = true := by
  rw [show mixedCheck b1853 = true from (numericMixedCheck_eq b1853).symm.trans (by decide +kernel : numericMixedCheck b1853 = true), Bool.true_or]

private theorem pass1853 : (mixedCheck b1853 || distinguishes numericPairs b1853 || distinguishes (singletonReturnKey 26) b1853) = true := by
  rw [baseline1853, Bool.true_or]

def b1854 : Bucket := ([1809, 255, 686], [[8, 8, 8, 2, 2, 1, 1, 1, 1]])

private theorem hs1854 : b1854.2.all (fun w => decide (numericShortKey w = b1854.1)) = true := by decide +kernel

private theorem baseline1854 : (mixedCheck b1854 || distinguishes numericPairs b1854) = true := by
  rw [show mixedCheck b1854 = true from (numericMixedCheck_eq b1854).symm.trans (by decide +kernel : numericMixedCheck b1854 = true), Bool.true_or]

private theorem pass1854 : (mixedCheck b1854 || distinguishes numericPairs b1854 || distinguishes (singletonReturnKey 26) b1854) = true := by
  rw [baseline1854, Bool.true_or]

def b1855 : Bucket := ([1809, 257, 694], [[5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1855 : b1855.2.all (fun w => decide (numericShortKey w = b1855.1)) = true := by decide +kernel

private theorem baseline1855 : (mixedCheck b1855 || distinguishes numericPairs b1855) = true := by
  rw [show mixedCheck b1855 = true from (numericMixedCheck_eq b1855).symm.trans (by decide +kernel : numericMixedCheck b1855 = true), Bool.true_or]

private theorem pass1855 : (mixedCheck b1855 || distinguishes numericPairs b1855 || distinguishes (singletonReturnKey 26) b1855) = true := by
  rw [baseline1855, Bool.true_or]

def b1856 : Bucket := ([1809, 261, 706], [[5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1856 : b1856.2.all (fun w => decide (numericShortKey w = b1856.1)) = true := by decide +kernel

private theorem baseline1856 : (mixedCheck b1856 || distinguishes numericPairs b1856) = true := by
  rw [show mixedCheck b1856 = true from (numericMixedCheck_eq b1856).symm.trans (by decide +kernel : numericMixedCheck b1856 = true), Bool.true_or]

private theorem pass1856 : (mixedCheck b1856 || distinguishes numericPairs b1856 || distinguishes (singletonReturnKey 26) b1856) = true := by
  rw [baseline1856, Bool.true_or]

def b1857 : Bucket := ([1809, 279, 757], [[8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1857 : b1857.2.all (fun w => decide (numericShortKey w = b1857.1)) = true := by decide +kernel

private theorem baseline1857 : (mixedCheck b1857 || distinguishes numericPairs b1857) = true := by
  rw [show mixedCheck b1857 = true from (numericMixedCheck_eq b1857).symm.trans (by decide +kernel : numericMixedCheck b1857 = true), Bool.true_or]

private theorem pass1857 : (mixedCheck b1857 || distinguishes numericPairs b1857 || distinguishes (singletonReturnKey 26) b1857) = true := by
  rw [baseline1857, Bool.true_or]

def b1858 : Bucket := ([1810, 261, 711], [[6, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1858 : b1858.2.all (fun w => decide (numericShortKey w = b1858.1)) = true := by decide +kernel

private theorem baseline1858 : (mixedCheck b1858 || distinguishes numericPairs b1858) = true := by
  rw [show mixedCheck b1858 = true from (numericMixedCheck_eq b1858).symm.trans (by decide +kernel : numericMixedCheck b1858 = true), Bool.true_or]

private theorem pass1858 : (mixedCheck b1858 || distinguishes numericPairs b1858 || distinguishes (singletonReturnKey 26) b1858) = true := by
  rw [baseline1858, Bool.true_or]

def b1859 : Bucket := ([1810, 272, 741], [[7, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1859 : b1859.2.all (fun w => decide (numericShortKey w = b1859.1)) = true := by decide +kernel

private theorem baseline1859 : (mixedCheck b1859 || distinguishes numericPairs b1859) = true := by
  rw [show mixedCheck b1859 = true from (numericMixedCheck_eq b1859).symm.trans (by decide +kernel : numericMixedCheck b1859 = true), Bool.true_or]

private theorem pass1859 : (mixedCheck b1859 || distinguishes numericPairs b1859 || distinguishes (singletonReturnKey 26) b1859) = true := by
  rw [baseline1859, Bool.true_or]

def b1860 : Bucket := ([1811, 261, 706], [[5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1860 : b1860.2.all (fun w => decide (numericShortKey w = b1860.1)) = true := by decide +kernel

private theorem baseline1860 : (mixedCheck b1860 || distinguishes numericPairs b1860) = true := by
  rw [show mixedCheck b1860 = true from (numericMixedCheck_eq b1860).symm.trans (by decide +kernel : numericMixedCheck b1860 = true), Bool.true_or]

private theorem pass1860 : (mixedCheck b1860 || distinguishes numericPairs b1860 || distinguishes (singletonReturnKey 26) b1860) = true := by
  rw [baseline1860, Bool.true_or]

def b1861 : Bucket := ([1812, 246, 648], [[6, 6, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs1861 : b1861.2.all (fun w => decide (numericShortKey w = b1861.1)) = true := by decide +kernel

private theorem baseline1861 : (mixedCheck b1861 || distinguishes numericPairs b1861) = true := by
  rw [show mixedCheck b1861 = true from (numericMixedCheck_eq b1861).symm.trans (by decide +kernel : numericMixedCheck b1861 = true), Bool.true_or]

private theorem pass1861 : (mixedCheck b1861 || distinguishes numericPairs b1861 || distinguishes (singletonReturnKey 26) b1861) = true := by
  rw [baseline1861, Bool.true_or]

def b1862 : Bucket := ([1812, 246, 661], [[6, 4, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs1862 : b1862.2.all (fun w => decide (numericShortKey w = b1862.1)) = true := by decide +kernel

private theorem baseline1862 : (mixedCheck b1862 || distinguishes numericPairs b1862) = true := by
  rw [show mixedCheck b1862 = true from (numericMixedCheck_eq b1862).symm.trans (by decide +kernel : numericMixedCheck b1862 = true), Bool.true_or]

private theorem pass1862 : (mixedCheck b1862 || distinguishes numericPairs b1862 || distinguishes (singletonReturnKey 26) b1862) = true := by
  rw [baseline1862, Bool.true_or]

def b1863 : Bucket := ([1812, 252, 679], [[5, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1863 : b1863.2.all (fun w => decide (numericShortKey w = b1863.1)) = true := by decide +kernel

private theorem baseline1863 : (mixedCheck b1863 || distinguishes numericPairs b1863) = true := by
  rw [show mixedCheck b1863 = true from (numericMixedCheck_eq b1863).symm.trans (by decide +kernel : numericMixedCheck b1863 = true), Bool.true_or]

private theorem pass1863 : (mixedCheck b1863 || distinguishes numericPairs b1863 || distinguishes (singletonReturnKey 26) b1863) = true := by
  rw [baseline1863, Bool.true_or]

def b1864 : Bucket := ([1812, 255, 692], [[5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1864 : b1864.2.all (fun w => decide (numericShortKey w = b1864.1)) = true := by decide +kernel

private theorem baseline1864 : (mixedCheck b1864 || distinguishes numericPairs b1864) = true := by
  rw [show mixedCheck b1864 = true from (numericMixedCheck_eq b1864).symm.trans (by decide +kernel : numericMixedCheck b1864 = true), Bool.true_or]

private theorem pass1864 : (mixedCheck b1864 || distinguishes numericPairs b1864 || distinguishes (singletonReturnKey 26) b1864) = true := by
  rw [baseline1864, Bool.true_or]

def b1865 : Bucket := ([1813, 245, 646], [[6, 5, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs1865 : b1865.2.all (fun w => decide (numericShortKey w = b1865.1)) = true := by decide +kernel

private theorem baseline1865 : (mixedCheck b1865 || distinguishes numericPairs b1865) = true := by
  rw [show mixedCheck b1865 = true from (numericMixedCheck_eq b1865).symm.trans (by decide +kernel : numericMixedCheck b1865 = true), Bool.true_or]

private theorem pass1865 : (mixedCheck b1865 || distinguishes numericPairs b1865 || distinguishes (singletonReturnKey 26) b1865) = true := by
  rw [baseline1865, Bool.true_or]

def b1866 : Bucket := ([1813, 270, 740], [[6, 6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1866 : b1866.2.all (fun w => decide (numericShortKey w = b1866.1)) = true := by decide +kernel

private theorem baseline1866 : (mixedCheck b1866 || distinguishes numericPairs b1866) = true := by
  rw [show mixedCheck b1866 = true from (numericMixedCheck_eq b1866).symm.trans (by decide +kernel : numericMixedCheck b1866 = true), Bool.true_or]

private theorem pass1866 : (mixedCheck b1866 || distinguishes numericPairs b1866 || distinguishes (singletonReturnKey 26) b1866) = true := by
  rw [baseline1866, Bool.true_or]

def b1867 : Bucket := ([1814, 284, 822], [[8, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1867 : b1867.2.all (fun w => decide (numericShortKey w = b1867.1)) = true := by decide +kernel

private theorem baseline1867 : (mixedCheck b1867 || distinguishes numericPairs b1867) = true := by
  rw [show mixedCheck b1867 = true from (numericMixedCheck_eq b1867).symm.trans (by decide +kernel : numericMixedCheck b1867 = true), Bool.true_or]

private theorem pass1867 : (mixedCheck b1867 || distinguishes numericPairs b1867 || distinguishes (singletonReturnKey 26) b1867) = true := by
  rw [baseline1867, Bool.true_or]

def b1868 : Bucket := ([1815, 279, 772], [[7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1868 : b1868.2.all (fun w => decide (numericShortKey w = b1868.1)) = true := by decide +kernel

private theorem baseline1868 : (mixedCheck b1868 || distinguishes numericPairs b1868) = true := by
  rw [show mixedCheck b1868 = true from (numericMixedCheck_eq b1868).symm.trans (by decide +kernel : numericMixedCheck b1868 = true), Bool.true_or]

private theorem pass1868 : (mixedCheck b1868 || distinguishes numericPairs b1868 || distinguishes (singletonReturnKey 26) b1868) = true := by
  rw [baseline1868, Bool.true_or]

def b1869 : Bucket := ([1815, 279, 819], [[8, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1869 : b1869.2.all (fun w => decide (numericShortKey w = b1869.1)) = true := by decide +kernel

private theorem baseline1869 : (mixedCheck b1869 || distinguishes numericPairs b1869) = true := by
  rw [show mixedCheck b1869 = true from (numericMixedCheck_eq b1869).symm.trans (by decide +kernel : numericMixedCheck b1869 = true), Bool.true_or]

private theorem pass1869 : (mixedCheck b1869 || distinguishes numericPairs b1869 || distinguishes (singletonReturnKey 26) b1869) = true := by
  rw [baseline1869, Bool.true_or]

def b1870 : Bucket := ([1815, 282, 807], [[9, 8, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1870 : b1870.2.all (fun w => decide (numericShortKey w = b1870.1)) = true := by decide +kernel

private theorem baseline1870 : (mixedCheck b1870 || distinguishes numericPairs b1870) = true := by
  rw [show mixedCheck b1870 = true from (numericMixedCheck_eq b1870).symm.trans (by decide +kernel : numericMixedCheck b1870 = true), Bool.true_or]

private theorem pass1870 : (mixedCheck b1870 || distinguishes numericPairs b1870 || distinguishes (singletonReturnKey 26) b1870) = true := by
  rw [baseline1870, Bool.true_or]

def b1871 : Bucket := ([1816, 264, 725], [[5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1871 : b1871.2.all (fun w => decide (numericShortKey w = b1871.1)) = true := by decide +kernel

private theorem baseline1871 : (mixedCheck b1871 || distinguishes numericPairs b1871) = true := by
  rw [show mixedCheck b1871 = true from (numericMixedCheck_eq b1871).symm.trans (by decide +kernel : numericMixedCheck b1871 = true), Bool.true_or]

private theorem pass1871 : (mixedCheck b1871 || distinguishes numericPairs b1871 || distinguishes (singletonReturnKey 26) b1871) = true := by
  rw [baseline1871, Bool.true_or]

def b1872 : Bucket := ([1816, 280, 803], [[9, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1872 : b1872.2.all (fun w => decide (numericShortKey w = b1872.1)) = true := by decide +kernel

private theorem baseline1872 : (mixedCheck b1872 || distinguishes numericPairs b1872) = true := by
  rw [show mixedCheck b1872 = true from (numericMixedCheck_eq b1872).symm.trans (by decide +kernel : numericMixedCheck b1872 = true), Bool.true_or]

private theorem pass1872 : (mixedCheck b1872 || distinguishes numericPairs b1872 || distinguishes (singletonReturnKey 26) b1872) = true := by
  rw [baseline1872, Bool.true_or]

def b1873 : Bucket := ([1817, 250, 670], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1873 : b1873.2.all (fun w => decide (numericShortKey w = b1873.1)) = true := by decide +kernel

private theorem baseline1873 : (mixedCheck b1873 || distinguishes numericPairs b1873) = true := by
  rw [show mixedCheck b1873 = true from (numericMixedCheck_eq b1873).symm.trans (by decide +kernel : numericMixedCheck b1873 = true), Bool.true_or]

private theorem pass1873 : (mixedCheck b1873 || distinguishes numericPairs b1873 || distinguishes (singletonReturnKey 26) b1873) = true := by
  rw [baseline1873, Bool.true_or]

def b1874 : Bucket := ([1817, 276, 818], [[9, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1874 : b1874.2.all (fun w => decide (numericShortKey w = b1874.1)) = true := by decide +kernel

private theorem baseline1874 : (mixedCheck b1874 || distinguishes numericPairs b1874) = true := by
  rw [show mixedCheck b1874 = true from (numericMixedCheck_eq b1874).symm.trans (by decide +kernel : numericMixedCheck b1874 = true), Bool.true_or]

private theorem pass1874 : (mixedCheck b1874 || distinguishes numericPairs b1874 || distinguishes (singletonReturnKey 26) b1874) = true := by
  rw [baseline1874, Bool.true_or]

def b1875 : Bucket := ([1817, 281, 803], [[10, 7, 2, 2, 2, 2, 2, 2, 2, 1], [10, 9, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1875 : b1875.2.all (fun w => decide (numericShortKey w = b1875.1)) = true := by decide +kernel

private theorem baseline1875 : (mixedCheck b1875 || distinguishes numericPairs b1875) = true := by
  rw [show mixedCheck b1875 = true from (numericMixedCheck_eq b1875).symm.trans (by decide +kernel : numericMixedCheck b1875 = true), Bool.true_or]

private theorem pass1875 : (mixedCheck b1875 || distinguishes numericPairs b1875 || distinguishes (singletonReturnKey 26) b1875) = true := by
  rw [baseline1875, Bool.true_or]

def b1876 : Bucket := ([1818, 244, 639], [[6, 6, 5, 4, 4, 3, 3, 1]])

private theorem hs1876 : b1876.2.all (fun w => decide (numericShortKey w = b1876.1)) = true := by decide +kernel

private theorem baseline1876 : (mixedCheck b1876 || distinguishes numericPairs b1876) = true := by
  rw [show mixedCheck b1876 = true from (numericMixedCheck_eq b1876).symm.trans (by decide +kernel : numericMixedCheck b1876 = true), Bool.true_or]

private theorem pass1876 : (mixedCheck b1876 || distinguishes numericPairs b1876 || distinguishes (singletonReturnKey 26) b1876) = true := by
  rw [baseline1876, Bool.true_or]

def b1877 : Bucket := ([1818, 252, 679], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1877 : b1877.2.all (fun w => decide (numericShortKey w = b1877.1)) = true := by decide +kernel

private theorem baseline1877 : (mixedCheck b1877 || distinguishes numericPairs b1877) = true := by
  rw [show mixedCheck b1877 = true from (numericMixedCheck_eq b1877).symm.trans (by decide +kernel : numericMixedCheck b1877 = true), Bool.true_or]

private theorem pass1877 : (mixedCheck b1877 || distinguishes numericPairs b1877 || distinguishes (singletonReturnKey 26) b1877) = true := by
  rw [baseline1877, Bool.true_or]

def b1878 : Bucket := ([1818, 256, 698], [[9, 4, 3, 3, 3, 3, 3, 3, 1], [9, 8, 8, 2, 1, 1, 1, 1, 1]])

private theorem hs1878 : b1878.2.all (fun w => decide (numericShortKey w = b1878.1)) = true := by decide +kernel

private theorem baseline1878 : (mixedCheck b1878 || distinguishes numericPairs b1878) = true := by
  rw [show mixedCheck b1878 = true from (numericMixedCheck_eq b1878).symm.trans (by decide +kernel : numericMixedCheck b1878 = true), Bool.true_or]

private theorem pass1878 : (mixedCheck b1878 || distinguishes numericPairs b1878 || distinguishes (singletonReturnKey 26) b1878) = true := by
  rw [baseline1878, Bool.true_or]

def b1879 : Bucket := ([1819, 251, 658], [[6, 6, 6, 4, 3, 3, 2, 2]])

private theorem hs1879 : b1879.2.all (fun w => decide (numericShortKey w = b1879.1)) = true := by decide +kernel

private theorem baseline1879 : (mixedCheck b1879 || distinguishes numericPairs b1879) = true := by
  rw [show mixedCheck b1879 = true from (numericMixedCheck_eq b1879).symm.trans (by decide +kernel : numericMixedCheck b1879 = true), Bool.true_or]

private theorem pass1879 : (mixedCheck b1879 || distinguishes numericPairs b1879 || distinguishes (singletonReturnKey 26) b1879) = true := by
  rw [baseline1879, Bool.true_or]

def b1880 : Bucket := ([1819, 292, 848], [[12, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1880 : b1880.2.all (fun w => decide (numericShortKey w = b1880.1)) = true := by decide +kernel

private theorem baseline1880 : (mixedCheck b1880 || distinguishes numericPairs b1880) = true := by
  rw [show mixedCheck b1880 = true from (numericMixedCheck_eq b1880).symm.trans (by decide +kernel : numericMixedCheck b1880 = true), Bool.true_or]

private theorem pass1880 : (mixedCheck b1880 || distinguishes numericPairs b1880 || distinguishes (singletonReturnKey 26) b1880) = true := by
  rw [baseline1880, Bool.true_or]

def b1881 : Bucket := ([1820, 248, 652], [[6, 6, 5, 4, 3, 3, 3, 2]])

private theorem hs1881 : b1881.2.all (fun w => decide (numericShortKey w = b1881.1)) = true := by decide +kernel

private theorem baseline1881 : (mixedCheck b1881 || distinguishes numericPairs b1881) = true := by
  rw [show mixedCheck b1881 = true from (numericMixedCheck_eq b1881).symm.trans (by decide +kernel : numericMixedCheck b1881 = true), Bool.true_or]

private theorem pass1881 : (mixedCheck b1881 || distinguishes numericPairs b1881 || distinguishes (singletonReturnKey 26) b1881) = true := by
  rw [baseline1881, Bool.true_or]

def b1882 : Bucket := ([1820, 282, 840], [[10, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1882 : b1882.2.all (fun w => decide (numericShortKey w = b1882.1)) = true := by decide +kernel

private theorem baseline1882 : (mixedCheck b1882 || distinguishes numericPairs b1882) = true := by
  rw [show mixedCheck b1882 = true from (numericMixedCheck_eq b1882).symm.trans (by decide +kernel : numericMixedCheck b1882 = true), Bool.true_or]

private theorem pass1882 : (mixedCheck b1882 || distinguishes numericPairs b1882 || distinguishes (singletonReturnKey 26) b1882) = true := by
  rw [baseline1882, Bool.true_or]

def b1883 : Bucket := ([1820, 291, 866], [[12, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1883 : b1883.2.all (fun w => decide (numericShortKey w = b1883.1)) = true := by decide +kernel

private theorem baseline1883 : (mixedCheck b1883 || distinguishes numericPairs b1883) = true := by
  rw [show mixedCheck b1883 = true from (numericMixedCheck_eq b1883).symm.trans (by decide +kernel : numericMixedCheck b1883 = true), Bool.true_or]

private theorem pass1883 : (mixedCheck b1883 || distinguishes numericPairs b1883 || distinguishes (singletonReturnKey 26) b1883) = true := by
  rw [baseline1883, Bool.true_or]

def b1884 : Bucket := ([1820, 293, 848], [[13, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1884 : b1884.2.all (fun w => decide (numericShortKey w = b1884.1)) = true := by decide +kernel

private theorem baseline1884 : (mixedCheck b1884 || distinguishes numericPairs b1884) = true := by
  rw [show mixedCheck b1884 = true from (numericMixedCheck_eq b1884).symm.trans (by decide +kernel : numericMixedCheck b1884 = true), Bool.true_or]

private theorem pass1884 : (mixedCheck b1884 || distinguishes numericPairs b1884 || distinguishes (singletonReturnKey 26) b1884) = true := by
  rw [baseline1884, Bool.true_or]

def b1885 : Bucket := ([1821, 259, 704], [[5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1885 : b1885.2.all (fun w => decide (numericShortKey w = b1885.1)) = true := by decide +kernel

private theorem baseline1885 : (mixedCheck b1885 || distinguishes numericPairs b1885) = true := by
  rw [show mixedCheck b1885 = true from (numericMixedCheck_eq b1885).symm.trans (by decide +kernel : numericMixedCheck b1885 = true), Bool.true_or]

private theorem pass1885 : (mixedCheck b1885 || distinguishes numericPairs b1885 || distinguishes (singletonReturnKey 26) b1885) = true := by
  rw [baseline1885, Bool.true_or]

def b1886 : Bucket := ([1821, 260, 713], [[6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1886 : b1886.2.all (fun w => decide (numericShortKey w = b1886.1)) = true := by decide +kernel

private theorem baseline1886 : (mixedCheck b1886 || distinguishes numericPairs b1886) = true := by
  rw [show mixedCheck b1886 = true from (numericMixedCheck_eq b1886).symm.trans (by decide +kernel : numericMixedCheck b1886 = true), Bool.true_or]

private theorem pass1886 : (mixedCheck b1886 || distinguishes numericPairs b1886 || distinguishes (singletonReturnKey 26) b1886) = true := by
  rw [baseline1886, Bool.true_or]

def b1887 : Bucket := ([1821, 285, 840], [[10, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1887 : b1887.2.all (fun w => decide (numericShortKey w = b1887.1)) = true := by decide +kernel

private theorem baseline1887 : (mixedCheck b1887 || distinguishes numericPairs b1887) = true := by
  rw [show mixedCheck b1887 = true from (numericMixedCheck_eq b1887).symm.trans (by decide +kernel : numericMixedCheck b1887 = true), Bool.true_or]

private theorem pass1887 : (mixedCheck b1887 || distinguishes numericPairs b1887 || distinguishes (singletonReturnKey 26) b1887) = true := by
  rw [baseline1887, Bool.true_or]

def b1888 : Bucket := ([1822, 268, 739], [[6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1888 : b1888.2.all (fun w => decide (numericShortKey w = b1888.1)) = true := by decide +kernel

private theorem baseline1888 : (mixedCheck b1888 || distinguishes numericPairs b1888) = true := by
  rw [show mixedCheck b1888 = true from (numericMixedCheck_eq b1888).symm.trans (by decide +kernel : numericMixedCheck b1888 = true), Bool.true_or]

private theorem pass1888 : (mixedCheck b1888 || distinguishes numericPairs b1888 || distinguishes (singletonReturnKey 26) b1888) = true := by
  rw [baseline1888, Bool.true_or]

def b1889 : Bucket := ([1822, 273, 757], [[6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1889 : b1889.2.all (fun w => decide (numericShortKey w = b1889.1)) = true := by decide +kernel

private theorem baseline1889 : (mixedCheck b1889 || distinguishes numericPairs b1889) = true := by
  rw [show mixedCheck b1889 = true from (numericMixedCheck_eq b1889).symm.trans (by decide +kernel : numericMixedCheck b1889 = true), Bool.true_or]

private theorem pass1889 : (mixedCheck b1889 || distinguishes numericPairs b1889 || distinguishes (singletonReturnKey 26) b1889) = true := by
  rw [baseline1889, Bool.true_or]

def b1890 : Bucket := ([1823, 277, 753], [[8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1890 : b1890.2.all (fun w => decide (numericShortKey w = b1890.1)) = true := by decide +kernel

private theorem baseline1890 : (mixedCheck b1890 || distinguishes numericPairs b1890) = true := by
  rw [show mixedCheck b1890 = true from (numericMixedCheck_eq b1890).symm.trans (by decide +kernel : numericMixedCheck b1890 = true), Bool.true_or]

private theorem pass1890 : (mixedCheck b1890 || distinguishes numericPairs b1890 || distinguishes (singletonReturnKey 26) b1890) = true := by
  rw [baseline1890, Bool.true_or]

def b1891 : Bucket := ([1824, 249, 680], [[6, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1891 : b1891.2.all (fun w => decide (numericShortKey w = b1891.1)) = true := by decide +kernel

private theorem baseline1891 : (mixedCheck b1891 || distinguishes numericPairs b1891) = true := by
  rw [show mixedCheck b1891 = true from (numericMixedCheck_eq b1891).symm.trans (by decide +kernel : numericMixedCheck b1891 = true), Bool.true_or]

private theorem pass1891 : (mixedCheck b1891 || distinguishes numericPairs b1891 || distinguishes (singletonReturnKey 26) b1891) = true := by
  rw [baseline1891, Bool.true_or]

def b1892 : Bucket := ([1824, 266, 734], [[5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1892 : b1892.2.all (fun w => decide (numericShortKey w = b1892.1)) = true := by decide +kernel

private theorem baseline1892 : (mixedCheck b1892 || distinguishes numericPairs b1892) = true := by
  rw [show mixedCheck b1892 = true from (numericMixedCheck_eq b1892).symm.trans (by decide +kernel : numericMixedCheck b1892 = true), Bool.true_or]

private theorem pass1892 : (mixedCheck b1892 || distinguishes numericPairs b1892 || distinguishes (singletonReturnKey 26) b1892) = true := by
  rw [baseline1892, Bool.true_or]

def b1893 : Bucket := ([1825, 289, 840], [[12, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1893 : b1893.2.all (fun w => decide (numericShortKey w = b1893.1)) = true := by decide +kernel

private theorem baseline1893 : (mixedCheck b1893 || distinguishes numericPairs b1893) = true := by
  rw [show mixedCheck b1893 = true from (numericMixedCheck_eq b1893).symm.trans (by decide +kernel : numericMixedCheck b1893 = true), Bool.true_or]

private theorem pass1893 : (mixedCheck b1893 || distinguishes numericPairs b1893 || distinguishes (singletonReturnKey 26) b1893) = true := by
  rw [baseline1893, Bool.true_or]

def b1894 : Bucket := ([1826, 262, 714], [[5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1894 : b1894.2.all (fun w => decide (numericShortKey w = b1894.1)) = true := by decide +kernel

private theorem baseline1894 : (mixedCheck b1894 || distinguishes numericPairs b1894) = true := by
  rw [show mixedCheck b1894 = true from (numericMixedCheck_eq b1894).symm.trans (by decide +kernel : numericMixedCheck b1894 = true), Bool.true_or]

private theorem pass1894 : (mixedCheck b1894 || distinguishes numericPairs b1894 || distinguishes (singletonReturnKey 26) b1894) = true := by
  rw [baseline1894, Bool.true_or]

def b1895 : Bucket := ([1826, 290, 810], [[12, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1895 : b1895.2.all (fun w => decide (numericShortKey w = b1895.1)) = true := by decide +kernel

private theorem baseline1895 : (mixedCheck b1895 || distinguishes numericPairs b1895) = true := by
  rw [show mixedCheck b1895 = true from (numericMixedCheck_eq b1895).symm.trans (by decide +kernel : numericMixedCheck b1895 = true), Bool.true_or]

private theorem pass1895 : (mixedCheck b1895 || distinguishes numericPairs b1895 || distinguishes (singletonReturnKey 26) b1895) = true := by
  rw [baseline1895, Bool.true_or]

def b1896 : Bucket := ([1828, 270, 725], [[7, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1896 : b1896.2.all (fun w => decide (numericShortKey w = b1896.1)) = true := by decide +kernel

private theorem baseline1896 : (mixedCheck b1896 || distinguishes numericPairs b1896) = true := by
  rw [show mixedCheck b1896 = true from (numericMixedCheck_eq b1896).symm.trans (by decide +kernel : numericMixedCheck b1896 = true), Bool.true_or]

private theorem pass1896 : (mixedCheck b1896 || distinguishes numericPairs b1896 || distinguishes (singletonReturnKey 26) b1896) = true := by
  rw [baseline1896, Bool.true_or]

def b1897 : Bucket := ([1829, 249, 656], [[6, 6, 5, 5, 3, 3, 2, 2]])

private theorem hs1897 : b1897.2.all (fun w => decide (numericShortKey w = b1897.1)) = true := by decide +kernel

private theorem baseline1897 : (mixedCheck b1897 || distinguishes numericPairs b1897) = true := by
  rw [show mixedCheck b1897 = true from (numericMixedCheck_eq b1897).symm.trans (by decide +kernel : numericMixedCheck b1897 = true), Bool.true_or]

private theorem pass1897 : (mixedCheck b1897 || distinguishes numericPairs b1897 || distinguishes (singletonReturnKey 26) b1897) = true := by
  rw [baseline1897, Bool.true_or]

def b1898 : Bucket := ([1830, 245, 637], [[7, 6, 5, 5, 3, 3, 3], [7, 7, 7, 4, 4, 2, 1]])

private theorem hs1898 : b1898.2.all (fun w => decide (numericShortKey w = b1898.1)) = true := by decide +kernel

private theorem baseline1898 : (mixedCheck b1898 || distinguishes numericPairs b1898) = true := by
  rw [show mixedCheck b1898 = true from (numericMixedCheck_eq b1898).symm.trans (by decide +kernel : numericMixedCheck b1898 = true), Bool.true_or]

private theorem pass1898 : (mixedCheck b1898 || distinguishes numericPairs b1898 || distinguishes (singletonReturnKey 26) b1898) = true := by
  rw [baseline1898, Bool.true_or]

def b1899 : Bucket := ([1830, 267, 718], [[6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1899 : b1899.2.all (fun w => decide (numericShortKey w = b1899.1)) = true := by decide +kernel

private theorem baseline1899 : (mixedCheck b1899 || distinguishes numericPairs b1899) = true := by
  rw [show mixedCheck b1899 = true from (numericMixedCheck_eq b1899).symm.trans (by decide +kernel : numericMixedCheck b1899 = true), Bool.true_or]

private theorem pass1899 : (mixedCheck b1899 || distinguishes numericPairs b1899 || distinguishes (singletonReturnKey 26) b1899) = true := by
  rw [baseline1899, Bool.true_or]

def b1900 : Bucket := ([1830, 288, 844], [[10, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1900 : b1900.2.all (fun w => decide (numericShortKey w = b1900.1)) = true := by decide +kernel

private theorem baseline1900 : (mixedCheck b1900 || distinguishes numericPairs b1900) = true := by
  rw [show mixedCheck b1900 = true from (numericMixedCheck_eq b1900).symm.trans (by decide +kernel : numericMixedCheck b1900 = true), Bool.true_or]

private theorem pass1900 : (mixedCheck b1900 || distinguishes numericPairs b1900 || distinguishes (singletonReturnKey 26) b1900) = true := by
  rw [baseline1900, Bool.true_or]

def b1901 : Bucket := ([1830, 293, 864], [[12, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1901 : b1901.2.all (fun w => decide (numericShortKey w = b1901.1)) = true := by decide +kernel

private theorem baseline1901 : (mixedCheck b1901 || distinguishes numericPairs b1901) = true := by
  rw [show mixedCheck b1901 = true from (numericMixedCheck_eq b1901).symm.trans (by decide +kernel : numericMixedCheck b1901 = true), Bool.true_or]

private theorem pass1901 : (mixedCheck b1901 || distinguishes numericPairs b1901 || distinguishes (singletonReturnKey 26) b1901) = true := by
  rw [baseline1901, Bool.true_or]

def b1902 : Bucket := ([1831, 262, 730], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1902 : b1902.2.all (fun w => decide (numericShortKey w = b1902.1)) = true := by decide +kernel

private theorem baseline1902 : (mixedCheck b1902 || distinguishes numericPairs b1902) = true := by
  rw [show mixedCheck b1902 = true from (numericMixedCheck_eq b1902).symm.trans (by decide +kernel : numericMixedCheck b1902 = true), Bool.true_or]

private theorem pass1902 : (mixedCheck b1902 || distinguishes numericPairs b1902 || distinguishes (singletonReturnKey 26) b1902) = true := by
  rw [baseline1902, Bool.true_or]

def b1903 : Bucket := ([1832, 278, 749], [[7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1903 : b1903.2.all (fun w => decide (numericShortKey w = b1903.1)) = true := by decide +kernel

private theorem baseline1903 : (mixedCheck b1903 || distinguishes numericPairs b1903) = true := by
  rw [show mixedCheck b1903 = true from (numericMixedCheck_eq b1903).symm.trans (by decide +kernel : numericMixedCheck b1903 = true), Bool.true_or]

private theorem pass1903 : (mixedCheck b1903 || distinguishes numericPairs b1903 || distinguishes (singletonReturnKey 26) b1903) = true := by
  rw [baseline1903, Bool.true_or]

def b1904 : Bucket := ([1832, 290, 869], [[11, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1904 : b1904.2.all (fun w => decide (numericShortKey w = b1904.1)) = true := by decide +kernel

private theorem baseline1904 : (mixedCheck b1904 || distinguishes numericPairs b1904) = true := by
  rw [show mixedCheck b1904 = true from (numericMixedCheck_eq b1904).symm.trans (by decide +kernel : numericMixedCheck b1904 = true), Bool.true_or]

private theorem pass1904 : (mixedCheck b1904 || distinguishes numericPairs b1904 || distinguishes (singletonReturnKey 26) b1904) = true := by
  rw [baseline1904, Bool.true_or]

def b1905 : Bucket := ([1833, 239, 634], [[7, 5, 5, 5, 5, 3, 1, 1]])

private theorem hs1905 : b1905.2.all (fun w => decide (numericShortKey w = b1905.1)) = true := by decide +kernel

private theorem baseline1905 : (mixedCheck b1905 || distinguishes numericPairs b1905) = true := by
  rw [show mixedCheck b1905 = true from (numericMixedCheck_eq b1905).symm.trans (by decide +kernel : numericMixedCheck b1905 = true), Bool.true_or]

private theorem pass1905 : (mixedCheck b1905 || distinguishes numericPairs b1905 || distinguishes (singletonReturnKey 26) b1905) = true := by
  rw [baseline1905, Bool.true_or]

def b1906 : Bucket := ([1833, 253, 688], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1906 : b1906.2.all (fun w => decide (numericShortKey w = b1906.1)) = true := by decide +kernel

private theorem baseline1906 : (mixedCheck b1906 || distinguishes numericPairs b1906) = true := by
  rw [show mixedCheck b1906 = true from (numericMixedCheck_eq b1906).symm.trans (by decide +kernel : numericMixedCheck b1906 = true), Bool.true_or]

private theorem pass1906 : (mixedCheck b1906 || distinguishes numericPairs b1906 || distinguishes (singletonReturnKey 26) b1906) = true := by
  rw [baseline1906, Bool.true_or]

def b1907 : Bucket := ([1833, 259, 709], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1907 : b1907.2.all (fun w => decide (numericShortKey w = b1907.1)) = true := by decide +kernel

private theorem baseline1907 : (mixedCheck b1907 || distinguishes numericPairs b1907) = true := by
  rw [show mixedCheck b1907 = true from (numericMixedCheck_eq b1907).symm.trans (by decide +kernel : numericMixedCheck b1907 = true), Bool.true_or]

private theorem pass1907 : (mixedCheck b1907 || distinguishes numericPairs b1907 || distinguishes (singletonReturnKey 26) b1907) = true := by
  rw [baseline1907, Bool.true_or]

def b1908 : Bucket := ([1834, 247, 650], [[6, 6, 6, 4, 4, 3, 2, 1]])

private theorem hs1908 : b1908.2.all (fun w => decide (numericShortKey w = b1908.1)) = true := by decide +kernel

private theorem baseline1908 : (mixedCheck b1908 || distinguishes numericPairs b1908) = true := by
  rw [show mixedCheck b1908 = true from (numericMixedCheck_eq b1908).symm.trans (by decide +kernel : numericMixedCheck b1908 = true), Bool.true_or]

private theorem pass1908 : (mixedCheck b1908 || distinguishes numericPairs b1908 || distinguishes (singletonReturnKey 26) b1908) = true := by
  rw [baseline1908, Bool.true_or]

def b1909 : Bucket := ([1834, 249, 669], [[6, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs1909 : b1909.2.all (fun w => decide (numericShortKey w = b1909.1)) = true := by decide +kernel

private theorem baseline1909 : (mixedCheck b1909 || distinguishes numericPairs b1909) = true := by
  rw [show mixedCheck b1909 = true from (numericMixedCheck_eq b1909).symm.trans (by decide +kernel : numericMixedCheck b1909 = true), Bool.true_or]

private theorem pass1909 : (mixedCheck b1909 || distinguishes numericPairs b1909 || distinguishes (singletonReturnKey 26) b1909) = true := by
  rw [baseline1909, Bool.true_or]

def b1910 : Bucket := ([1834, 250, 680], [[7, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs1910 : b1910.2.all (fun w => decide (numericShortKey w = b1910.1)) = true := by decide +kernel

private theorem baseline1910 : (mixedCheck b1910 || distinguishes numericPairs b1910) = true := by
  rw [show mixedCheck b1910 = true from (numericMixedCheck_eq b1910).symm.trans (by decide +kernel : numericMixedCheck b1910 = true), Bool.true_or]

private theorem pass1910 : (mixedCheck b1910 || distinguishes numericPairs b1910 || distinguishes (singletonReturnKey 26) b1910) = true := by
  rw [baseline1910, Bool.true_or]

def b1911 : Bucket := ([1834, 254, 702], [[8, 7, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs1911 : b1911.2.all (fun w => decide (numericShortKey w = b1911.1)) = true := by decide +kernel

private theorem baseline1911 : (mixedCheck b1911 || distinguishes numericPairs b1911) = true := by
  rw [show mixedCheck b1911 = true from (numericMixedCheck_eq b1911).symm.trans (by decide +kernel : numericMixedCheck b1911 = true), Bool.true_or]

private theorem pass1911 : (mixedCheck b1911 || distinguishes numericPairs b1911 || distinguishes (singletonReturnKey 26) b1911) = true := by
  rw [baseline1911, Bool.true_or]

def b1912 : Bucket := ([1834, 256, 698], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1912 : b1912.2.all (fun w => decide (numericShortKey w = b1912.1)) = true := by decide +kernel

private theorem baseline1912 : (mixedCheck b1912 || distinguishes numericPairs b1912) = true := by
  rw [show mixedCheck b1912 = true from (numericMixedCheck_eq b1912).symm.trans (by decide +kernel : numericMixedCheck b1912 = true), Bool.true_or]

private theorem pass1912 : (mixedCheck b1912 || distinguishes numericPairs b1912 || distinguishes (singletonReturnKey 26) b1912) = true := by
  rw [baseline1912, Bool.true_or]

def b1913 : Bucket := ([1834, 273, 752], [[6, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1913 : b1913.2.all (fun w => decide (numericShortKey w = b1913.1)) = true := by decide +kernel

private theorem baseline1913 : (mixedCheck b1913 || distinguishes numericPairs b1913) = true := by
  rw [show mixedCheck b1913 = true from (numericMixedCheck_eq b1913).symm.trans (by decide +kernel : numericMixedCheck b1913 = true), Bool.true_or]

private theorem pass1913 : (mixedCheck b1913 || distinguishes numericPairs b1913 || distinguishes (singletonReturnKey 26) b1913) = true := by
  rw [baseline1913, Bool.true_or]

def b1914 : Bucket := ([1835, 276, 818], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1914 : b1914.2.all (fun w => decide (numericShortKey w = b1914.1)) = true := by decide +kernel

private theorem baseline1914 : (mixedCheck b1914 || distinguishes numericPairs b1914) = true := by
  rw [show mixedCheck b1914 = true from (numericMixedCheck_eq b1914).symm.trans (by decide +kernel : numericMixedCheck b1914 = true), Bool.true_or]

private theorem pass1914 : (mixedCheck b1914 || distinguishes numericPairs b1914 || distinguishes (singletonReturnKey 26) b1914) = true := by
  rw [baseline1914, Bool.true_or]

def b1915 : Bucket := ([1835, 283, 784], [[8, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1915 : b1915.2.all (fun w => decide (numericShortKey w = b1915.1)) = true := by decide +kernel

private theorem baseline1915 : (mixedCheck b1915 || distinguishes numericPairs b1915) = true := by
  rw [show mixedCheck b1915 = true from (numericMixedCheck_eq b1915).symm.trans (by decide +kernel : numericMixedCheck b1915 = true), Bool.true_or]

private theorem pass1915 : (mixedCheck b1915 || distinguishes numericPairs b1915 || distinguishes (singletonReturnKey 26) b1915) = true := by
  rw [baseline1915, Bool.true_or]

def b1916 : Bucket := ([1835, 284, 828], [[9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1916 : b1916.2.all (fun w => decide (numericShortKey w = b1916.1)) = true := by decide +kernel

private theorem baseline1916 : (mixedCheck b1916 || distinguishes numericPairs b1916) = true := by
  rw [show mixedCheck b1916 = true from (numericMixedCheck_eq b1916).symm.trans (by decide +kernel : numericMixedCheck b1916 = true), Bool.true_or]

private theorem pass1916 : (mixedCheck b1916 || distinguishes numericPairs b1916 || distinguishes (singletonReturnKey 26) b1916) = true := by
  rw [baseline1916, Bool.true_or]

def b1917 : Bucket := ([1836, 255, 699], [[5, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1917 : b1917.2.all (fun w => decide (numericShortKey w = b1917.1)) = true := by decide +kernel

private theorem baseline1917 : (mixedCheck b1917 || distinguishes numericPairs b1917) = true := by
  rw [show mixedCheck b1917 = true from (numericMixedCheck_eq b1917).symm.trans (by decide +kernel : numericMixedCheck b1917 = true), Bool.true_or]

private theorem pass1917 : (mixedCheck b1917 || distinguishes numericPairs b1917 || distinguishes (singletonReturnKey 26) b1917) = true := by
  rw [baseline1917, Bool.true_or]

def b1918 : Bucket := ([1836, 258, 703], [[5, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1918 : b1918.2.all (fun w => decide (numericShortKey w = b1918.1)) = true := by decide +kernel

private theorem baseline1918 : (mixedCheck b1918 || distinguishes numericPairs b1918) = true := by
  rw [show mixedCheck b1918 = true from (numericMixedCheck_eq b1918).symm.trans (by decide +kernel : numericMixedCheck b1918 = true), Bool.true_or]

private theorem pass1918 : (mixedCheck b1918 || distinguishes numericPairs b1918 || distinguishes (singletonReturnKey 26) b1918) = true := by
  rw [baseline1918, Bool.true_or]

def b1919 : Bucket := ([1838, 273, 761], [[7, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1919 : b1919.2.all (fun w => decide (numericShortKey w = b1919.1)) = true := by decide +kernel

private theorem baseline1919 : (mixedCheck b1919 || distinguishes numericPairs b1919) = true := by
  rw [show mixedCheck b1919 = true from (numericMixedCheck_eq b1919).symm.trans (by decide +kernel : numericMixedCheck b1919 = true), Bool.true_or]

private theorem pass1919 : (mixedCheck b1919 || distinguishes numericPairs b1919 || distinguishes (singletonReturnKey 26) b1919) = true := by
  rw [baseline1919, Bool.true_or]

def chunk14 : List Bucket := [b1792, b1793, b1794, b1795, b1796, b1797, b1798, b1799, b1800, b1801, b1802, b1803, b1804, b1805, b1806, b1807, b1808, b1809, b1810, b1811, b1812, b1813, b1814, b1815, b1816, b1817, b1818, b1819, b1820, b1821, b1822, b1823, b1824, b1825, b1826, b1827, b1828, b1829, b1830, b1831, b1832, b1833, b1834, b1835, b1836, b1837, b1838, b1839, b1840, b1841, b1842, b1843, b1844, b1845, b1846, b1847, b1848, b1849, b1850, b1851, b1852, b1853, b1854, b1855, b1856, b1857, b1858, b1859, b1860, b1861, b1862, b1863, b1864, b1865, b1866, b1867, b1868, b1869, b1870, b1871, b1872, b1873, b1874, b1875, b1876, b1877, b1878, b1879, b1880, b1881, b1882, b1883, b1884, b1885, b1886, b1887, b1888, b1889, b1890, b1891, b1892, b1893, b1894, b1895, b1896, b1897, b1898, b1899, b1900, b1901, b1902, b1903, b1904, b1905, b1906, b1907, b1908, b1909, b1910, b1911, b1912, b1913, b1914, b1915, b1916, b1917, b1918, b1919]

theorem chunk14_checks : chunk14.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 26) g) = true := by
  simp only [chunk14, List.all_cons, List.all_nil, Bool.true_and, pass1792, pass1793, pass1794, pass1795, pass1796, pass1797, pass1798, pass1799, pass1800, pass1801, pass1802, pass1803, pass1804, pass1805, pass1806, pass1807, pass1808, pass1809, pass1810, pass1811, pass1812, pass1813, pass1814, pass1815, pass1816, pass1817, pass1818, pass1819, pass1820, pass1821, pass1822, pass1823, pass1824, pass1825, pass1826, pass1827, pass1828, pass1829, pass1830, pass1831, pass1832, pass1833, pass1834, pass1835, pass1836, pass1837, pass1838, pass1839, pass1840, pass1841, pass1842, pass1843, pass1844, pass1845, pass1846, pass1847, pass1848, pass1849, pass1850, pass1851, pass1852, pass1853, pass1854, pass1855, pass1856, pass1857, pass1858, pass1859, pass1860, pass1861, pass1862, pass1863, pass1864, pass1865, pass1866, pass1867, pass1868, pass1869, pass1870, pass1871, pass1872, pass1873, pass1874, pass1875, pass1876, pass1877, pass1878, pass1879, pass1880, pass1881, pass1882, pass1883, pass1884, pass1885, pass1886, pass1887, pass1888, pass1889, pass1890, pass1891, pass1892, pass1893, pass1894, pass1895, pass1896, pass1897, pass1898, pass1899, pass1900, pass1901, pass1902, pass1903, pass1904, pass1905, pass1906, pass1907, pass1908, pass1909, pass1910, pass1911, pass1912, pass1913, pass1914, pass1915, pass1916, pass1917, pass1918, pass1919]

theorem chunk14_keys : chunk14.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk14, List.all_cons, List.all_nil, Bool.true_and, hs1792, hs1793, hs1794, hs1795, hs1796, hs1797, hs1798, hs1799, hs1800, hs1801, hs1802, hs1803, hs1804, hs1805, hs1806, hs1807, hs1808, hs1809, hs1810, hs1811, hs1812, hs1813, hs1814, hs1815, hs1816, hs1817, hs1818, hs1819, hs1820, hs1821, hs1822, hs1823, hs1824, hs1825, hs1826, hs1827, hs1828, hs1829, hs1830, hs1831, hs1832, hs1833, hs1834, hs1835, hs1836, hs1837, hs1838, hs1839, hs1840, hs1841, hs1842, hs1843, hs1844, hs1845, hs1846, hs1847, hs1848, hs1849, hs1850, hs1851, hs1852, hs1853, hs1854, hs1855, hs1856, hs1857, hs1858, hs1859, hs1860, hs1861, hs1862, hs1863, hs1864, hs1865, hs1866, hs1867, hs1868, hs1869, hs1870, hs1871, hs1872, hs1873, hs1874, hs1875, hs1876, hs1877, hs1878, hs1879, hs1880, hs1881, hs1882, hs1883, hs1884, hs1885, hs1886, hs1887, hs1888, hs1889, hs1890, hs1891, hs1892, hs1893, hs1894, hs1895, hs1896, hs1897, hs1898, hs1899, hs1900, hs1901, hs1902, hs1903, hs1904, hs1905, hs1906, hs1907, hs1908, hs1909, hs1910, hs1911, hs1912, hs1913, hs1914, hs1915, hs1916, hs1917, hs1918, hs1919]

end AllDiagrams.NumericCompact32
