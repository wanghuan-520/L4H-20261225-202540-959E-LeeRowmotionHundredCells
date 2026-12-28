import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12800 : Bucket := ([8602, 419, 1798], [[9, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12800 : b12800.2.all (fun w => decide (numericShortKey w = b12800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12800 : (mixedCheck b12800 || distinguishes numericPairs b12800) = true := by
  rw [show mixedCheck b12800 = true from (numericMixedCheck_eq b12800).symm.trans (by decide +kernel : numericMixedCheck b12800 = true), Bool.true_or]

private theorem pass12800 : (mixedCheck b12800 || distinguishes numericPairs b12800 || distinguishes area38Feature b12800) = true := by
  rw [baseline12800, Bool.true_or]

def b12801 : Bucket := ([8602, 423, 1833], [[11, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12801 : b12801.2.all (fun w => decide (numericShortKey w = b12801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12801 : (mixedCheck b12801 || distinguishes numericPairs b12801) = true := by
  rw [show mixedCheck b12801 = true from (numericMixedCheck_eq b12801).symm.trans (by decide +kernel : numericMixedCheck b12801 = true), Bool.true_or]

private theorem pass12801 : (mixedCheck b12801 || distinguishes numericPairs b12801 || distinguishes area38Feature b12801) = true := by
  rw [baseline12801, Bool.true_or]

def b12802 : Bucket := ([8603, 425, 1860], [[11, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12802 : b12802.2.all (fun w => decide (numericShortKey w = b12802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12802 : (mixedCheck b12802 || distinguishes numericPairs b12802) = true := by
  rw [show mixedCheck b12802 = true from (numericMixedCheck_eq b12802).symm.trans (by decide +kernel : numericMixedCheck b12802 = true), Bool.true_or]

private theorem pass12802 : (mixedCheck b12802 || distinguishes numericPairs b12802 || distinguishes area38Feature b12802) = true := by
  rw [baseline12802, Bool.true_or]

def b12803 : Bucket := ([8606, 412, 1744], [[9, 8, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12803 : b12803.2.all (fun w => decide (numericShortKey w = b12803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12803 : (mixedCheck b12803 || distinguishes numericPairs b12803) = true := by
  rw [show mixedCheck b12803 = true from (numericMixedCheck_eq b12803).symm.trans (by decide +kernel : numericMixedCheck b12803 = true), Bool.true_or]

private theorem pass12803 : (mixedCheck b12803 || distinguishes numericPairs b12803 || distinguishes area38Feature b12803) = true := by
  rw [baseline12803, Bool.true_or]

def b12804 : Bucket := ([8610, 409, 1726], [[9, 7, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12804 : b12804.2.all (fun w => decide (numericShortKey w = b12804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12804 : (mixedCheck b12804 || distinguishes numericPairs b12804) = true := by
  rw [show mixedCheck b12804 = true from (numericMixedCheck_eq b12804).symm.trans (by decide +kernel : numericMixedCheck b12804 = true), Bool.true_or]

private theorem pass12804 : (mixedCheck b12804 || distinguishes numericPairs b12804 || distinguishes area38Feature b12804) = true := by
  rw [baseline12804, Bool.true_or]

def b12805 : Bucket := ([8611, 409, 1730], [[10, 6, 5, 5, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs12805 : b12805.2.all (fun w => decide (numericShortKey w = b12805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12805 : (mixedCheck b12805 || distinguishes numericPairs b12805) = true := by
  rw [show mixedCheck b12805 = true from (numericMixedCheck_eq b12805).symm.trans (by decide +kernel : numericMixedCheck b12805 = true), Bool.true_or]

private theorem pass12805 : (mixedCheck b12805 || distinguishes numericPairs b12805 || distinguishes area38Feature b12805) = true := by
  rw [baseline12805, Bool.true_or]

def b12806 : Bucket := ([8615, 419, 1802], [[10, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12806 : b12806.2.all (fun w => decide (numericShortKey w = b12806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12806 : (mixedCheck b12806 || distinguishes numericPairs b12806) = true := by
  rw [show mixedCheck b12806 = true from (numericMixedCheck_eq b12806).symm.trans (by decide +kernel : numericMixedCheck b12806 = true), Bool.true_or]

private theorem pass12806 : (mixedCheck b12806 || distinguishes numericPairs b12806 || distinguishes area38Feature b12806) = true := by
  rw [baseline12806, Bool.true_or]

def b12807 : Bucket := ([8616, 425, 1861], [[10, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12807 : b12807.2.all (fun w => decide (numericShortKey w = b12807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12807 : (mixedCheck b12807 || distinguishes numericPairs b12807) = true := by
  rw [show mixedCheck b12807 = true from (numericMixedCheck_eq b12807).symm.trans (by decide +kernel : numericMixedCheck b12807 = true), Bool.true_or]

private theorem pass12807 : (mixedCheck b12807 || distinguishes numericPairs b12807 || distinguishes area38Feature b12807) = true := by
  rw [baseline12807, Bool.true_or]

def b12808 : Bucket := ([8617, 425, 1863], [[11, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12808 : b12808.2.all (fun w => decide (numericShortKey w = b12808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12808 : (mixedCheck b12808 || distinguishes numericPairs b12808) = true := by
  rw [show mixedCheck b12808 = true from (numericMixedCheck_eq b12808).symm.trans (by decide +kernel : numericMixedCheck b12808 = true), Bool.true_or]

private theorem pass12808 : (mixedCheck b12808 || distinguishes numericPairs b12808 || distinguishes area38Feature b12808) = true := by
  rw [baseline12808, Bool.true_or]

def b12809 : Bucket := ([8619, 416, 1767], [[8, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12809 : b12809.2.all (fun w => decide (numericShortKey w = b12809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12809 : (mixedCheck b12809 || distinguishes numericPairs b12809) = true := by
  rw [show mixedCheck b12809 = true from (numericMixedCheck_eq b12809).symm.trans (by decide +kernel : numericMixedCheck b12809 = true), Bool.true_or]

private theorem pass12809 : (mixedCheck b12809 || distinguishes numericPairs b12809 || distinguishes area38Feature b12809) = true := by
  rw [baseline12809, Bool.true_or]

def b12810 : Bucket := ([8621, 425, 1843], [[10, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12810 : b12810.2.all (fun w => decide (numericShortKey w = b12810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12810 : (mixedCheck b12810 || distinguishes numericPairs b12810) = true := by
  rw [show mixedCheck b12810 = true from (numericMixedCheck_eq b12810).symm.trans (by decide +kernel : numericMixedCheck b12810 = true), Bool.true_or]

private theorem pass12810 : (mixedCheck b12810 || distinguishes numericPairs b12810 || distinguishes area38Feature b12810) = true := by
  rw [baseline12810, Bool.true_or]

def b12811 : Bucket := ([8622, 435, 1927], [[12, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12811 : b12811.2.all (fun w => decide (numericShortKey w = b12811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12811 : (mixedCheck b12811 || distinguishes numericPairs b12811) = true := by
  rw [show mixedCheck b12811 = true from (numericMixedCheck_eq b12811).symm.trans (by decide +kernel : numericMixedCheck b12811 = true), Bool.true_or]

private theorem pass12811 : (mixedCheck b12811 || distinguishes numericPairs b12811 || distinguishes area38Feature b12811) = true := by
  rw [baseline12811, Bool.true_or]

def b12812 : Bucket := ([8626, 414, 1776], [[10, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12812 : b12812.2.all (fun w => decide (numericShortKey w = b12812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12812 : (mixedCheck b12812 || distinguishes numericPairs b12812) = true := by
  rw [show mixedCheck b12812 = true from (numericMixedCheck_eq b12812).symm.trans (by decide +kernel : numericMixedCheck b12812 = true), Bool.true_or]

private theorem pass12812 : (mixedCheck b12812 || distinguishes numericPairs b12812 || distinguishes area38Feature b12812) = true := by
  rw [baseline12812, Bool.true_or]

def b12813 : Bucket := ([8627, 405, 1692], [[9, 7, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs12813 : b12813.2.all (fun w => decide (numericShortKey w = b12813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12813 : (mixedCheck b12813 || distinguishes numericPairs b12813) = true := by
  rw [show mixedCheck b12813 = true from (numericMixedCheck_eq b12813).symm.trans (by decide +kernel : numericMixedCheck b12813 = true), Bool.true_or]

private theorem pass12813 : (mixedCheck b12813 || distinguishes numericPairs b12813 || distinguishes area38Feature b12813) = true := by
  rw [baseline12813, Bool.true_or]

def b12814 : Bucket := ([8627, 418, 1807], [[9, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12814 : b12814.2.all (fun w => decide (numericShortKey w = b12814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12814 : (mixedCheck b12814 || distinguishes numericPairs b12814) = true := by
  rw [show mixedCheck b12814 = true from (numericMixedCheck_eq b12814).symm.trans (by decide +kernel : numericMixedCheck b12814 = true), Bool.true_or]

private theorem pass12814 : (mixedCheck b12814 || distinguishes numericPairs b12814 || distinguishes area38Feature b12814) = true := by
  rw [baseline12814, Bool.true_or]

def b12815 : Bucket := ([8631, 414, 1768], [[9, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12815 : b12815.2.all (fun w => decide (numericShortKey w = b12815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12815 : (mixedCheck b12815 || distinguishes numericPairs b12815) = true := by
  rw [show mixedCheck b12815 = true from (numericMixedCheck_eq b12815).symm.trans (by decide +kernel : numericMixedCheck b12815 = true), Bool.true_or]

private theorem pass12815 : (mixedCheck b12815 || distinguishes numericPairs b12815 || distinguishes area38Feature b12815) = true := by
  rw [baseline12815, Bool.true_or]

def b12816 : Bucket := ([8632, 424, 1855], [[10, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12816 : b12816.2.all (fun w => decide (numericShortKey w = b12816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12816 : (mixedCheck b12816 || distinguishes numericPairs b12816) = true := by
  rw [show mixedCheck b12816 = true from (numericMixedCheck_eq b12816).symm.trans (by decide +kernel : numericMixedCheck b12816 = true), Bool.true_or]

private theorem pass12816 : (mixedCheck b12816 || distinguishes numericPairs b12816 || distinguishes area38Feature b12816) = true := by
  rw [baseline12816, Bool.true_or]

def b12817 : Bucket := ([8636, 431, 1907], [[11, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12817 : b12817.2.all (fun w => decide (numericShortKey w = b12817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12817 : (mixedCheck b12817 || distinguishes numericPairs b12817) = true := by
  rw [show mixedCheck b12817 = true from (numericMixedCheck_eq b12817).symm.trans (by decide +kernel : numericMixedCheck b12817 = true), Bool.true_or]

private theorem pass12817 : (mixedCheck b12817 || distinguishes numericPairs b12817 || distinguishes area38Feature b12817) = true := by
  rw [baseline12817, Bool.true_or]

def b12818 : Bucket := ([8646, 419, 1806], [[10, 7, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12818 : b12818.2.all (fun w => decide (numericShortKey w = b12818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12818 : (mixedCheck b12818 || distinguishes numericPairs b12818) = true := by
  rw [show mixedCheck b12818 = true from (numericMixedCheck_eq b12818).symm.trans (by decide +kernel : numericMixedCheck b12818 = true), Bool.true_or]

private theorem pass12818 : (mixedCheck b12818 || distinguishes numericPairs b12818 || distinguishes area38Feature b12818) = true := by
  rw [baseline12818, Bool.true_or]

def b12819 : Bucket := ([8651, 413, 1767], [[10, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12819 : b12819.2.all (fun w => decide (numericShortKey w = b12819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12819 : (mixedCheck b12819 || distinguishes numericPairs b12819) = true := by
  rw [show mixedCheck b12819 = true from (numericMixedCheck_eq b12819).symm.trans (by decide +kernel : numericMixedCheck b12819 = true), Bool.true_or]

private theorem pass12819 : (mixedCheck b12819 || distinguishes numericPairs b12819 || distinguishes area38Feature b12819) = true := by
  rw [baseline12819, Bool.true_or]

def b12820 : Bucket := ([8653, 407, 1697], [[9, 7, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs12820 : b12820.2.all (fun w => decide (numericShortKey w = b12820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12820 : (mixedCheck b12820 || distinguishes numericPairs b12820) = true := by
  rw [show mixedCheck b12820 = true from (numericMixedCheck_eq b12820).symm.trans (by decide +kernel : numericMixedCheck b12820 = true), Bool.true_or]

private theorem pass12820 : (mixedCheck b12820 || distinguishes numericPairs b12820 || distinguishes area38Feature b12820) = true := by
  rw [baseline12820, Bool.true_or]

def b12821 : Bucket := ([8655, 421, 1828], [[10, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12821 : b12821.2.all (fun w => decide (numericShortKey w = b12821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12821 : (mixedCheck b12821 || distinguishes numericPairs b12821) = true := by
  rw [show mixedCheck b12821 = true from (numericMixedCheck_eq b12821).symm.trans (by decide +kernel : numericMixedCheck b12821 = true), Bool.true_or]

private theorem pass12821 : (mixedCheck b12821 || distinguishes numericPairs b12821 || distinguishes area38Feature b12821) = true := by
  rw [baseline12821, Bool.true_or]

def b12822 : Bucket := ([8657, 408, 1724], [[9, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12822 : b12822.2.all (fun w => decide (numericShortKey w = b12822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12822 : (mixedCheck b12822 || distinguishes numericPairs b12822) = true := by
  rw [show mixedCheck b12822 = true from (numericMixedCheck_eq b12822).symm.trans (by decide +kernel : numericMixedCheck b12822 = true), Bool.true_or]

private theorem pass12822 : (mixedCheck b12822 || distinguishes numericPairs b12822 || distinguishes area38Feature b12822) = true := by
  rw [baseline12822, Bool.true_or]

def b12823 : Bucket := ([8660, 422, 1830], [[9, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12823 : b12823.2.all (fun w => decide (numericShortKey w = b12823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12823 : (mixedCheck b12823 || distinguishes numericPairs b12823) = true := by
  rw [show mixedCheck b12823 = true from (numericMixedCheck_eq b12823).symm.trans (by decide +kernel : numericMixedCheck b12823 = true), Bool.true_or]

private theorem pass12823 : (mixedCheck b12823 || distinguishes numericPairs b12823 || distinguishes area38Feature b12823) = true := by
  rw [baseline12823, Bool.true_or]

def b12824 : Bucket := ([8663, 412, 1747], [[8, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12824 : b12824.2.all (fun w => decide (numericShortKey w = b12824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12824 : (mixedCheck b12824 || distinguishes numericPairs b12824) = true := by
  rw [show mixedCheck b12824 = true from (numericMixedCheck_eq b12824).symm.trans (by decide +kernel : numericMixedCheck b12824 = true), Bool.true_or]

private theorem pass12824 : (mixedCheck b12824 || distinguishes numericPairs b12824 || distinguishes area38Feature b12824) = true := by
  rw [baseline12824, Bool.true_or]

def b12825 : Bucket := ([8666, 403, 1680], [[9, 7, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs12825 : b12825.2.all (fun w => decide (numericShortKey w = b12825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12825 : (mixedCheck b12825 || distinguishes numericPairs b12825) = true := by
  rw [show mixedCheck b12825 = true from (numericMixedCheck_eq b12825).symm.trans (by decide +kernel : numericMixedCheck b12825 = true), Bool.true_or]

private theorem pass12825 : (mixedCheck b12825 || distinguishes numericPairs b12825 || distinguishes area38Feature b12825) = true := by
  rw [baseline12825, Bool.true_or]

def b12826 : Bucket := ([8671, 429, 1885], [[10, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12826 : b12826.2.all (fun w => decide (numericShortKey w = b12826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12826 : (mixedCheck b12826 || distinguishes numericPairs b12826) = true := by
  rw [show mixedCheck b12826 = true from (numericMixedCheck_eq b12826).symm.trans (by decide +kernel : numericMixedCheck b12826 = true), Bool.true_or]

private theorem pass12826 : (mixedCheck b12826 || distinguishes numericPairs b12826 || distinguishes area38Feature b12826) = true := by
  rw [baseline12826, Bool.true_or]

def b12827 : Bucket := ([8676, 416, 1784], [[10, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12827 : b12827.2.all (fun w => decide (numericShortKey w = b12827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12827 : (mixedCheck b12827 || distinguishes numericPairs b12827) = true := by
  rw [show mixedCheck b12827 = true from (numericMixedCheck_eq b12827).symm.trans (by decide +kernel : numericMixedCheck b12827 = true), Bool.true_or]

private theorem pass12827 : (mixedCheck b12827 || distinguishes numericPairs b12827 || distinguishes area38Feature b12827) = true := by
  rw [baseline12827, Bool.true_or]

def b12828 : Bucket := ([8678, 414, 1768], [[9, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12828 : b12828.2.all (fun w => decide (numericShortKey w = b12828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12828 : (mixedCheck b12828 || distinguishes numericPairs b12828) = true := by
  rw [show mixedCheck b12828 = true from (numericMixedCheck_eq b12828).symm.trans (by decide +kernel : numericMixedCheck b12828 = true), Bool.true_or]

private theorem pass12828 : (mixedCheck b12828 || distinguishes numericPairs b12828 || distinguishes area38Feature b12828) = true := by
  rw [baseline12828, Bool.true_or]

def b12829 : Bucket := ([8680, 403, 1681], [[9, 7, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs12829 : b12829.2.all (fun w => decide (numericShortKey w = b12829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12829 : (mixedCheck b12829 || distinguishes numericPairs b12829) = true := by
  rw [show mixedCheck b12829 = true from (numericMixedCheck_eq b12829).symm.trans (by decide +kernel : numericMixedCheck b12829 = true), Bool.true_or]

private theorem pass12829 : (mixedCheck b12829 || distinguishes numericPairs b12829 || distinguishes area38Feature b12829) = true := by
  rw [baseline12829, Bool.true_or]

def b12830 : Bucket := ([8683, 428, 1887], [[11, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12830 : b12830.2.all (fun w => decide (numericShortKey w = b12830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12830 : (mixedCheck b12830 || distinguishes numericPairs b12830) = true := by
  rw [show mixedCheck b12830 = true from (numericMixedCheck_eq b12830).symm.trans (by decide +kernel : numericMixedCheck b12830 = true), Bool.true_or]

private theorem pass12830 : (mixedCheck b12830 || distinguishes numericPairs b12830 || distinguishes area38Feature b12830) = true := by
  rw [baseline12830, Bool.true_or]

def b12831 : Bucket := ([8684, 407, 1717], [[9, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12831 : b12831.2.all (fun w => decide (numericShortKey w = b12831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12831 : (mixedCheck b12831 || distinguishes numericPairs b12831) = true := by
  rw [show mixedCheck b12831 = true from (numericMixedCheck_eq b12831).symm.trans (by decide +kernel : numericMixedCheck b12831 = true), Bool.true_or]

private theorem pass12831 : (mixedCheck b12831 || distinguishes numericPairs b12831 || distinguishes area38Feature b12831) = true := by
  rw [baseline12831, Bool.true_or]

def b12832 : Bucket := ([8685, 428, 1874], [[10, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12832 : b12832.2.all (fun w => decide (numericShortKey w = b12832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12832 : (mixedCheck b12832 || distinguishes numericPairs b12832) = true := by
  rw [show mixedCheck b12832 = true from (numericMixedCheck_eq b12832).symm.trans (by decide +kernel : numericMixedCheck b12832 = true), Bool.true_or]

private theorem pass12832 : (mixedCheck b12832 || distinguishes numericPairs b12832 || distinguishes area38Feature b12832) = true := by
  rw [baseline12832, Bool.true_or]

def b12833 : Bucket := ([8690, 411, 1738], [[10, 6, 5, 4, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12833 : b12833.2.all (fun w => decide (numericShortKey w = b12833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12833 : (mixedCheck b12833 || distinguishes numericPairs b12833) = true := by
  rw [show mixedCheck b12833 = true from (numericMixedCheck_eq b12833).symm.trans (by decide +kernel : numericMixedCheck b12833 = true), Bool.true_or]

private theorem pass12833 : (mixedCheck b12833 || distinguishes numericPairs b12833 || distinguishes area38Feature b12833) = true := by
  rw [baseline12833, Bool.true_or]

def b12834 : Bucket := ([8696, 435, 1934], [[12, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12834 : b12834.2.all (fun w => decide (numericShortKey w = b12834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12834 : (mixedCheck b12834 || distinguishes numericPairs b12834) = true := by
  rw [show mixedCheck b12834 = true from (numericMixedCheck_eq b12834).symm.trans (by decide +kernel : numericMixedCheck b12834 = true), Bool.true_or]

private theorem pass12834 : (mixedCheck b12834 || distinguishes numericPairs b12834 || distinguishes area38Feature b12834) = true := by
  rw [baseline12834, Bool.true_or]

def b12835 : Bucket := ([8697, 414, 1775], [[10, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12835 : b12835.2.all (fun w => decide (numericShortKey w = b12835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12835 : (mixedCheck b12835 || distinguishes numericPairs b12835) = true := by
  rw [show mixedCheck b12835 = true from (numericMixedCheck_eq b12835).symm.trans (by decide +kernel : numericMixedCheck b12835 = true), Bool.true_or]

private theorem pass12835 : (mixedCheck b12835 || distinguishes numericPairs b12835 || distinguishes area38Feature b12835) = true := by
  rw [baseline12835, Bool.true_or]

def b12836 : Bucket := ([8697, 426, 1869], [[11, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12836 : b12836.2.all (fun w => decide (numericShortKey w = b12836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12836 : (mixedCheck b12836 || distinguishes numericPairs b12836) = true := by
  rw [show mixedCheck b12836 = true from (numericMixedCheck_eq b12836).symm.trans (by decide +kernel : numericMixedCheck b12836 = true), Bool.true_or]

private theorem pass12836 : (mixedCheck b12836 || distinguishes numericPairs b12836 || distinguishes area38Feature b12836) = true := by
  rw [baseline12836, Bool.true_or]

def b12837 : Bucket := ([8698, 426, 1867], [[11, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12837 : b12837.2.all (fun w => decide (numericShortKey w = b12837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12837 : (mixedCheck b12837 || distinguishes numericPairs b12837) = true := by
  rw [show mixedCheck b12837 = true from (numericMixedCheck_eq b12837).symm.trans (by decide +kernel : numericMixedCheck b12837 = true), Bool.true_or]

private theorem pass12837 : (mixedCheck b12837 || distinguishes numericPairs b12837 || distinguishes area38Feature b12837) = true := by
  rw [baseline12837, Bool.true_or]

def b12838 : Bucket := ([8703, 421, 1818], [[10, 8, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12838 : b12838.2.all (fun w => decide (numericShortKey w = b12838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12838 : (mixedCheck b12838 || distinguishes numericPairs b12838) = true := by
  rw [show mixedCheck b12838 = true from (numericMixedCheck_eq b12838).symm.trans (by decide +kernel : numericMixedCheck b12838 = true), Bool.true_or]

private theorem pass12838 : (mixedCheck b12838 || distinguishes numericPairs b12838 || distinguishes area38Feature b12838) = true := by
  rw [baseline12838, Bool.true_or]

def b12839 : Bucket := ([8706, 418, 1805], [[10, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12839 : b12839.2.all (fun w => decide (numericShortKey w = b12839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12839 : (mixedCheck b12839 || distinguishes numericPairs b12839) = true := by
  rw [show mixedCheck b12839 = true from (numericMixedCheck_eq b12839).symm.trans (by decide +kernel : numericMixedCheck b12839 = true), Bool.true_or]

private theorem pass12839 : (mixedCheck b12839 || distinguishes numericPairs b12839 || distinguishes area38Feature b12839) = true := by
  rw [baseline12839, Bool.true_or]

def b12840 : Bucket := ([8711, 417, 1796], [[9, 7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12840 : b12840.2.all (fun w => decide (numericShortKey w = b12840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12840 : (mixedCheck b12840 || distinguishes numericPairs b12840) = true := by
  rw [show mixedCheck b12840 = true from (numericMixedCheck_eq b12840).symm.trans (by decide +kernel : numericMixedCheck b12840 = true), Bool.true_or]

private theorem pass12840 : (mixedCheck b12840 || distinguishes numericPairs b12840 || distinguishes area38Feature b12840) = true := by
  rw [baseline12840, Bool.true_or]

def b12841 : Bucket := ([8711, 422, 1834], [[10, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12841 : b12841.2.all (fun w => decide (numericShortKey w = b12841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12841 : (mixedCheck b12841 || distinguishes numericPairs b12841) = true := by
  rw [show mixedCheck b12841 = true from (numericMixedCheck_eq b12841).symm.trans (by decide +kernel : numericMixedCheck b12841 = true), Bool.true_or]

private theorem pass12841 : (mixedCheck b12841 || distinguishes numericPairs b12841 || distinguishes area38Feature b12841) = true := by
  rw [baseline12841, Bool.true_or]

def b12842 : Bucket := ([8717, 418, 1789], [[10, 9, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12842 : b12842.2.all (fun w => decide (numericShortKey w = b12842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12842 : (mixedCheck b12842 || distinguishes numericPairs b12842) = true := by
  rw [show mixedCheck b12842 = true from (numericMixedCheck_eq b12842).symm.trans (by decide +kernel : numericMixedCheck b12842 = true), Bool.true_or]

private theorem pass12842 : (mixedCheck b12842 || distinguishes numericPairs b12842 || distinguishes area38Feature b12842) = true := by
  rw [baseline12842, Bool.true_or]

def b12843 : Bucket := ([8717, 431, 1901], [[11, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12843 : b12843.2.all (fun w => decide (numericShortKey w = b12843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12843 : (mixedCheck b12843 || distinguishes numericPairs b12843) = true := by
  rw [show mixedCheck b12843 = true from (numericMixedCheck_eq b12843).symm.trans (by decide +kernel : numericMixedCheck b12843 = true), Bool.true_or]

private theorem pass12843 : (mixedCheck b12843 || distinguishes numericPairs b12843 || distinguishes area38Feature b12843) = true := by
  rw [baseline12843, Bool.true_or]

def b12844 : Bucket := ([8720, 432, 1919], [[12, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12844 : b12844.2.all (fun w => decide (numericShortKey w = b12844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12844 : (mixedCheck b12844 || distinguishes numericPairs b12844) = true := by
  rw [show mixedCheck b12844 = true from (numericMixedCheck_eq b12844).symm.trans (by decide +kernel : numericMixedCheck b12844 = true), Bool.true_or]

private theorem pass12844 : (mixedCheck b12844 || distinguishes numericPairs b12844 || distinguishes area38Feature b12844) = true := by
  rw [baseline12844, Bool.true_or]

def b12845 : Bucket := ([8721, 411, 1746], [[10, 6, 6, 4, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12845 : b12845.2.all (fun w => decide (numericShortKey w = b12845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12845 : (mixedCheck b12845 || distinguishes numericPairs b12845) = true := by
  rw [show mixedCheck b12845 = true from (numericMixedCheck_eq b12845).symm.trans (by decide +kernel : numericMixedCheck b12845 = true), Bool.true_or]

private theorem pass12845 : (mixedCheck b12845 || distinguishes numericPairs b12845 || distinguishes area38Feature b12845) = true := by
  rw [baseline12845, Bool.true_or]

def b12846 : Bucket := ([8728, 427, 1877], [[11, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12846 : b12846.2.all (fun w => decide (numericShortKey w = b12846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12846 : (mixedCheck b12846 || distinguishes numericPairs b12846) = true := by
  rw [show mixedCheck b12846 = true from (numericMixedCheck_eq b12846).symm.trans (by decide +kernel : numericMixedCheck b12846 = true), Bool.true_or]

private theorem pass12846 : (mixedCheck b12846 || distinguishes numericPairs b12846 || distinguishes area38Feature b12846) = true := by
  rw [baseline12846, Bool.true_or]

def b12847 : Bucket := ([8728, 428, 1881], [[11, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12847 : b12847.2.all (fun w => decide (numericShortKey w = b12847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12847 : (mixedCheck b12847 || distinguishes numericPairs b12847) = true := by
  rw [show mixedCheck b12847 = true from (numericMixedCheck_eq b12847).symm.trans (by decide +kernel : numericMixedCheck b12847 = true), Bool.true_or]

private theorem pass12847 : (mixedCheck b12847 || distinguishes numericPairs b12847 || distinguishes area38Feature b12847) = true := by
  rw [baseline12847, Bool.true_or]

def b12848 : Bucket := ([8729, 416, 1787], [[10, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12848 : b12848.2.all (fun w => decide (numericShortKey w = b12848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12848 : (mixedCheck b12848 || distinguishes numericPairs b12848) = true := by
  rw [show mixedCheck b12848 = true from (numericMixedCheck_eq b12848).symm.trans (by decide +kernel : numericMixedCheck b12848 = true), Bool.true_or]

private theorem pass12848 : (mixedCheck b12848 || distinguishes numericPairs b12848 || distinguishes area38Feature b12848) = true := by
  rw [baseline12848, Bool.true_or]

def b12849 : Bucket := ([8730, 409, 1711], [[9, 8, 6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12849 : b12849.2.all (fun w => decide (numericShortKey w = b12849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12849 : (mixedCheck b12849 || distinguishes numericPairs b12849) = true := by
  rw [show mixedCheck b12849 = true from (numericMixedCheck_eq b12849).symm.trans (by decide +kernel : numericMixedCheck b12849 = true), Bool.true_or]

private theorem pass12849 : (mixedCheck b12849 || distinguishes numericPairs b12849 || distinguishes area38Feature b12849) = true := by
  rw [baseline12849, Bool.true_or]

def b12850 : Bucket := ([8746, 410, 1738], [[9, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12850 : b12850.2.all (fun w => decide (numericShortKey w = b12850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12850 : (mixedCheck b12850 || distinguishes numericPairs b12850) = true := by
  rw [show mixedCheck b12850 = true from (numericMixedCheck_eq b12850).symm.trans (by decide +kernel : numericMixedCheck b12850 = true), Bool.true_or]

private theorem pass12850 : (mixedCheck b12850 || distinguishes numericPairs b12850 || distinguishes area38Feature b12850) = true := by
  rw [baseline12850, Bool.true_or]

def b12851 : Bucket := ([8747, 421, 1820], [[10, 8, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12851 : b12851.2.all (fun w => decide (numericShortKey w = b12851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12851 : (mixedCheck b12851 || distinguishes numericPairs b12851) = true := by
  rw [show mixedCheck b12851 = true from (numericMixedCheck_eq b12851).symm.trans (by decide +kernel : numericMixedCheck b12851 = true), Bool.true_or]

private theorem pass12851 : (mixedCheck b12851 || distinguishes numericPairs b12851 || distinguishes area38Feature b12851) = true := by
  rw [baseline12851, Bool.true_or]

def b12852 : Bucket := ([8753, 414, 1775], [[9, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12852 : b12852.2.all (fun w => decide (numericShortKey w = b12852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12852 : (mixedCheck b12852 || distinguishes numericPairs b12852) = true := by
  rw [show mixedCheck b12852 = true from (numericMixedCheck_eq b12852).symm.trans (by decide +kernel : numericMixedCheck b12852 = true), Bool.true_or]

private theorem pass12852 : (mixedCheck b12852 || distinguishes numericPairs b12852 || distinguishes area38Feature b12852) = true := by
  rw [baseline12852, Bool.true_or]

def b12853 : Bucket := ([8753, 423, 1844], [[10, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12853 : b12853.2.all (fun w => decide (numericShortKey w = b12853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12853 : (mixedCheck b12853 || distinguishes numericPairs b12853) = true := by
  rw [show mixedCheck b12853 = true from (numericMixedCheck_eq b12853).symm.trans (by decide +kernel : numericMixedCheck b12853 = true), Bool.true_or]

private theorem pass12853 : (mixedCheck b12853 || distinguishes numericPairs b12853 || distinguishes area38Feature b12853) = true := by
  rw [baseline12853, Bool.true_or]

def b12854 : Bucket := ([8754, 407, 1703], [[9, 8, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12854 : b12854.2.all (fun w => decide (numericShortKey w = b12854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12854 : (mixedCheck b12854 || distinguishes numericPairs b12854) = true := by
  rw [show mixedCheck b12854 = true from (numericMixedCheck_eq b12854).symm.trans (by decide +kernel : numericMixedCheck b12854 = true), Bool.true_or]

private theorem pass12854 : (mixedCheck b12854 || distinguishes numericPairs b12854 || distinguishes area38Feature b12854) = true := by
  rw [baseline12854, Bool.true_or]

def b12855 : Bucket := ([8758, 411, 1737], [[8, 7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12855 : b12855.2.all (fun w => decide (numericShortKey w = b12855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12855 : (mixedCheck b12855 || distinguishes numericPairs b12855) = true := by
  rw [show mixedCheck b12855 = true from (numericMixedCheck_eq b12855).symm.trans (by decide +kernel : numericMixedCheck b12855 = true), Bool.true_or]

private theorem pass12855 : (mixedCheck b12855 || distinguishes numericPairs b12855 || distinguishes area38Feature b12855) = true := by
  rw [baseline12855, Bool.true_or]

def b12856 : Bucket := ([8765, 420, 1820], [[10, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12856 : b12856.2.all (fun w => decide (numericShortKey w = b12856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12856 : (mixedCheck b12856 || distinguishes numericPairs b12856) = true := by
  rw [show mixedCheck b12856 = true from (numericMixedCheck_eq b12856).symm.trans (by decide +kernel : numericMixedCheck b12856 = true), Bool.true_or]

private theorem pass12856 : (mixedCheck b12856 || distinguishes numericPairs b12856 || distinguishes area38Feature b12856) = true := by
  rw [baseline12856, Bool.true_or]

def b12857 : Bucket := ([8772, 428, 1886], [[11, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12857 : b12857.2.all (fun w => decide (numericShortKey w = b12857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12857 : (mixedCheck b12857 || distinguishes numericPairs b12857) = true := by
  rw [show mixedCheck b12857 = true from (numericMixedCheck_eq b12857).symm.trans (by decide +kernel : numericMixedCheck b12857 = true), Bool.true_or]

private theorem pass12857 : (mixedCheck b12857 || distinguishes numericPairs b12857 || distinguishes area38Feature b12857) = true := by
  rw [baseline12857, Bool.true_or]

def b12858 : Bucket := ([8775, 412, 1761], [[9, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12858 : b12858.2.all (fun w => decide (numericShortKey w = b12858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12858 : (mixedCheck b12858 || distinguishes numericPairs b12858) = true := by
  rw [show mixedCheck b12858 = true from (numericMixedCheck_eq b12858).symm.trans (by decide +kernel : numericMixedCheck b12858 = true), Bool.true_or]

private theorem pass12858 : (mixedCheck b12858 || distinguishes numericPairs b12858 || distinguishes area38Feature b12858) = true := by
  rw [baseline12858, Bool.true_or]

def b12859 : Bucket := ([8777, 410, 1739], [[9, 7, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12859 : b12859.2.all (fun w => decide (numericShortKey w = b12859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12859 : (mixedCheck b12859 || distinguishes numericPairs b12859) = true := by
  rw [show mixedCheck b12859 = true from (numericMixedCheck_eq b12859).symm.trans (by decide +kernel : numericMixedCheck b12859 = true), Bool.true_or]

private theorem pass12859 : (mixedCheck b12859 || distinguishes numericPairs b12859 || distinguishes area38Feature b12859) = true := by
  rw [baseline12859, Bool.true_or]

def b12860 : Bucket := ([8777, 418, 1802], [[9, 7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12860 : b12860.2.all (fun w => decide (numericShortKey w = b12860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12860 : (mixedCheck b12860 || distinguishes numericPairs b12860) = true := by
  rw [show mixedCheck b12860 = true from (numericMixedCheck_eq b12860).symm.trans (by decide +kernel : numericMixedCheck b12860 = true), Bool.true_or]

private theorem pass12860 : (mixedCheck b12860 || distinguishes numericPairs b12860 || distinguishes area38Feature b12860) = true := by
  rw [baseline12860, Bool.true_or]

def b12861 : Bucket := ([8793, 424, 1850], [[11, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12861 : b12861.2.all (fun w => decide (numericShortKey w = b12861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12861 : (mixedCheck b12861 || distinguishes numericPairs b12861) = true := by
  rw [show mixedCheck b12861 = true from (numericMixedCheck_eq b12861).symm.trans (by decide +kernel : numericMixedCheck b12861 = true), Bool.true_or]

private theorem pass12861 : (mixedCheck b12861 || distinguishes numericPairs b12861 || distinguishes area38Feature b12861) = true := by
  rw [baseline12861, Bool.true_or]

def b12862 : Bucket := ([8795, 420, 1820], [[10, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12862 : b12862.2.all (fun w => decide (numericShortKey w = b12862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12862 : (mixedCheck b12862 || distinguishes numericPairs b12862) = true := by
  rw [show mixedCheck b12862 = true from (numericMixedCheck_eq b12862).symm.trans (by decide +kernel : numericMixedCheck b12862 = true), Bool.true_or]

private theorem pass12862 : (mixedCheck b12862 || distinguishes numericPairs b12862 || distinguishes area38Feature b12862) = true := by
  rw [baseline12862, Bool.true_or]

def b12863 : Bucket := ([8797, 416, 1784], [[9, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12863 : b12863.2.all (fun w => decide (numericShortKey w = b12863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12863 : (mixedCheck b12863 || distinguishes numericPairs b12863) = true := by
  rw [show mixedCheck b12863 = true from (numericMixedCheck_eq b12863).symm.trans (by decide +kernel : numericMixedCheck b12863 = true), Bool.true_or]

private theorem pass12863 : (mixedCheck b12863 || distinguishes numericPairs b12863 || distinguishes area38Feature b12863) = true := by
  rw [baseline12863, Bool.true_or]

def b12864 : Bucket := ([8799, 409, 1714], [[9, 8, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs12864 : b12864.2.all (fun w => decide (numericShortKey w = b12864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12864 : (mixedCheck b12864 || distinguishes numericPairs b12864) = true := by
  rw [show mixedCheck b12864 = true from (numericMixedCheck_eq b12864).symm.trans (by decide +kernel : numericMixedCheck b12864 = true), Bool.true_or]

private theorem pass12864 : (mixedCheck b12864 || distinguishes numericPairs b12864 || distinguishes area38Feature b12864) = true := by
  rw [baseline12864, Bool.true_or]

def b12865 : Bucket := ([8799, 419, 1810], [[10, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12865 : b12865.2.all (fun w => decide (numericShortKey w = b12865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12865 : (mixedCheck b12865 || distinguishes numericPairs b12865) = true := by
  rw [show mixedCheck b12865 = true from (numericMixedCheck_eq b12865).symm.trans (by decide +kernel : numericMixedCheck b12865 = true), Bool.true_or]

private theorem pass12865 : (mixedCheck b12865 || distinguishes numericPairs b12865 || distinguishes area38Feature b12865) = true := by
  rw [baseline12865, Bool.true_or]

def b12866 : Bucket := ([8802, 426, 1858], [[11, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12866 : b12866.2.all (fun w => decide (numericShortKey w = b12866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12866 : (mixedCheck b12866 || distinguishes numericPairs b12866) = true := by
  rw [show mixedCheck b12866 = true from (numericMixedCheck_eq b12866).symm.trans (by decide +kernel : numericMixedCheck b12866 = true), Bool.true_or]

private theorem pass12866 : (mixedCheck b12866 || distinguishes numericPairs b12866 || distinguishes area38Feature b12866) = true := by
  rw [baseline12866, Bool.true_or]

def b12867 : Bucket := ([8810, 423, 1844], [[10, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12867 : b12867.2.all (fun w => decide (numericShortKey w = b12867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12867 : (mixedCheck b12867 || distinguishes numericPairs b12867) = true := by
  rw [show mixedCheck b12867 = true from (numericMixedCheck_eq b12867).symm.trans (by decide +kernel : numericMixedCheck b12867 = true), Bool.true_or]

private theorem pass12867 : (mixedCheck b12867 || distinguishes numericPairs b12867 || distinguishes area38Feature b12867) = true := by
  rw [baseline12867, Bool.true_or]

def b12868 : Bucket := ([8813, 432, 1913], [[12, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12868 : b12868.2.all (fun w => decide (numericShortKey w = b12868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12868 : (mixedCheck b12868 || distinguishes numericPairs b12868) = true := by
  rw [show mixedCheck b12868 = true from (numericMixedCheck_eq b12868).symm.trans (by decide +kernel : numericMixedCheck b12868 = true), Bool.true_or]

private theorem pass12868 : (mixedCheck b12868 || distinguishes numericPairs b12868 || distinguishes area38Feature b12868) = true := by
  rw [baseline12868, Bool.true_or]

def b12869 : Bucket := ([8815, 409, 1741], [[10, 7, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs12869 : b12869.2.all (fun w => decide (numericShortKey w = b12869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12869 : (mixedCheck b12869 || distinguishes numericPairs b12869) = true := by
  rw [show mixedCheck b12869 = true from (numericMixedCheck_eq b12869).symm.trans (by decide +kernel : numericMixedCheck b12869 = true), Bool.true_or]

private theorem pass12869 : (mixedCheck b12869 || distinguishes numericPairs b12869 || distinguishes area38Feature b12869) = true := by
  rw [baseline12869, Bool.true_or]

def b12870 : Bucket := ([8816, 425, 1857], [[10, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12870 : b12870.2.all (fun w => decide (numericShortKey w = b12870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12870 : (mixedCheck b12870 || distinguishes numericPairs b12870) = true := by
  rw [show mixedCheck b12870 = true from (numericMixedCheck_eq b12870).symm.trans (by decide +kernel : numericMixedCheck b12870 = true), Bool.true_or]

private theorem pass12870 : (mixedCheck b12870 || distinguishes numericPairs b12870 || distinguishes area38Feature b12870) = true := by
  rw [baseline12870, Bool.true_or]

def b12871 : Bucket := ([8821, 426, 1877], [[11, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12871 : b12871.2.all (fun w => decide (numericShortKey w = b12871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12871 : (mixedCheck b12871 || distinguishes numericPairs b12871) = true := by
  rw [show mixedCheck b12871 = true from (numericMixedCheck_eq b12871).symm.trans (by decide +kernel : numericMixedCheck b12871 = true), Bool.true_or]

private theorem pass12871 : (mixedCheck b12871 || distinguishes numericPairs b12871 || distinguishes area38Feature b12871) = true := by
  rw [baseline12871, Bool.true_or]

def b12872 : Bucket := ([8829, 427, 1885], [[11, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12872 : b12872.2.all (fun w => decide (numericShortKey w = b12872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12872 : (mixedCheck b12872 || distinguishes numericPairs b12872) = true := by
  rw [show mixedCheck b12872 = true from (numericMixedCheck_eq b12872).symm.trans (by decide +kernel : numericMixedCheck b12872 = true), Bool.true_or]

private theorem pass12872 : (mixedCheck b12872 || distinguishes numericPairs b12872 || distinguishes area38Feature b12872) = true := by
  rw [baseline12872, Bool.true_or]

def b12873 : Bucket := ([8831, 416, 1794], [[10, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12873 : b12873.2.all (fun w => decide (numericShortKey w = b12873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12873 : (mixedCheck b12873 || distinguishes numericPairs b12873) = true := by
  rw [show mixedCheck b12873 = true from (numericMixedCheck_eq b12873).symm.trans (by decide +kernel : numericMixedCheck b12873 = true), Bool.true_or]

private theorem pass12873 : (mixedCheck b12873 || distinguishes numericPairs b12873 || distinguishes area38Feature b12873) = true := by
  rw [baseline12873, Bool.true_or]

def b12874 : Bucket := ([8831, 418, 1804], [[10, 8, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12874 : b12874.2.all (fun w => decide (numericShortKey w = b12874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12874 : (mixedCheck b12874 || distinguishes numericPairs b12874) = true := by
  rw [show mixedCheck b12874 = true from (numericMixedCheck_eq b12874).symm.trans (by decide +kernel : numericMixedCheck b12874 = true), Bool.true_or]

private theorem pass12874 : (mixedCheck b12874 || distinguishes numericPairs b12874 || distinguishes area38Feature b12874) = true := by
  rw [baseline12874, Bool.true_or]

def b12875 : Bucket := ([8832, 410, 1738], [[10, 7, 5, 4, 3, 3, 3, 1, 1, 1], [10, 7, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12875 : b12875.2.all (fun w => decide (numericShortKey w = b12875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12875 : (mixedCheck b12875 || distinguishes numericPairs b12875) = true := by
  rw [show mixedCheck b12875 = true from (numericMixedCheck_eq b12875).symm.trans (by decide +kernel : numericMixedCheck b12875 = true), Bool.true_or]

private theorem pass12875 : (mixedCheck b12875 || distinguishes numericPairs b12875 || distinguishes area38Feature b12875) = true := by
  rw [baseline12875, Bool.true_or]

def b12876 : Bucket := ([8835, 431, 1911], [[11, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12876 : b12876.2.all (fun w => decide (numericShortKey w = b12876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12876 : (mixedCheck b12876 || distinguishes numericPairs b12876) = true := by
  rw [show mixedCheck b12876 = true from (numericMixedCheck_eq b12876).symm.trans (by decide +kernel : numericMixedCheck b12876 = true), Bool.true_or]

private theorem pass12876 : (mixedCheck b12876 || distinguishes numericPairs b12876 || distinguishes area38Feature b12876) = true := by
  rw [baseline12876, Bool.true_or]

def b12877 : Bucket := ([8836, 414, 1782], [[10, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12877 : b12877.2.all (fun w => decide (numericShortKey w = b12877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12877 : (mixedCheck b12877 || distinguishes numericPairs b12877) = true := by
  rw [show mixedCheck b12877 = true from (numericMixedCheck_eq b12877).symm.trans (by decide +kernel : numericMixedCheck b12877 = true), Bool.true_or]

private theorem pass12877 : (mixedCheck b12877 || distinguishes numericPairs b12877 || distinguishes area38Feature b12877) = true := by
  rw [baseline12877, Bool.true_or]

def b12878 : Bucket := ([8839, 420, 1811], [[10, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12878 : b12878.2.all (fun w => decide (numericShortKey w = b12878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12878 : (mixedCheck b12878 || distinguishes numericPairs b12878) = true := by
  rw [show mixedCheck b12878 = true from (numericMixedCheck_eq b12878).symm.trans (by decide +kernel : numericMixedCheck b12878 = true), Bool.true_or]

private theorem pass12878 : (mixedCheck b12878 || distinguishes numericPairs b12878 || distinguishes area38Feature b12878) = true := by
  rw [baseline12878, Bool.true_or]

def b12879 : Bucket := ([8841, 420, 1817], [[10, 8, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12879 : b12879.2.all (fun w => decide (numericShortKey w = b12879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12879 : (mixedCheck b12879 || distinguishes numericPairs b12879) = true := by
  rw [show mixedCheck b12879 = true from (numericMixedCheck_eq b12879).symm.trans (by decide +kernel : numericMixedCheck b12879 = true), Bool.true_or]

private theorem pass12879 : (mixedCheck b12879 || distinguishes numericPairs b12879 || distinguishes area38Feature b12879) = true := by
  rw [baseline12879, Bool.true_or]

def b12880 : Bucket := ([8845, 410, 1743], [[9, 7, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12880 : b12880.2.all (fun w => decide (numericShortKey w = b12880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12880 : (mixedCheck b12880 || distinguishes numericPairs b12880) = true := by
  rw [show mixedCheck b12880 = true from (numericMixedCheck_eq b12880).symm.trans (by decide +kernel : numericMixedCheck b12880 = true), Bool.true_or]

private theorem pass12880 : (mixedCheck b12880 || distinguishes numericPairs b12880 || distinguishes area38Feature b12880) = true := by
  rw [baseline12880, Bool.true_or]

def b12881 : Bucket := ([8852, 423, 1838], [[9, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12881 : b12881.2.all (fun w => decide (numericShortKey w = b12881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12881 : (mixedCheck b12881 || distinguishes numericPairs b12881) = true := by
  rw [show mixedCheck b12881 = true from (numericMixedCheck_eq b12881).symm.trans (by decide +kernel : numericMixedCheck b12881 = true), Bool.true_or]

private theorem pass12881 : (mixedCheck b12881 || distinguishes numericPairs b12881 || distinguishes area38Feature b12881) = true := by
  rw [baseline12881, Bool.true_or]

def b12882 : Bucket := ([8864, 428, 1884], [[11, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12882 : b12882.2.all (fun w => decide (numericShortKey w = b12882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12882 : (mixedCheck b12882 || distinguishes numericPairs b12882) = true := by
  rw [show mixedCheck b12882 = true from (numericMixedCheck_eq b12882).symm.trans (by decide +kernel : numericMixedCheck b12882 = true), Bool.true_or]

private theorem pass12882 : (mixedCheck b12882 || distinguishes numericPairs b12882 || distinguishes area38Feature b12882) = true := by
  rw [baseline12882, Bool.true_or]

def b12883 : Bucket := ([8866, 423, 1850], [[11, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12883 : b12883.2.all (fun w => decide (numericShortKey w = b12883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12883 : (mixedCheck b12883 || distinguishes numericPairs b12883) = true := by
  rw [show mixedCheck b12883 = true from (numericMixedCheck_eq b12883).symm.trans (by decide +kernel : numericMixedCheck b12883 = true), Bool.true_or]

private theorem pass12883 : (mixedCheck b12883 || distinguishes numericPairs b12883 || distinguishes area38Feature b12883) = true := by
  rw [baseline12883, Bool.true_or]

def b12884 : Bucket := ([8867, 405, 1698], [[9, 7, 5, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs12884 : b12884.2.all (fun w => decide (numericShortKey w = b12884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12884 : (mixedCheck b12884 || distinguishes numericPairs b12884) = true := by
  rw [show mixedCheck b12884 = true from (numericMixedCheck_eq b12884).symm.trans (by decide +kernel : numericMixedCheck b12884 = true), Bool.true_or]

private theorem pass12884 : (mixedCheck b12884 || distinguishes numericPairs b12884 || distinguishes area38Feature b12884) = true := by
  rw [baseline12884, Bool.true_or]

def b12885 : Bucket := ([8867, 423, 1834], [[9, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12885 : b12885.2.all (fun w => decide (numericShortKey w = b12885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12885 : (mixedCheck b12885 || distinguishes numericPairs b12885) = true := by
  rw [show mixedCheck b12885 = true from (numericMixedCheck_eq b12885).symm.trans (by decide +kernel : numericMixedCheck b12885 = true), Bool.true_or]

private theorem pass12885 : (mixedCheck b12885 || distinguishes numericPairs b12885 || distinguishes area38Feature b12885) = true := by
  rw [baseline12885, Bool.true_or]

def b12886 : Bucket := ([8872, 432, 1915], [[11, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12886 : b12886.2.all (fun w => decide (numericShortKey w = b12886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12886 : (mixedCheck b12886 || distinguishes numericPairs b12886) = true := by
  rw [show mixedCheck b12886 = true from (numericMixedCheck_eq b12886).symm.trans (by decide +kernel : numericMixedCheck b12886 = true), Bool.true_or]

private theorem pass12886 : (mixedCheck b12886 || distinguishes numericPairs b12886 || distinguishes area38Feature b12886) = true := by
  rw [baseline12886, Bool.true_or]

def b12887 : Bucket := ([8873, 425, 1857], [[10, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12887 : b12887.2.all (fun w => decide (numericShortKey w = b12887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12887 : (mixedCheck b12887 || distinguishes numericPairs b12887) = true := by
  rw [show mixedCheck b12887 = true from (numericMixedCheck_eq b12887).symm.trans (by decide +kernel : numericMixedCheck b12887 = true), Bool.true_or]

private theorem pass12887 : (mixedCheck b12887 || distinguishes numericPairs b12887 || distinguishes area38Feature b12887) = true := by
  rw [baseline12887, Bool.true_or]

def b12888 : Bucket := ([8876, 409, 1737], [[10, 6, 5, 4, 4, 3, 2, 2, 1, 1], [10, 8, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs12888 : b12888.2.all (fun w => decide (numericShortKey w = b12888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12888 : (mixedCheck b12888 || distinguishes numericPairs b12888) = true := by
  rw [show mixedCheck b12888 = true from (numericMixedCheck_eq b12888).symm.trans (by decide +kernel : numericMixedCheck b12888 = true), Bool.true_or]

private theorem pass12888 : (mixedCheck b12888 || distinguishes numericPairs b12888 || distinguishes area38Feature b12888) = true := by
  rw [baseline12888, Bool.true_or]

def b12889 : Bucket := ([8880, 428, 1884], [[10, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12889 : b12889.2.all (fun w => decide (numericShortKey w = b12889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12889 : (mixedCheck b12889 || distinguishes numericPairs b12889) = true := by
  rw [show mixedCheck b12889 = true from (numericMixedCheck_eq b12889).symm.trans (by decide +kernel : numericMixedCheck b12889 = true), Bool.true_or]

private theorem pass12889 : (mixedCheck b12889 || distinguishes numericPairs b12889 || distinguishes area38Feature b12889) = true := by
  rw [baseline12889, Bool.true_or]

def b12890 : Bucket := ([8888, 430, 1900], [[11, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12890 : b12890.2.all (fun w => decide (numericShortKey w = b12890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12890 : (mixedCheck b12890 || distinguishes numericPairs b12890) = true := by
  rw [show mixedCheck b12890 = true from (numericMixedCheck_eq b12890).symm.trans (by decide +kernel : numericMixedCheck b12890 = true), Bool.true_or]

private theorem pass12890 : (mixedCheck b12890 || distinguishes numericPairs b12890 || distinguishes area38Feature b12890) = true := by
  rw [baseline12890, Bool.true_or]

def b12891 : Bucket := ([8895, 422, 1843], [[11, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12891 : b12891.2.all (fun w => decide (numericShortKey w = b12891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12891 : (mixedCheck b12891 || distinguishes numericPairs b12891) = true := by
  rw [show mixedCheck b12891 = true from (numericMixedCheck_eq b12891).symm.trans (by decide +kernel : numericMixedCheck b12891 = true), Bool.true_or]

private theorem pass12891 : (mixedCheck b12891 || distinguishes numericPairs b12891 || distinguishes area38Feature b12891) = true := by
  rw [baseline12891, Bool.true_or]

def b12892 : Bucket := ([8895, 431, 1915], [[11, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12892 : b12892.2.all (fun w => decide (numericShortKey w = b12892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12892 : (mixedCheck b12892 || distinguishes numericPairs b12892) = true := by
  rw [show mixedCheck b12892 = true from (numericMixedCheck_eq b12892).symm.trans (by decide +kernel : numericMixedCheck b12892 = true), Bool.true_or]

private theorem pass12892 : (mixedCheck b12892 || distinguishes numericPairs b12892 || distinguishes area38Feature b12892) = true := by
  rw [baseline12892, Bool.true_or]

def b12893 : Bucket := ([8901, 422, 1847], [[10, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12893 : b12893.2.all (fun w => decide (numericShortKey w = b12893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12893 : (mixedCheck b12893 || distinguishes numericPairs b12893) = true := by
  rw [show mixedCheck b12893 = true from (numericMixedCheck_eq b12893).symm.trans (by decide +kernel : numericMixedCheck b12893 = true), Bool.true_or]

private theorem pass12893 : (mixedCheck b12893 || distinguishes numericPairs b12893 || distinguishes area38Feature b12893) = true := by
  rw [baseline12893, Bool.true_or]

def b12894 : Bucket := ([8905, 428, 1884], [[10, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12894 : b12894.2.all (fun w => decide (numericShortKey w = b12894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12894 : (mixedCheck b12894 || distinguishes numericPairs b12894) = true := by
  rw [show mixedCheck b12894 = true from (numericMixedCheck_eq b12894).symm.trans (by decide +kernel : numericMixedCheck b12894 = true), Bool.true_or]

private theorem pass12894 : (mixedCheck b12894 || distinguishes numericPairs b12894 || distinguishes area38Feature b12894) = true := by
  rw [baseline12894, Bool.true_or]

def b12895 : Bucket := ([8906, 412, 1754], [[9, 7, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12895 : b12895.2.all (fun w => decide (numericShortKey w = b12895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12895 : (mixedCheck b12895 || distinguishes numericPairs b12895) = true := by
  rw [show mixedCheck b12895 = true from (numericMixedCheck_eq b12895).symm.trans (by decide +kernel : numericMixedCheck b12895 = true), Bool.true_or]

private theorem pass12895 : (mixedCheck b12895 || distinguishes numericPairs b12895 || distinguishes area38Feature b12895) = true := by
  rw [baseline12895, Bool.true_or]

def b12896 : Bucket := ([8911, 416, 1794], [[10, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12896 : b12896.2.all (fun w => decide (numericShortKey w = b12896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12896 : (mixedCheck b12896 || distinguishes numericPairs b12896) = true := by
  rw [show mixedCheck b12896 = true from (numericMixedCheck_eq b12896).symm.trans (by decide +kernel : numericMixedCheck b12896 = true), Bool.true_or]

private theorem pass12896 : (mixedCheck b12896 || distinguishes numericPairs b12896 || distinguishes area38Feature b12896) = true := by
  rw [baseline12896, Bool.true_or]

def b12897 : Bucket := ([8911, 430, 1898], [[11, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12897 : b12897.2.all (fun w => decide (numericShortKey w = b12897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12897 : (mixedCheck b12897 || distinguishes numericPairs b12897) = true := by
  rw [show mixedCheck b12897 = true from (numericMixedCheck_eq b12897).symm.trans (by decide +kernel : numericMixedCheck b12897 = true), Bool.true_or]

private theorem pass12897 : (mixedCheck b12897 || distinguishes numericPairs b12897 || distinguishes area38Feature b12897) = true := by
  rw [baseline12897, Bool.true_or]

def b12898 : Bucket := ([8912, 410, 1740], [[9, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12898 : b12898.2.all (fun w => decide (numericShortKey w = b12898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12898 : (mixedCheck b12898 || distinguishes numericPairs b12898) = true := by
  rw [show mixedCheck b12898 = true from (numericMixedCheck_eq b12898).symm.trans (by decide +kernel : numericMixedCheck b12898 = true), Bool.true_or]

private theorem pass12898 : (mixedCheck b12898 || distinguishes numericPairs b12898 || distinguishes area38Feature b12898) = true := by
  rw [baseline12898, Bool.true_or]

def b12899 : Bucket := ([8915, 414, 1779], [[10, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12899 : b12899.2.all (fun w => decide (numericShortKey w = b12899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12899 : (mixedCheck b12899 || distinguishes numericPairs b12899) = true := by
  rw [show mixedCheck b12899 = true from (numericMixedCheck_eq b12899).symm.trans (by decide +kernel : numericMixedCheck b12899 = true), Bool.true_or]

private theorem pass12899 : (mixedCheck b12899 || distinguishes numericPairs b12899 || distinguishes area38Feature b12899) = true := by
  rw [baseline12899, Bool.true_or]

def b12900 : Bucket := ([8920, 426, 1878], [[10, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12900 : b12900.2.all (fun w => decide (numericShortKey w = b12900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12900 : (mixedCheck b12900 || distinguishes numericPairs b12900) = true := by
  rw [show mixedCheck b12900 = true from (numericMixedCheck_eq b12900).symm.trans (by decide +kernel : numericMixedCheck b12900 = true), Bool.true_or]

private theorem pass12900 : (mixedCheck b12900 || distinguishes numericPairs b12900 || distinguishes area38Feature b12900) = true := by
  rw [baseline12900, Bool.true_or]

def b12901 : Bucket := ([8926, 423, 1854], [[10, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12901 : b12901.2.all (fun w => decide (numericShortKey w = b12901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12901 : (mixedCheck b12901 || distinguishes numericPairs b12901) = true := by
  rw [show mixedCheck b12901 = true from (numericMixedCheck_eq b12901).symm.trans (by decide +kernel : numericMixedCheck b12901 = true), Bool.true_or]

private theorem pass12901 : (mixedCheck b12901 || distinguishes numericPairs b12901 || distinguishes area38Feature b12901) = true := by
  rw [baseline12901, Bool.true_or]

def b12902 : Bucket := ([8938, 420, 1820], [[10, 7, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12902 : b12902.2.all (fun w => decide (numericShortKey w = b12902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12902 : (mixedCheck b12902 || distinguishes numericPairs b12902) = true := by
  rw [show mixedCheck b12902 = true from (numericMixedCheck_eq b12902).symm.trans (by decide +kernel : numericMixedCheck b12902 = true), Bool.true_or]

private theorem pass12902 : (mixedCheck b12902 || distinguishes numericPairs b12902 || distinguishes area38Feature b12902) = true := by
  rw [baseline12902, Bool.true_or]

def b12903 : Bucket := ([8938, 422, 1843], [[10, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12903 : b12903.2.all (fun w => decide (numericShortKey w = b12903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12903 : (mixedCheck b12903 || distinguishes numericPairs b12903) = true := by
  rw [show mixedCheck b12903 = true from (numericMixedCheck_eq b12903).symm.trans (by decide +kernel : numericMixedCheck b12903 = true), Bool.true_or]

private theorem pass12903 : (mixedCheck b12903 || distinguishes numericPairs b12903 || distinguishes area38Feature b12903) = true := by
  rw [baseline12903, Bool.true_or]

def b12904 : Bucket := ([8939, 416, 1787], [[9, 7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12904 : b12904.2.all (fun w => decide (numericShortKey w = b12904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12904 : (mixedCheck b12904 || distinguishes numericPairs b12904) = true := by
  rw [show mixedCheck b12904 = true from (numericMixedCheck_eq b12904).symm.trans (by decide +kernel : numericMixedCheck b12904 = true), Bool.true_or]

private theorem pass12904 : (mixedCheck b12904 || distinguishes numericPairs b12904 || distinguishes area38Feature b12904) = true := by
  rw [baseline12904, Bool.true_or]

def b12905 : Bucket := ([8942, 408, 1733], [[9, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12905 : b12905.2.all (fun w => decide (numericShortKey w = b12905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12905 : (mixedCheck b12905 || distinguishes numericPairs b12905) = true := by
  rw [show mixedCheck b12905 = true from (numericMixedCheck_eq b12905).symm.trans (by decide +kernel : numericMixedCheck b12905 = true), Bool.true_or]

private theorem pass12905 : (mixedCheck b12905 || distinguishes numericPairs b12905 || distinguishes area38Feature b12905) = true := by
  rw [baseline12905, Bool.true_or]

def b12906 : Bucket := ([8942, 412, 1758], [[9, 7, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12906 : b12906.2.all (fun w => decide (numericShortKey w = b12906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12906 : (mixedCheck b12906 || distinguishes numericPairs b12906) = true := by
  rw [show mixedCheck b12906 = true from (numericMixedCheck_eq b12906).symm.trans (by decide +kernel : numericMixedCheck b12906 = true), Bool.true_or]

private theorem pass12906 : (mixedCheck b12906 || distinguishes numericPairs b12906 || distinguishes area38Feature b12906) = true := by
  rw [baseline12906, Bool.true_or]

def b12907 : Bucket := ([8942, 432, 1923], [[12, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12907 : b12907.2.all (fun w => decide (numericShortKey w = b12907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12907 : (mixedCheck b12907 || distinguishes numericPairs b12907) = true := by
  rw [show mixedCheck b12907 = true from (numericMixedCheck_eq b12907).symm.trans (by decide +kernel : numericMixedCheck b12907 = true), Bool.true_or]

private theorem pass12907 : (mixedCheck b12907 || distinguishes numericPairs b12907 || distinguishes area38Feature b12907) = true := by
  rw [baseline12907, Bool.true_or]

def b12908 : Bucket := ([8947, 410, 1740], [[9, 7, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12908 : b12908.2.all (fun w => decide (numericShortKey w = b12908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12908 : (mixedCheck b12908 || distinguishes numericPairs b12908) = true := by
  rw [show mixedCheck b12908 = true from (numericMixedCheck_eq b12908).symm.trans (by decide +kernel : numericMixedCheck b12908 = true), Bool.true_or]

private theorem pass12908 : (mixedCheck b12908 || distinguishes numericPairs b12908 || distinguishes area38Feature b12908) = true := by
  rw [baseline12908, Bool.true_or]

def b12909 : Bucket := ([8950, 433, 1924], [[11, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12909 : b12909.2.all (fun w => decide (numericShortKey w = b12909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12909 : (mixedCheck b12909 || distinguishes numericPairs b12909) = true := by
  rw [show mixedCheck b12909 = true from (numericMixedCheck_eq b12909).symm.trans (by decide +kernel : numericMixedCheck b12909 = true), Bool.true_or]

private theorem pass12909 : (mixedCheck b12909 || distinguishes numericPairs b12909 || distinguishes area38Feature b12909) = true := by
  rw [baseline12909, Bool.true_or]

def b12910 : Bucket := ([8951, 420, 1828], [[10, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12910 : b12910.2.all (fun w => decide (numericShortKey w = b12910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12910 : (mixedCheck b12910 || distinguishes numericPairs b12910) = true := by
  rw [show mixedCheck b12910 = true from (numericMixedCheck_eq b12910).symm.trans (by decide +kernel : numericMixedCheck b12910 = true), Bool.true_or]

private theorem pass12910 : (mixedCheck b12910 || distinguishes numericPairs b12910 || distinguishes area38Feature b12910) = true := by
  rw [baseline12910, Bool.true_or]

def b12911 : Bucket := ([8953, 420, 1820], [[10, 8, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12911 : b12911.2.all (fun w => decide (numericShortKey w = b12911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12911 : (mixedCheck b12911 || distinguishes numericPairs b12911) = true := by
  rw [show mixedCheck b12911 = true from (numericMixedCheck_eq b12911).symm.trans (by decide +kernel : numericMixedCheck b12911 = true), Bool.true_or]

private theorem pass12911 : (mixedCheck b12911 || distinguishes numericPairs b12911 || distinguishes area38Feature b12911) = true := by
  rw [baseline12911, Bool.true_or]

def b12912 : Bucket := ([8956, 416, 1799], [[10, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12912 : b12912.2.all (fun w => decide (numericShortKey w = b12912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12912 : (mixedCheck b12912 || distinguishes numericPairs b12912) = true := by
  rw [show mixedCheck b12912 = true from (numericMixedCheck_eq b12912).symm.trans (by decide +kernel : numericMixedCheck b12912 = true), Bool.true_or]

private theorem pass12912 : (mixedCheck b12912 || distinguishes numericPairs b12912 || distinguishes area38Feature b12912) = true := by
  rw [baseline12912, Bool.true_or]

def b12913 : Bucket := ([8957, 416, 1790], [[9, 7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12913 : b12913.2.all (fun w => decide (numericShortKey w = b12913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12913 : (mixedCheck b12913 || distinguishes numericPairs b12913) = true := by
  rw [show mixedCheck b12913 = true from (numericMixedCheck_eq b12913).symm.trans (by decide +kernel : numericMixedCheck b12913 = true), Bool.true_or]

private theorem pass12913 : (mixedCheck b12913 || distinguishes numericPairs b12913 || distinguishes area38Feature b12913) = true := by
  rw [baseline12913, Bool.true_or]

def b12914 : Bucket := ([8959, 421, 1842], [[10, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12914 : b12914.2.all (fun w => decide (numericShortKey w = b12914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12914 : (mixedCheck b12914 || distinguishes numericPairs b12914) = true := by
  rw [show mixedCheck b12914 = true from (numericMixedCheck_eq b12914).symm.trans (by decide +kernel : numericMixedCheck b12914 = true), Bool.true_or]

private theorem pass12914 : (mixedCheck b12914 || distinguishes numericPairs b12914 || distinguishes area38Feature b12914) = true := by
  rw [baseline12914, Bool.true_or]

def b12915 : Bucket := ([8960, 425, 1865], [[10, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12915 : b12915.2.all (fun w => decide (numericShortKey w = b12915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12915 : (mixedCheck b12915 || distinguishes numericPairs b12915) = true := by
  rw [show mixedCheck b12915 = true from (numericMixedCheck_eq b12915).symm.trans (by decide +kernel : numericMixedCheck b12915 = true), Bool.true_or]

private theorem pass12915 : (mixedCheck b12915 || distinguishes numericPairs b12915 || distinguishes area38Feature b12915) = true := by
  rw [baseline12915, Bool.true_or]

def b12916 : Bucket := ([8968, 407, 1709], [[9, 7, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs12916 : b12916.2.all (fun w => decide (numericShortKey w = b12916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12916 : (mixedCheck b12916 || distinguishes numericPairs b12916) = true := by
  rw [show mixedCheck b12916 = true from (numericMixedCheck_eq b12916).symm.trans (by decide +kernel : numericMixedCheck b12916 = true), Bool.true_or]

private theorem pass12916 : (mixedCheck b12916 || distinguishes numericPairs b12916 || distinguishes area38Feature b12916) = true := by
  rw [baseline12916, Bool.true_or]

def b12917 : Bucket := ([8973, 430, 1902], [[11, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12917 : b12917.2.all (fun w => decide (numericShortKey w = b12917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12917 : (mixedCheck b12917 || distinguishes numericPairs b12917) = true := by
  rw [show mixedCheck b12917 = true from (numericMixedCheck_eq b12917).symm.trans (by decide +kernel : numericMixedCheck b12917 = true), Bool.true_or]

private theorem pass12917 : (mixedCheck b12917 || distinguishes numericPairs b12917 || distinguishes area38Feature b12917) = true := by
  rw [baseline12917, Bool.true_or]

def b12918 : Bucket := ([8977, 416, 1799], [[10, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12918 : b12918.2.all (fun w => decide (numericShortKey w = b12918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12918 : (mixedCheck b12918 || distinguishes numericPairs b12918) = true := by
  rw [show mixedCheck b12918 = true from (numericMixedCheck_eq b12918).symm.trans (by decide +kernel : numericMixedCheck b12918 = true), Bool.true_or]

private theorem pass12918 : (mixedCheck b12918 || distinguishes numericPairs b12918 || distinguishes area38Feature b12918) = true := by
  rw [baseline12918, Bool.true_or]

def b12919 : Bucket := ([8981, 429, 1895], [[11, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12919 : b12919.2.all (fun w => decide (numericShortKey w = b12919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12919 : (mixedCheck b12919 || distinguishes numericPairs b12919) = true := by
  rw [show mixedCheck b12919 = true from (numericMixedCheck_eq b12919).symm.trans (by decide +kernel : numericMixedCheck b12919 = true), Bool.true_or]

private theorem pass12919 : (mixedCheck b12919 || distinguishes numericPairs b12919 || distinguishes area38Feature b12919) = true := by
  rw [baseline12919, Bool.true_or]

def b12920 : Bucket := ([8986, 428, 1890], [[10, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12920 : b12920.2.all (fun w => decide (numericShortKey w = b12920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12920 : (mixedCheck b12920 || distinguishes numericPairs b12920) = true := by
  rw [show mixedCheck b12920 = true from (numericMixedCheck_eq b12920).symm.trans (by decide +kernel : numericMixedCheck b12920 = true), Bool.true_or]

private theorem pass12920 : (mixedCheck b12920 || distinguishes numericPairs b12920 || distinguishes area38Feature b12920) = true := by
  rw [baseline12920, Bool.true_or]

def b12921 : Bucket := ([8991, 427, 1885], [[10, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12921 : b12921.2.all (fun w => decide (numericShortKey w = b12921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12921 : (mixedCheck b12921 || distinguishes numericPairs b12921) = true := by
  rw [show mixedCheck b12921 = true from (numericMixedCheck_eq b12921).symm.trans (by decide +kernel : numericMixedCheck b12921 = true), Bool.true_or]

private theorem pass12921 : (mixedCheck b12921 || distinguishes numericPairs b12921 || distinguishes area38Feature b12921) = true := by
  rw [baseline12921, Bool.true_or]

def b12922 : Bucket := ([8992, 433, 1928], [[11, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12922 : b12922.2.all (fun w => decide (numericShortKey w = b12922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12922 : (mixedCheck b12922 || distinguishes numericPairs b12922) = true := by
  rw [show mixedCheck b12922 = true from (numericMixedCheck_eq b12922).symm.trans (by decide +kernel : numericMixedCheck b12922 = true), Bool.true_or]

private theorem pass12922 : (mixedCheck b12922 || distinguishes numericPairs b12922 || distinguishes area38Feature b12922) = true := by
  rw [baseline12922, Bool.true_or]

def b12923 : Bucket := ([8993, 416, 1789], [[9, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12923 : b12923.2.all (fun w => decide (numericShortKey w = b12923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12923 : (mixedCheck b12923 || distinguishes numericPairs b12923) = true := by
  rw [show mixedCheck b12923 = true from (numericMixedCheck_eq b12923).symm.trans (by decide +kernel : numericMixedCheck b12923 = true), Bool.true_or]

private theorem pass12923 : (mixedCheck b12923 || distinguishes numericPairs b12923 || distinguishes area38Feature b12923) = true := by
  rw [baseline12923, Bool.true_or]

def b12924 : Bucket := ([8999, 420, 1832], [[10, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12924 : b12924.2.all (fun w => decide (numericShortKey w = b12924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12924 : (mixedCheck b12924 || distinguishes numericPairs b12924) = true := by
  rw [show mixedCheck b12924 = true from (numericMixedCheck_eq b12924).symm.trans (by decide +kernel : numericMixedCheck b12924 = true), Bool.true_or]

private theorem pass12924 : (mixedCheck b12924 || distinguishes numericPairs b12924 || distinguishes area38Feature b12924) = true := by
  rw [baseline12924, Bool.true_or]

def b12925 : Bucket := ([9002, 430, 1900], [[11, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12925 : b12925.2.all (fun w => decide (numericShortKey w = b12925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12925 : (mixedCheck b12925 || distinguishes numericPairs b12925) = true := by
  rw [show mixedCheck b12925 = true from (numericMixedCheck_eq b12925).symm.trans (by decide +kernel : numericMixedCheck b12925 = true), Bool.true_or]

private theorem pass12925 : (mixedCheck b12925 || distinguishes numericPairs b12925 || distinguishes area38Feature b12925) = true := by
  rw [baseline12925, Bool.true_or]

def b12926 : Bucket := ([9008, 419, 1816], [[9, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12926 : b12926.2.all (fun w => decide (numericShortKey w = b12926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12926 : (mixedCheck b12926 || distinguishes numericPairs b12926) = true := by
  rw [show mixedCheck b12926 = true from (numericMixedCheck_eq b12926).symm.trans (by decide +kernel : numericMixedCheck b12926 = true), Bool.true_or]

private theorem pass12926 : (mixedCheck b12926 || distinguishes numericPairs b12926 || distinguishes area38Feature b12926) = true := by
  rw [baseline12926, Bool.true_or]

def b12927 : Bucket := ([9008, 419, 1821], [[10, 7, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12927 : b12927.2.all (fun w => decide (numericShortKey w = b12927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12927 : (mixedCheck b12927 || distinguishes numericPairs b12927) = true := by
  rw [show mixedCheck b12927 = true from (numericMixedCheck_eq b12927).symm.trans (by decide +kernel : numericMixedCheck b12927 = true), Bool.true_or]

private theorem pass12927 : (mixedCheck b12927 || distinguishes numericPairs b12927 || distinguishes area38Feature b12927) = true := by
  rw [baseline12927, Bool.true_or]

def chunk100 : List Bucket := [b12800, b12801, b12802, b12803, b12804, b12805, b12806, b12807, b12808, b12809, b12810, b12811, b12812, b12813, b12814, b12815, b12816, b12817, b12818, b12819, b12820, b12821, b12822, b12823, b12824, b12825, b12826, b12827, b12828, b12829, b12830, b12831, b12832, b12833, b12834, b12835, b12836, b12837, b12838, b12839, b12840, b12841, b12842, b12843, b12844, b12845, b12846, b12847, b12848, b12849, b12850, b12851, b12852, b12853, b12854, b12855, b12856, b12857, b12858, b12859, b12860, b12861, b12862, b12863, b12864, b12865, b12866, b12867, b12868, b12869, b12870, b12871, b12872, b12873, b12874, b12875, b12876, b12877, b12878, b12879, b12880, b12881, b12882, b12883, b12884, b12885, b12886, b12887, b12888, b12889, b12890, b12891, b12892, b12893, b12894, b12895, b12896, b12897, b12898, b12899, b12900, b12901, b12902, b12903, b12904, b12905, b12906, b12907, b12908, b12909, b12910, b12911, b12912, b12913, b12914, b12915, b12916, b12917, b12918, b12919, b12920, b12921, b12922, b12923, b12924, b12925, b12926, b12927]

theorem chunk100_checks : chunk100.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk100, List.all_cons, List.all_nil, Bool.true_and, pass12800, pass12801, pass12802, pass12803, pass12804, pass12805, pass12806, pass12807, pass12808, pass12809, pass12810, pass12811, pass12812, pass12813, pass12814, pass12815, pass12816, pass12817, pass12818, pass12819, pass12820, pass12821, pass12822, pass12823, pass12824, pass12825, pass12826, pass12827, pass12828, pass12829, pass12830, pass12831, pass12832, pass12833, pass12834, pass12835, pass12836, pass12837, pass12838, pass12839, pass12840, pass12841, pass12842, pass12843, pass12844, pass12845, pass12846, pass12847, pass12848, pass12849, pass12850, pass12851, pass12852, pass12853, pass12854, pass12855, pass12856, pass12857, pass12858, pass12859, pass12860, pass12861, pass12862, pass12863, pass12864, pass12865, pass12866, pass12867, pass12868, pass12869, pass12870, pass12871, pass12872, pass12873, pass12874, pass12875, pass12876, pass12877, pass12878, pass12879, pass12880, pass12881, pass12882, pass12883, pass12884, pass12885, pass12886, pass12887, pass12888, pass12889, pass12890, pass12891, pass12892, pass12893, pass12894, pass12895, pass12896, pass12897, pass12898, pass12899, pass12900, pass12901, pass12902, pass12903, pass12904, pass12905, pass12906, pass12907, pass12908, pass12909, pass12910, pass12911, pass12912, pass12913, pass12914, pass12915, pass12916, pass12917, pass12918, pass12919, pass12920, pass12921, pass12922, pass12923, pass12924, pass12925, pass12926, pass12927]

theorem chunk100_keys : chunk100.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk100, List.all_cons, List.all_nil, Bool.true_and, hs12800, hs12801, hs12802, hs12803, hs12804, hs12805, hs12806, hs12807, hs12808, hs12809, hs12810, hs12811, hs12812, hs12813, hs12814, hs12815, hs12816, hs12817, hs12818, hs12819, hs12820, hs12821, hs12822, hs12823, hs12824, hs12825, hs12826, hs12827, hs12828, hs12829, hs12830, hs12831, hs12832, hs12833, hs12834, hs12835, hs12836, hs12837, hs12838, hs12839, hs12840, hs12841, hs12842, hs12843, hs12844, hs12845, hs12846, hs12847, hs12848, hs12849, hs12850, hs12851, hs12852, hs12853, hs12854, hs12855, hs12856, hs12857, hs12858, hs12859, hs12860, hs12861, hs12862, hs12863, hs12864, hs12865, hs12866, hs12867, hs12868, hs12869, hs12870, hs12871, hs12872, hs12873, hs12874, hs12875, hs12876, hs12877, hs12878, hs12879, hs12880, hs12881, hs12882, hs12883, hs12884, hs12885, hs12886, hs12887, hs12888, hs12889, hs12890, hs12891, hs12892, hs12893, hs12894, hs12895, hs12896, hs12897, hs12898, hs12899, hs12900, hs12901, hs12902, hs12903, hs12904, hs12905, hs12906, hs12907, hs12908, hs12909, hs12910, hs12911, hs12912, hs12913, hs12914, hs12915, hs12916, hs12917, hs12918, hs12919, hs12920, hs12921, hs12922, hs12923, hs12924, hs12925, hs12926, hs12927]

end AllDiagrams.NumericCompact38
