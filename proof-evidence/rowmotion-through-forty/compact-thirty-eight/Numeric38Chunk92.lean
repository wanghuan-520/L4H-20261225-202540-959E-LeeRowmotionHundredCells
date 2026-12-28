import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11776 : Bucket := ([7341, 395, 1586], [[9, 8, 6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs11776 : b11776.2.all (fun w => decide (numericShortKey w = b11776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11776 : (mixedCheck b11776 || distinguishes numericPairs b11776) = true := by
  rw [show mixedCheck b11776 = true from (numericMixedCheck_eq b11776).symm.trans (by decide +kernel : numericMixedCheck b11776 = true), Bool.true_or]

private theorem pass11776 : (mixedCheck b11776 || distinguishes numericPairs b11776 || distinguishes area38Feature b11776) = true := by
  rw [baseline11776, Bool.true_or]

def b11777 : Bucket := ([7342, 414, 1742], [[11, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11777 : b11777.2.all (fun w => decide (numericShortKey w = b11777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11777 : (mixedCheck b11777 || distinguishes numericPairs b11777) = true := by
  rw [show mixedCheck b11777 = true from (numericMixedCheck_eq b11777).symm.trans (by decide +kernel : numericMixedCheck b11777 = true), Bool.true_or]

private theorem pass11777 : (mixedCheck b11777 || distinguishes numericPairs b11777 || distinguishes area38Feature b11777) = true := by
  rw [baseline11777, Bool.true_or]

def b11778 : Bucket := ([7344, 399, 1618], [[9, 7, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs11778 : b11778.2.all (fun w => decide (numericShortKey w = b11778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11778 : (mixedCheck b11778 || distinguishes numericPairs b11778) = true := by
  rw [show mixedCheck b11778 = true from (numericMixedCheck_eq b11778).symm.trans (by decide +kernel : numericMixedCheck b11778 = true), Bool.true_or]

private theorem pass11778 : (mixedCheck b11778 || distinguishes numericPairs b11778 || distinguishes area38Feature b11778) = true := by
  rw [baseline11778, Bool.true_or]

def b11779 : Bucket := ([7345, 408, 1689], [[9, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11779 : b11779.2.all (fun w => decide (numericShortKey w = b11779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11779 : (mixedCheck b11779 || distinguishes numericPairs b11779) = true := by
  rw [show mixedCheck b11779 = true from (numericMixedCheck_eq b11779).symm.trans (by decide +kernel : numericMixedCheck b11779 = true), Bool.true_or]

private theorem pass11779 : (mixedCheck b11779 || distinguishes numericPairs b11779 || distinguishes area38Feature b11779) = true := by
  rw [baseline11779, Bool.true_or]

def b11780 : Bucket := ([7346, 389, 1538], [[9, 7, 6, 4, 4, 4, 2, 1, 1], [9, 7, 6, 6, 3, 3, 2, 1, 1]])

private theorem hs11780 : b11780.2.all (fun w => decide (numericShortKey w = b11780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11780 : (mixedCheck b11780 || distinguishes numericPairs b11780) = true := by
  rw [show mixedCheck b11780 = true from (numericMixedCheck_eq b11780).symm.trans (by decide +kernel : numericMixedCheck b11780 = true), Bool.true_or]

private theorem pass11780 : (mixedCheck b11780 || distinguishes numericPairs b11780 || distinguishes area38Feature b11780) = true := by
  rw [baseline11780, Bool.true_or]

def b11781 : Bucket := ([7348, 417, 1744], [[9, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11781 : b11781.2.all (fun w => decide (numericShortKey w = b11781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11781 : (mixedCheck b11781 || distinguishes numericPairs b11781) = true := by
  rw [show mixedCheck b11781 = true from (numericMixedCheck_eq b11781).symm.trans (by decide +kernel : numericMixedCheck b11781 = true), Bool.true_or]

private theorem pass11781 : (mixedCheck b11781 || distinguishes numericPairs b11781 || distinguishes area38Feature b11781) = true := by
  rw [baseline11781, Bool.true_or]

def b11782 : Bucket := ([7349, 396, 1575], [[8, 7, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs11782 : b11782.2.all (fun w => decide (numericShortKey w = b11782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11782 : (mixedCheck b11782 || distinguishes numericPairs b11782) = true := by
  rw [show mixedCheck b11782 = true from (numericMixedCheck_eq b11782).symm.trans (by decide +kernel : numericMixedCheck b11782 = true), Bool.true_or]

private theorem pass11782 : (mixedCheck b11782 || distinguishes numericPairs b11782 || distinguishes area38Feature b11782) = true := by
  rw [baseline11782, Bool.true_or]

def b11783 : Bucket := ([7350, 390, 1546], [[9, 7, 5, 5, 4, 3, 3, 1, 1], [9, 7, 7, 5, 4, 2, 2, 1, 1]])

private theorem hs11783 : b11783.2.all (fun w => decide (numericShortKey w = b11783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11783 : (mixedCheck b11783 || distinguishes numericPairs b11783) = true := by
  rw [show mixedCheck b11783 = true from (numericMixedCheck_eq b11783).symm.trans (by decide +kernel : numericMixedCheck b11783 = true), Bool.true_or]

private theorem pass11783 : (mixedCheck b11783 || distinguishes numericPairs b11783 || distinguishes area38Feature b11783) = true := by
  rw [baseline11783, Bool.true_or]

def b11784 : Bucket := ([7351, 414, 1706], [[10, 10, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11784 : b11784.2.all (fun w => decide (numericShortKey w = b11784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11784 : (mixedCheck b11784 || distinguishes numericPairs b11784) = true := by
  rw [show mixedCheck b11784 = true from (numericMixedCheck_eq b11784).symm.trans (by decide +kernel : numericMixedCheck b11784 = true), Bool.true_or]

private theorem pass11784 : (mixedCheck b11784 || distinguishes numericPairs b11784 || distinguishes area38Feature b11784) = true := by
  rw [baseline11784, Bool.true_or]

def b11785 : Bucket := ([7352, 427, 1844], [[11, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11785 : b11785.2.all (fun w => decide (numericShortKey w = b11785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11785 : (mixedCheck b11785 || distinguishes numericPairs b11785) = true := by
  rw [show mixedCheck b11785 = true from (numericMixedCheck_eq b11785).symm.trans (by decide +kernel : numericMixedCheck b11785 = true), Bool.true_or]

private theorem pass11785 : (mixedCheck b11785 || distinguishes numericPairs b11785 || distinguishes area38Feature b11785) = true := by
  rw [baseline11785, Bool.true_or]

def b11786 : Bucket := ([7354, 410, 1677], [[10, 7, 4, 4, 3, 2, 2, 2, 2, 2], [10, 10, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs11786 : b11786.2.all (fun w => decide (numericShortKey w = b11786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11786 : (mixedCheck b11786 || distinguishes numericPairs b11786) = true := by
  rw [show mixedCheck b11786 = true from (numericMixedCheck_eq b11786).symm.trans (by decide +kernel : numericMixedCheck b11786 = true), Bool.true_or]

private theorem pass11786 : (mixedCheck b11786 || distinguishes numericPairs b11786 || distinguishes area38Feature b11786) = true := by
  rw [baseline11786, Bool.true_or]

def b11787 : Bucket := ([7355, 403, 1633], [[9, 9, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11787 : b11787.2.all (fun w => decide (numericShortKey w = b11787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11787 : (mixedCheck b11787 || distinguishes numericPairs b11787) = true := by
  rw [show mixedCheck b11787 = true from (numericMixedCheck_eq b11787).symm.trans (by decide +kernel : numericMixedCheck b11787 = true), Bool.true_or]

private theorem pass11787 : (mixedCheck b11787 || distinguishes numericPairs b11787 || distinguishes area38Feature b11787) = true := by
  rw [baseline11787, Bool.true_or]

def b11788 : Bucket := ([7355, 418, 1743], [[10, 9, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11788 : b11788.2.all (fun w => decide (numericShortKey w = b11788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11788 : (mixedCheck b11788 || distinguishes numericPairs b11788) = true := by
  rw [show mixedCheck b11788 = true from (numericMixedCheck_eq b11788).symm.trans (by decide +kernel : numericMixedCheck b11788 = true), Bool.true_or]

private theorem pass11788 : (mixedCheck b11788 || distinguishes numericPairs b11788 || distinguishes area38Feature b11788) = true := by
  rw [baseline11788, Bool.true_or]

def b11789 : Bucket := ([7355, 420, 1772], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11789 : b11789.2.all (fun w => decide (numericShortKey w = b11789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11789 : (mixedCheck b11789 || distinguishes numericPairs b11789) = true := by
  rw [show mixedCheck b11789 = true from (numericMixedCheck_eq b11789).symm.trans (by decide +kernel : numericMixedCheck b11789 = true), Bool.true_or]

private theorem pass11789 : (mixedCheck b11789 || distinguishes numericPairs b11789 || distinguishes area38Feature b11789) = true := by
  rw [baseline11789, Bool.true_or]

def b11790 : Bucket := ([7356, 404, 1634], [[9, 8, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs11790 : b11790.2.all (fun w => decide (numericShortKey w = b11790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11790 : (mixedCheck b11790 || distinguishes numericPairs b11790) = true := by
  rw [show mixedCheck b11790 = true from (numericMixedCheck_eq b11790).symm.trans (by decide +kernel : numericMixedCheck b11790 = true), Bool.true_or]

private theorem pass11790 : (mixedCheck b11790 || distinguishes numericPairs b11790 || distinguishes area38Feature b11790) = true := by
  rw [baseline11790, Bool.true_or]

def b11791 : Bucket := ([7356, 405, 1676], [[10, 6, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11791 : b11791.2.all (fun w => decide (numericShortKey w = b11791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11791 : (mixedCheck b11791 || distinguishes numericPairs b11791) = true := by
  rw [show mixedCheck b11791 = true from (numericMixedCheck_eq b11791).symm.trans (by decide +kernel : numericMixedCheck b11791 = true), Bool.true_or]

private theorem pass11791 : (mixedCheck b11791 || distinguishes numericPairs b11791 || distinguishes area38Feature b11791) = true := by
  rw [baseline11791, Bool.true_or]

def b11792 : Bucket := ([7358, 413, 1698], [[9, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11792 : b11792.2.all (fun w => decide (numericShortKey w = b11792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11792 : (mixedCheck b11792 || distinguishes numericPairs b11792) = true := by
  rw [show mixedCheck b11792 = true from (numericMixedCheck_eq b11792).symm.trans (by decide +kernel : numericMixedCheck b11792 = true), Bool.true_or]

private theorem pass11792 : (mixedCheck b11792 || distinguishes numericPairs b11792 || distinguishes area38Feature b11792) = true := by
  rw [baseline11792, Bool.true_or]

def b11793 : Bucket := ([7358, 419, 1754], [[9, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11793 : b11793.2.all (fun w => decide (numericShortKey w = b11793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11793 : (mixedCheck b11793 || distinguishes numericPairs b11793) = true := by
  rw [show mixedCheck b11793 = true from (numericMixedCheck_eq b11793).symm.trans (by decide +kernel : numericMixedCheck b11793 = true), Bool.true_or]

private theorem pass11793 : (mixedCheck b11793 || distinguishes numericPairs b11793 || distinguishes area38Feature b11793) = true := by
  rw [baseline11793, Bool.true_or]

def b11794 : Bucket := ([7359, 395, 1586], [[8, 7, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11794 : b11794.2.all (fun w => decide (numericShortKey w = b11794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11794 : (mixedCheck b11794 || distinguishes numericPairs b11794) = true := by
  rw [show mixedCheck b11794 = true from (numericMixedCheck_eq b11794).symm.trans (by decide +kernel : numericMixedCheck b11794 = true), Bool.true_or]

private theorem pass11794 : (mixedCheck b11794 || distinguishes numericPairs b11794 || distinguishes area38Feature b11794) = true := by
  rw [baseline11794, Bool.true_or]

def b11795 : Bucket := ([7359, 406, 1685], [[9, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11795 : b11795.2.all (fun w => decide (numericShortKey w = b11795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11795 : (mixedCheck b11795 || distinguishes numericPairs b11795) = true := by
  rw [show mixedCheck b11795 = true from (numericMixedCheck_eq b11795).symm.trans (by decide +kernel : numericMixedCheck b11795 = true), Bool.true_or]

private theorem pass11795 : (mixedCheck b11795 || distinguishes numericPairs b11795 || distinguishes area38Feature b11795) = true := by
  rw [baseline11795, Bool.true_or]

def b11796 : Bucket := ([7360, 410, 1691], [[8, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11796 : b11796.2.all (fun w => decide (numericShortKey w = b11796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11796 : (mixedCheck b11796 || distinguishes numericPairs b11796) = true := by
  rw [show mixedCheck b11796 = true from (numericMixedCheck_eq b11796).symm.trans (by decide +kernel : numericMixedCheck b11796 = true), Bool.true_or]

private theorem pass11796 : (mixedCheck b11796 || distinguishes numericPairs b11796 || distinguishes area38Feature b11796) = true := by
  rw [baseline11796, Bool.true_or]

def b11797 : Bucket := ([7360, 413, 1698], [[9, 9, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11797 : b11797.2.all (fun w => decide (numericShortKey w = b11797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11797 : (mixedCheck b11797 || distinguishes numericPairs b11797) = true := by
  rw [show mixedCheck b11797 = true from (numericMixedCheck_eq b11797).symm.trans (by decide +kernel : numericMixedCheck b11797 = true), Bool.true_or]

private theorem pass11797 : (mixedCheck b11797 || distinguishes numericPairs b11797 || distinguishes area38Feature b11797) = true := by
  rw [baseline11797, Bool.true_or]

def b11798 : Bucket := ([7361, 398, 1604], [[9, 8, 7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11798 : b11798.2.all (fun w => decide (numericShortKey w = b11798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11798 : (mixedCheck b11798 || distinguishes numericPairs b11798) = true := by
  rw [show mixedCheck b11798 = true from (numericMixedCheck_eq b11798).symm.trans (by decide +kernel : numericMixedCheck b11798 = true), Bool.true_or]

private theorem pass11798 : (mixedCheck b11798 || distinguishes numericPairs b11798 || distinguishes area38Feature b11798) = true := by
  rw [baseline11798, Bool.true_or]

def b11799 : Bucket := ([7361, 413, 1709], [[10, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11799 : b11799.2.all (fun w => decide (numericShortKey w = b11799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11799 : (mixedCheck b11799 || distinguishes numericPairs b11799) = true := by
  rw [show mixedCheck b11799 = true from (numericMixedCheck_eq b11799).symm.trans (by decide +kernel : numericMixedCheck b11799 = true), Bool.true_or]

private theorem pass11799 : (mixedCheck b11799 || distinguishes numericPairs b11799 || distinguishes area38Feature b11799) = true := by
  rw [baseline11799, Bool.true_or]

def b11800 : Bucket := ([7362, 404, 1664], [[9, 7, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11800 : b11800.2.all (fun w => decide (numericShortKey w = b11800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11800 : (mixedCheck b11800 || distinguishes numericPairs b11800) = true := by
  rw [show mixedCheck b11800 = true from (numericMixedCheck_eq b11800).symm.trans (by decide +kernel : numericMixedCheck b11800 = true), Bool.true_or]

private theorem pass11800 : (mixedCheck b11800 || distinguishes numericPairs b11800 || distinguishes area38Feature b11800) = true := by
  rw [baseline11800, Bool.true_or]

def b11801 : Bucket := ([7363, 406, 1647], [[9, 8, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs11801 : b11801.2.all (fun w => decide (numericShortKey w = b11801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11801 : (mixedCheck b11801 || distinguishes numericPairs b11801) = true := by
  rw [show mixedCheck b11801 = true from (numericMixedCheck_eq b11801).symm.trans (by decide +kernel : numericMixedCheck b11801 = true), Bool.true_or]

private theorem pass11801 : (mixedCheck b11801 || distinguishes numericPairs b11801 || distinguishes area38Feature b11801) = true := by
  rw [baseline11801, Bool.true_or]

def b11802 : Bucket := ([7363, 408, 1692], [[9, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11802 : b11802.2.all (fun w => decide (numericShortKey w = b11802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11802 : (mixedCheck b11802 || distinguishes numericPairs b11802) = true := by
  rw [show mixedCheck b11802 = true from (numericMixedCheck_eq b11802).symm.trans (by decide +kernel : numericMixedCheck b11802 = true), Bool.true_or]

private theorem pass11802 : (mixedCheck b11802 || distinguishes numericPairs b11802 || distinguishes area38Feature b11802) = true := by
  rw [baseline11802, Bool.true_or]

def b11803 : Bucket := ([7364, 391, 1569], [[9, 6, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs11803 : b11803.2.all (fun w => decide (numericShortKey w = b11803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11803 : (mixedCheck b11803 || distinguishes numericPairs b11803) = true := by
  rw [show mixedCheck b11803 = true from (numericMixedCheck_eq b11803).symm.trans (by decide +kernel : numericMixedCheck b11803 = true), Bool.true_or]

private theorem pass11803 : (mixedCheck b11803 || distinguishes numericPairs b11803 || distinguishes area38Feature b11803) = true := by
  rw [baseline11803, Bool.true_or]

def b11804 : Bucket := ([7365, 412, 1713], [[10, 9, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11804 : b11804.2.all (fun w => decide (numericShortKey w = b11804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11804 : (mixedCheck b11804 || distinguishes numericPairs b11804) = true := by
  rw [show mixedCheck b11804 = true from (numericMixedCheck_eq b11804).symm.trans (by decide +kernel : numericMixedCheck b11804 = true), Bool.true_or]

private theorem pass11804 : (mixedCheck b11804 || distinguishes numericPairs b11804 || distinguishes area38Feature b11804) = true := by
  rw [baseline11804, Bool.true_or]

def b11805 : Bucket := ([7367, 402, 1628], [[9, 7, 6, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs11805 : b11805.2.all (fun w => decide (numericShortKey w = b11805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11805 : (mixedCheck b11805 || distinguishes numericPairs b11805) = true := by
  rw [show mixedCheck b11805 = true from (numericMixedCheck_eq b11805).symm.trans (by decide +kernel : numericMixedCheck b11805 = true), Bool.true_or]

private theorem pass11805 : (mixedCheck b11805 || distinguishes numericPairs b11805 || distinguishes area38Feature b11805) = true := by
  rw [baseline11805, Bool.true_or]

def b11806 : Bucket := ([7368, 402, 1650], [[9, 5, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs11806 : b11806.2.all (fun w => decide (numericShortKey w = b11806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11806 : (mixedCheck b11806 || distinguishes numericPairs b11806) = true := by
  rw [show mixedCheck b11806 = true from (numericMixedCheck_eq b11806).symm.trans (by decide +kernel : numericMixedCheck b11806 = true), Bool.true_or]

private theorem pass11806 : (mixedCheck b11806 || distinguishes numericPairs b11806 || distinguishes area38Feature b11806) = true := by
  rw [baseline11806, Bool.true_or]

def b11807 : Bucket := ([7369, 411, 1691], [[8, 8, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11807 : b11807.2.all (fun w => decide (numericShortKey w = b11807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11807 : (mixedCheck b11807 || distinguishes numericPairs b11807) = true := by
  rw [show mixedCheck b11807 = true from (numericMixedCheck_eq b11807).symm.trans (by decide +kernel : numericMixedCheck b11807 = true), Bool.true_or]

private theorem pass11807 : (mixedCheck b11807 || distinguishes numericPairs b11807 || distinguishes area38Feature b11807) = true := by
  rw [baseline11807, Bool.true_or]

def b11808 : Bucket := ([7370, 401, 1595], [[9, 8, 6, 4, 3, 2, 2, 2, 2], [9, 9, 5, 4, 3, 3, 2, 2, 1]])

private theorem hs11808 : b11808.2.all (fun w => decide (numericShortKey w = b11808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11808 : (mixedCheck b11808 || distinguishes numericPairs b11808) = true := by
  rw [show mixedCheck b11808 = true from (numericMixedCheck_eq b11808).symm.trans (by decide +kernel : numericMixedCheck b11808 = true), Bool.true_or]

private theorem pass11808 : (mixedCheck b11808 || distinguishes numericPairs b11808 || distinguishes area38Feature b11808) = true := by
  rw [baseline11808, Bool.true_or]

def b11809 : Bucket := ([7370, 408, 1671], [[9, 9, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11809 : b11809.2.all (fun w => decide (numericShortKey w = b11809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11809 : (mixedCheck b11809 || distinguishes numericPairs b11809) = true := by
  rw [show mixedCheck b11809 = true from (numericMixedCheck_eq b11809).symm.trans (by decide +kernel : numericMixedCheck b11809 = true), Bool.true_or]

private theorem pass11809 : (mixedCheck b11809 || distinguishes numericPairs b11809 || distinguishes area38Feature b11809) = true := by
  rw [baseline11809, Bool.true_or]

def b11810 : Bucket := ([7370, 425, 1800], [[10, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11810 : b11810.2.all (fun w => decide (numericShortKey w = b11810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11810 : (mixedCheck b11810 || distinguishes numericPairs b11810) = true := by
  rw [show mixedCheck b11810 = true from (numericMixedCheck_eq b11810).symm.trans (by decide +kernel : numericMixedCheck b11810 = true), Bool.true_or]

private theorem pass11810 : (mixedCheck b11810 || distinguishes numericPairs b11810 || distinguishes area38Feature b11810) = true := by
  rw [baseline11810, Bool.true_or]

def b11811 : Bucket := ([7371, 390, 1544], [[8, 6, 6, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs11811 : b11811.2.all (fun w => decide (numericShortKey w = b11811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11811 : (mixedCheck b11811 || distinguishes numericPairs b11811) = true := by
  rw [show mixedCheck b11811 = true from (numericMixedCheck_eq b11811).symm.trans (by decide +kernel : numericMixedCheck b11811 = true), Bool.true_or]

private theorem pass11811 : (mixedCheck b11811 || distinguishes numericPairs b11811 || distinguishes area38Feature b11811) = true := by
  rw [baseline11811, Bool.true_or]

def b11812 : Bucket := ([7371, 407, 1646], [[9, 8, 6, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11812 : b11812.2.all (fun w => decide (numericShortKey w = b11812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11812 : (mixedCheck b11812 || distinguishes numericPairs b11812) = true := by
  rw [show mixedCheck b11812 = true from (numericMixedCheck_eq b11812).symm.trans (by decide +kernel : numericMixedCheck b11812 = true), Bool.true_or]

private theorem pass11812 : (mixedCheck b11812 || distinguishes numericPairs b11812 || distinguishes area38Feature b11812) = true := by
  rw [baseline11812, Bool.true_or]

def b11813 : Bucket := ([7371, 419, 1740], [[11, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11813 : b11813.2.all (fun w => decide (numericShortKey w = b11813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11813 : (mixedCheck b11813 || distinguishes numericPairs b11813) = true := by
  rw [show mixedCheck b11813 = true from (numericMixedCheck_eq b11813).symm.trans (by decide +kernel : numericMixedCheck b11813 = true), Bool.true_or]

private theorem pass11813 : (mixedCheck b11813 || distinguishes numericPairs b11813 || distinguishes area38Feature b11813) = true := by
  rw [baseline11813, Bool.true_or]

def b11814 : Bucket := ([7371, 423, 1772], [[9, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11814 : b11814.2.all (fun w => decide (numericShortKey w = b11814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11814 : (mixedCheck b11814 || distinguishes numericPairs b11814) = true := by
  rw [show mixedCheck b11814 = true from (numericMixedCheck_eq b11814).symm.trans (by decide +kernel : numericMixedCheck b11814 = true), Bool.true_or]

private theorem pass11814 : (mixedCheck b11814 || distinguishes numericPairs b11814 || distinguishes area38Feature b11814) = true := by
  rw [baseline11814, Bool.true_or]

def b11815 : Bucket := ([7373, 430, 1855], [[12, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11815 : b11815.2.all (fun w => decide (numericShortKey w = b11815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11815 : (mixedCheck b11815 || distinguishes numericPairs b11815) = true := by
  rw [show mixedCheck b11815 = true from (numericMixedCheck_eq b11815).symm.trans (by decide +kernel : numericMixedCheck b11815 = true), Bool.true_or]

private theorem pass11815 : (mixedCheck b11815 || distinguishes numericPairs b11815 || distinguishes area38Feature b11815) = true := by
  rw [baseline11815, Bool.true_or]

def b11816 : Bucket := ([7374, 415, 1736], [[9, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11816 : b11816.2.all (fun w => decide (numericShortKey w = b11816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11816 : (mixedCheck b11816 || distinguishes numericPairs b11816) = true := by
  rw [show mixedCheck b11816 = true from (numericMixedCheck_eq b11816).symm.trans (by decide +kernel : numericMixedCheck b11816 = true), Bool.true_or]

private theorem pass11816 : (mixedCheck b11816 || distinguishes numericPairs b11816 || distinguishes area38Feature b11816) = true := by
  rw [baseline11816, Bool.true_or]

def b11817 : Bucket := ([7375, 409, 1672], [[10, 8, 4, 3, 3, 3, 3, 2, 1, 1], [10, 8, 7, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11817 : b11817.2.all (fun w => decide (numericShortKey w = b11817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11817 : (mixedCheck b11817 || distinguishes numericPairs b11817) = true := by
  rw [show mixedCheck b11817 = true from (numericMixedCheck_eq b11817).symm.trans (by decide +kernel : numericMixedCheck b11817 = true), Bool.true_or]

private theorem pass11817 : (mixedCheck b11817 || distinguishes numericPairs b11817 || distinguishes area38Feature b11817) = true := by
  rw [baseline11817, Bool.true_or]

def b11818 : Bucket := ([7375, 410, 1689], [[10, 7, 5, 5, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs11818 : b11818.2.all (fun w => decide (numericShortKey w = b11818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11818 : (mixedCheck b11818 || distinguishes numericPairs b11818) = true := by
  rw [show mixedCheck b11818 = true from (numericMixedCheck_eq b11818).symm.trans (by decide +kernel : numericMixedCheck b11818 = true), Bool.true_or]

private theorem pass11818 : (mixedCheck b11818 || distinguishes numericPairs b11818 || distinguishes area38Feature b11818) = true := by
  rw [baseline11818, Bool.true_or]

def b11819 : Bucket := ([7376, 399, 1620], [[9, 8, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs11819 : b11819.2.all (fun w => decide (numericShortKey w = b11819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11819 : (mixedCheck b11819 || distinguishes numericPairs b11819) = true := by
  rw [show mixedCheck b11819 = true from (numericMixedCheck_eq b11819).symm.trans (by decide +kernel : numericMixedCheck b11819 = true), Bool.true_or]

private theorem pass11819 : (mixedCheck b11819 || distinguishes numericPairs b11819 || distinguishes area38Feature b11819) = true := by
  rw [baseline11819, Bool.true_or]

def b11820 : Bucket := ([7376, 413, 1721], [[10, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11820 : b11820.2.all (fun w => decide (numericShortKey w = b11820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11820 : (mixedCheck b11820 || distinguishes numericPairs b11820) = true := by
  rw [show mixedCheck b11820 = true from (numericMixedCheck_eq b11820).symm.trans (by decide +kernel : numericMixedCheck b11820 = true), Bool.true_or]

private theorem pass11820 : (mixedCheck b11820 || distinguishes numericPairs b11820 || distinguishes area38Feature b11820) = true := by
  rw [baseline11820, Bool.true_or]

def b11821 : Bucket := ([7377, 422, 1790], [[9, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11821 : b11821.2.all (fun w => decide (numericShortKey w = b11821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11821 : (mixedCheck b11821 || distinguishes numericPairs b11821) = true := by
  rw [show mixedCheck b11821 = true from (numericMixedCheck_eq b11821).symm.trans (by decide +kernel : numericMixedCheck b11821 = true), Bool.true_or]

private theorem pass11821 : (mixedCheck b11821 || distinguishes numericPairs b11821 || distinguishes area38Feature b11821) = true := by
  rw [baseline11821, Bool.true_or]

def b11822 : Bucket := ([7377, 427, 1810], [[10, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11822 : b11822.2.all (fun w => decide (numericShortKey w = b11822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11822 : (mixedCheck b11822 || distinguishes numericPairs b11822) = true := by
  rw [show mixedCheck b11822 = true from (numericMixedCheck_eq b11822).symm.trans (by decide +kernel : numericMixedCheck b11822 = true), Bool.true_or]

private theorem pass11822 : (mixedCheck b11822 || distinguishes numericPairs b11822 || distinguishes area38Feature b11822) = true := by
  rw [baseline11822, Bool.true_or]

def b11823 : Bucket := ([7378, 394, 1568], [[9, 7, 5, 5, 3, 3, 3, 2, 1], [9, 8, 7, 4, 4, 2, 2, 1, 1]])

private theorem hs11823 : b11823.2.all (fun w => decide (numericShortKey w = b11823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11823 : (mixedCheck b11823 || distinguishes numericPairs b11823) = true := by
  rw [show mixedCheck b11823 = true from (numericMixedCheck_eq b11823).symm.trans (by decide +kernel : numericMixedCheck b11823 = true), Bool.true_or]

private theorem pass11823 : (mixedCheck b11823 || distinguishes numericPairs b11823 || distinguishes area38Feature b11823) = true := by
  rw [baseline11823, Bool.true_or]

def b11824 : Bucket := ([7379, 403, 1636], [[8, 8, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11824 : b11824.2.all (fun w => decide (numericShortKey w = b11824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11824 : (mixedCheck b11824 || distinguishes numericPairs b11824) = true := by
  rw [show mixedCheck b11824 = true from (numericMixedCheck_eq b11824).symm.trans (by decide +kernel : numericMixedCheck b11824 = true), Bool.true_or]

private theorem pass11824 : (mixedCheck b11824 || distinguishes numericPairs b11824 || distinguishes area38Feature b11824) = true := by
  rw [baseline11824, Bool.true_or]

def b11825 : Bucket := ([7380, 400, 1625], [[9, 6, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11825 : b11825.2.all (fun w => decide (numericShortKey w = b11825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11825 : (mixedCheck b11825 || distinguishes numericPairs b11825) = true := by
  rw [show mixedCheck b11825 = true from (numericMixedCheck_eq b11825).symm.trans (by decide +kernel : numericMixedCheck b11825 = true), Bool.true_or]

private theorem pass11825 : (mixedCheck b11825 || distinguishes numericPairs b11825 || distinguishes area38Feature b11825) = true := by
  rw [baseline11825, Bool.true_or]

def b11826 : Bucket := ([7381, 402, 1635], [[9, 7, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs11826 : b11826.2.all (fun w => decide (numericShortKey w = b11826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11826 : (mixedCheck b11826 || distinguishes numericPairs b11826) = true := by
  rw [show mixedCheck b11826 = true from (numericMixedCheck_eq b11826).symm.trans (by decide +kernel : numericMixedCheck b11826 = true), Bool.true_or]

private theorem pass11826 : (mixedCheck b11826 || distinguishes numericPairs b11826 || distinguishes area38Feature b11826) = true := by
  rw [baseline11826, Bool.true_or]

def b11827 : Bucket := ([7381, 408, 1676], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11827 : b11827.2.all (fun w => decide (numericShortKey w = b11827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11827 : (mixedCheck b11827 || distinguishes numericPairs b11827) = true := by
  rw [show mixedCheck b11827 = true from (numericMixedCheck_eq b11827).symm.trans (by decide +kernel : numericMixedCheck b11827 = true), Bool.true_or]

private theorem pass11827 : (mixedCheck b11827 || distinguishes numericPairs b11827 || distinguishes area38Feature b11827) = true := by
  rw [baseline11827, Bool.true_or]

def b11828 : Bucket := ([7381, 409, 1670], [[8, 7, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11828 : b11828.2.all (fun w => decide (numericShortKey w = b11828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11828 : (mixedCheck b11828 || distinguishes numericPairs b11828) = true := by
  rw [show mixedCheck b11828 = true from (numericMixedCheck_eq b11828).symm.trans (by decide +kernel : numericMixedCheck b11828 = true), Bool.true_or]

private theorem pass11828 : (mixedCheck b11828 || distinguishes numericPairs b11828 || distinguishes area38Feature b11828) = true := by
  rw [baseline11828, Bool.true_or]

def b11829 : Bucket := ([7381, 413, 1741], [[10, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11829 : b11829.2.all (fun w => decide (numericShortKey w = b11829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11829 : (mixedCheck b11829 || distinguishes numericPairs b11829) = true := by
  rw [show mixedCheck b11829 = true from (numericMixedCheck_eq b11829).symm.trans (by decide +kernel : numericMixedCheck b11829 = true), Bool.true_or]

private theorem pass11829 : (mixedCheck b11829 || distinguishes numericPairs b11829 || distinguishes area38Feature b11829) = true := by
  rw [baseline11829, Bool.true_or]

def b11830 : Bucket := ([7381, 414, 1726], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11830 : b11830.2.all (fun w => decide (numericShortKey w = b11830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11830 : (mixedCheck b11830 || distinguishes numericPairs b11830) = true := by
  rw [show mixedCheck b11830 = true from (numericMixedCheck_eq b11830).symm.trans (by decide +kernel : numericMixedCheck b11830 = true), Bool.true_or]

private theorem pass11830 : (mixedCheck b11830 || distinguishes numericPairs b11830 || distinguishes area38Feature b11830) = true := by
  rw [baseline11830, Bool.true_or]

def b11831 : Bucket := ([7383, 406, 1679], [[9, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11831 : b11831.2.all (fun w => decide (numericShortKey w = b11831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11831 : (mixedCheck b11831 || distinguishes numericPairs b11831) = true := by
  rw [show mixedCheck b11831 = true from (numericMixedCheck_eq b11831).symm.trans (by decide +kernel : numericMixedCheck b11831 = true), Bool.true_or]

private theorem pass11831 : (mixedCheck b11831 || distinguishes numericPairs b11831 || distinguishes area38Feature b11831) = true := by
  rw [baseline11831, Bool.true_or]

def b11832 : Bucket := ([7386, 411, 1716], [[10, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11832 : b11832.2.all (fun w => decide (numericShortKey w = b11832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11832 : (mixedCheck b11832 || distinguishes numericPairs b11832) = true := by
  rw [show mixedCheck b11832 = true from (numericMixedCheck_eq b11832).symm.trans (by decide +kernel : numericMixedCheck b11832 = true), Bool.true_or]

private theorem pass11832 : (mixedCheck b11832 || distinguishes numericPairs b11832 || distinguishes area38Feature b11832) = true := by
  rw [baseline11832, Bool.true_or]

def b11833 : Bucket := ([7386, 414, 1725], [[8, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11833 : b11833.2.all (fun w => decide (numericShortKey w = b11833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11833 : (mixedCheck b11833 || distinguishes numericPairs b11833) = true := by
  rw [show mixedCheck b11833 = true from (numericMixedCheck_eq b11833).symm.trans (by decide +kernel : numericMixedCheck b11833 = true), Bool.true_or]

private theorem pass11833 : (mixedCheck b11833 || distinguishes numericPairs b11833 || distinguishes area38Feature b11833) = true := by
  rw [baseline11833, Bool.true_or]

def b11834 : Bucket := ([7387, 401, 1624], [[9, 6, 6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs11834 : b11834.2.all (fun w => decide (numericShortKey w = b11834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11834 : (mixedCheck b11834 || distinguishes numericPairs b11834) = true := by
  rw [show mixedCheck b11834 = true from (numericMixedCheck_eq b11834).symm.trans (by decide +kernel : numericMixedCheck b11834 = true), Bool.true_or]

private theorem pass11834 : (mixedCheck b11834 || distinguishes numericPairs b11834 || distinguishes area38Feature b11834) = true := by
  rw [baseline11834, Bool.true_or]

def b11835 : Bucket := ([7387, 415, 1755], [[11, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11835 : b11835.2.all (fun w => decide (numericShortKey w = b11835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11835 : (mixedCheck b11835 || distinguishes numericPairs b11835) = true := by
  rw [show mixedCheck b11835 = true from (numericMixedCheck_eq b11835).symm.trans (by decide +kernel : numericMixedCheck b11835 = true), Bool.true_or]

private theorem pass11835 : (mixedCheck b11835 || distinguishes numericPairs b11835 || distinguishes area38Feature b11835) = true := by
  rw [baseline11835, Bool.true_or]

def b11836 : Bucket := ([7387, 417, 1766], [[9, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11836 : b11836.2.all (fun w => decide (numericShortKey w = b11836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11836 : (mixedCheck b11836 || distinguishes numericPairs b11836) = true := by
  rw [show mixedCheck b11836 = true from (numericMixedCheck_eq b11836).symm.trans (by decide +kernel : numericMixedCheck b11836 = true), Bool.true_or]

private theorem pass11836 : (mixedCheck b11836 || distinguishes numericPairs b11836 || distinguishes area38Feature b11836) = true := by
  rw [baseline11836, Bool.true_or]

def b11837 : Bucket := ([7388, 423, 1775], [[9, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11837 : b11837.2.all (fun w => decide (numericShortKey w = b11837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11837 : (mixedCheck b11837 || distinguishes numericPairs b11837) = true := by
  rw [show mixedCheck b11837 = true from (numericMixedCheck_eq b11837).symm.trans (by decide +kernel : numericMixedCheck b11837 = true), Bool.true_or]

private theorem pass11837 : (mixedCheck b11837 || distinguishes numericPairs b11837 || distinguishes area38Feature b11837) = true := by
  rw [baseline11837, Bool.true_or]

def b11838 : Bucket := ([7389, 408, 1691], [[10, 7, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11838 : b11838.2.all (fun w => decide (numericShortKey w = b11838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11838 : (mixedCheck b11838 || distinguishes numericPairs b11838) = true := by
  rw [show mixedCheck b11838 = true from (numericMixedCheck_eq b11838).symm.trans (by decide +kernel : numericMixedCheck b11838 = true), Bool.true_or]

private theorem pass11838 : (mixedCheck b11838 || distinguishes numericPairs b11838 || distinguishes area38Feature b11838) = true := by
  rw [baseline11838, Bool.true_or]

def b11839 : Bucket := ([7390, 419, 1774], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11839 : b11839.2.all (fun w => decide (numericShortKey w = b11839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11839 : (mixedCheck b11839 || distinguishes numericPairs b11839) = true := by
  rw [show mixedCheck b11839 = true from (numericMixedCheck_eq b11839).symm.trans (by decide +kernel : numericMixedCheck b11839 = true), Bool.true_or]

private theorem pass11839 : (mixedCheck b11839 || distinguishes numericPairs b11839 || distinguishes area38Feature b11839) = true := by
  rw [baseline11839, Bool.true_or]

def b11840 : Bucket := ([7393, 418, 1772], [[11, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11840 : b11840.2.all (fun w => decide (numericShortKey w = b11840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11840 : (mixedCheck b11840 || distinguishes numericPairs b11840) = true := by
  rw [show mixedCheck b11840 = true from (numericMixedCheck_eq b11840).symm.trans (by decide +kernel : numericMixedCheck b11840 = true), Bool.true_or]

private theorem pass11840 : (mixedCheck b11840 || distinguishes numericPairs b11840 || distinguishes area38Feature b11840) = true := by
  rw [baseline11840, Bool.true_or]

def b11841 : Bucket := ([7394, 395, 1569], [[8, 7, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs11841 : b11841.2.all (fun w => decide (numericShortKey w = b11841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11841 : (mixedCheck b11841 || distinguishes numericPairs b11841) = true := by
  rw [show mixedCheck b11841 = true from (numericMixedCheck_eq b11841).symm.trans (by decide +kernel : numericMixedCheck b11841 = true), Bool.true_or]

private theorem pass11841 : (mixedCheck b11841 || distinguishes numericPairs b11841 || distinguishes area38Feature b11841) = true := by
  rw [baseline11841, Bool.true_or]

def b11842 : Bucket := ([7394, 399, 1612], [[9, 6, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs11842 : b11842.2.all (fun w => decide (numericShortKey w = b11842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11842 : (mixedCheck b11842 || distinguishes numericPairs b11842) = true := by
  rw [show mixedCheck b11842 = true from (numericMixedCheck_eq b11842).symm.trans (by decide +kernel : numericMixedCheck b11842 = true), Bool.true_or]

private theorem pass11842 : (mixedCheck b11842 || distinguishes numericPairs b11842 || distinguishes area38Feature b11842) = true := by
  rw [baseline11842, Bool.true_or]

def b11843 : Bucket := ([7394, 413, 1739], [[9, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11843 : b11843.2.all (fun w => decide (numericShortKey w = b11843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11843 : (mixedCheck b11843 || distinguishes numericPairs b11843) = true := by
  rw [show mixedCheck b11843 = true from (numericMixedCheck_eq b11843).symm.trans (by decide +kernel : numericMixedCheck b11843 = true), Bool.true_or]

private theorem pass11843 : (mixedCheck b11843 || distinguishes numericPairs b11843 || distinguishes area38Feature b11843) = true := by
  rw [baseline11843, Bool.true_or]

def b11844 : Bucket := ([7395, 409, 1708], [[9, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11844 : b11844.2.all (fun w => decide (numericShortKey w = b11844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11844 : (mixedCheck b11844 || distinguishes numericPairs b11844) = true := by
  rw [show mixedCheck b11844 = true from (numericMixedCheck_eq b11844).symm.trans (by decide +kernel : numericMixedCheck b11844 = true), Bool.true_or]

private theorem pass11844 : (mixedCheck b11844 || distinguishes numericPairs b11844 || distinguishes area38Feature b11844) = true := by
  rw [baseline11844, Bool.true_or]

def b11845 : Bucket := ([7395, 429, 1832], [[11, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11845 : b11845.2.all (fun w => decide (numericShortKey w = b11845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11845 : (mixedCheck b11845 || distinguishes numericPairs b11845) = true := by
  rw [show mixedCheck b11845 = true from (numericMixedCheck_eq b11845).symm.trans (by decide +kernel : numericMixedCheck b11845 = true), Bool.true_or]

private theorem pass11845 : (mixedCheck b11845 || distinguishes numericPairs b11845 || distinguishes area38Feature b11845) = true := by
  rw [baseline11845, Bool.true_or]

def b11846 : Bucket := ([7395, 429, 1834], [[12, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11846 : b11846.2.all (fun w => decide (numericShortKey w = b11846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11846 : (mixedCheck b11846 || distinguishes numericPairs b11846) = true := by
  rw [show mixedCheck b11846 = true from (numericMixedCheck_eq b11846).symm.trans (by decide +kernel : numericMixedCheck b11846 = true), Bool.true_or]

private theorem pass11846 : (mixedCheck b11846 || distinguishes numericPairs b11846 || distinguishes area38Feature b11846) = true := by
  rw [baseline11846, Bool.true_or]

def b11847 : Bucket := ([7396, 398, 1623], [[10, 6, 5, 5, 5, 2, 2, 1, 1, 1], [10, 7, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs11847 : b11847.2.all (fun w => decide (numericShortKey w = b11847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11847 : (mixedCheck b11847 || distinguishes numericPairs b11847) = true := by
  rw [show mixedCheck b11847 = true from (numericMixedCheck_eq b11847).symm.trans (by decide +kernel : numericMixedCheck b11847 = true), Bool.true_or]

private theorem pass11847 : (mixedCheck b11847 || distinguishes numericPairs b11847 || distinguishes area38Feature b11847) = true := by
  rw [baseline11847, Bool.true_or]

def b11848 : Bucket := ([7396, 425, 1796], [[11, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11848 : b11848.2.all (fun w => decide (numericShortKey w = b11848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11848 : (mixedCheck b11848 || distinguishes numericPairs b11848) = true := by
  rw [show mixedCheck b11848 = true from (numericMixedCheck_eq b11848).symm.trans (by decide +kernel : numericMixedCheck b11848 = true), Bool.true_or]

private theorem pass11848 : (mixedCheck b11848 || distinguishes numericPairs b11848 || distinguishes area38Feature b11848) = true := by
  rw [baseline11848, Bool.true_or]

def b11849 : Bucket := ([7397, 404, 1646], [[9, 8, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs11849 : b11849.2.all (fun w => decide (numericShortKey w = b11849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11849 : (mixedCheck b11849 || distinguishes numericPairs b11849) = true := by
  rw [show mixedCheck b11849 = true from (numericMixedCheck_eq b11849).symm.trans (by decide +kernel : numericMixedCheck b11849 = true), Bool.true_or]

private theorem pass11849 : (mixedCheck b11849 || distinguishes numericPairs b11849 || distinguishes area38Feature b11849) = true := by
  rw [baseline11849, Bool.true_or]

def b11850 : Bucket := ([7400, 420, 1770], [[9, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11850 : b11850.2.all (fun w => decide (numericShortKey w = b11850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11850 : (mixedCheck b11850 || distinguishes numericPairs b11850) = true := by
  rw [show mixedCheck b11850 = true from (numericMixedCheck_eq b11850).symm.trans (by decide +kernel : numericMixedCheck b11850 = true), Bool.true_or]

private theorem pass11850 : (mixedCheck b11850 || distinguishes numericPairs b11850 || distinguishes area38Feature b11850) = true := by
  rw [baseline11850, Bool.true_or]

def b11851 : Bucket := ([7400, 421, 1773], [[9, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11851 : b11851.2.all (fun w => decide (numericShortKey w = b11851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11851 : (mixedCheck b11851 || distinguishes numericPairs b11851) = true := by
  rw [show mixedCheck b11851 = true from (numericMixedCheck_eq b11851).symm.trans (by decide +kernel : numericMixedCheck b11851 = true), Bool.true_or]

private theorem pass11851 : (mixedCheck b11851 || distinguishes numericPairs b11851 || distinguishes area38Feature b11851) = true := by
  rw [baseline11851, Bool.true_or]

def b11852 : Bucket := ([7401, 407, 1675], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11852 : b11852.2.all (fun w => decide (numericShortKey w = b11852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11852 : (mixedCheck b11852 || distinguishes numericPairs b11852) = true := by
  rw [show mixedCheck b11852 = true from (numericMixedCheck_eq b11852).symm.trans (by decide +kernel : numericMixedCheck b11852 = true), Bool.true_or]

private theorem pass11852 : (mixedCheck b11852 || distinguishes numericPairs b11852 || distinguishes area38Feature b11852) = true := by
  rw [baseline11852, Bool.true_or]

def b11853 : Bucket := ([7401, 409, 1687], [[10, 6, 6, 3, 3, 3, 2, 2, 2, 1], [10, 9, 6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11853 : b11853.2.all (fun w => decide (numericShortKey w = b11853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11853 : (mixedCheck b11853 || distinguishes numericPairs b11853) = true := by
  rw [show mixedCheck b11853 = true from (numericMixedCheck_eq b11853).symm.trans (by decide +kernel : numericMixedCheck b11853 = true), Bool.true_or]

private theorem pass11853 : (mixedCheck b11853 || distinguishes numericPairs b11853 || distinguishes area38Feature b11853) = true := by
  rw [baseline11853, Bool.true_or]

def b11854 : Bucket := ([7401, 413, 1717], [[9, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11854 : b11854.2.all (fun w => decide (numericShortKey w = b11854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11854 : (mixedCheck b11854 || distinguishes numericPairs b11854) = true := by
  rw [show mixedCheck b11854 = true from (numericMixedCheck_eq b11854).symm.trans (by decide +kernel : numericMixedCheck b11854 = true), Bool.true_or]

private theorem pass11854 : (mixedCheck b11854 || distinguishes numericPairs b11854 || distinguishes area38Feature b11854) = true := by
  rw [baseline11854, Bool.true_or]

def b11855 : Bucket := ([7401, 415, 1726], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11855 : b11855.2.all (fun w => decide (numericShortKey w = b11855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11855 : (mixedCheck b11855 || distinguishes numericPairs b11855) = true := by
  rw [show mixedCheck b11855 = true from (numericMixedCheck_eq b11855).symm.trans (by decide +kernel : numericMixedCheck b11855 = true), Bool.true_or]

private theorem pass11855 : (mixedCheck b11855 || distinguishes numericPairs b11855 || distinguishes area38Feature b11855) = true := by
  rw [baseline11855, Bool.true_or]

def b11856 : Bucket := ([7402, 408, 1670], [[9, 7, 7, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11856 : b11856.2.all (fun w => decide (numericShortKey w = b11856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11856 : (mixedCheck b11856 || distinguishes numericPairs b11856) = true := by
  rw [show mixedCheck b11856 = true from (numericMixedCheck_eq b11856).symm.trans (by decide +kernel : numericMixedCheck b11856 = true), Bool.true_or]

private theorem pass11856 : (mixedCheck b11856 || distinguishes numericPairs b11856 || distinguishes area38Feature b11856) = true := by
  rw [baseline11856, Bool.true_or]

def b11857 : Bucket := ([7403, 411, 1702], [[9, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11857 : b11857.2.all (fun w => decide (numericShortKey w = b11857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11857 : (mixedCheck b11857 || distinguishes numericPairs b11857) = true := by
  rw [show mixedCheck b11857 = true from (numericMixedCheck_eq b11857).symm.trans (by decide +kernel : numericMixedCheck b11857 = true), Bool.true_or]

private theorem pass11857 : (mixedCheck b11857 || distinguishes numericPairs b11857 || distinguishes area38Feature b11857) = true := by
  rw [baseline11857, Bool.true_or]

def b11858 : Bucket := ([7403, 421, 1795], [[11, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11858 : b11858.2.all (fun w => decide (numericShortKey w = b11858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11858 : (mixedCheck b11858 || distinguishes numericPairs b11858) = true := by
  rw [show mixedCheck b11858 = true from (numericMixedCheck_eq b11858).symm.trans (by decide +kernel : numericMixedCheck b11858 = true), Bool.true_or]

private theorem pass11858 : (mixedCheck b11858 || distinguishes numericPairs b11858 || distinguishes area38Feature b11858) = true := by
  rw [baseline11858, Bool.true_or]

def b11859 : Bucket := ([7404, 411, 1720], [[9, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11859 : b11859.2.all (fun w => decide (numericShortKey w = b11859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11859 : (mixedCheck b11859 || distinguishes numericPairs b11859) = true := by
  rw [show mixedCheck b11859 = true from (numericMixedCheck_eq b11859).symm.trans (by decide +kernel : numericMixedCheck b11859 = true), Bool.true_or]

private theorem pass11859 : (mixedCheck b11859 || distinguishes numericPairs b11859 || distinguishes area38Feature b11859) = true := by
  rw [baseline11859, Bool.true_or]

def b11860 : Bucket := ([7405, 412, 1685], [[10, 8, 6, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11860 : b11860.2.all (fun w => decide (numericShortKey w = b11860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11860 : (mixedCheck b11860 || distinguishes numericPairs b11860) = true := by
  rw [show mixedCheck b11860 = true from (numericMixedCheck_eq b11860).symm.trans (by decide +kernel : numericMixedCheck b11860 = true), Bool.true_or]

private theorem pass11860 : (mixedCheck b11860 || distinguishes numericPairs b11860 || distinguishes area38Feature b11860) = true := by
  rw [baseline11860, Bool.true_or]

def b11861 : Bucket := ([7406, 406, 1664], [[9, 7, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11861 : b11861.2.all (fun w => decide (numericShortKey w = b11861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11861 : (mixedCheck b11861 || distinguishes numericPairs b11861) = true := by
  rw [show mixedCheck b11861 = true from (numericMixedCheck_eq b11861).symm.trans (by decide +kernel : numericMixedCheck b11861 = true), Bool.true_or]

private theorem pass11861 : (mixedCheck b11861 || distinguishes numericPairs b11861 || distinguishes area38Feature b11861) = true := by
  rw [baseline11861, Bool.true_or]

def b11862 : Bucket := ([7406, 424, 1794], [[10, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11862 : b11862.2.all (fun w => decide (numericShortKey w = b11862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11862 : (mixedCheck b11862 || distinguishes numericPairs b11862) = true := by
  rw [show mixedCheck b11862 = true from (numericMixedCheck_eq b11862).symm.trans (by decide +kernel : numericMixedCheck b11862 = true), Bool.true_or]

private theorem pass11862 : (mixedCheck b11862 || distinguishes numericPairs b11862 || distinguishes area38Feature b11862) = true := by
  rw [baseline11862, Bool.true_or]

def b11863 : Bucket := ([7409, 420, 1787], [[11, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11863 : b11863.2.all (fun w => decide (numericShortKey w = b11863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11863 : (mixedCheck b11863 || distinguishes numericPairs b11863) = true := by
  rw [show mixedCheck b11863 = true from (numericMixedCheck_eq b11863).symm.trans (by decide +kernel : numericMixedCheck b11863 = true), Bool.true_or]

private theorem pass11863 : (mixedCheck b11863 || distinguishes numericPairs b11863 || distinguishes area38Feature b11863) = true := by
  rw [baseline11863, Bool.true_or]

def b11864 : Bucket := ([7411, 414, 1749], [[10, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11864 : b11864.2.all (fun w => decide (numericShortKey w = b11864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11864 : (mixedCheck b11864 || distinguishes numericPairs b11864) = true := by
  rw [show mixedCheck b11864 = true from (numericMixedCheck_eq b11864).symm.trans (by decide +kernel : numericMixedCheck b11864 = true), Bool.true_or]

private theorem pass11864 : (mixedCheck b11864 || distinguishes numericPairs b11864 || distinguishes area38Feature b11864) = true := by
  rw [baseline11864, Bool.true_or]

def b11865 : Bucket := ([7411, 419, 1779], [[10, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11865 : b11865.2.all (fun w => decide (numericShortKey w = b11865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11865 : (mixedCheck b11865 || distinguishes numericPairs b11865) = true := by
  rw [show mixedCheck b11865 = true from (numericMixedCheck_eq b11865).symm.trans (by decide +kernel : numericMixedCheck b11865 = true), Bool.true_or]

private theorem pass11865 : (mixedCheck b11865 || distinguishes numericPairs b11865 || distinguishes area38Feature b11865) = true := by
  rw [baseline11865, Bool.true_or]

def b11866 : Bucket := ([7413, 413, 1728], [[11, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11866 : b11866.2.all (fun w => decide (numericShortKey w = b11866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11866 : (mixedCheck b11866 || distinguishes numericPairs b11866) = true := by
  rw [show mixedCheck b11866 = true from (numericMixedCheck_eq b11866).symm.trans (by decide +kernel : numericMixedCheck b11866 = true), Bool.true_or]

private theorem pass11866 : (mixedCheck b11866 || distinguishes numericPairs b11866 || distinguishes area38Feature b11866) = true := by
  rw [baseline11866, Bool.true_or]

def b11867 : Bucket := ([7414, 403, 1638], [[8, 8, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11867 : b11867.2.all (fun w => decide (numericShortKey w = b11867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11867 : (mixedCheck b11867 || distinguishes numericPairs b11867) = true := by
  rw [show mixedCheck b11867 = true from (numericMixedCheck_eq b11867).symm.trans (by decide +kernel : numericMixedCheck b11867 = true), Bool.true_or]

private theorem pass11867 : (mixedCheck b11867 || distinguishes numericPairs b11867 || distinguishes area38Feature b11867) = true := by
  rw [baseline11867, Bool.true_or]

def b11868 : Bucket := ([7414, 406, 1666], [[8, 7, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11868 : b11868.2.all (fun w => decide (numericShortKey w = b11868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11868 : (mixedCheck b11868 || distinguishes numericPairs b11868) = true := by
  rw [show mixedCheck b11868 = true from (numericMixedCheck_eq b11868).symm.trans (by decide +kernel : numericMixedCheck b11868 = true), Bool.true_or]

private theorem pass11868 : (mixedCheck b11868 || distinguishes numericPairs b11868 || distinguishes area38Feature b11868) = true := by
  rw [baseline11868, Bool.true_or]

def b11869 : Bucket := ([7415, 407, 1681], [[8, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11869 : b11869.2.all (fun w => decide (numericShortKey w = b11869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11869 : (mixedCheck b11869 || distinguishes numericPairs b11869) = true := by
  rw [show mixedCheck b11869 = true from (numericMixedCheck_eq b11869).symm.trans (by decide +kernel : numericMixedCheck b11869 = true), Bool.true_or]

private theorem pass11869 : (mixedCheck b11869 || distinguishes numericPairs b11869 || distinguishes area38Feature b11869) = true := by
  rw [baseline11869, Bool.true_or]

def b11870 : Bucket := ([7415, 413, 1698], [[9, 9, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11870 : b11870.2.all (fun w => decide (numericShortKey w = b11870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11870 : (mixedCheck b11870 || distinguishes numericPairs b11870) = true := by
  rw [show mixedCheck b11870 = true from (numericMixedCheck_eq b11870).symm.trans (by decide +kernel : numericMixedCheck b11870 = true), Bool.true_or]

private theorem pass11870 : (mixedCheck b11870 || distinguishes numericPairs b11870 || distinguishes area38Feature b11870) = true := by
  rw [baseline11870, Bool.true_or]

def b11871 : Bucket := ([7415, 424, 1780], [[10, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11871 : b11871.2.all (fun w => decide (numericShortKey w = b11871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11871 : (mixedCheck b11871 || distinguishes numericPairs b11871) = true := by
  rw [show mixedCheck b11871 = true from (numericMixedCheck_eq b11871).symm.trans (by decide +kernel : numericMixedCheck b11871 = true), Bool.true_or]

private theorem pass11871 : (mixedCheck b11871 || distinguishes numericPairs b11871 || distinguishes area38Feature b11871) = true := by
  rw [baseline11871, Bool.true_or]

def b11872 : Bucket := ([7415, 429, 1827], [[11, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11872 : b11872.2.all (fun w => decide (numericShortKey w = b11872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11872 : (mixedCheck b11872 || distinguishes numericPairs b11872) = true := by
  rw [show mixedCheck b11872 = true from (numericMixedCheck_eq b11872).symm.trans (by decide +kernel : numericMixedCheck b11872 = true), Bool.true_or]

private theorem pass11872 : (mixedCheck b11872 || distinguishes numericPairs b11872 || distinguishes area38Feature b11872) = true := by
  rw [baseline11872, Bool.true_or]

def b11873 : Bucket := ([7416, 406, 1667], [[10, 6, 5, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11873 : b11873.2.all (fun w => decide (numericShortKey w = b11873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11873 : (mixedCheck b11873 || distinguishes numericPairs b11873) = true := by
  rw [show mixedCheck b11873 = true from (numericMixedCheck_eq b11873).symm.trans (by decide +kernel : numericMixedCheck b11873 = true), Bool.true_or]

private theorem pass11873 : (mixedCheck b11873 || distinguishes numericPairs b11873 || distinguishes area38Feature b11873) = true := by
  rw [baseline11873, Bool.true_or]

def b11874 : Bucket := ([7419, 394, 1577], [[9, 6, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs11874 : b11874.2.all (fun w => decide (numericShortKey w = b11874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11874 : (mixedCheck b11874 || distinguishes numericPairs b11874) = true := by
  rw [show mixedCheck b11874 = true from (numericMixedCheck_eq b11874).symm.trans (by decide +kernel : numericMixedCheck b11874 = true), Bool.true_or]

private theorem pass11874 : (mixedCheck b11874 || distinguishes numericPairs b11874 || distinguishes area38Feature b11874) = true := by
  rw [baseline11874, Bool.true_or]

def b11875 : Bucket := ([7420, 401, 1601], [[9, 8, 5, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 2, 2, 2, 1]])

private theorem hs11875 : b11875.2.all (fun w => decide (numericShortKey w = b11875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11875 : (mixedCheck b11875 || distinguishes numericPairs b11875) = true := by
  rw [show mixedCheck b11875 = true from (numericMixedCheck_eq b11875).symm.trans (by decide +kernel : numericMixedCheck b11875 = true), Bool.true_or]

private theorem pass11875 : (mixedCheck b11875 || distinguishes numericPairs b11875 || distinguishes area38Feature b11875) = true := by
  rw [baseline11875, Bool.true_or]

def b11876 : Bucket := ([7421, 406, 1653], [[7, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11876 : b11876.2.all (fun w => decide (numericShortKey w = b11876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11876 : (mixedCheck b11876 || distinguishes numericPairs b11876) = true := by
  rw [show mixedCheck b11876 = true from (numericMixedCheck_eq b11876).symm.trans (by decide +kernel : numericMixedCheck b11876 = true), Bool.true_or]

private theorem pass11876 : (mixedCheck b11876 || distinguishes numericPairs b11876 || distinguishes area38Feature b11876) = true := by
  rw [baseline11876, Bool.true_or]

def b11877 : Bucket := ([7421, 430, 1859], [[12, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11877 : b11877.2.all (fun w => decide (numericShortKey w = b11877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11877 : (mixedCheck b11877 || distinguishes numericPairs b11877) = true := by
  rw [show mixedCheck b11877 = true from (numericMixedCheck_eq b11877).symm.trans (by decide +kernel : numericMixedCheck b11877 = true), Bool.true_or]

private theorem pass11877 : (mixedCheck b11877 || distinguishes numericPairs b11877 || distinguishes area38Feature b11877) = true := by
  rw [baseline11877, Bool.true_or]

def b11878 : Bucket := ([7424, 417, 1737], [[8, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11878 : b11878.2.all (fun w => decide (numericShortKey w = b11878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11878 : (mixedCheck b11878 || distinguishes numericPairs b11878) = true := by
  rw [show mixedCheck b11878 = true from (numericMixedCheck_eq b11878).symm.trans (by decide +kernel : numericMixedCheck b11878 = true), Bool.true_or]

private theorem pass11878 : (mixedCheck b11878 || distinguishes numericPairs b11878 || distinguishes area38Feature b11878) = true := by
  rw [baseline11878, Bool.true_or]

def b11879 : Bucket := ([7425, 394, 1570], [[8, 7, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs11879 : b11879.2.all (fun w => decide (numericShortKey w = b11879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11879 : (mixedCheck b11879 || distinguishes numericPairs b11879) = true := by
  rw [show mixedCheck b11879 = true from (numericMixedCheck_eq b11879).symm.trans (by decide +kernel : numericMixedCheck b11879 = true), Bool.true_or]

private theorem pass11879 : (mixedCheck b11879 || distinguishes numericPairs b11879 || distinguishes area38Feature b11879) = true := by
  rw [baseline11879, Bool.true_or]

def b11880 : Bucket := ([7426, 401, 1652], [[10, 6, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs11880 : b11880.2.all (fun w => decide (numericShortKey w = b11880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11880 : (mixedCheck b11880 || distinguishes numericPairs b11880) = true := by
  rw [show mixedCheck b11880 = true from (numericMixedCheck_eq b11880).symm.trans (by decide +kernel : numericMixedCheck b11880 = true), Bool.true_or]

private theorem pass11880 : (mixedCheck b11880 || distinguishes numericPairs b11880 || distinguishes area38Feature b11880) = true := by
  rw [baseline11880, Bool.true_or]

def b11881 : Bucket := ([7426, 413, 1717], [[9, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11881 : b11881.2.all (fun w => decide (numericShortKey w = b11881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11881 : (mixedCheck b11881 || distinguishes numericPairs b11881) = true := by
  rw [show mixedCheck b11881 = true from (numericMixedCheck_eq b11881).symm.trans (by decide +kernel : numericMixedCheck b11881 = true), Bool.true_or]

private theorem pass11881 : (mixedCheck b11881 || distinguishes numericPairs b11881 || distinguishes area38Feature b11881) = true := by
  rw [baseline11881, Bool.true_or]

def b11882 : Bucket := ([7427, 394, 1589], [[9, 7, 5, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs11882 : b11882.2.all (fun w => decide (numericShortKey w = b11882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11882 : (mixedCheck b11882 || distinguishes numericPairs b11882) = true := by
  rw [show mixedCheck b11882 = true from (numericMixedCheck_eq b11882).symm.trans (by decide +kernel : numericMixedCheck b11882 = true), Bool.true_or]

private theorem pass11882 : (mixedCheck b11882 || distinguishes numericPairs b11882 || distinguishes area38Feature b11882) = true := by
  rw [baseline11882, Bool.true_or]

def b11883 : Bucket := ([7429, 433, 1856], [[12, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11883 : b11883.2.all (fun w => decide (numericShortKey w = b11883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11883 : (mixedCheck b11883 || distinguishes numericPairs b11883) = true := by
  rw [show mixedCheck b11883 = true from (numericMixedCheck_eq b11883).symm.trans (by decide +kernel : numericMixedCheck b11883 = true), Bool.true_or]

private theorem pass11883 : (mixedCheck b11883 || distinguishes numericPairs b11883 || distinguishes area38Feature b11883) = true := by
  rw [baseline11883, Bool.true_or]

def b11884 : Bucket := ([7430, 398, 1593], [[8, 8, 5, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs11884 : b11884.2.all (fun w => decide (numericShortKey w = b11884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11884 : (mixedCheck b11884 || distinguishes numericPairs b11884) = true := by
  rw [show mixedCheck b11884 = true from (numericMixedCheck_eq b11884).symm.trans (by decide +kernel : numericMixedCheck b11884 = true), Bool.true_or]

private theorem pass11884 : (mixedCheck b11884 || distinguishes numericPairs b11884 || distinguishes area38Feature b11884) = true := by
  rw [baseline11884, Bool.true_or]

def b11885 : Bucket := ([7430, 411, 1694], [[9, 9, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11885 : b11885.2.all (fun w => decide (numericShortKey w = b11885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11885 : (mixedCheck b11885 || distinguishes numericPairs b11885) = true := by
  rw [show mixedCheck b11885 = true from (numericMixedCheck_eq b11885).symm.trans (by decide +kernel : numericMixedCheck b11885 = true), Bool.true_or]

private theorem pass11885 : (mixedCheck b11885 || distinguishes numericPairs b11885 || distinguishes area38Feature b11885) = true := by
  rw [baseline11885, Bool.true_or]

def b11886 : Bucket := ([7432, 402, 1640], [[8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11886 : b11886.2.all (fun w => decide (numericShortKey w = b11886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11886 : (mixedCheck b11886 || distinguishes numericPairs b11886) = true := by
  rw [show mixedCheck b11886 = true from (numericMixedCheck_eq b11886).symm.trans (by decide +kernel : numericMixedCheck b11886 = true), Bool.true_or]

private theorem pass11886 : (mixedCheck b11886 || distinguishes numericPairs b11886 || distinguishes area38Feature b11886) = true := by
  rw [baseline11886, Bool.true_or]

def b11887 : Bucket := ([7435, 407, 1669], [[9, 7, 7, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11887 : b11887.2.all (fun w => decide (numericShortKey w = b11887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11887 : (mixedCheck b11887 || distinguishes numericPairs b11887) = true := by
  rw [show mixedCheck b11887 = true from (numericMixedCheck_eq b11887).symm.trans (by decide +kernel : numericMixedCheck b11887 = true), Bool.true_or]

private theorem pass11887 : (mixedCheck b11887 || distinguishes numericPairs b11887 || distinguishes area38Feature b11887) = true := by
  rw [baseline11887, Bool.true_or]

def b11888 : Bucket := ([7435, 416, 1725], [[8, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11888 : b11888.2.all (fun w => decide (numericShortKey w = b11888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11888 : (mixedCheck b11888 || distinguishes numericPairs b11888) = true := by
  rw [show mixedCheck b11888 = true from (numericMixedCheck_eq b11888).symm.trans (by decide +kernel : numericMixedCheck b11888 = true), Bool.true_or]

private theorem pass11888 : (mixedCheck b11888 || distinguishes numericPairs b11888 || distinguishes area38Feature b11888) = true := by
  rw [baseline11888, Bool.true_or]

def b11889 : Bucket := ([7435, 418, 1775], [[10, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11889 : b11889.2.all (fun w => decide (numericShortKey w = b11889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11889 : (mixedCheck b11889 || distinguishes numericPairs b11889) = true := by
  rw [show mixedCheck b11889 = true from (numericMixedCheck_eq b11889).symm.trans (by decide +kernel : numericMixedCheck b11889 = true), Bool.true_or]

private theorem pass11889 : (mixedCheck b11889 || distinguishes numericPairs b11889 || distinguishes area38Feature b11889) = true := by
  rw [baseline11889, Bool.true_or]

def b11890 : Bucket := ([7436, 410, 1715], [[9, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11890 : b11890.2.all (fun w => decide (numericShortKey w = b11890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11890 : (mixedCheck b11890 || distinguishes numericPairs b11890) = true := by
  rw [show mixedCheck b11890 = true from (numericMixedCheck_eq b11890).symm.trans (by decide +kernel : numericMixedCheck b11890 = true), Bool.true_or]

private theorem pass11890 : (mixedCheck b11890 || distinguishes numericPairs b11890 || distinguishes area38Feature b11890) = true := by
  rw [baseline11890, Bool.true_or]

def b11891 : Bucket := ([7438, 401, 1620], [[9, 6, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs11891 : b11891.2.all (fun w => decide (numericShortKey w = b11891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11891 : (mixedCheck b11891 || distinguishes numericPairs b11891) = true := by
  rw [show mixedCheck b11891 = true from (numericMixedCheck_eq b11891).symm.trans (by decide +kernel : numericMixedCheck b11891 = true), Bool.true_or]

private theorem pass11891 : (mixedCheck b11891 || distinguishes numericPairs b11891 || distinguishes area38Feature b11891) = true := by
  rw [baseline11891, Bool.true_or]

def b11892 : Bucket := ([7439, 414, 1745], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11892 : b11892.2.all (fun w => decide (numericShortKey w = b11892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11892 : (mixedCheck b11892 || distinguishes numericPairs b11892) = true := by
  rw [show mixedCheck b11892 = true from (numericMixedCheck_eq b11892).symm.trans (by decide +kernel : numericMixedCheck b11892 = true), Bool.true_or]

private theorem pass11892 : (mixedCheck b11892 || distinguishes numericPairs b11892 || distinguishes area38Feature b11892) = true := by
  rw [baseline11892, Bool.true_or]

def b11893 : Bucket := ([7440, 408, 1700], [[9, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11893 : b11893.2.all (fun w => decide (numericShortKey w = b11893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11893 : (mixedCheck b11893 || distinguishes numericPairs b11893) = true := by
  rw [show mixedCheck b11893 = true from (numericMixedCheck_eq b11893).symm.trans (by decide +kernel : numericMixedCheck b11893 = true), Bool.true_or]

private theorem pass11893 : (mixedCheck b11893 || distinguishes numericPairs b11893 || distinguishes area38Feature b11893) = true := by
  rw [baseline11893, Bool.true_or]

def b11894 : Bucket := ([7441, 392, 1556], [[9, 7, 6, 5, 3, 3, 3, 1, 1], [9, 7, 7, 4, 4, 3, 2, 1, 1]])

private theorem hs11894 : b11894.2.all (fun w => decide (numericShortKey w = b11894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11894 : (mixedCheck b11894 || distinguishes numericPairs b11894) = true := by
  rw [show mixedCheck b11894 = true from (numericMixedCheck_eq b11894).symm.trans (by decide +kernel : numericMixedCheck b11894 = true), Bool.true_or]

private theorem pass11894 : (mixedCheck b11894 || distinguishes numericPairs b11894 || distinguishes area38Feature b11894) = true := by
  rw [baseline11894, Bool.true_or]

def b11895 : Bucket := ([7441, 420, 1793], [[11, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11895 : b11895.2.all (fun w => decide (numericShortKey w = b11895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11895 : (mixedCheck b11895 || distinguishes numericPairs b11895) = true := by
  rw [show mixedCheck b11895 = true from (numericMixedCheck_eq b11895).symm.trans (by decide +kernel : numericMixedCheck b11895 = true), Bool.true_or]

private theorem pass11895 : (mixedCheck b11895 || distinguishes numericPairs b11895 || distinguishes area38Feature b11895) = true := by
  rw [baseline11895, Bool.true_or]

def b11896 : Bucket := ([7442, 421, 1774], [[9, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11896 : b11896.2.all (fun w => decide (numericShortKey w = b11896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11896 : (mixedCheck b11896 || distinguishes numericPairs b11896) = true := by
  rw [show mixedCheck b11896 = true from (numericMixedCheck_eq b11896).symm.trans (by decide +kernel : numericMixedCheck b11896 = true), Bool.true_or]

private theorem pass11896 : (mixedCheck b11896 || distinguishes numericPairs b11896 || distinguishes area38Feature b11896) = true := by
  rw [baseline11896, Bool.true_or]

def b11897 : Bucket := ([7443, 415, 1730], [[8, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11897 : b11897.2.all (fun w => decide (numericShortKey w = b11897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11897 : (mixedCheck b11897 || distinguishes numericPairs b11897) = true := by
  rw [show mixedCheck b11897 = true from (numericMixedCheck_eq b11897).symm.trans (by decide +kernel : numericMixedCheck b11897 = true), Bool.true_or]

private theorem pass11897 : (mixedCheck b11897 || distinguishes numericPairs b11897 || distinguishes area38Feature b11897) = true := by
  rw [baseline11897, Bool.true_or]

def b11898 : Bucket := ([7445, 396, 1602], [[9, 6, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs11898 : b11898.2.all (fun w => decide (numericShortKey w = b11898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11898 : (mixedCheck b11898 || distinguishes numericPairs b11898) = true := by
  rw [show mixedCheck b11898 = true from (numericMixedCheck_eq b11898).symm.trans (by decide +kernel : numericMixedCheck b11898 = true), Bool.true_or]

private theorem pass11898 : (mixedCheck b11898 || distinguishes numericPairs b11898 || distinguishes area38Feature b11898) = true := by
  rw [baseline11898, Bool.true_or]

def b11899 : Bucket := ([7445, 419, 1741], [[8, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11899 : b11899.2.all (fun w => decide (numericShortKey w = b11899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11899 : (mixedCheck b11899 || distinguishes numericPairs b11899) = true := by
  rw [show mixedCheck b11899 = true from (numericMixedCheck_eq b11899).symm.trans (by decide +kernel : numericMixedCheck b11899 = true), Bool.true_or]

private theorem pass11899 : (mixedCheck b11899 || distinguishes numericPairs b11899 || distinguishes area38Feature b11899) = true := by
  rw [baseline11899, Bool.true_or]

def b11900 : Bucket := ([7445, 427, 1834], [[11, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11900 : b11900.2.all (fun w => decide (numericShortKey w = b11900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11900 : (mixedCheck b11900 || distinguishes numericPairs b11900) = true := by
  rw [show mixedCheck b11900 = true from (numericMixedCheck_eq b11900).symm.trans (by decide +kernel : numericMixedCheck b11900 = true), Bool.true_or]

private theorem pass11900 : (mixedCheck b11900 || distinguishes numericPairs b11900 || distinguishes area38Feature b11900) = true := by
  rw [baseline11900, Bool.true_or]

def b11901 : Bucket := ([7447, 419, 1765], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11901 : b11901.2.all (fun w => decide (numericShortKey w = b11901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11901 : (mixedCheck b11901 || distinguishes numericPairs b11901) = true := by
  rw [show mixedCheck b11901 = true from (numericMixedCheck_eq b11901).symm.trans (by decide +kernel : numericMixedCheck b11901 = true), Bool.true_or]

private theorem pass11901 : (mixedCheck b11901 || distinguishes numericPairs b11901 || distinguishes area38Feature b11901) = true := by
  rw [baseline11901, Bool.true_or]

def b11902 : Bucket := ([7447, 421, 1771], [[11, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11902 : b11902.2.all (fun w => decide (numericShortKey w = b11902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11902 : (mixedCheck b11902 || distinguishes numericPairs b11902) = true := by
  rw [show mixedCheck b11902 = true from (numericMixedCheck_eq b11902).symm.trans (by decide +kernel : numericMixedCheck b11902 = true), Bool.true_or]

private theorem pass11902 : (mixedCheck b11902 || distinguishes numericPairs b11902 || distinguishes area38Feature b11902) = true := by
  rw [baseline11902, Bool.true_or]

def b11903 : Bucket := ([7448, 400, 1618], [[9, 8, 7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11903 : b11903.2.all (fun w => decide (numericShortKey w = b11903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11903 : (mixedCheck b11903 || distinguishes numericPairs b11903) = true := by
  rw [show mixedCheck b11903 = true from (numericMixedCheck_eq b11903).symm.trans (by decide +kernel : numericMixedCheck b11903 = true), Bool.true_or]

private theorem pass11903 : (mixedCheck b11903 || distinguishes numericPairs b11903 || distinguishes area38Feature b11903) = true := by
  rw [baseline11903, Bool.true_or]

def chunk92 : List Bucket := [b11776, b11777, b11778, b11779, b11780, b11781, b11782, b11783, b11784, b11785, b11786, b11787, b11788, b11789, b11790, b11791, b11792, b11793, b11794, b11795, b11796, b11797, b11798, b11799, b11800, b11801, b11802, b11803, b11804, b11805, b11806, b11807, b11808, b11809, b11810, b11811, b11812, b11813, b11814, b11815, b11816, b11817, b11818, b11819, b11820, b11821, b11822, b11823, b11824, b11825, b11826, b11827, b11828, b11829, b11830, b11831, b11832, b11833, b11834, b11835, b11836, b11837, b11838, b11839, b11840, b11841, b11842, b11843, b11844, b11845, b11846, b11847, b11848, b11849, b11850, b11851, b11852, b11853, b11854, b11855, b11856, b11857, b11858, b11859, b11860, b11861, b11862, b11863, b11864, b11865, b11866, b11867, b11868, b11869, b11870, b11871, b11872, b11873, b11874, b11875, b11876, b11877, b11878, b11879, b11880, b11881, b11882, b11883, b11884, b11885, b11886, b11887, b11888, b11889, b11890, b11891, b11892, b11893, b11894, b11895, b11896, b11897, b11898, b11899, b11900, b11901, b11902, b11903]

theorem chunk92_checks : chunk92.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk92, List.all_cons, List.all_nil, Bool.true_and, pass11776, pass11777, pass11778, pass11779, pass11780, pass11781, pass11782, pass11783, pass11784, pass11785, pass11786, pass11787, pass11788, pass11789, pass11790, pass11791, pass11792, pass11793, pass11794, pass11795, pass11796, pass11797, pass11798, pass11799, pass11800, pass11801, pass11802, pass11803, pass11804, pass11805, pass11806, pass11807, pass11808, pass11809, pass11810, pass11811, pass11812, pass11813, pass11814, pass11815, pass11816, pass11817, pass11818, pass11819, pass11820, pass11821, pass11822, pass11823, pass11824, pass11825, pass11826, pass11827, pass11828, pass11829, pass11830, pass11831, pass11832, pass11833, pass11834, pass11835, pass11836, pass11837, pass11838, pass11839, pass11840, pass11841, pass11842, pass11843, pass11844, pass11845, pass11846, pass11847, pass11848, pass11849, pass11850, pass11851, pass11852, pass11853, pass11854, pass11855, pass11856, pass11857, pass11858, pass11859, pass11860, pass11861, pass11862, pass11863, pass11864, pass11865, pass11866, pass11867, pass11868, pass11869, pass11870, pass11871, pass11872, pass11873, pass11874, pass11875, pass11876, pass11877, pass11878, pass11879, pass11880, pass11881, pass11882, pass11883, pass11884, pass11885, pass11886, pass11887, pass11888, pass11889, pass11890, pass11891, pass11892, pass11893, pass11894, pass11895, pass11896, pass11897, pass11898, pass11899, pass11900, pass11901, pass11902, pass11903]

theorem chunk92_keys : chunk92.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk92, List.all_cons, List.all_nil, Bool.true_and, hs11776, hs11777, hs11778, hs11779, hs11780, hs11781, hs11782, hs11783, hs11784, hs11785, hs11786, hs11787, hs11788, hs11789, hs11790, hs11791, hs11792, hs11793, hs11794, hs11795, hs11796, hs11797, hs11798, hs11799, hs11800, hs11801, hs11802, hs11803, hs11804, hs11805, hs11806, hs11807, hs11808, hs11809, hs11810, hs11811, hs11812, hs11813, hs11814, hs11815, hs11816, hs11817, hs11818, hs11819, hs11820, hs11821, hs11822, hs11823, hs11824, hs11825, hs11826, hs11827, hs11828, hs11829, hs11830, hs11831, hs11832, hs11833, hs11834, hs11835, hs11836, hs11837, hs11838, hs11839, hs11840, hs11841, hs11842, hs11843, hs11844, hs11845, hs11846, hs11847, hs11848, hs11849, hs11850, hs11851, hs11852, hs11853, hs11854, hs11855, hs11856, hs11857, hs11858, hs11859, hs11860, hs11861, hs11862, hs11863, hs11864, hs11865, hs11866, hs11867, hs11868, hs11869, hs11870, hs11871, hs11872, hs11873, hs11874, hs11875, hs11876, hs11877, hs11878, hs11879, hs11880, hs11881, hs11882, hs11883, hs11884, hs11885, hs11886, hs11887, hs11888, hs11889, hs11890, hs11891, hs11892, hs11893, hs11894, hs11895, hs11896, hs11897, hs11898, hs11899, hs11900, hs11901, hs11902, hs11903]

end AllDiagrams.NumericCompact38
