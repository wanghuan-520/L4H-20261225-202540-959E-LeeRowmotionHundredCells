import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7808 : Bucket := ([5291, 404, 1548], [[10, 8, 3, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7808 : b7808.2.all (fun w => decide (numericShortKey w = b7808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7808 : (mixedCheck b7808 || distinguishes numericPairs b7808) = true := by
  rw [show mixedCheck b7808 = true from (numericMixedCheck_eq b7808).symm.trans (by decide +kernel : numericMixedCheck b7808 = true), Bool.true_or]

private theorem pass7808 : (mixedCheck b7808 || distinguishes numericPairs b7808 || distinguishes area38Feature b7808) = true := by
  rw [baseline7808, Bool.true_or]

def b7809 : Bucket := ([5291, 411, 1542], [[8, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7809 : b7809.2.all (fun w => decide (numericShortKey w = b7809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7809 : (mixedCheck b7809 || distinguishes numericPairs b7809) = true := by
  rw [show mixedCheck b7809 = true from (numericMixedCheck_eq b7809).symm.trans (by decide +kernel : numericMixedCheck b7809 = true), Bool.true_or]

private theorem pass7809 : (mixedCheck b7809 || distinguishes numericPairs b7809 || distinguishes area38Feature b7809) = true := by
  rw [baseline7809, Bool.true_or]

def b7810 : Bucket := ([5291, 414, 1657], [[10, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7810 : b7810.2.all (fun w => decide (numericShortKey w = b7810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7810 : (mixedCheck b7810 || distinguishes numericPairs b7810) = true := by
  rw [show mixedCheck b7810 = true from (numericMixedCheck_eq b7810).symm.trans (by decide +kernel : numericMixedCheck b7810 = true), Bool.true_or]

private theorem pass7810 : (mixedCheck b7810 || distinguishes numericPairs b7810 || distinguishes area38Feature b7810) = true := by
  rw [baseline7810, Bool.true_or]

def b7811 : Bucket := ([5291, 422, 1661], [[10, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7811 : b7811.2.all (fun w => decide (numericShortKey w = b7811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7811 : (mixedCheck b7811 || distinguishes numericPairs b7811) = true := by
  rw [show mixedCheck b7811 = true from (numericMixedCheck_eq b7811).symm.trans (by decide +kernel : numericMixedCheck b7811 = true), Bool.true_or]

private theorem pass7811 : (mixedCheck b7811 || distinguishes numericPairs b7811 || distinguishes area38Feature b7811) = true := by
  rw [baseline7811, Bool.true_or]

def b7812 : Bucket := ([5292, 378, 1414], [[9, 7, 6, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs7812 : b7812.2.all (fun w => decide (numericShortKey w = b7812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7812 : (mixedCheck b7812 || distinguishes numericPairs b7812) = true := by
  rw [show mixedCheck b7812 = true from (numericMixedCheck_eq b7812).symm.trans (by decide +kernel : numericMixedCheck b7812 = true), Bool.true_or]

private theorem pass7812 : (mixedCheck b7812 || distinguishes numericPairs b7812 || distinguishes area38Feature b7812) = true := by
  rw [baseline7812, Bool.true_or]

def b7813 : Bucket := ([5292, 392, 1477], [[7, 7, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7813 : b7813.2.all (fun w => decide (numericShortKey w = b7813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7813 : (mixedCheck b7813 || distinguishes numericPairs b7813) = true := by
  rw [show mixedCheck b7813 = true from (numericMixedCheck_eq b7813).symm.trans (by decide +kernel : numericMixedCheck b7813 = true), Bool.true_or]

private theorem pass7813 : (mixedCheck b7813 || distinguishes numericPairs b7813 || distinguishes area38Feature b7813) = true := by
  rw [baseline7813, Bool.true_or]

def b7814 : Bucket := ([5292, 408, 1541], [[7, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7814 : b7814.2.all (fun w => decide (numericShortKey w = b7814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7814 : (mixedCheck b7814 || distinguishes numericPairs b7814) = true := by
  rw [show mixedCheck b7814 = true from (numericMixedCheck_eq b7814).symm.trans (by decide +kernel : numericMixedCheck b7814 = true), Bool.true_or]

private theorem pass7814 : (mixedCheck b7814 || distinguishes numericPairs b7814 || distinguishes area38Feature b7814) = true := by
  rw [baseline7814, Bool.true_or]

def b7815 : Bucket := ([5293, 383, 1428], [[7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7815 : b7815.2.all (fun w => decide (numericShortKey w = b7815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7815 : (mixedCheck b7815 || distinguishes numericPairs b7815) = true := by
  rw [show mixedCheck b7815 = true from (numericMixedCheck_eq b7815).symm.trans (by decide +kernel : numericMixedCheck b7815 = true), Bool.true_or]

private theorem pass7815 : (mixedCheck b7815 || distinguishes numericPairs b7815 || distinguishes area38Feature b7815) = true := by
  rw [baseline7815, Bool.true_or]

def b7816 : Bucket := ([5294, 392, 1453], [[7, 7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7816 : b7816.2.all (fun w => decide (numericShortKey w = b7816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7816 : (mixedCheck b7816 || distinguishes numericPairs b7816) = true := by
  rw [show mixedCheck b7816 = true from (numericMixedCheck_eq b7816).symm.trans (by decide +kernel : numericMixedCheck b7816 = true), Bool.true_or]

private theorem pass7816 : (mixedCheck b7816 || distinguishes numericPairs b7816 || distinguishes area38Feature b7816) = true := by
  rw [baseline7816, Bool.true_or]

def b7817 : Bucket := ([5294, 409, 1596], [[8, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7817 : b7817.2.all (fun w => decide (numericShortKey w = b7817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7817 : (mixedCheck b7817 || distinguishes numericPairs b7817) = true := by
  rw [show mixedCheck b7817 = true from (numericMixedCheck_eq b7817).symm.trans (by decide +kernel : numericMixedCheck b7817 = true), Bool.true_or]

private theorem pass7817 : (mixedCheck b7817 || distinguishes numericPairs b7817 || distinguishes area38Feature b7817) = true := by
  rw [baseline7817, Bool.true_or]

def b7818 : Bucket := ([5294, 412, 1605], [[8, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7818 : b7818.2.all (fun w => decide (numericShortKey w = b7818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7818 : (mixedCheck b7818 || distinguishes numericPairs b7818) = true := by
  rw [show mixedCheck b7818 = true from (numericMixedCheck_eq b7818).symm.trans (by decide +kernel : numericMixedCheck b7818 = true), Bool.true_or]

private theorem pass7818 : (mixedCheck b7818 || distinguishes numericPairs b7818 || distinguishes area38Feature b7818) = true := by
  rw [baseline7818, Bool.true_or]

def b7819 : Bucket := ([5295, 384, 1418], [[8, 8, 8, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs7819 : b7819.2.all (fun w => decide (numericShortKey w = b7819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7819 : (mixedCheck b7819 || distinguishes numericPairs b7819) = true := by
  rw [show mixedCheck b7819 = true from (numericMixedCheck_eq b7819).symm.trans (by decide +kernel : numericMixedCheck b7819 = true), Bool.true_or]

private theorem pass7819 : (mixedCheck b7819 || distinguishes numericPairs b7819 || distinguishes area38Feature b7819) = true := by
  rw [baseline7819, Bool.true_or]

def b7820 : Bucket := ([5295, 429, 1744], [[13, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7820 : b7820.2.all (fun w => decide (numericShortKey w = b7820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7820 : (mixedCheck b7820 || distinguishes numericPairs b7820) = true := by
  rw [show mixedCheck b7820 = true from (numericMixedCheck_eq b7820).symm.trans (by decide +kernel : numericMixedCheck b7820 = true), Bool.true_or]

private theorem pass7820 : (mixedCheck b7820 || distinguishes numericPairs b7820 || distinguishes area38Feature b7820) = true := by
  rw [baseline7820, Bool.true_or]

def b7821 : Bucket := ([5296, 403, 1588], [[11, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1], [11, 8, 7, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7821 : b7821.2.all (fun w => decide (numericShortKey w = b7821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7821 : (mixedCheck b7821 || distinguishes numericPairs b7821) = true := by
  rw [show mixedCheck b7821 = true from (numericMixedCheck_eq b7821).symm.trans (by decide +kernel : numericMixedCheck b7821 = true), Bool.true_or]

private theorem pass7821 : (mixedCheck b7821 || distinguishes numericPairs b7821 || distinguishes area38Feature b7821) = true := by
  rw [baseline7821, Bool.true_or]

def b7822 : Bucket := ([5298, 393, 1440], [[9, 9, 4, 3, 3, 3, 3, 2, 2], [9, 9, 7, 3, 2, 2, 2, 2, 2]])

private theorem hs7822 : b7822.2.all (fun w => decide (numericShortKey w = b7822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7822 : (mixedCheck b7822 || distinguishes numericPairs b7822) = true := by
  rw [show mixedCheck b7822 = true from (numericMixedCheck_eq b7822).symm.trans (by decide +kernel : numericMixedCheck b7822 = true), Bool.true_or]

private theorem pass7822 : (mixedCheck b7822 || distinguishes numericPairs b7822 || distinguishes area38Feature b7822) = true := by
  rw [baseline7822, Bool.true_or]

def b7823 : Bucket := ([5298, 394, 1468], [[6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7823 : b7823.2.all (fun w => decide (numericShortKey w = b7823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7823 : (mixedCheck b7823 || distinguishes numericPairs b7823) = true := by
  rw [show mixedCheck b7823 = true from (numericMixedCheck_eq b7823).symm.trans (by decide +kernel : numericMixedCheck b7823 = true), Bool.true_or]

private theorem pass7823 : (mixedCheck b7823 || distinguishes numericPairs b7823 || distinguishes area38Feature b7823) = true := by
  rw [baseline7823, Bool.true_or]

def b7824 : Bucket := ([5298, 429, 1716], [[14, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [14, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7824 : b7824.2.all (fun w => decide (numericShortKey w = b7824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7824 : (mixedCheck b7824 || distinguishes numericPairs b7824) = true := by
  rw [show mixedCheck b7824 = true from (numericMixedCheck_eq b7824).symm.trans (by decide +kernel : numericMixedCheck b7824 = true), Bool.true_or]

private theorem pass7824 : (mixedCheck b7824 || distinguishes numericPairs b7824 || distinguishes area38Feature b7824) = true := by
  rw [baseline7824, Bool.true_or]

def b7825 : Bucket := ([5300, 390, 1437], [[7, 7, 7, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7825 : b7825.2.all (fun w => decide (numericShortKey w = b7825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7825 : (mixedCheck b7825 || distinguishes numericPairs b7825) = true := by
  rw [show mixedCheck b7825 = true from (numericMixedCheck_eq b7825).symm.trans (by decide +kernel : numericMixedCheck b7825 = true), Bool.true_or]

private theorem pass7825 : (mixedCheck b7825 || distinguishes numericPairs b7825 || distinguishes area38Feature b7825) = true := by
  rw [baseline7825, Bool.true_or]

def b7826 : Bucket := ([5301, 390, 1436], [[8, 8, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs7826 : b7826.2.all (fun w => decide (numericShortKey w = b7826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7826 : (mixedCheck b7826 || distinguishes numericPairs b7826) = true := by
  rw [show mixedCheck b7826 = true from (numericMixedCheck_eq b7826).symm.trans (by decide +kernel : numericMixedCheck b7826 = true), Bool.true_or]

private theorem pass7826 : (mixedCheck b7826 || distinguishes numericPairs b7826 || distinguishes area38Feature b7826) = true := by
  rw [baseline7826, Bool.true_or]

def b7827 : Bucket := ([5301, 390, 1505], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7827 : b7827.2.all (fun w => decide (numericShortKey w = b7827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7827 : (mixedCheck b7827 || distinguishes numericPairs b7827) = true := by
  rw [show mixedCheck b7827 = true from (numericMixedCheck_eq b7827).symm.trans (by decide +kernel : numericMixedCheck b7827 = true), Bool.true_or]

private theorem pass7827 : (mixedCheck b7827 || distinguishes numericPairs b7827 || distinguishes area38Feature b7827) = true := by
  rw [baseline7827, Bool.true_or]

def b7828 : Bucket := ([5301, 399, 1492], [[7, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7828 : b7828.2.all (fun w => decide (numericShortKey w = b7828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7828 : (mixedCheck b7828 || distinguishes numericPairs b7828) = true := by
  rw [show mixedCheck b7828 = true from (numericMixedCheck_eq b7828).symm.trans (by decide +kernel : numericMixedCheck b7828 = true), Bool.true_or]

private theorem pass7828 : (mixedCheck b7828 || distinguishes numericPairs b7828 || distinguishes area38Feature b7828) = true := by
  rw [baseline7828, Bool.true_or]

def b7829 : Bucket := ([5301, 416, 1645], [[10, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7829 : b7829.2.all (fun w => decide (numericShortKey w = b7829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7829 : (mixedCheck b7829 || distinguishes numericPairs b7829) = true := by
  rw [show mixedCheck b7829 = true from (numericMixedCheck_eq b7829).symm.trans (by decide +kernel : numericMixedCheck b7829 = true), Bool.true_or]

private theorem pass7829 : (mixedCheck b7829 || distinguishes numericPairs b7829 || distinguishes area38Feature b7829) = true := by
  rw [baseline7829, Bool.true_or]

def b7830 : Bucket := ([5302, 405, 1560], [[9, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7830 : b7830.2.all (fun w => decide (numericShortKey w = b7830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7830 : (mixedCheck b7830 || distinguishes numericPairs b7830) = true := by
  rw [show mixedCheck b7830 = true from (numericMixedCheck_eq b7830).symm.trans (by decide +kernel : numericMixedCheck b7830 = true), Bool.true_or]

private theorem pass7830 : (mixedCheck b7830 || distinguishes numericPairs b7830 || distinguishes area38Feature b7830) = true := by
  rw [baseline7830, Bool.true_or]

def b7831 : Bucket := ([5302, 410, 1550], [[8, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7831 : b7831.2.all (fun w => decide (numericShortKey w = b7831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7831 : (mixedCheck b7831 || distinguishes numericPairs b7831) = true := by
  rw [show mixedCheck b7831 = true from (numericMixedCheck_eq b7831).symm.trans (by decide +kernel : numericMixedCheck b7831 = true), Bool.true_or]

private theorem pass7831 : (mixedCheck b7831 || distinguishes numericPairs b7831 || distinguishes area38Feature b7831) = true := by
  rw [baseline7831, Bool.true_or]

def b7832 : Bucket := ([5303, 396, 1540], [[9, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7832 : b7832.2.all (fun w => decide (numericShortKey w = b7832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7832 : (mixedCheck b7832 || distinguishes numericPairs b7832) = true := by
  rw [show mixedCheck b7832 = true from (numericMixedCheck_eq b7832).symm.trans (by decide +kernel : numericMixedCheck b7832 = true), Bool.true_or]

private theorem pass7832 : (mixedCheck b7832 || distinguishes numericPairs b7832 || distinguishes area38Feature b7832) = true := by
  rw [baseline7832, Bool.true_or]

def b7833 : Bucket := ([5303, 419, 1618], [[10, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7833 : b7833.2.all (fun w => decide (numericShortKey w = b7833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7833 : (mixedCheck b7833 || distinguishes numericPairs b7833) = true := by
  rw [show mixedCheck b7833 = true from (numericMixedCheck_eq b7833).symm.trans (by decide +kernel : numericMixedCheck b7833 = true), Bool.true_or]

private theorem pass7833 : (mixedCheck b7833 || distinguishes numericPairs b7833 || distinguishes area38Feature b7833) = true := by
  rw [baseline7833, Bool.true_or]

def b7834 : Bucket := ([5304, 373, 1349], [[8, 8, 8, 5, 4, 2, 1, 1, 1]])

private theorem hs7834 : b7834.2.all (fun w => decide (numericShortKey w = b7834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7834 : (mixedCheck b7834 || distinguishes numericPairs b7834) = true := by
  rw [show mixedCheck b7834 = true from (numericMixedCheck_eq b7834).symm.trans (by decide +kernel : numericMixedCheck b7834 = true), Bool.true_or]

private theorem pass7834 : (mixedCheck b7834 || distinguishes numericPairs b7834 || distinguishes area38Feature b7834) = true := by
  rw [baseline7834, Bool.true_or]

def b7835 : Bucket := ([5304, 417, 1606], [[10, 10, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7835 : b7835.2.all (fun w => decide (numericShortKey w = b7835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7835 : (mixedCheck b7835 || distinguishes numericPairs b7835) = true := by
  rw [show mixedCheck b7835 = true from (numericMixedCheck_eq b7835).symm.trans (by decide +kernel : numericMixedCheck b7835 = true), Bool.true_or]

private theorem pass7835 : (mixedCheck b7835 || distinguishes numericPairs b7835 || distinguishes area38Feature b7835) = true := by
  rw [baseline7835, Bool.true_or]

def b7836 : Bucket := ([5306, 393, 1505], [[9, 6, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7836 : b7836.2.all (fun w => decide (numericShortKey w = b7836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7836 : (mixedCheck b7836 || distinguishes numericPairs b7836) = true := by
  rw [show mixedCheck b7836 = true from (numericMixedCheck_eq b7836).symm.trans (by decide +kernel : numericMixedCheck b7836 = true), Bool.true_or]

private theorem pass7836 : (mixedCheck b7836 || distinguishes numericPairs b7836 || distinguishes area38Feature b7836) = true := by
  rw [baseline7836, Bool.true_or]

def b7837 : Bucket := ([5306, 416, 1650], [[10, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7837 : b7837.2.all (fun w => decide (numericShortKey w = b7837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7837 : (mixedCheck b7837 || distinguishes numericPairs b7837) = true := by
  rw [show mixedCheck b7837 = true from (numericMixedCheck_eq b7837).symm.trans (by decide +kernel : numericMixedCheck b7837 = true), Bool.true_or]

private theorem pass7837 : (mixedCheck b7837 || distinguishes numericPairs b7837 || distinguishes area38Feature b7837) = true := by
  rw [baseline7837, Bool.true_or]

def b7838 : Bucket := ([5306, 419, 1670], [[10, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7838 : b7838.2.all (fun w => decide (numericShortKey w = b7838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7838 : (mixedCheck b7838 || distinguishes numericPairs b7838) = true := by
  rw [show mixedCheck b7838 = true from (numericMixedCheck_eq b7838).symm.trans (by decide +kernel : numericMixedCheck b7838 = true), Bool.true_or]

private theorem pass7838 : (mixedCheck b7838 || distinguishes numericPairs b7838 || distinguishes area38Feature b7838) = true := by
  rw [baseline7838, Bool.true_or]

def b7839 : Bucket := ([5307, 363, 1284], [[8, 7, 6, 6, 4, 4, 2, 1]])

private theorem hs7839 : b7839.2.all (fun w => decide (numericShortKey w = b7839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7839 : (mixedCheck b7839 || distinguishes numericPairs b7839) = true := by
  rw [show mixedCheck b7839 = true from (numericMixedCheck_eq b7839).symm.trans (by decide +kernel : numericMixedCheck b7839 = true), Bool.true_or]

private theorem pass7839 : (mixedCheck b7839 || distinguishes numericPairs b7839 || distinguishes area38Feature b7839) = true := by
  rw [baseline7839, Bool.true_or]

def b7840 : Bucket := ([5307, 378, 1364], [[8, 8, 6, 5, 3, 3, 3, 2], [8, 8, 7, 4, 4, 3, 2, 2]])

private theorem hs7840 : b7840.2.all (fun w => decide (numericShortKey w = b7840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7840 : (mixedCheck b7840 || distinguishes numericPairs b7840) = true := by
  rw [show mixedCheck b7840 = true from (numericMixedCheck_eq b7840).symm.trans (by decide +kernel : numericMixedCheck b7840 = true), Bool.true_or]

private theorem pass7840 : (mixedCheck b7840 || distinguishes numericPairs b7840 || distinguishes area38Feature b7840) = true := by
  rw [baseline7840, Bool.true_or]

def b7841 : Bucket := ([5309, 421, 1694], [[12, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7841 : b7841.2.all (fun w => decide (numericShortKey w = b7841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7841 : (mixedCheck b7841 || distinguishes numericPairs b7841) = true := by
  rw [show mixedCheck b7841 = true from (numericMixedCheck_eq b7841).symm.trans (by decide +kernel : numericMixedCheck b7841 = true), Bool.true_or]

private theorem pass7841 : (mixedCheck b7841 || distinguishes numericPairs b7841 || distinguishes area38Feature b7841) = true := by
  rw [baseline7841, Bool.true_or]

def b7842 : Bucket := ([5309, 428, 1742], [[13, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7842 : b7842.2.all (fun w => decide (numericShortKey w = b7842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7842 : (mixedCheck b7842 || distinguishes numericPairs b7842) = true := by
  rw [show mixedCheck b7842 = true from (numericMixedCheck_eq b7842).symm.trans (by decide +kernel : numericMixedCheck b7842 = true), Bool.true_or]

private theorem pass7842 : (mixedCheck b7842 || distinguishes numericPairs b7842 || distinguishes area38Feature b7842) = true := by
  rw [baseline7842, Bool.true_or]

def b7843 : Bucket := ([5310, 381, 1404], [[6, 6, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7843 : b7843.2.all (fun w => decide (numericShortKey w = b7843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7843 : (mixedCheck b7843 || distinguishes numericPairs b7843) = true := by
  rw [show mixedCheck b7843 = true from (numericMixedCheck_eq b7843).symm.trans (by decide +kernel : numericMixedCheck b7843 = true), Bool.true_or]

private theorem pass7843 : (mixedCheck b7843 || distinguishes numericPairs b7843 || distinguishes area38Feature b7843) = true := by
  rw [baseline7843, Bool.true_or]

def b7844 : Bucket := ([5310, 399, 1499], [[7, 7, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7844 : b7844.2.all (fun w => decide (numericShortKey w = b7844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7844 : (mixedCheck b7844 || distinguishes numericPairs b7844) = true := by
  rw [show mixedCheck b7844 = true from (numericMixedCheck_eq b7844).symm.trans (by decide +kernel : numericMixedCheck b7844 = true), Bool.true_or]

private theorem pass7844 : (mixedCheck b7844 || distinguishes numericPairs b7844 || distinguishes area38Feature b7844) = true := by
  rw [baseline7844, Bool.true_or]

def b7845 : Bucket := ([5310, 400, 1531], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7845 : b7845.2.all (fun w => decide (numericShortKey w = b7845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7845 : (mixedCheck b7845 || distinguishes numericPairs b7845) = true := by
  rw [show mixedCheck b7845 = true from (numericMixedCheck_eq b7845).symm.trans (by decide +kernel : numericMixedCheck b7845 = true), Bool.true_or]

private theorem pass7845 : (mixedCheck b7845 || distinguishes numericPairs b7845 || distinguishes area38Feature b7845) = true := by
  rw [baseline7845, Bool.true_or]

def b7846 : Bucket := ([5310, 405, 1534], [[8, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7846 : b7846.2.all (fun w => decide (numericShortKey w = b7846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7846 : (mixedCheck b7846 || distinguishes numericPairs b7846) = true := by
  rw [show mixedCheck b7846 = true from (numericMixedCheck_eq b7846).symm.trans (by decide +kernel : numericMixedCheck b7846 = true), Bool.true_or]

private theorem pass7846 : (mixedCheck b7846 || distinguishes numericPairs b7846 || distinguishes area38Feature b7846) = true := by
  rw [baseline7846, Bool.true_or]

def b7847 : Bucket := ([5310, 413, 1596], [[9, 9, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7847 : b7847.2.all (fun w => decide (numericShortKey w = b7847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7847 : (mixedCheck b7847 || distinguishes numericPairs b7847) = true := by
  rw [show mixedCheck b7847 = true from (numericMixedCheck_eq b7847).symm.trans (by decide +kernel : numericMixedCheck b7847 = true), Bool.true_or]

private theorem pass7847 : (mixedCheck b7847 || distinguishes numericPairs b7847 || distinguishes area38Feature b7847) = true := by
  rw [baseline7847, Bool.true_or]

def b7848 : Bucket := ([5310, 416, 1595], [[9, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7848 : b7848.2.all (fun w => decide (numericShortKey w = b7848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7848 : (mixedCheck b7848 || distinguishes numericPairs b7848) = true := by
  rw [show mixedCheck b7848 = true from (numericMixedCheck_eq b7848).symm.trans (by decide +kernel : numericMixedCheck b7848 = true), Bool.true_or]

private theorem pass7848 : (mixedCheck b7848 || distinguishes numericPairs b7848 || distinguishes area38Feature b7848) = true := by
  rw [baseline7848, Bool.true_or]

def b7849 : Bucket := ([5311, 373, 1336], [[7, 6, 6, 6, 3, 3, 3, 2, 1, 1]])

private theorem hs7849 : b7849.2.all (fun w => decide (numericShortKey w = b7849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7849 : (mixedCheck b7849 || distinguishes numericPairs b7849) = true := by
  rw [show mixedCheck b7849 = true from (numericMixedCheck_eq b7849).symm.trans (by decide +kernel : numericMixedCheck b7849 = true), Bool.true_or]

private theorem pass7849 : (mixedCheck b7849 || distinguishes numericPairs b7849 || distinguishes area38Feature b7849) = true := by
  rw [baseline7849, Bool.true_or]

def b7850 : Bucket := ([5311, 397, 1520], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7850 : b7850.2.all (fun w => decide (numericShortKey w = b7850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7850 : (mixedCheck b7850 || distinguishes numericPairs b7850) = true := by
  rw [show mixedCheck b7850 = true from (numericMixedCheck_eq b7850).symm.trans (by decide +kernel : numericMixedCheck b7850 = true), Bool.true_or]

private theorem pass7850 : (mixedCheck b7850 || distinguishes numericPairs b7850 || distinguishes area38Feature b7850) = true := by
  rw [baseline7850, Bool.true_or]

def b7851 : Bucket := ([5311, 417, 1627], [[11, 9, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7851 : b7851.2.all (fun w => decide (numericShortKey w = b7851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7851 : (mixedCheck b7851 || distinguishes numericPairs b7851) = true := by
  rw [show mixedCheck b7851 = true from (numericMixedCheck_eq b7851).symm.trans (by decide +kernel : numericMixedCheck b7851 = true), Bool.true_or]

private theorem pass7851 : (mixedCheck b7851 || distinguishes numericPairs b7851 || distinguishes area38Feature b7851) = true := by
  rw [baseline7851, Bool.true_or]

def b7852 : Bucket := ([5311, 426, 1700], [[12, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7852 : b7852.2.all (fun w => decide (numericShortKey w = b7852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7852 : (mixedCheck b7852 || distinguishes numericPairs b7852) = true := by
  rw [show mixedCheck b7852 = true from (numericMixedCheck_eq b7852).symm.trans (by decide +kernel : numericMixedCheck b7852 = true), Bool.true_or]

private theorem pass7852 : (mixedCheck b7852 || distinguishes numericPairs b7852 || distinguishes area38Feature b7852) = true := by
  rw [baseline7852, Bool.true_or]

def b7853 : Bucket := ([5312, 375, 1367], [[7, 5, 5, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs7853 : b7853.2.all (fun w => decide (numericShortKey w = b7853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7853 : (mixedCheck b7853 || distinguishes numericPairs b7853) = true := by
  rw [show mixedCheck b7853 = true from (numericMixedCheck_eq b7853).symm.trans (by decide +kernel : numericMixedCheck b7853 = true), Bool.true_or]

private theorem pass7853 : (mixedCheck b7853 || distinguishes numericPairs b7853 || distinguishes area38Feature b7853) = true := by
  rw [baseline7853, Bool.true_or]

def b7854 : Bucket := ([5312, 384, 1417], [[9, 6, 6, 3, 3, 3, 3, 3, 2], [9, 9, 8, 3, 3, 3, 1, 1, 1]])

private theorem hs7854 : b7854.2.all (fun w => decide (numericShortKey w = b7854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7854 : (mixedCheck b7854 || distinguishes numericPairs b7854) = true := by
  rw [show mixedCheck b7854 = true from (numericMixedCheck_eq b7854).symm.trans (by decide +kernel : numericMixedCheck b7854 = true), Bool.true_or]

private theorem pass7854 : (mixedCheck b7854 || distinguishes numericPairs b7854 || distinguishes area38Feature b7854) = true := by
  rw [baseline7854, Bool.true_or]

def b7855 : Bucket := ([5312, 413, 1605], [[9, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7855 : b7855.2.all (fun w => decide (numericShortKey w = b7855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7855 : (mixedCheck b7855 || distinguishes numericPairs b7855) = true := by
  rw [show mixedCheck b7855 = true from (numericMixedCheck_eq b7855).symm.trans (by decide +kernel : numericMixedCheck b7855 = true), Bool.true_or]

private theorem pass7855 : (mixedCheck b7855 || distinguishes numericPairs b7855 || distinguishes area38Feature b7855) = true := by
  rw [baseline7855, Bool.true_or]

def b7856 : Bucket := ([5312, 425, 1676], [[11, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7856 : b7856.2.all (fun w => decide (numericShortKey w = b7856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7856 : (mixedCheck b7856 || distinguishes numericPairs b7856) = true := by
  rw [show mixedCheck b7856 = true from (numericMixedCheck_eq b7856).symm.trans (by decide +kernel : numericMixedCheck b7856 = true), Bool.true_or]

private theorem pass7856 : (mixedCheck b7856 || distinguishes numericPairs b7856 || distinguishes area38Feature b7856) = true := by
  rw [baseline7856, Bool.true_or]

def b7857 : Bucket := ([5313, 373, 1381], [[9, 5, 4, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs7857 : b7857.2.all (fun w => decide (numericShortKey w = b7857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7857 : (mixedCheck b7857 || distinguishes numericPairs b7857) = true := by
  rw [show mixedCheck b7857 = true from (numericMixedCheck_eq b7857).symm.trans (by decide +kernel : numericMixedCheck b7857 = true), Bool.true_or]

private theorem pass7857 : (mixedCheck b7857 || distinguishes numericPairs b7857 || distinguishes area38Feature b7857) = true := by
  rw [baseline7857, Bool.true_or]

def b7858 : Bucket := ([5313, 397, 1548], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7858 : b7858.2.all (fun w => decide (numericShortKey w = b7858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7858 : (mixedCheck b7858 || distinguishes numericPairs b7858) = true := by
  rw [show mixedCheck b7858 = true from (numericMixedCheck_eq b7858).symm.trans (by decide +kernel : numericMixedCheck b7858 = true), Bool.true_or]

private theorem pass7858 : (mixedCheck b7858 || distinguishes numericPairs b7858 || distinguishes area38Feature b7858) = true := by
  rw [baseline7858, Bool.true_or]

def b7859 : Bucket := ([5313, 414, 1660], [[11, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7859 : b7859.2.all (fun w => decide (numericShortKey w = b7859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7859 : (mixedCheck b7859 || distinguishes numericPairs b7859) = true := by
  rw [show mixedCheck b7859 = true from (numericMixedCheck_eq b7859).symm.trans (by decide +kernel : numericMixedCheck b7859 = true), Bool.true_or]

private theorem pass7859 : (mixedCheck b7859 || distinguishes numericPairs b7859 || distinguishes area38Feature b7859) = true := by
  rw [baseline7859, Bool.true_or]

def b7860 : Bucket := ([5314, 371, 1360], [[8, 6, 6, 6, 5, 3, 1, 1, 1, 1]])

private theorem hs7860 : b7860.2.all (fun w => decide (numericShortKey w = b7860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7860 : (mixedCheck b7860 || distinguishes numericPairs b7860) = true := by
  rw [show mixedCheck b7860 = true from (numericMixedCheck_eq b7860).symm.trans (by decide +kernel : numericMixedCheck b7860 = true), Bool.true_or]

private theorem pass7860 : (mixedCheck b7860 || distinguishes numericPairs b7860 || distinguishes area38Feature b7860) = true := by
  rw [baseline7860, Bool.true_or]

def b7861 : Bucket := ([5315, 375, 1358], [[8, 6, 6, 5, 5, 2, 2, 2, 2]])

private theorem hs7861 : b7861.2.all (fun w => decide (numericShortKey w = b7861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7861 : (mixedCheck b7861 || distinguishes numericPairs b7861) = true := by
  rw [show mixedCheck b7861 = true from (numericMixedCheck_eq b7861).symm.trans (by decide +kernel : numericMixedCheck b7861 = true), Bool.true_or]

private theorem pass7861 : (mixedCheck b7861 || distinguishes numericPairs b7861 || distinguishes area38Feature b7861) = true := by
  rw [baseline7861, Bool.true_or]

def b7862 : Bucket := ([5315, 390, 1469], [[6, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7862 : b7862.2.all (fun w => decide (numericShortKey w = b7862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7862 : (mixedCheck b7862 || distinguishes numericPairs b7862) = true := by
  rw [show mixedCheck b7862 = true from (numericMixedCheck_eq b7862).symm.trans (by decide +kernel : numericMixedCheck b7862 = true), Bool.true_or]

private theorem pass7862 : (mixedCheck b7862 || distinguishes numericPairs b7862 || distinguishes area38Feature b7862) = true := by
  rw [baseline7862, Bool.true_or]

def b7863 : Bucket := ([5315, 415, 1664], [[10, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7863 : b7863.2.all (fun w => decide (numericShortKey w = b7863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7863 : (mixedCheck b7863 || distinguishes numericPairs b7863) = true := by
  rw [show mixedCheck b7863 = true from (numericMixedCheck_eq b7863).symm.trans (by decide +kernel : numericMixedCheck b7863 = true), Bool.true_or]

private theorem pass7863 : (mixedCheck b7863 || distinguishes numericPairs b7863 || distinguishes area38Feature b7863) = true := by
  rw [baseline7863, Bool.true_or]

def b7864 : Bucket := ([5315, 418, 1622], [[9, 9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7864 : b7864.2.all (fun w => decide (numericShortKey w = b7864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7864 : (mixedCheck b7864 || distinguishes numericPairs b7864) = true := by
  rw [show mixedCheck b7864 = true from (numericMixedCheck_eq b7864).symm.trans (by decide +kernel : numericMixedCheck b7864 = true), Bool.true_or]

private theorem pass7864 : (mixedCheck b7864 || distinguishes numericPairs b7864 || distinguishes area38Feature b7864) = true := by
  rw [baseline7864, Bool.true_or]

def b7865 : Bucket := ([5316, 373, 1364], [[9, 7, 4, 4, 4, 4, 4, 1, 1], [9, 7, 7, 7, 2, 2, 2, 1, 1]])

private theorem hs7865 : b7865.2.all (fun w => decide (numericShortKey w = b7865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7865 : (mixedCheck b7865 || distinguishes numericPairs b7865) = true := by
  rw [show mixedCheck b7865 = true from (numericMixedCheck_eq b7865).symm.trans (by decide +kernel : numericMixedCheck b7865 = true), Bool.true_or]

private theorem pass7865 : (mixedCheck b7865 || distinguishes numericPairs b7865 || distinguishes area38Feature b7865) = true := by
  rw [baseline7865, Bool.true_or]

def b7866 : Bucket := ([5316, 387, 1447], [[8, 8, 7, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7866 : b7866.2.all (fun w => decide (numericShortKey w = b7866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7866 : (mixedCheck b7866 || distinguishes numericPairs b7866) = true := by
  rw [show mixedCheck b7866 = true from (numericMixedCheck_eq b7866).symm.trans (by decide +kernel : numericMixedCheck b7866 = true), Bool.true_or]

private theorem pass7866 : (mixedCheck b7866 || distinguishes numericPairs b7866 || distinguishes area38Feature b7866) = true := by
  rw [baseline7866, Bool.true_or]

def b7867 : Bucket := ([5317, 408, 1571], [[8, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7867 : b7867.2.all (fun w => decide (numericShortKey w = b7867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7867 : (mixedCheck b7867 || distinguishes numericPairs b7867) = true := by
  rw [show mixedCheck b7867 = true from (numericMixedCheck_eq b7867).symm.trans (by decide +kernel : numericMixedCheck b7867 = true), Bool.true_or]

private theorem pass7867 : (mixedCheck b7867 || distinguishes numericPairs b7867 || distinguishes area38Feature b7867) = true := by
  rw [baseline7867, Bool.true_or]

def b7868 : Bucket := ([5318, 376, 1358], [[8, 6, 6, 6, 4, 2, 2, 2, 2]])

private theorem hs7868 : b7868.2.all (fun w => decide (numericShortKey w = b7868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7868 : (mixedCheck b7868 || distinguishes numericPairs b7868) = true := by
  rw [show mixedCheck b7868 = true from (numericMixedCheck_eq b7868).symm.trans (by decide +kernel : numericMixedCheck b7868 = true), Bool.true_or]

private theorem pass7868 : (mixedCheck b7868 || distinguishes numericPairs b7868 || distinguishes area38Feature b7868) = true := by
  rw [baseline7868, Bool.true_or]

def b7869 : Bucket := ([5318, 403, 1565], [[11, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1], [11, 10, 7, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7869 : b7869.2.all (fun w => decide (numericShortKey w = b7869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7869 : (mixedCheck b7869 || distinguishes numericPairs b7869) = true := by
  rw [show mixedCheck b7869 = true from (numericMixedCheck_eq b7869).symm.trans (by decide +kernel : numericMixedCheck b7869 = true), Bool.true_or]

private theorem pass7869 : (mixedCheck b7869 || distinguishes numericPairs b7869 || distinguishes area38Feature b7869) = true := by
  rw [baseline7869, Bool.true_or]

def b7870 : Bucket := ([5319, 425, 1675], [[11, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7870 : b7870.2.all (fun w => decide (numericShortKey w = b7870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7870 : (mixedCheck b7870 || distinguishes numericPairs b7870) = true := by
  rw [show mixedCheck b7870 = true from (numericMixedCheck_eq b7870).symm.trans (by decide +kernel : numericMixedCheck b7870 = true), Bool.true_or]

private theorem pass7870 : (mixedCheck b7870 || distinguishes numericPairs b7870 || distinguishes area38Feature b7870) = true := by
  rw [baseline7870, Bool.true_or]

def b7871 : Bucket := ([5320, 428, 1720], [[13, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7871 : b7871.2.all (fun w => decide (numericShortKey w = b7871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7871 : (mixedCheck b7871 || distinguishes numericPairs b7871) = true := by
  rw [show mixedCheck b7871 = true from (numericMixedCheck_eq b7871).symm.trans (by decide +kernel : numericMixedCheck b7871 = true), Bool.true_or]

private theorem pass7871 : (mixedCheck b7871 || distinguishes numericPairs b7871 || distinguishes area38Feature b7871) = true := by
  rw [baseline7871, Bool.true_or]

def b7872 : Bucket := ([5321, 363, 1301], [[7, 6, 5, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs7872 : b7872.2.all (fun w => decide (numericShortKey w = b7872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7872 : (mixedCheck b7872 || distinguishes numericPairs b7872) = true := by
  rw [show mixedCheck b7872 = true from (numericMixedCheck_eq b7872).symm.trans (by decide +kernel : numericMixedCheck b7872 = true), Bool.true_or]

private theorem pass7872 : (mixedCheck b7872 || distinguishes numericPairs b7872 || distinguishes area38Feature b7872) = true := by
  rw [baseline7872, Bool.true_or]

def b7873 : Bucket := ([5321, 383, 1410], [[7, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7873 : b7873.2.all (fun w => decide (numericShortKey w = b7873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7873 : (mixedCheck b7873 || distinguishes numericPairs b7873) = true := by
  rw [show mixedCheck b7873 = true from (numericMixedCheck_eq b7873).symm.trans (by decide +kernel : numericMixedCheck b7873 = true), Bool.true_or]

private theorem pass7873 : (mixedCheck b7873 || distinguishes numericPairs b7873 || distinguishes area38Feature b7873) = true := by
  rw [baseline7873, Bool.true_or]

def b7874 : Bucket := ([5321, 424, 1685], [[12, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7874 : b7874.2.all (fun w => decide (numericShortKey w = b7874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7874 : (mixedCheck b7874 || distinguishes numericPairs b7874) = true := by
  rw [show mixedCheck b7874 = true from (numericMixedCheck_eq b7874).symm.trans (by decide +kernel : numericMixedCheck b7874 = true), Bool.true_or]

private theorem pass7874 : (mixedCheck b7874 || distinguishes numericPairs b7874 || distinguishes area38Feature b7874) = true := by
  rw [baseline7874, Bool.true_or]

def b7875 : Bucket := ([5322, 371, 1371], [[8, 5, 4, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs7875 : b7875.2.all (fun w => decide (numericShortKey w = b7875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7875 : (mixedCheck b7875 || distinguishes numericPairs b7875) = true := by
  rw [show mixedCheck b7875 = true from (numericMixedCheck_eq b7875).symm.trans (by decide +kernel : numericMixedCheck b7875 = true), Bool.true_or]

private theorem pass7875 : (mixedCheck b7875 || distinguishes numericPairs b7875 || distinguishes area38Feature b7875) = true := by
  rw [baseline7875, Bool.true_or]

def b7876 : Bucket := ([5322, 378, 1404], [[9, 5, 5, 4, 4, 4, 3, 2, 2], [9, 9, 7, 6, 3, 1, 1, 1, 1]])

private theorem hs7876 : b7876.2.all (fun w => decide (numericShortKey w = b7876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7876 : (mixedCheck b7876 || distinguishes numericPairs b7876) = true := by
  rw [show mixedCheck b7876 = true from (numericMixedCheck_eq b7876).symm.trans (by decide +kernel : numericMixedCheck b7876 = true), Bool.true_or]

private theorem pass7876 : (mixedCheck b7876 || distinguishes numericPairs b7876 || distinguishes area38Feature b7876) = true := by
  rw [baseline7876, Bool.true_or]

def b7877 : Bucket := ([5322, 417, 1666], [[11, 8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7877 : b7877.2.all (fun w => decide (numericShortKey w = b7877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7877 : (mixedCheck b7877 || distinguishes numericPairs b7877) = true := by
  rw [show mixedCheck b7877 = true from (numericMixedCheck_eq b7877).symm.trans (by decide +kernel : numericMixedCheck b7877 = true), Bool.true_or]

private theorem pass7877 : (mixedCheck b7877 || distinguishes numericPairs b7877 || distinguishes area38Feature b7877) = true := by
  rw [baseline7877, Bool.true_or]

def b7878 : Bucket := ([5324, 376, 1355], [[7, 7, 6, 5, 4, 3, 2, 2, 2]])

private theorem hs7878 : b7878.2.all (fun w => decide (numericShortKey w = b7878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7878 : (mixedCheck b7878 || distinguishes numericPairs b7878) = true := by
  rw [show mixedCheck b7878 = true from (numericMixedCheck_eq b7878).symm.trans (by decide +kernel : numericMixedCheck b7878 = true), Bool.true_or]

private theorem pass7878 : (mixedCheck b7878 || distinguishes numericPairs b7878 || distinguishes area38Feature b7878) = true := by
  rw [baseline7878, Bool.true_or]

def b7879 : Bucket := ([5324, 395, 1538], [[9, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7879 : b7879.2.all (fun w => decide (numericShortKey w = b7879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7879 : (mixedCheck b7879 || distinguishes numericPairs b7879) = true := by
  rw [show mixedCheck b7879 = true from (numericMixedCheck_eq b7879).symm.trans (by decide +kernel : numericMixedCheck b7879 = true), Bool.true_or]

private theorem pass7879 : (mixedCheck b7879 || distinguishes numericPairs b7879 || distinguishes area38Feature b7879) = true := by
  rw [baseline7879, Bool.true_or]

def b7880 : Bucket := ([5325, 374, 1360], [[8, 6, 5, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs7880 : b7880.2.all (fun w => decide (numericShortKey w = b7880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7880 : (mixedCheck b7880 || distinguishes numericPairs b7880) = true := by
  rw [show mixedCheck b7880 = true from (numericMixedCheck_eq b7880).symm.trans (by decide +kernel : numericMixedCheck b7880 = true), Bool.true_or]

private theorem pass7880 : (mixedCheck b7880 || distinguishes numericPairs b7880 || distinguishes area38Feature b7880) = true := by
  rw [baseline7880, Bool.true_or]

def b7881 : Bucket := ([5325, 393, 1448], [[8, 8, 8, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7881 : b7881.2.all (fun w => decide (numericShortKey w = b7881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7881 : (mixedCheck b7881 || distinguishes numericPairs b7881) = true := by
  rw [show mixedCheck b7881 = true from (numericMixedCheck_eq b7881).symm.trans (by decide +kernel : numericMixedCheck b7881 = true), Bool.true_or]

private theorem pass7881 : (mixedCheck b7881 || distinguishes numericPairs b7881 || distinguishes area38Feature b7881) = true := by
  rw [baseline7881, Bool.true_or]

def b7882 : Bucket := ([5325, 417, 1672], [[10, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7882 : b7882.2.all (fun w => decide (numericShortKey w = b7882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7882 : (mixedCheck b7882 || distinguishes numericPairs b7882) = true := by
  rw [show mixedCheck b7882 = true from (numericMixedCheck_eq b7882).symm.trans (by decide +kernel : numericMixedCheck b7882 = true), Bool.true_or]

private theorem pass7882 : (mixedCheck b7882 || distinguishes numericPairs b7882 || distinguishes area38Feature b7882) = true := by
  rw [baseline7882, Bool.true_or]

def b7883 : Bucket := ([5325, 427, 1702], [[12, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7883 : b7883.2.all (fun w => decide (numericShortKey w = b7883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7883 : (mixedCheck b7883 || distinguishes numericPairs b7883) = true := by
  rw [show mixedCheck b7883 = true from (numericMixedCheck_eq b7883).symm.trans (by decide +kernel : numericMixedCheck b7883 = true), Bool.true_or]

private theorem pass7883 : (mixedCheck b7883 || distinguishes numericPairs b7883 || distinguishes area38Feature b7883) = true := by
  rw [baseline7883, Bool.true_or]

def b7884 : Bucket := ([5326, 371, 1364], [[8, 6, 6, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs7884 : b7884.2.all (fun w => decide (numericShortKey w = b7884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7884 : (mixedCheck b7884 || distinguishes numericPairs b7884) = true := by
  rw [show mixedCheck b7884 = true from (numericMixedCheck_eq b7884).symm.trans (by decide +kernel : numericMixedCheck b7884 = true), Bool.true_or]

private theorem pass7884 : (mixedCheck b7884 || distinguishes numericPairs b7884 || distinguishes area38Feature b7884) = true := by
  rw [baseline7884, Bool.true_or]

def b7885 : Bucket := ([5326, 414, 1628], [[11, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7885 : b7885.2.all (fun w => decide (numericShortKey w = b7885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7885 : (mixedCheck b7885 || distinguishes numericPairs b7885) = true := by
  rw [show mixedCheck b7885 = true from (numericMixedCheck_eq b7885).symm.trans (by decide +kernel : numericMixedCheck b7885 = true), Bool.true_or]

private theorem pass7885 : (mixedCheck b7885 || distinguishes numericPairs b7885 || distinguishes area38Feature b7885) = true := by
  rw [baseline7885, Bool.true_or]

def b7886 : Bucket := ([5328, 378, 1377], [[7, 6, 6, 6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7886 : b7886.2.all (fun w => decide (numericShortKey w = b7886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7886 : (mixedCheck b7886 || distinguishes numericPairs b7886) = true := by
  rw [show mixedCheck b7886 = true from (numericMixedCheck_eq b7886).symm.trans (by decide +kernel : numericMixedCheck b7886 = true), Bool.true_or]

private theorem pass7886 : (mixedCheck b7886 || distinguishes numericPairs b7886 || distinguishes area38Feature b7886) = true := by
  rw [baseline7886, Bool.true_or]

def b7887 : Bucket := ([5328, 382, 1407], [[6, 6, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs7887 : b7887.2.all (fun w => decide (numericShortKey w = b7887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7887 : (mixedCheck b7887 || distinguishes numericPairs b7887) = true := by
  rw [show mixedCheck b7887 = true from (numericMixedCheck_eq b7887).symm.trans (by decide +kernel : numericMixedCheck b7887 = true), Bool.true_or]

private theorem pass7887 : (mixedCheck b7887 || distinguishes numericPairs b7887 || distinguishes area38Feature b7887) = true := by
  rw [baseline7887, Bool.true_or]

def b7888 : Bucket := ([5328, 403, 1536], [[7, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7888 : b7888.2.all (fun w => decide (numericShortKey w = b7888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7888 : (mixedCheck b7888 || distinguishes numericPairs b7888) = true := by
  rw [show mixedCheck b7888 = true from (numericMixedCheck_eq b7888).symm.trans (by decide +kernel : numericMixedCheck b7888 = true), Bool.true_or]

private theorem pass7888 : (mixedCheck b7888 || distinguishes numericPairs b7888 || distinguishes area38Feature b7888) = true := by
  rw [baseline7888, Bool.true_or]

def b7889 : Bucket := ([5329, 392, 1467], [[7, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7889 : b7889.2.all (fun w => decide (numericShortKey w = b7889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7889 : (mixedCheck b7889 || distinguishes numericPairs b7889) = true := by
  rw [show mixedCheck b7889 = true from (numericMixedCheck_eq b7889).symm.trans (by decide +kernel : numericMixedCheck b7889 = true), Bool.true_or]

private theorem pass7889 : (mixedCheck b7889 || distinguishes numericPairs b7889 || distinguishes area38Feature b7889) = true := by
  rw [baseline7889, Bool.true_or]

def b7890 : Bucket := ([5330, 376, 1387], [[9, 5, 4, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs7890 : b7890.2.all (fun w => decide (numericShortKey w = b7890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7890 : (mixedCheck b7890 || distinguishes numericPairs b7890) = true := by
  rw [show mixedCheck b7890 = true from (numericMixedCheck_eq b7890).symm.trans (by decide +kernel : numericMixedCheck b7890 = true), Bool.true_or]

private theorem pass7890 : (mixedCheck b7890 || distinguishes numericPairs b7890 || distinguishes area38Feature b7890) = true := by
  rw [baseline7890, Bool.true_or]

def b7891 : Bucket := ([5330, 378, 1388], [[7, 6, 5, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs7891 : b7891.2.all (fun w => decide (numericShortKey w = b7891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7891 : (mixedCheck b7891 || distinguishes numericPairs b7891) = true := by
  rw [show mixedCheck b7891 = true from (numericMixedCheck_eq b7891).symm.trans (by decide +kernel : numericMixedCheck b7891 = true), Bool.true_or]

private theorem pass7891 : (mixedCheck b7891 || distinguishes numericPairs b7891 || distinguishes area38Feature b7891) = true := by
  rw [baseline7891, Bool.true_or]

def b7892 : Bucket := ([5330, 393, 1481], [[6, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7892 : b7892.2.all (fun w => decide (numericShortKey w = b7892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7892 : (mixedCheck b7892 || distinguishes numericPairs b7892) = true := by
  rw [show mixedCheck b7892 = true from (numericMixedCheck_eq b7892).symm.trans (by decide +kernel : numericMixedCheck b7892 = true), Bool.true_or]

private theorem pass7892 : (mixedCheck b7892 || distinguishes numericPairs b7892 || distinguishes area38Feature b7892) = true := by
  rw [baseline7892, Bool.true_or]

def b7893 : Bucket := ([5331, 407, 1586], [[8, 7, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7893 : b7893.2.all (fun w => decide (numericShortKey w = b7893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7893 : (mixedCheck b7893 || distinguishes numericPairs b7893) = true := by
  rw [show mixedCheck b7893 = true from (numericMixedCheck_eq b7893).symm.trans (by decide +kernel : numericMixedCheck b7893 = true), Bool.true_or]

private theorem pass7893 : (mixedCheck b7893 || distinguishes numericPairs b7893 || distinguishes area38Feature b7893) = true := by
  rw [baseline7893, Bool.true_or]

def b7894 : Bucket := ([5332, 371, 1359], [[9, 6, 4, 4, 4, 4, 4, 2, 1], [9, 8, 7, 7, 2, 2, 1, 1, 1]])

private theorem hs7894 : b7894.2.all (fun w => decide (numericShortKey w = b7894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7894 : (mixedCheck b7894 || distinguishes numericPairs b7894) = true := by
  rw [show mixedCheck b7894 = true from (numericMixedCheck_eq b7894).symm.trans (by decide +kernel : numericMixedCheck b7894 = true), Bool.true_or]

private theorem pass7894 : (mixedCheck b7894 || distinguishes numericPairs b7894 || distinguishes area38Feature b7894) = true := by
  rw [baseline7894, Bool.true_or]

def b7895 : Bucket := ([5332, 380, 1400], [[6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7895 : b7895.2.all (fun w => decide (numericShortKey w = b7895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7895 : (mixedCheck b7895 || distinguishes numericPairs b7895) = true := by
  rw [show mixedCheck b7895 = true from (numericMixedCheck_eq b7895).symm.trans (by decide +kernel : numericMixedCheck b7895 = true), Bool.true_or]

private theorem pass7895 : (mixedCheck b7895 || distinguishes numericPairs b7895 || distinguishes area38Feature b7895) = true := by
  rw [baseline7895, Bool.true_or]

def b7896 : Bucket := ([5332, 391, 1464], [[6, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7896 : b7896.2.all (fun w => decide (numericShortKey w = b7896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7896 : (mixedCheck b7896 || distinguishes numericPairs b7896) = true := by
  rw [show mixedCheck b7896 = true from (numericMixedCheck_eq b7896).symm.trans (by decide +kernel : numericMixedCheck b7896 = true), Bool.true_or]

private theorem pass7896 : (mixedCheck b7896 || distinguishes numericPairs b7896 || distinguishes area38Feature b7896) = true := by
  rw [baseline7896, Bool.true_or]

def b7897 : Bucket := ([5332, 395, 1473], [[7, 7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7897 : b7897.2.all (fun w => decide (numericShortKey w = b7897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7897 : (mixedCheck b7897 || distinguishes numericPairs b7897) = true := by
  rw [show mixedCheck b7897 = true from (numericMixedCheck_eq b7897).symm.trans (by decide +kernel : numericMixedCheck b7897 = true), Bool.true_or]

private theorem pass7897 : (mixedCheck b7897 || distinguishes numericPairs b7897 || distinguishes area38Feature b7897) = true := by
  rw [baseline7897, Bool.true_or]

def b7898 : Bucket := ([5332, 397, 1492], [[7, 7, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7898 : b7898.2.all (fun w => decide (numericShortKey w = b7898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7898 : (mixedCheck b7898 || distinguishes numericPairs b7898) = true := by
  rw [show mixedCheck b7898 = true from (numericMixedCheck_eq b7898).symm.trans (by decide +kernel : numericMixedCheck b7898 = true), Bool.true_or]

private theorem pass7898 : (mixedCheck b7898 || distinguishes numericPairs b7898 || distinguishes area38Feature b7898) = true := by
  rw [baseline7898, Bool.true_or]

def b7899 : Bucket := ([5333, 386, 1422], [[7, 7, 4, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs7899 : b7899.2.all (fun w => decide (numericShortKey w = b7899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7899 : (mixedCheck b7899 || distinguishes numericPairs b7899) = true := by
  rw [show mixedCheck b7899 = true from (numericMixedCheck_eq b7899).symm.trans (by decide +kernel : numericMixedCheck b7899 = true), Bool.true_or]

private theorem pass7899 : (mixedCheck b7899 || distinguishes numericPairs b7899 || distinguishes area38Feature b7899) = true := by
  rw [baseline7899, Bool.true_or]

def b7900 : Bucket := ([5333, 409, 1552], [[8, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7900 : b7900.2.all (fun w => decide (numericShortKey w = b7900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7900 : (mixedCheck b7900 || distinguishes numericPairs b7900) = true := by
  rw [show mixedCheck b7900 = true from (numericMixedCheck_eq b7900).symm.trans (by decide +kernel : numericMixedCheck b7900 = true), Bool.true_or]

private theorem pass7900 : (mixedCheck b7900 || distinguishes numericPairs b7900 || distinguishes area38Feature b7900) = true := by
  rw [baseline7900, Bool.true_or]

def b7901 : Bucket := ([5333, 409, 1604], [[11, 9, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7901 : b7901.2.all (fun w => decide (numericShortKey w = b7901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7901 : (mixedCheck b7901 || distinguishes numericPairs b7901) = true := by
  rw [show mixedCheck b7901 = true from (numericMixedCheck_eq b7901).symm.trans (by decide +kernel : numericMixedCheck b7901 = true), Bool.true_or]

private theorem pass7901 : (mixedCheck b7901 || distinguishes numericPairs b7901 || distinguishes area38Feature b7901) = true := by
  rw [baseline7901, Bool.true_or]

def b7902 : Bucket := ([5333, 416, 1614], [[10, 9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7902 : b7902.2.all (fun w => decide (numericShortKey w = b7902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7902 : (mixedCheck b7902 || distinguishes numericPairs b7902) = true := by
  rw [show mixedCheck b7902 = true from (numericMixedCheck_eq b7902).symm.trans (by decide +kernel : numericMixedCheck b7902 = true), Bool.true_or]

private theorem pass7902 : (mixedCheck b7902 || distinguishes numericPairs b7902 || distinguishes area38Feature b7902) = true := by
  rw [baseline7902, Bool.true_or]

def b7903 : Bucket := ([5333, 416, 1623], [[10, 10, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7903 : b7903.2.all (fun w => decide (numericShortKey w = b7903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7903 : (mixedCheck b7903 || distinguishes numericPairs b7903) = true := by
  rw [show mixedCheck b7903 = true from (numericMixedCheck_eq b7903).symm.trans (by decide +kernel : numericMixedCheck b7903 = true), Bool.true_or]

private theorem pass7903 : (mixedCheck b7903 || distinguishes numericPairs b7903 || distinguishes area38Feature b7903) = true := by
  rw [baseline7903, Bool.true_or]

def b7904 : Bucket := ([5334, 394, 1511], [[9, 6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7904 : b7904.2.all (fun w => decide (numericShortKey w = b7904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7904 : (mixedCheck b7904 || distinguishes numericPairs b7904) = true := by
  rw [show mixedCheck b7904 = true from (numericMixedCheck_eq b7904).symm.trans (by decide +kernel : numericMixedCheck b7904 = true), Bool.true_or]

private theorem pass7904 : (mixedCheck b7904 || distinguishes numericPairs b7904 || distinguishes area38Feature b7904) = true := by
  rw [baseline7904, Bool.true_or]

def b7905 : Bucket := ([5334, 423, 1666], [[11, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7905 : b7905.2.all (fun w => decide (numericShortKey w = b7905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7905 : (mixedCheck b7905 || distinguishes numericPairs b7905) = true := by
  rw [show mixedCheck b7905 = true from (numericMixedCheck_eq b7905).symm.trans (by decide +kernel : numericMixedCheck b7905 = true), Bool.true_or]

private theorem pass7905 : (mixedCheck b7905 || distinguishes numericPairs b7905 || distinguishes area38Feature b7905) = true := by
  rw [baseline7905, Bool.true_or]

def b7906 : Bucket := ([5335, 415, 1665], [[11, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7906 : b7906.2.all (fun w => decide (numericShortKey w = b7906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7906 : (mixedCheck b7906 || distinguishes numericPairs b7906) = true := by
  rw [show mixedCheck b7906 = true from (numericMixedCheck_eq b7906).symm.trans (by decide +kernel : numericMixedCheck b7906 = true), Bool.true_or]

private theorem pass7906 : (mixedCheck b7906 || distinguishes numericPairs b7906 || distinguishes area38Feature b7906) = true := by
  rw [baseline7906, Bool.true_or]

def b7907 : Bucket := ([5336, 390, 1418], [[8, 7, 7, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs7907 : b7907.2.all (fun w => decide (numericShortKey w = b7907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7907 : (mixedCheck b7907 || distinguishes numericPairs b7907) = true := by
  rw [show mixedCheck b7907 = true from (numericMixedCheck_eq b7907).symm.trans (by decide +kernel : numericMixedCheck b7907 = true), Bool.true_or]

private theorem pass7907 : (mixedCheck b7907 || distinguishes numericPairs b7907 || distinguishes area38Feature b7907) = true := by
  rw [baseline7907, Bool.true_or]

def b7908 : Bucket := ([5336, 418, 1624], [[9, 9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7908 : b7908.2.all (fun w => decide (numericShortKey w = b7908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7908 : (mixedCheck b7908 || distinguishes numericPairs b7908) = true := by
  rw [show mixedCheck b7908 = true from (numericMixedCheck_eq b7908).symm.trans (by decide +kernel : numericMixedCheck b7908 = true), Bool.true_or]

private theorem pass7908 : (mixedCheck b7908 || distinguishes numericPairs b7908 || distinguishes area38Feature b7908) = true := by
  rw [baseline7908, Bool.true_or]

def b7909 : Bucket := ([5338, 362, 1284], [[8, 7, 6, 5, 5, 4, 2, 1], [8, 7, 6, 6, 5, 3, 2, 1]])

private theorem hs7909 : b7909.2.all (fun w => decide (numericShortKey w = b7909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7909 : (mixedCheck b7909 || distinguishes numericPairs b7909) = true := by
  rw [show mixedCheck b7909 = true from (numericMixedCheck_eq b7909).symm.trans (by decide +kernel : numericMixedCheck b7909 = true), Bool.true_or]

private theorem pass7909 : (mixedCheck b7909 || distinguishes numericPairs b7909 || distinguishes area38Feature b7909) = true := by
  rw [baseline7909, Bool.true_or]

def b7910 : Bucket := ([5339, 373, 1345], [[7, 6, 5, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs7910 : b7910.2.all (fun w => decide (numericShortKey w = b7910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7910 : (mixedCheck b7910 || distinguishes numericPairs b7910) = true := by
  rw [show mixedCheck b7910 = true from (numericMixedCheck_eq b7910).symm.trans (by decide +kernel : numericMixedCheck b7910 = true), Bool.true_or]

private theorem pass7910 : (mixedCheck b7910 || distinguishes numericPairs b7910 || distinguishes area38Feature b7910) = true := by
  rw [baseline7910, Bool.true_or]

def b7911 : Bucket := ([5339, 375, 1371], [[7, 7, 6, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs7911 : b7911.2.all (fun w => decide (numericShortKey w = b7911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7911 : (mixedCheck b7911 || distinguishes numericPairs b7911) = true := by
  rw [show mixedCheck b7911 = true from (numericMixedCheck_eq b7911).symm.trans (by decide +kernel : numericMixedCheck b7911 = true), Bool.true_or]

private theorem pass7911 : (mixedCheck b7911 || distinguishes numericPairs b7911 || distinguishes area38Feature b7911) = true := by
  rw [baseline7911, Bool.true_or]

def b7912 : Bucket := ([5339, 396, 1490], [[8, 7, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7912 : b7912.2.all (fun w => decide (numericShortKey w = b7912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7912 : (mixedCheck b7912 || distinguishes numericPairs b7912) = true := by
  rw [show mixedCheck b7912 = true from (numericMixedCheck_eq b7912).symm.trans (by decide +kernel : numericMixedCheck b7912 = true), Bool.true_or]

private theorem pass7912 : (mixedCheck b7912 || distinguishes numericPairs b7912 || distinguishes area38Feature b7912) = true := by
  rw [baseline7912, Bool.true_or]

def b7913 : Bucket := ([5339, 405, 1523], [[7, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7913 : b7913.2.all (fun w => decide (numericShortKey w = b7913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7913 : (mixedCheck b7913 || distinguishes numericPairs b7913) = true := by
  rw [show mixedCheck b7913 = true from (numericMixedCheck_eq b7913).symm.trans (by decide +kernel : numericMixedCheck b7913 = true), Bool.true_or]

private theorem pass7913 : (mixedCheck b7913 || distinguishes numericPairs b7913 || distinguishes area38Feature b7913) = true := by
  rw [baseline7913, Bool.true_or]

def b7914 : Bucket := ([5339, 411, 1620], [[9, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7914 : b7914.2.all (fun w => decide (numericShortKey w = b7914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7914 : (mixedCheck b7914 || distinguishes numericPairs b7914) = true := by
  rw [show mixedCheck b7914 = true from (numericMixedCheck_eq b7914).symm.trans (by decide +kernel : numericMixedCheck b7914 = true), Bool.true_or]

private theorem pass7914 : (mixedCheck b7914 || distinguishes numericPairs b7914 || distinguishes area38Feature b7914) = true := by
  rw [baseline7914, Bool.true_or]

def b7915 : Bucket := ([5340, 415, 1641], [[10, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7915 : b7915.2.all (fun w => decide (numericShortKey w = b7915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7915 : (mixedCheck b7915 || distinguishes numericPairs b7915) = true := by
  rw [show mixedCheck b7915 = true from (numericMixedCheck_eq b7915).symm.trans (by decide +kernel : numericMixedCheck b7915 = true), Bool.true_or]

private theorem pass7915 : (mixedCheck b7915 || distinguishes numericPairs b7915 || distinguishes area38Feature b7915) = true := by
  rw [baseline7915, Bool.true_or]

def b7916 : Bucket := ([5341, 387, 1447], [[6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7916 : b7916.2.all (fun w => decide (numericShortKey w = b7916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7916 : (mixedCheck b7916 || distinguishes numericPairs b7916) = true := by
  rw [show mixedCheck b7916 = true from (numericMixedCheck_eq b7916).symm.trans (by decide +kernel : numericMixedCheck b7916 = true), Bool.true_or]

private theorem pass7916 : (mixedCheck b7916 || distinguishes numericPairs b7916 || distinguishes area38Feature b7916) = true := by
  rw [baseline7916, Bool.true_or]

def b7917 : Bucket := ([5341, 405, 1582], [[9, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7917 : b7917.2.all (fun w => decide (numericShortKey w = b7917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7917 : (mixedCheck b7917 || distinguishes numericPairs b7917) = true := by
  rw [show mixedCheck b7917 = true from (numericMixedCheck_eq b7917).symm.trans (by decide +kernel : numericMixedCheck b7917 = true), Bool.true_or]

private theorem pass7917 : (mixedCheck b7917 || distinguishes numericPairs b7917 || distinguishes area38Feature b7917) = true := by
  rw [baseline7917, Bool.true_or]

def b7918 : Bucket := ([5341, 430, 1718], [[13, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7918 : b7918.2.all (fun w => decide (numericShortKey w = b7918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7918 : (mixedCheck b7918 || distinguishes numericPairs b7918) = true := by
  rw [show mixedCheck b7918 = true from (numericMixedCheck_eq b7918).symm.trans (by decide +kernel : numericMixedCheck b7918 = true), Bool.true_or]

private theorem pass7918 : (mixedCheck b7918 || distinguishes numericPairs b7918 || distinguishes area38Feature b7918) = true := by
  rw [baseline7918, Bool.true_or]

def b7919 : Bucket := ([5342, 409, 1570], [[11, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7919 : b7919.2.all (fun w => decide (numericShortKey w = b7919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7919 : (mixedCheck b7919 || distinguishes numericPairs b7919) = true := by
  rw [show mixedCheck b7919 = true from (numericMixedCheck_eq b7919).symm.trans (by decide +kernel : numericMixedCheck b7919 = true), Bool.true_or]

private theorem pass7919 : (mixedCheck b7919 || distinguishes numericPairs b7919 || distinguishes area38Feature b7919) = true := by
  rw [baseline7919, Bool.true_or]

def b7920 : Bucket := ([5342, 430, 1729], [[13, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7920 : b7920.2.all (fun w => decide (numericShortKey w = b7920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7920 : (mixedCheck b7920 || distinguishes numericPairs b7920) = true := by
  rw [show mixedCheck b7920 = true from (numericMixedCheck_eq b7920).symm.trans (by decide +kernel : numericMixedCheck b7920 = true), Bool.true_or]

private theorem pass7920 : (mixedCheck b7920 || distinguishes numericPairs b7920 || distinguishes area38Feature b7920) = true := by
  rw [baseline7920, Bool.true_or]

def b7921 : Bucket := ([5343, 404, 1558], [[10, 8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7921 : b7921.2.all (fun w => decide (numericShortKey w = b7921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7921 : (mixedCheck b7921 || distinguishes numericPairs b7921) = true := by
  rw [show mixedCheck b7921 = true from (numericMixedCheck_eq b7921).symm.trans (by decide +kernel : numericMixedCheck b7921 = true), Bool.true_or]

private theorem pass7921 : (mixedCheck b7921 || distinguishes numericPairs b7921 || distinguishes area38Feature b7921) = true := by
  rw [baseline7921, Bool.true_or]

def b7922 : Bucket := ([5344, 369, 1333], [[7, 6, 6, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs7922 : b7922.2.all (fun w => decide (numericShortKey w = b7922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7922 : (mixedCheck b7922 || distinguishes numericPairs b7922) = true := by
  rw [show mixedCheck b7922 = true from (numericMixedCheck_eq b7922).symm.trans (by decide +kernel : numericMixedCheck b7922 = true), Bool.true_or]

private theorem pass7922 : (mixedCheck b7922 || distinguishes numericPairs b7922 || distinguishes area38Feature b7922) = true := by
  rw [baseline7922, Bool.true_or]

def b7923 : Bucket := ([5344, 413, 1612], [[8, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7923 : b7923.2.all (fun w => decide (numericShortKey w = b7923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7923 : (mixedCheck b7923 || distinguishes numericPairs b7923) = true := by
  rw [show mixedCheck b7923 = true from (numericMixedCheck_eq b7923).symm.trans (by decide +kernel : numericMixedCheck b7923 = true), Bool.true_or]

private theorem pass7923 : (mixedCheck b7923 || distinguishes numericPairs b7923 || distinguishes area38Feature b7923) = true := by
  rw [baseline7923, Bool.true_or]

def b7924 : Bucket := ([5344, 414, 1571], [[9, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7924 : b7924.2.all (fun w => decide (numericShortKey w = b7924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7924 : (mixedCheck b7924 || distinguishes numericPairs b7924) = true := by
  rw [show mixedCheck b7924 = true from (numericMixedCheck_eq b7924).symm.trans (by decide +kernel : numericMixedCheck b7924 = true), Bool.true_or]

private theorem pass7924 : (mixedCheck b7924 || distinguishes numericPairs b7924 || distinguishes area38Feature b7924) = true := by
  rw [baseline7924, Bool.true_or]

def b7925 : Bucket := ([5345, 374, 1394], [[9, 5, 5, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs7925 : b7925.2.all (fun w => decide (numericShortKey w = b7925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7925 : (mixedCheck b7925 || distinguishes numericPairs b7925) = true := by
  rw [show mixedCheck b7925 = true from (numericMixedCheck_eq b7925).symm.trans (by decide +kernel : numericMixedCheck b7925 = true), Bool.true_or]

private theorem pass7925 : (mixedCheck b7925 || distinguishes numericPairs b7925 || distinguishes area38Feature b7925) = true := by
  rw [baseline7925, Bool.true_or]

def b7926 : Bucket := ([5345, 394, 1532], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7926 : b7926.2.all (fun w => decide (numericShortKey w = b7926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7926 : (mixedCheck b7926 || distinguishes numericPairs b7926) = true := by
  rw [show mixedCheck b7926 = true from (numericMixedCheck_eq b7926).symm.trans (by decide +kernel : numericMixedCheck b7926 = true), Bool.true_or]

private theorem pass7926 : (mixedCheck b7926 || distinguishes numericPairs b7926 || distinguishes area38Feature b7926) = true := by
  rw [baseline7926, Bool.true_or]

def b7927 : Bucket := ([5345, 427, 1744], [[12, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7927 : b7927.2.all (fun w => decide (numericShortKey w = b7927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7927 : (mixedCheck b7927 || distinguishes numericPairs b7927) = true := by
  rw [show mixedCheck b7927 = true from (numericMixedCheck_eq b7927).symm.trans (by decide +kernel : numericMixedCheck b7927 = true), Bool.true_or]

private theorem pass7927 : (mixedCheck b7927 || distinguishes numericPairs b7927 || distinguishes area38Feature b7927) = true := by
  rw [baseline7927, Bool.true_or]

def b7928 : Bucket := ([5346, 373, 1341], [[7, 6, 6, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs7928 : b7928.2.all (fun w => decide (numericShortKey w = b7928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7928 : (mixedCheck b7928 || distinguishes numericPairs b7928) = true := by
  rw [show mixedCheck b7928 = true from (numericMixedCheck_eq b7928).symm.trans (by decide +kernel : numericMixedCheck b7928 = true), Bool.true_or]

private theorem pass7928 : (mixedCheck b7928 || distinguishes numericPairs b7928 || distinguishes area38Feature b7928) = true := by
  rw [baseline7928, Bool.true_or]

def b7929 : Bucket := ([5346, 396, 1504], [[8, 8, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7929 : b7929.2.all (fun w => decide (numericShortKey w = b7929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7929 : (mixedCheck b7929 || distinguishes numericPairs b7929) = true := by
  rw [show mixedCheck b7929 = true from (numericMixedCheck_eq b7929).symm.trans (by decide +kernel : numericMixedCheck b7929 = true), Bool.true_or]

private theorem pass7929 : (mixedCheck b7929 || distinguishes numericPairs b7929 || distinguishes area38Feature b7929) = true := by
  rw [baseline7929, Bool.true_or]

def b7930 : Bucket := ([5346, 426, 1714], [[11, 8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7930 : b7930.2.all (fun w => decide (numericShortKey w = b7930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7930 : (mixedCheck b7930 || distinguishes numericPairs b7930) = true := by
  rw [show mixedCheck b7930 = true from (numericMixedCheck_eq b7930).symm.trans (by decide +kernel : numericMixedCheck b7930 = true), Bool.true_or]

private theorem pass7930 : (mixedCheck b7930 || distinguishes numericPairs b7930 || distinguishes area38Feature b7930) = true := by
  rw [baseline7930, Bool.true_or]

def b7931 : Bucket := ([5348, 383, 1432], [[7, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7931 : b7931.2.all (fun w => decide (numericShortKey w = b7931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7931 : (mixedCheck b7931 || distinguishes numericPairs b7931) = true := by
  rw [show mixedCheck b7931 = true from (numericMixedCheck_eq b7931).symm.trans (by decide +kernel : numericMixedCheck b7931 = true), Bool.true_or]

private theorem pass7931 : (mixedCheck b7931 || distinguishes numericPairs b7931 || distinguishes area38Feature b7931) = true := by
  rw [baseline7931, Bool.true_or]

def b7932 : Bucket := ([5348, 398, 1527], [[9, 6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7932 : b7932.2.all (fun w => decide (numericShortKey w = b7932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7932 : (mixedCheck b7932 || distinguishes numericPairs b7932) = true := by
  rw [show mixedCheck b7932 = true from (numericMixedCheck_eq b7932).symm.trans (by decide +kernel : numericMixedCheck b7932 = true), Bool.true_or]

private theorem pass7932 : (mixedCheck b7932 || distinguishes numericPairs b7932 || distinguishes area38Feature b7932) = true := by
  rw [baseline7932, Bool.true_or]

def b7933 : Bucket := ([5349, 382, 1409], [[6, 6, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7933 : b7933.2.all (fun w => decide (numericShortKey w = b7933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7933 : (mixedCheck b7933 || distinguishes numericPairs b7933) = true := by
  rw [show mixedCheck b7933 = true from (numericMixedCheck_eq b7933).symm.trans (by decide +kernel : numericMixedCheck b7933 = true), Bool.true_or]

private theorem pass7933 : (mixedCheck b7933 || distinguishes numericPairs b7933 || distinguishes area38Feature b7933) = true := by
  rw [baseline7933, Bool.true_or]

def b7934 : Bucket := ([5349, 389, 1469], [[7, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7934 : b7934.2.all (fun w => decide (numericShortKey w = b7934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7934 : (mixedCheck b7934 || distinguishes numericPairs b7934) = true := by
  rw [show mixedCheck b7934 = true from (numericMixedCheck_eq b7934).symm.trans (by decide +kernel : numericMixedCheck b7934 = true), Bool.true_or]

private theorem pass7934 : (mixedCheck b7934 || distinguishes numericPairs b7934 || distinguishes area38Feature b7934) = true := by
  rw [baseline7934, Bool.true_or]

def b7935 : Bucket := ([5349, 405, 1585], [[8, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7935 : b7935.2.all (fun w => decide (numericShortKey w = b7935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7935 : (mixedCheck b7935 || distinguishes numericPairs b7935) = true := by
  rw [show mixedCheck b7935 = true from (numericMixedCheck_eq b7935).symm.trans (by decide +kernel : numericMixedCheck b7935 = true), Bool.true_or]

private theorem pass7935 : (mixedCheck b7935 || distinguishes numericPairs b7935 || distinguishes area38Feature b7935) = true := by
  rw [baseline7935, Bool.true_or]

def chunk61 : List Bucket := [b7808, b7809, b7810, b7811, b7812, b7813, b7814, b7815, b7816, b7817, b7818, b7819, b7820, b7821, b7822, b7823, b7824, b7825, b7826, b7827, b7828, b7829, b7830, b7831, b7832, b7833, b7834, b7835, b7836, b7837, b7838, b7839, b7840, b7841, b7842, b7843, b7844, b7845, b7846, b7847, b7848, b7849, b7850, b7851, b7852, b7853, b7854, b7855, b7856, b7857, b7858, b7859, b7860, b7861, b7862, b7863, b7864, b7865, b7866, b7867, b7868, b7869, b7870, b7871, b7872, b7873, b7874, b7875, b7876, b7877, b7878, b7879, b7880, b7881, b7882, b7883, b7884, b7885, b7886, b7887, b7888, b7889, b7890, b7891, b7892, b7893, b7894, b7895, b7896, b7897, b7898, b7899, b7900, b7901, b7902, b7903, b7904, b7905, b7906, b7907, b7908, b7909, b7910, b7911, b7912, b7913, b7914, b7915, b7916, b7917, b7918, b7919, b7920, b7921, b7922, b7923, b7924, b7925, b7926, b7927, b7928, b7929, b7930, b7931, b7932, b7933, b7934, b7935]

theorem chunk61_checks : chunk61.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk61, List.all_cons, List.all_nil, Bool.true_and, pass7808, pass7809, pass7810, pass7811, pass7812, pass7813, pass7814, pass7815, pass7816, pass7817, pass7818, pass7819, pass7820, pass7821, pass7822, pass7823, pass7824, pass7825, pass7826, pass7827, pass7828, pass7829, pass7830, pass7831, pass7832, pass7833, pass7834, pass7835, pass7836, pass7837, pass7838, pass7839, pass7840, pass7841, pass7842, pass7843, pass7844, pass7845, pass7846, pass7847, pass7848, pass7849, pass7850, pass7851, pass7852, pass7853, pass7854, pass7855, pass7856, pass7857, pass7858, pass7859, pass7860, pass7861, pass7862, pass7863, pass7864, pass7865, pass7866, pass7867, pass7868, pass7869, pass7870, pass7871, pass7872, pass7873, pass7874, pass7875, pass7876, pass7877, pass7878, pass7879, pass7880, pass7881, pass7882, pass7883, pass7884, pass7885, pass7886, pass7887, pass7888, pass7889, pass7890, pass7891, pass7892, pass7893, pass7894, pass7895, pass7896, pass7897, pass7898, pass7899, pass7900, pass7901, pass7902, pass7903, pass7904, pass7905, pass7906, pass7907, pass7908, pass7909, pass7910, pass7911, pass7912, pass7913, pass7914, pass7915, pass7916, pass7917, pass7918, pass7919, pass7920, pass7921, pass7922, pass7923, pass7924, pass7925, pass7926, pass7927, pass7928, pass7929, pass7930, pass7931, pass7932, pass7933, pass7934, pass7935]

theorem chunk61_keys : chunk61.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk61, List.all_cons, List.all_nil, Bool.true_and, hs7808, hs7809, hs7810, hs7811, hs7812, hs7813, hs7814, hs7815, hs7816, hs7817, hs7818, hs7819, hs7820, hs7821, hs7822, hs7823, hs7824, hs7825, hs7826, hs7827, hs7828, hs7829, hs7830, hs7831, hs7832, hs7833, hs7834, hs7835, hs7836, hs7837, hs7838, hs7839, hs7840, hs7841, hs7842, hs7843, hs7844, hs7845, hs7846, hs7847, hs7848, hs7849, hs7850, hs7851, hs7852, hs7853, hs7854, hs7855, hs7856, hs7857, hs7858, hs7859, hs7860, hs7861, hs7862, hs7863, hs7864, hs7865, hs7866, hs7867, hs7868, hs7869, hs7870, hs7871, hs7872, hs7873, hs7874, hs7875, hs7876, hs7877, hs7878, hs7879, hs7880, hs7881, hs7882, hs7883, hs7884, hs7885, hs7886, hs7887, hs7888, hs7889, hs7890, hs7891, hs7892, hs7893, hs7894, hs7895, hs7896, hs7897, hs7898, hs7899, hs7900, hs7901, hs7902, hs7903, hs7904, hs7905, hs7906, hs7907, hs7908, hs7909, hs7910, hs7911, hs7912, hs7913, hs7914, hs7915, hs7916, hs7917, hs7918, hs7919, hs7920, hs7921, hs7922, hs7923, hs7924, hs7925, hs7926, hs7927, hs7928, hs7929, hs7930, hs7931, hs7932, hs7933, hs7934, hs7935]

end AllDiagrams.NumericCompact38
