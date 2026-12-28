import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10880 : Bucket := ([6739, 426, 1798], [[11, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10880 : b10880.2.all (fun w => decide (numericShortKey w = b10880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10880 : (mixedCheck b10880 || distinguishes numericPairs b10880) = true := by
  rw [show mixedCheck b10880 = true from (numericMixedCheck_eq b10880).symm.trans (by decide +kernel : numericMixedCheck b10880 = true), Bool.true_or]

private theorem pass10880 : (mixedCheck b10880 || distinguishes numericPairs b10880 || distinguishes area38Feature b10880) = true := by
  rw [baseline10880, Bool.true_or]

def b10881 : Bucket := ([6741, 401, 1596], [[8, 8, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10881 : b10881.2.all (fun w => decide (numericShortKey w = b10881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10881 : (mixedCheck b10881 || distinguishes numericPairs b10881) = true := by
  rw [show mixedCheck b10881 = true from (numericMixedCheck_eq b10881).symm.trans (by decide +kernel : numericMixedCheck b10881 = true), Bool.true_or]

private theorem pass10881 : (mixedCheck b10881 || distinguishes numericPairs b10881 || distinguishes area38Feature b10881) = true := by
  rw [baseline10881, Bool.true_or]

def b10882 : Bucket := ([6741, 405, 1655], [[10, 7, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs10882 : b10882.2.all (fun w => decide (numericShortKey w = b10882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10882 : (mixedCheck b10882 || distinguishes numericPairs b10882) = true := by
  rw [show mixedCheck b10882 = true from (numericMixedCheck_eq b10882).symm.trans (by decide +kernel : numericMixedCheck b10882 = true), Bool.true_or]

private theorem pass10882 : (mixedCheck b10882 || distinguishes numericPairs b10882 || distinguishes area38Feature b10882) = true := by
  rw [baseline10882, Bool.true_or]

def b10883 : Bucket := ([6741, 411, 1661], [[10, 6, 6, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10883 : b10883.2.all (fun w => decide (numericShortKey w = b10883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10883 : (mixedCheck b10883 || distinguishes numericPairs b10883) = true := by
  rw [show mixedCheck b10883 = true from (numericMixedCheck_eq b10883).symm.trans (by decide +kernel : numericMixedCheck b10883 = true), Bool.true_or]

private theorem pass10883 : (mixedCheck b10883 || distinguishes numericPairs b10883 || distinguishes area38Feature b10883) = true := by
  rw [baseline10883, Bool.true_or]

def b10884 : Bucket := ([6742, 384, 1489], [[9, 6, 5, 4, 4, 4, 3, 2, 1], [9, 8, 7, 6, 3, 2, 1, 1, 1]])

private theorem hs10884 : b10884.2.all (fun w => decide (numericShortKey w = b10884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10884 : (mixedCheck b10884 || distinguishes numericPairs b10884) = true := by
  rw [show mixedCheck b10884 = true from (numericMixedCheck_eq b10884).symm.trans (by decide +kernel : numericMixedCheck b10884 = true), Bool.true_or]

private theorem pass10884 : (mixedCheck b10884 || distinguishes numericPairs b10884 || distinguishes area38Feature b10884) = true := by
  rw [baseline10884, Bool.true_or]

def b10885 : Bucket := ([6742, 395, 1549], [[7, 6, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10885 : b10885.2.all (fun w => decide (numericShortKey w = b10885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10885 : (mixedCheck b10885 || distinguishes numericPairs b10885) = true := by
  rw [show mixedCheck b10885 = true from (numericMixedCheck_eq b10885).symm.trans (by decide +kernel : numericMixedCheck b10885 = true), Bool.true_or]

private theorem pass10885 : (mixedCheck b10885 || distinguishes numericPairs b10885 || distinguishes area38Feature b10885) = true := by
  rw [baseline10885, Bool.true_or]

def b10886 : Bucket := ([6742, 410, 1676], [[10, 9, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs10886 : b10886.2.all (fun w => decide (numericShortKey w = b10886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10886 : (mixedCheck b10886 || distinguishes numericPairs b10886) = true := by
  rw [show mixedCheck b10886 = true from (numericMixedCheck_eq b10886).symm.trans (by decide +kernel : numericMixedCheck b10886 = true), Bool.true_or]

private theorem pass10886 : (mixedCheck b10886 || distinguishes numericPairs b10886 || distinguishes area38Feature b10886) = true := by
  rw [baseline10886, Bool.true_or]

def b10887 : Bucket := ([6742, 417, 1714], [[8, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10887 : b10887.2.all (fun w => decide (numericShortKey w = b10887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10887 : (mixedCheck b10887 || distinguishes numericPairs b10887) = true := by
  rw [show mixedCheck b10887 = true from (numericMixedCheck_eq b10887).symm.trans (by decide +kernel : numericMixedCheck b10887 = true), Bool.true_or]

private theorem pass10887 : (mixedCheck b10887 || distinguishes numericPairs b10887 || distinguishes area38Feature b10887) = true := by
  rw [baseline10887, Bool.true_or]

def b10888 : Bucket := ([6743, 401, 1593], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs10888 : b10888.2.all (fun w => decide (numericShortKey w = b10888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10888 : (mixedCheck b10888 || distinguishes numericPairs b10888) = true := by
  rw [show mixedCheck b10888 = true from (numericMixedCheck_eq b10888).symm.trans (by decide +kernel : numericMixedCheck b10888 = true), Bool.true_or]

private theorem pass10888 : (mixedCheck b10888 || distinguishes numericPairs b10888 || distinguishes area38Feature b10888) = true := by
  rw [baseline10888, Bool.true_or]

def b10889 : Bucket := ([6743, 413, 1663], [[9, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10889 : b10889.2.all (fun w => decide (numericShortKey w = b10889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10889 : (mixedCheck b10889 || distinguishes numericPairs b10889) = true := by
  rw [show mixedCheck b10889 = true from (numericMixedCheck_eq b10889).symm.trans (by decide +kernel : numericMixedCheck b10889 = true), Bool.true_or]

private theorem pass10889 : (mixedCheck b10889 || distinguishes numericPairs b10889 || distinguishes area38Feature b10889) = true := by
  rw [baseline10889, Bool.true_or]

def b10890 : Bucket := ([6744, 385, 1495], [[8, 7, 6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs10890 : b10890.2.all (fun w => decide (numericShortKey w = b10890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10890 : (mixedCheck b10890 || distinguishes numericPairs b10890) = true := by
  rw [show mixedCheck b10890 = true from (numericMixedCheck_eq b10890).symm.trans (by decide +kernel : numericMixedCheck b10890 = true), Bool.true_or]

private theorem pass10890 : (mixedCheck b10890 || distinguishes numericPairs b10890 || distinguishes area38Feature b10890) = true := by
  rw [baseline10890, Bool.true_or]

def b10891 : Bucket := ([6745, 392, 1549], [[9, 8, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs10891 : b10891.2.all (fun w => decide (numericShortKey w = b10891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10891 : (mixedCheck b10891 || distinguishes numericPairs b10891) = true := by
  rw [show mixedCheck b10891 = true from (numericMixedCheck_eq b10891).symm.trans (by decide +kernel : numericMixedCheck b10891 = true), Bool.true_or]

private theorem pass10891 : (mixedCheck b10891 || distinguishes numericPairs b10891 || distinguishes area38Feature b10891) = true := by
  rw [baseline10891, Bool.true_or]

def b10892 : Bucket := ([6745, 405, 1610], [[8, 8, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10892 : b10892.2.all (fun w => decide (numericShortKey w = b10892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10892 : (mixedCheck b10892 || distinguishes numericPairs b10892) = true := by
  rw [show mixedCheck b10892 = true from (numericMixedCheck_eq b10892).symm.trans (by decide +kernel : numericMixedCheck b10892 = true), Bool.true_or]

private theorem pass10892 : (mixedCheck b10892 || distinguishes numericPairs b10892 || distinguishes area38Feature b10892) = true := by
  rw [baseline10892, Bool.true_or]

def b10893 : Bucket := ([6746, 385, 1476], [[8, 7, 6, 4, 4, 3, 3, 2, 1]])

private theorem hs10893 : b10893.2.all (fun w => decide (numericShortKey w = b10893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10893 : (mixedCheck b10893 || distinguishes numericPairs b10893) = true := by
  rw [show mixedCheck b10893 = true from (numericMixedCheck_eq b10893).symm.trans (by decide +kernel : numericMixedCheck b10893 = true), Bool.true_or]

private theorem pass10893 : (mixedCheck b10893 || distinguishes numericPairs b10893 || distinguishes area38Feature b10893) = true := by
  rw [baseline10893, Bool.true_or]

def b10894 : Bucket := ([6746, 396, 1574], [[9, 8, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs10894 : b10894.2.all (fun w => decide (numericShortKey w = b10894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10894 : (mixedCheck b10894 || distinguishes numericPairs b10894) = true := by
  rw [show mixedCheck b10894 = true from (numericMixedCheck_eq b10894).symm.trans (by decide +kernel : numericMixedCheck b10894 = true), Bool.true_or]

private theorem pass10894 : (mixedCheck b10894 || distinguishes numericPairs b10894 || distinguishes area38Feature b10894) = true := by
  rw [baseline10894, Bool.true_or]

def b10895 : Bucket := ([6746, 397, 1575], [[8, 8, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10895 : b10895.2.all (fun w => decide (numericShortKey w = b10895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10895 : (mixedCheck b10895 || distinguishes numericPairs b10895) = true := by
  rw [show mixedCheck b10895 = true from (numericMixedCheck_eq b10895).symm.trans (by decide +kernel : numericMixedCheck b10895 = true), Bool.true_or]

private theorem pass10895 : (mixedCheck b10895 || distinguishes numericPairs b10895 || distinguishes area38Feature b10895) = true := by
  rw [baseline10895, Bool.true_or]

def b10896 : Bucket := ([6746, 411, 1650], [[8, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10896 : b10896.2.all (fun w => decide (numericShortKey w = b10896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10896 : (mixedCheck b10896 || distinguishes numericPairs b10896) = true := by
  rw [show mixedCheck b10896 = true from (numericMixedCheck_eq b10896).symm.trans (by decide +kernel : numericMixedCheck b10896 = true), Bool.true_or]

private theorem pass10896 : (mixedCheck b10896 || distinguishes numericPairs b10896 || distinguishes area38Feature b10896) = true := by
  rw [baseline10896, Bool.true_or]

def b10897 : Bucket := ([6747, 400, 1622], [[9, 5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10897 : b10897.2.all (fun w => decide (numericShortKey w = b10897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10897 : (mixedCheck b10897 || distinguishes numericPairs b10897) = true := by
  rw [show mixedCheck b10897 = true from (numericMixedCheck_eq b10897).symm.trans (by decide +kernel : numericMixedCheck b10897 = true), Bool.true_or]

private theorem pass10897 : (mixedCheck b10897 || distinguishes numericPairs b10897 || distinguishes area38Feature b10897) = true := by
  rw [baseline10897, Bool.true_or]

def b10898 : Bucket := ([6748, 393, 1539], [[9, 6, 6, 5, 3, 3, 2, 2, 2], [9, 9, 6, 4, 4, 3, 1, 1, 1]])

private theorem hs10898 : b10898.2.all (fun w => decide (numericShortKey w = b10898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10898 : (mixedCheck b10898 || distinguishes numericPairs b10898) = true := by
  rw [show mixedCheck b10898 = true from (numericMixedCheck_eq b10898).symm.trans (by decide +kernel : numericMixedCheck b10898 = true), Bool.true_or]

private theorem pass10898 : (mixedCheck b10898 || distinguishes numericPairs b10898 || distinguishes area38Feature b10898) = true := by
  rw [baseline10898, Bool.true_or]

def b10899 : Bucket := ([6748, 396, 1531], [[8, 7, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs10899 : b10899.2.all (fun w => decide (numericShortKey w = b10899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10899 : (mixedCheck b10899 || distinguishes numericPairs b10899) = true := by
  rw [show mixedCheck b10899 = true from (numericMixedCheck_eq b10899).symm.trans (by decide +kernel : numericMixedCheck b10899 = true), Bool.true_or]

private theorem pass10899 : (mixedCheck b10899 || distinguishes numericPairs b10899 || distinguishes area38Feature b10899) = true := by
  rw [baseline10899, Bool.true_or]

def b10900 : Bucket := ([6749, 406, 1633], [[8, 7, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10900 : b10900.2.all (fun w => decide (numericShortKey w = b10900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10900 : (mixedCheck b10900 || distinguishes numericPairs b10900) = true := by
  rw [show mixedCheck b10900 = true from (numericMixedCheck_eq b10900).symm.trans (by decide +kernel : numericMixedCheck b10900 = true), Bool.true_or]

private theorem pass10900 : (mixedCheck b10900 || distinguishes numericPairs b10900 || distinguishes area38Feature b10900) = true := by
  rw [baseline10900, Bool.true_or]

def b10901 : Bucket := ([6750, 405, 1632], [[9, 8, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10901 : b10901.2.all (fun w => decide (numericShortKey w = b10901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10901 : (mixedCheck b10901 || distinguishes numericPairs b10901) = true := by
  rw [show mixedCheck b10901 = true from (numericMixedCheck_eq b10901).symm.trans (by decide +kernel : numericMixedCheck b10901 = true), Bool.true_or]

private theorem pass10901 : (mixedCheck b10901 || distinguishes numericPairs b10901 || distinguishes area38Feature b10901) = true := by
  rw [baseline10901, Bool.true_or]

def b10902 : Bucket := ([6750, 428, 1808], [[11, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10902 : b10902.2.all (fun w => decide (numericShortKey w = b10902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10902 : (mixedCheck b10902 || distinguishes numericPairs b10902) = true := by
  rw [show mixedCheck b10902 = true from (numericMixedCheck_eq b10902).symm.trans (by decide +kernel : numericMixedCheck b10902 = true), Bool.true_or]

private theorem pass10902 : (mixedCheck b10902 || distinguishes numericPairs b10902 || distinguishes area38Feature b10902) = true := by
  rw [baseline10902, Bool.true_or]

def b10903 : Bucket := ([6751, 402, 1601], [[8, 8, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10903 : b10903.2.all (fun w => decide (numericShortKey w = b10903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10903 : (mixedCheck b10903 || distinguishes numericPairs b10903) = true := by
  rw [show mixedCheck b10903 = true from (numericMixedCheck_eq b10903).symm.trans (by decide +kernel : numericMixedCheck b10903 = true), Bool.true_or]

private theorem pass10903 : (mixedCheck b10903 || distinguishes numericPairs b10903 || distinguishes area38Feature b10903) = true := by
  rw [baseline10903, Bool.true_or]

def b10904 : Bucket := ([6751, 422, 1788], [[10, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10904 : b10904.2.all (fun w => decide (numericShortKey w = b10904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10904 : (mixedCheck b10904 || distinguishes numericPairs b10904) = true := by
  rw [show mixedCheck b10904 = true from (numericMixedCheck_eq b10904).symm.trans (by decide +kernel : numericMixedCheck b10904 = true), Bool.true_or]

private theorem pass10904 : (mixedCheck b10904 || distinguishes numericPairs b10904 || distinguishes area38Feature b10904) = true := by
  rw [baseline10904, Bool.true_or]

def b10905 : Bucket := ([6752, 383, 1479], [[8, 6, 5, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs10905 : b10905.2.all (fun w => decide (numericShortKey w = b10905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10905 : (mixedCheck b10905 || distinguishes numericPairs b10905) = true := by
  rw [show mixedCheck b10905 = true from (numericMixedCheck_eq b10905).symm.trans (by decide +kernel : numericMixedCheck b10905 = true), Bool.true_or]

private theorem pass10905 : (mixedCheck b10905 || distinguishes numericPairs b10905 || distinguishes area38Feature b10905) = true := by
  rw [baseline10905, Bool.true_or]

def b10906 : Bucket := ([6752, 385, 1495], [[8, 6, 6, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs10906 : b10906.2.all (fun w => decide (numericShortKey w = b10906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10906 : (mixedCheck b10906 || distinguishes numericPairs b10906) = true := by
  rw [show mixedCheck b10906 = true from (numericMixedCheck_eq b10906).symm.trans (by decide +kernel : numericMixedCheck b10906 = true), Bool.true_or]

private theorem pass10906 : (mixedCheck b10906 || distinguishes numericPairs b10906 || distinguishes area38Feature b10906) = true := by
  rw [baseline10906, Bool.true_or]

def b10907 : Bucket := ([6752, 403, 1603], [[8, 6, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10907 : b10907.2.all (fun w => decide (numericShortKey w = b10907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10907 : (mixedCheck b10907 || distinguishes numericPairs b10907) = true := by
  rw [show mixedCheck b10907 = true from (numericMixedCheck_eq b10907).symm.trans (by decide +kernel : numericMixedCheck b10907 = true), Bool.true_or]

private theorem pass10907 : (mixedCheck b10907 || distinguishes numericPairs b10907 || distinguishes area38Feature b10907) = true := by
  rw [baseline10907, Bool.true_or]

def b10908 : Bucket := ([6752, 406, 1642], [[10, 9, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10908 : b10908.2.all (fun w => decide (numericShortKey w = b10908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10908 : (mixedCheck b10908 || distinguishes numericPairs b10908) = true := by
  rw [show mixedCheck b10908 = true from (numericMixedCheck_eq b10908).symm.trans (by decide +kernel : numericMixedCheck b10908 = true), Bool.true_or]

private theorem pass10908 : (mixedCheck b10908 || distinguishes numericPairs b10908 || distinguishes area38Feature b10908) = true := by
  rw [baseline10908, Bool.true_or]

def b10909 : Bucket := ([6752, 420, 1730], [[9, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10909 : b10909.2.all (fun w => decide (numericShortKey w = b10909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10909 : (mixedCheck b10909 || distinguishes numericPairs b10909) = true := by
  rw [show mixedCheck b10909 = true from (numericMixedCheck_eq b10909).symm.trans (by decide +kernel : numericMixedCheck b10909 = true), Bool.true_or]

private theorem pass10909 : (mixedCheck b10909 || distinguishes numericPairs b10909 || distinguishes area38Feature b10909) = true := by
  rw [baseline10909, Bool.true_or]

def b10910 : Bucket := ([6753, 431, 1834], [[12, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10910 : b10910.2.all (fun w => decide (numericShortKey w = b10910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10910 : (mixedCheck b10910 || distinguishes numericPairs b10910) = true := by
  rw [show mixedCheck b10910 = true from (numericMixedCheck_eq b10910).symm.trans (by decide +kernel : numericMixedCheck b10910 = true), Bool.true_or]

private theorem pass10910 : (mixedCheck b10910 || distinguishes numericPairs b10910 || distinguishes area38Feature b10910) = true := by
  rw [baseline10910, Bool.true_or]

def b10911 : Bucket := ([6754, 401, 1617], [[8, 7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10911 : b10911.2.all (fun w => decide (numericShortKey w = b10911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10911 : (mixedCheck b10911 || distinguishes numericPairs b10911) = true := by
  rw [show mixedCheck b10911 = true from (numericMixedCheck_eq b10911).symm.trans (by decide +kernel : numericMixedCheck b10911 = true), Bool.true_or]

private theorem pass10911 : (mixedCheck b10911 || distinguishes numericPairs b10911 || distinguishes area38Feature b10911) = true := by
  rw [baseline10911, Bool.true_or]

def b10912 : Bucket := ([6754, 404, 1624], [[8, 7, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10912 : b10912.2.all (fun w => decide (numericShortKey w = b10912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10912 : (mixedCheck b10912 || distinguishes numericPairs b10912) = true := by
  rw [show mixedCheck b10912 = true from (numericMixedCheck_eq b10912).symm.trans (by decide +kernel : numericMixedCheck b10912 = true), Bool.true_or]

private theorem pass10912 : (mixedCheck b10912 || distinguishes numericPairs b10912 || distinguishes area38Feature b10912) = true := by
  rw [baseline10912, Bool.true_or]

def b10913 : Bucket := ([6755, 383, 1488], [[9, 6, 6, 5, 4, 4, 2, 1, 1], [9, 7, 6, 6, 4, 3, 1, 1, 1]])

private theorem hs10913 : b10913.2.all (fun w => decide (numericShortKey w = b10913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10913 : (mixedCheck b10913 || distinguishes numericPairs b10913) = true := by
  rw [show mixedCheck b10913 = true from (numericMixedCheck_eq b10913).symm.trans (by decide +kernel : numericMixedCheck b10913 = true), Bool.true_or]

private theorem pass10913 : (mixedCheck b10913 || distinguishes numericPairs b10913 || distinguishes area38Feature b10913) = true := by
  rw [baseline10913, Bool.true_or]

def b10914 : Bucket := ([6755, 414, 1699], [[8, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10914 : b10914.2.all (fun w => decide (numericShortKey w = b10914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10914 : (mixedCheck b10914 || distinguishes numericPairs b10914) = true := by
  rw [show mixedCheck b10914 = true from (numericMixedCheck_eq b10914).symm.trans (by decide +kernel : numericMixedCheck b10914 = true), Bool.true_or]

private theorem pass10914 : (mixedCheck b10914 || distinguishes numericPairs b10914 || distinguishes area38Feature b10914) = true := by
  rw [baseline10914, Bool.true_or]

def b10915 : Bucket := ([6755, 419, 1719], [[9, 9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10915 : b10915.2.all (fun w => decide (numericShortKey w = b10915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10915 : (mixedCheck b10915 || distinguishes numericPairs b10915) = true := by
  rw [show mixedCheck b10915 = true from (numericMixedCheck_eq b10915).symm.trans (by decide +kernel : numericMixedCheck b10915 = true), Bool.true_or]

private theorem pass10915 : (mixedCheck b10915 || distinguishes numericPairs b10915 || distinguishes area38Feature b10915) = true := by
  rw [baseline10915, Bool.true_or]

def b10916 : Bucket := ([6756, 400, 1581], [[8, 7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10916 : b10916.2.all (fun w => decide (numericShortKey w = b10916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10916 : (mixedCheck b10916 || distinguishes numericPairs b10916) = true := by
  rw [show mixedCheck b10916 = true from (numericMixedCheck_eq b10916).symm.trans (by decide +kernel : numericMixedCheck b10916 = true), Bool.true_or]

private theorem pass10916 : (mixedCheck b10916 || distinguishes numericPairs b10916 || distinguishes area38Feature b10916) = true := by
  rw [baseline10916, Bool.true_or]

def b10917 : Bucket := ([6758, 394, 1557], [[8, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10917 : b10917.2.all (fun w => decide (numericShortKey w = b10917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10917 : (mixedCheck b10917 || distinguishes numericPairs b10917) = true := by
  rw [show mixedCheck b10917 = true from (numericMixedCheck_eq b10917).symm.trans (by decide +kernel : numericMixedCheck b10917 = true), Bool.true_or]

private theorem pass10917 : (mixedCheck b10917 || distinguishes numericPairs b10917 || distinguishes area38Feature b10917) = true := by
  rw [baseline10917, Bool.true_or]

def b10918 : Bucket := ([6759, 390, 1531], [[8, 6, 5, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs10918 : b10918.2.all (fun w => decide (numericShortKey w = b10918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10918 : (mixedCheck b10918 || distinguishes numericPairs b10918) = true := by
  rw [show mixedCheck b10918 = true from (numericMixedCheck_eq b10918).symm.trans (by decide +kernel : numericMixedCheck b10918 = true), Bool.true_or]

private theorem pass10918 : (mixedCheck b10918 || distinguishes numericPairs b10918 || distinguishes area38Feature b10918) = true := by
  rw [baseline10918, Bool.true_or]

def b10919 : Bucket := ([6759, 427, 1813], [[11, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10919 : b10919.2.all (fun w => decide (numericShortKey w = b10919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10919 : (mixedCheck b10919 || distinguishes numericPairs b10919) = true := by
  rw [show mixedCheck b10919 = true from (numericMixedCheck_eq b10919).symm.trans (by decide +kernel : numericMixedCheck b10919 = true), Bool.true_or]

private theorem pass10919 : (mixedCheck b10919 || distinguishes numericPairs b10919 || distinguishes area38Feature b10919) = true := by
  rw [baseline10919, Bool.true_or]

def b10920 : Bucket := ([6760, 386, 1495], [[7, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10920 : b10920.2.all (fun w => decide (numericShortKey w = b10920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10920 : (mixedCheck b10920 || distinguishes numericPairs b10920) = true := by
  rw [show mixedCheck b10920 = true from (numericMixedCheck_eq b10920).symm.trans (by decide +kernel : numericMixedCheck b10920 = true), Bool.true_or]

private theorem pass10920 : (mixedCheck b10920 || distinguishes numericPairs b10920 || distinguishes area38Feature b10920) = true := by
  rw [baseline10920, Bool.true_or]

def b10921 : Bucket := ([6760, 398, 1563], [[8, 8, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs10921 : b10921.2.all (fun w => decide (numericShortKey w = b10921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10921 : (mixedCheck b10921 || distinguishes numericPairs b10921) = true := by
  rw [show mixedCheck b10921 = true from (numericMixedCheck_eq b10921).symm.trans (by decide +kernel : numericMixedCheck b10921 = true), Bool.true_or]

private theorem pass10921 : (mixedCheck b10921 || distinguishes numericPairs b10921 || distinguishes area38Feature b10921) = true := by
  rw [baseline10921, Bool.true_or]

def b10922 : Bucket := ([6760, 417, 1704], [[9, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10922 : b10922.2.all (fun w => decide (numericShortKey w = b10922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10922 : (mixedCheck b10922 || distinguishes numericPairs b10922) = true := by
  rw [show mixedCheck b10922 = true from (numericMixedCheck_eq b10922).symm.trans (by decide +kernel : numericMixedCheck b10922 = true), Bool.true_or]

private theorem pass10922 : (mixedCheck b10922 || distinguishes numericPairs b10922 || distinguishes area38Feature b10922) = true := by
  rw [baseline10922, Bool.true_or]

def b10923 : Bucket := ([6761, 405, 1661], [[10, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10923 : b10923.2.all (fun w => decide (numericShortKey w = b10923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10923 : (mixedCheck b10923 || distinguishes numericPairs b10923) = true := by
  rw [show mixedCheck b10923 = true from (numericMixedCheck_eq b10923).symm.trans (by decide +kernel : numericMixedCheck b10923 = true), Bool.true_or]

private theorem pass10923 : (mixedCheck b10923 || distinguishes numericPairs b10923 || distinguishes area38Feature b10923) = true := by
  rw [baseline10923, Bool.true_or]

def b10924 : Bucket := ([6761, 417, 1712], [[9, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10924 : b10924.2.all (fun w => decide (numericShortKey w = b10924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10924 : (mixedCheck b10924 || distinguishes numericPairs b10924) = true := by
  rw [show mixedCheck b10924 = true from (numericMixedCheck_eq b10924).symm.trans (by decide +kernel : numericMixedCheck b10924 = true), Bool.true_or]

private theorem pass10924 : (mixedCheck b10924 || distinguishes numericPairs b10924 || distinguishes area38Feature b10924) = true := by
  rw [baseline10924, Bool.true_or]

def b10925 : Bucket := ([6763, 405, 1634], [[9, 6, 6, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10925 : b10925.2.all (fun w => decide (numericShortKey w = b10925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10925 : (mixedCheck b10925 || distinguishes numericPairs b10925) = true := by
  rw [show mixedCheck b10925 = true from (numericMixedCheck_eq b10925).symm.trans (by decide +kernel : numericMixedCheck b10925 = true), Bool.true_or]

private theorem pass10925 : (mixedCheck b10925 || distinguishes numericPairs b10925 || distinguishes area38Feature b10925) = true := by
  rw [baseline10925, Bool.true_or]

def b10926 : Bucket := ([6764, 402, 1595], [[9, 6, 5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs10926 : b10926.2.all (fun w => decide (numericShortKey w = b10926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10926 : (mixedCheck b10926 || distinguishes numericPairs b10926) = true := by
  rw [show mixedCheck b10926 = true from (numericMixedCheck_eq b10926).symm.trans (by decide +kernel : numericMixedCheck b10926 = true), Bool.true_or]

private theorem pass10926 : (mixedCheck b10926 || distinguishes numericPairs b10926 || distinguishes area38Feature b10926) = true := by
  rw [baseline10926, Bool.true_or]

def b10927 : Bucket := ([6764, 410, 1656], [[8, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10927 : b10927.2.all (fun w => decide (numericShortKey w = b10927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10927 : (mixedCheck b10927 || distinguishes numericPairs b10927) = true := by
  rw [show mixedCheck b10927 = true from (numericMixedCheck_eq b10927).symm.trans (by decide +kernel : numericMixedCheck b10927 = true), Bool.true_or]

private theorem pass10927 : (mixedCheck b10927 || distinguishes numericPairs b10927 || distinguishes area38Feature b10927) = true := by
  rw [baseline10927, Bool.true_or]

def b10928 : Bucket := ([6765, 417, 1699], [[8, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10928 : b10928.2.all (fun w => decide (numericShortKey w = b10928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10928 : (mixedCheck b10928 || distinguishes numericPairs b10928) = true := by
  rw [show mixedCheck b10928 = true from (numericMixedCheck_eq b10928).symm.trans (by decide +kernel : numericMixedCheck b10928 = true), Bool.true_or]

private theorem pass10928 : (mixedCheck b10928 || distinguishes numericPairs b10928 || distinguishes area38Feature b10928) = true := by
  rw [baseline10928, Bool.true_or]

def b10929 : Bucket := ([6765, 428, 1793], [[11, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10929 : b10929.2.all (fun w => decide (numericShortKey w = b10929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10929 : (mixedCheck b10929 || distinguishes numericPairs b10929) = true := by
  rw [show mixedCheck b10929 = true from (numericMixedCheck_eq b10929).symm.trans (by decide +kernel : numericMixedCheck b10929 = true), Bool.true_or]

private theorem pass10929 : (mixedCheck b10929 || distinguishes numericPairs b10929 || distinguishes area38Feature b10929) = true := by
  rw [baseline10929, Bool.true_or]

def b10930 : Bucket := ([6766, 404, 1620], [[7, 7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10930 : b10930.2.all (fun w => decide (numericShortKey w = b10930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10930 : (mixedCheck b10930 || distinguishes numericPairs b10930) = true := by
  rw [show mixedCheck b10930 = true from (numericMixedCheck_eq b10930).symm.trans (by decide +kernel : numericMixedCheck b10930 = true), Bool.true_or]

private theorem pass10930 : (mixedCheck b10930 || distinguishes numericPairs b10930 || distinguishes area38Feature b10930) = true := by
  rw [baseline10930, Bool.true_or]

def b10931 : Bucket := ([6767, 394, 1557], [[8, 6, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs10931 : b10931.2.all (fun w => decide (numericShortKey w = b10931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10931 : (mixedCheck b10931 || distinguishes numericPairs b10931) = true := by
  rw [show mixedCheck b10931 = true from (numericMixedCheck_eq b10931).symm.trans (by decide +kernel : numericMixedCheck b10931 = true), Bool.true_or]

private theorem pass10931 : (mixedCheck b10931 || distinguishes numericPairs b10931 || distinguishes area38Feature b10931) = true := by
  rw [baseline10931, Bool.true_or]

def b10932 : Bucket := ([6767, 409, 1682], [[11, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1], [11, 7, 7, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10932 : b10932.2.all (fun w => decide (numericShortKey w = b10932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10932 : (mixedCheck b10932 || distinguishes numericPairs b10932) = true := by
  rw [show mixedCheck b10932 = true from (numericMixedCheck_eq b10932).symm.trans (by decide +kernel : numericMixedCheck b10932 = true), Bool.true_or]

private theorem pass10932 : (mixedCheck b10932 || distinguishes numericPairs b10932 || distinguishes area38Feature b10932) = true := by
  rw [baseline10932, Bool.true_or]

def b10933 : Bucket := ([6767, 414, 1709], [[9, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10933 : b10933.2.all (fun w => decide (numericShortKey w = b10933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10933 : (mixedCheck b10933 || distinguishes numericPairs b10933) = true := by
  rw [show mixedCheck b10933 = true from (numericMixedCheck_eq b10933).symm.trans (by decide +kernel : numericMixedCheck b10933 = true), Bool.true_or]

private theorem pass10933 : (mixedCheck b10933 || distinguishes numericPairs b10933 || distinguishes area38Feature b10933) = true := by
  rw [baseline10933, Bool.true_or]

def b10934 : Bucket := ([6768, 414, 1684], [[10, 10, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10934 : b10934.2.all (fun w => decide (numericShortKey w = b10934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10934 : (mixedCheck b10934 || distinguishes numericPairs b10934) = true := by
  rw [show mixedCheck b10934 = true from (numericMixedCheck_eq b10934).symm.trans (by decide +kernel : numericMixedCheck b10934 = true), Bool.true_or]

private theorem pass10934 : (mixedCheck b10934 || distinguishes numericPairs b10934 || distinguishes area38Feature b10934) = true := by
  rw [baseline10934, Bool.true_or]

def b10935 : Bucket := ([6768, 417, 1746], [[11, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10935 : b10935.2.all (fun w => decide (numericShortKey w = b10935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10935 : (mixedCheck b10935 || distinguishes numericPairs b10935) = true := by
  rw [show mixedCheck b10935 = true from (numericMixedCheck_eq b10935).symm.trans (by decide +kernel : numericMixedCheck b10935 = true), Bool.true_or]

private theorem pass10935 : (mixedCheck b10935 || distinguishes numericPairs b10935 || distinguishes area38Feature b10935) = true := by
  rw [baseline10935, Bool.true_or]

def b10936 : Bucket := ([6769, 404, 1631], [[8, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10936 : b10936.2.all (fun w => decide (numericShortKey w = b10936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10936 : (mixedCheck b10936 || distinguishes numericPairs b10936) = true := by
  rw [show mixedCheck b10936 = true from (numericMixedCheck_eq b10936).symm.trans (by decide +kernel : numericMixedCheck b10936 = true), Bool.true_or]

private theorem pass10936 : (mixedCheck b10936 || distinguishes numericPairs b10936 || distinguishes area38Feature b10936) = true := by
  rw [baseline10936, Bool.true_or]

def b10937 : Bucket := ([6770, 401, 1564], [[9, 9, 5, 4, 3, 2, 2, 2, 2]])

private theorem hs10937 : b10937.2.all (fun w => decide (numericShortKey w = b10937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10937 : (mixedCheck b10937 || distinguishes numericPairs b10937) = true := by
  rw [show mixedCheck b10937 = true from (numericMixedCheck_eq b10937).symm.trans (by decide +kernel : numericMixedCheck b10937 = true), Bool.true_or]

private theorem pass10937 : (mixedCheck b10937 || distinguishes numericPairs b10937 || distinguishes area38Feature b10937) = true := by
  rw [baseline10937, Bool.true_or]

def b10938 : Bucket := ([6770, 424, 1784], [[10, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10938 : b10938.2.all (fun w => decide (numericShortKey w = b10938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10938 : (mixedCheck b10938 || distinguishes numericPairs b10938) = true := by
  rw [show mixedCheck b10938 = true from (numericMixedCheck_eq b10938).symm.trans (by decide +kernel : numericMixedCheck b10938 = true), Bool.true_or]

private theorem pass10938 : (mixedCheck b10938 || distinguishes numericPairs b10938 || distinguishes area38Feature b10938) = true := by
  rw [baseline10938, Bool.true_or]

def b10939 : Bucket := ([6771, 404, 1626], [[7, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10939 : b10939.2.all (fun w => decide (numericShortKey w = b10939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10939 : (mixedCheck b10939 || distinguishes numericPairs b10939) = true := by
  rw [show mixedCheck b10939 = true from (numericMixedCheck_eq b10939).symm.trans (by decide +kernel : numericMixedCheck b10939 = true), Bool.true_or]

private theorem pass10939 : (mixedCheck b10939 || distinguishes numericPairs b10939 || distinguishes area38Feature b10939) = true := by
  rw [baseline10939, Bool.true_or]

def b10940 : Bucket := ([6771, 408, 1667], [[10, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs10940 : b10940.2.all (fun w => decide (numericShortKey w = b10940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10940 : (mixedCheck b10940 || distinguishes numericPairs b10940) = true := by
  rw [show mixedCheck b10940 = true from (numericMixedCheck_eq b10940).symm.trans (by decide +kernel : numericMixedCheck b10940 = true), Bool.true_or]

private theorem pass10940 : (mixedCheck b10940 || distinguishes numericPairs b10940 || distinguishes area38Feature b10940) = true := by
  rw [baseline10940, Bool.true_or]

def b10941 : Bucket := ([6772, 397, 1586], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10941 : b10941.2.all (fun w => decide (numericShortKey w = b10941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10941 : (mixedCheck b10941 || distinguishes numericPairs b10941) = true := by
  rw [show mixedCheck b10941 = true from (numericMixedCheck_eq b10941).symm.trans (by decide +kernel : numericMixedCheck b10941 = true), Bool.true_or]

private theorem pass10941 : (mixedCheck b10941 || distinguishes numericPairs b10941 || distinguishes area38Feature b10941) = true := by
  rw [baseline10941, Bool.true_or]

def b10942 : Bucket := ([6772, 411, 1642], [[9, 9, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10942 : b10942.2.all (fun w => decide (numericShortKey w = b10942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10942 : (mixedCheck b10942 || distinguishes numericPairs b10942) = true := by
  rw [show mixedCheck b10942 = true from (numericMixedCheck_eq b10942).symm.trans (by decide +kernel : numericMixedCheck b10942 = true), Bool.true_or]

private theorem pass10942 : (mixedCheck b10942 || distinguishes numericPairs b10942 || distinguishes area38Feature b10942) = true := by
  rw [baseline10942, Bool.true_or]

def b10943 : Bucket := ([6772, 425, 1804], [[10, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10943 : b10943.2.all (fun w => decide (numericShortKey w = b10943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10943 : (mixedCheck b10943 || distinguishes numericPairs b10943) = true := by
  rw [show mixedCheck b10943 = true from (numericMixedCheck_eq b10943).symm.trans (by decide +kernel : numericMixedCheck b10943 = true), Bool.true_or]

private theorem pass10943 : (mixedCheck b10943 || distinguishes numericPairs b10943 || distinguishes area38Feature b10943) = true := by
  rw [baseline10943, Bool.true_or]

def b10944 : Bucket := ([6774, 393, 1538], [[8, 6, 6, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10944 : b10944.2.all (fun w => decide (numericShortKey w = b10944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10944 : (mixedCheck b10944 || distinguishes numericPairs b10944) = true := by
  rw [show mixedCheck b10944 = true from (numericMixedCheck_eq b10944).symm.trans (by decide +kernel : numericMixedCheck b10944 = true), Bool.true_or]

private theorem pass10944 : (mixedCheck b10944 || distinguishes numericPairs b10944 || distinguishes area38Feature b10944) = true := by
  rw [baseline10944, Bool.true_or]

def b10945 : Bucket := ([6775, 406, 1635], [[7, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10945 : b10945.2.all (fun w => decide (numericShortKey w = b10945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10945 : (mixedCheck b10945 || distinguishes numericPairs b10945) = true := by
  rw [show mixedCheck b10945 = true from (numericMixedCheck_eq b10945).symm.trans (by decide +kernel : numericMixedCheck b10945 = true), Bool.true_or]

private theorem pass10945 : (mixedCheck b10945 || distinguishes numericPairs b10945 || distinguishes area38Feature b10945) = true := by
  rw [baseline10945, Bool.true_or]

def b10946 : Bucket := ([6776, 388, 1516], [[9, 7, 5, 5, 5, 2, 2, 2, 1], [9, 8, 5, 5, 5, 2, 2, 1, 1]])

private theorem hs10946 : b10946.2.all (fun w => decide (numericShortKey w = b10946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10946 : (mixedCheck b10946 || distinguishes numericPairs b10946) = true := by
  rw [show mixedCheck b10946 = true from (numericMixedCheck_eq b10946).symm.trans (by decide +kernel : numericMixedCheck b10946 = true), Bool.true_or]

private theorem pass10946 : (mixedCheck b10946 || distinguishes numericPairs b10946 || distinguishes area38Feature b10946) = true := by
  rw [baseline10946, Bool.true_or]

def b10947 : Bucket := ([6776, 399, 1592], [[9, 8, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs10947 : b10947.2.all (fun w => decide (numericShortKey w = b10947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10947 : (mixedCheck b10947 || distinguishes numericPairs b10947) = true := by
  rw [show mixedCheck b10947 = true from (numericMixedCheck_eq b10947).symm.trans (by decide +kernel : numericMixedCheck b10947 = true), Bool.true_or]

private theorem pass10947 : (mixedCheck b10947 || distinguishes numericPairs b10947 || distinguishes area38Feature b10947) = true := by
  rw [baseline10947, Bool.true_or]

def b10948 : Bucket := ([6776, 405, 1652], [[10, 6, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10948 : b10948.2.all (fun w => decide (numericShortKey w = b10948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10948 : (mixedCheck b10948 || distinguishes numericPairs b10948) = true := by
  rw [show mixedCheck b10948 = true from (numericMixedCheck_eq b10948).symm.trans (by decide +kernel : numericMixedCheck b10948 = true), Bool.true_or]

private theorem pass10948 : (mixedCheck b10948 || distinguishes numericPairs b10948 || distinguishes area38Feature b10948) = true := by
  rw [baseline10948, Bool.true_or]

def b10949 : Bucket := ([6776, 407, 1633], [[10, 6, 6, 3, 3, 2, 2, 2, 2, 2], [10, 10, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10949 : b10949.2.all (fun w => decide (numericShortKey w = b10949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10949 : (mixedCheck b10949 || distinguishes numericPairs b10949) = true := by
  rw [show mixedCheck b10949 = true from (numericMixedCheck_eq b10949).symm.trans (by decide +kernel : numericMixedCheck b10949 = true), Bool.true_or]

private theorem pass10949 : (mixedCheck b10949 || distinguishes numericPairs b10949 || distinguishes area38Feature b10949) = true := by
  rw [baseline10949, Bool.true_or]

def b10950 : Bucket := ([6776, 407, 1653], [[10, 9, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10950 : b10950.2.all (fun w => decide (numericShortKey w = b10950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10950 : (mixedCheck b10950 || distinguishes numericPairs b10950) = true := by
  rw [show mixedCheck b10950 = true from (numericMixedCheck_eq b10950).symm.trans (by decide +kernel : numericMixedCheck b10950 = true), Bool.true_or]

private theorem pass10950 : (mixedCheck b10950 || distinguishes numericPairs b10950 || distinguishes area38Feature b10950) = true := by
  rw [baseline10950, Bool.true_or]

def b10951 : Bucket := ([6777, 407, 1625], [[10, 7, 7, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs10951 : b10951.2.all (fun w => decide (numericShortKey w = b10951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10951 : (mixedCheck b10951 || distinguishes numericPairs b10951) = true := by
  rw [show mixedCheck b10951 = true from (numericMixedCheck_eq b10951).symm.trans (by decide +kernel : numericMixedCheck b10951 = true), Bool.true_or]

private theorem pass10951 : (mixedCheck b10951 || distinguishes numericPairs b10951 || distinguishes area38Feature b10951) = true := by
  rw [baseline10951, Bool.true_or]

def b10952 : Bucket := ([6777, 417, 1722], [[9, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10952 : b10952.2.all (fun w => decide (numericShortKey w = b10952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10952 : (mixedCheck b10952 || distinguishes numericPairs b10952) = true := by
  rw [show mixedCheck b10952 = true from (numericMixedCheck_eq b10952).symm.trans (by decide +kernel : numericMixedCheck b10952 = true), Bool.true_or]

private theorem pass10952 : (mixedCheck b10952 || distinguishes numericPairs b10952 || distinguishes area38Feature b10952) = true := by
  rw [baseline10952, Bool.true_or]

def b10953 : Bucket := ([6778, 400, 1602], [[8, 6, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10953 : b10953.2.all (fun w => decide (numericShortKey w = b10953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10953 : (mixedCheck b10953 || distinguishes numericPairs b10953) = true := by
  rw [show mixedCheck b10953 = true from (numericMixedCheck_eq b10953).symm.trans (by decide +kernel : numericMixedCheck b10953 = true), Bool.true_or]

private theorem pass10953 : (mixedCheck b10953 || distinguishes numericPairs b10953 || distinguishes area38Feature b10953) = true := by
  rw [baseline10953, Bool.true_or]

def b10954 : Bucket := ([6778, 418, 1721], [[10, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10954 : b10954.2.all (fun w => decide (numericShortKey w = b10954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10954 : (mixedCheck b10954 || distinguishes numericPairs b10954) = true := by
  rw [show mixedCheck b10954 = true from (numericMixedCheck_eq b10954).symm.trans (by decide +kernel : numericMixedCheck b10954 = true), Bool.true_or]

private theorem pass10954 : (mixedCheck b10954 || distinguishes numericPairs b10954 || distinguishes area38Feature b10954) = true := by
  rw [baseline10954, Bool.true_or]

def b10955 : Bucket := ([6778, 433, 1847], [[13, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10955 : b10955.2.all (fun w => decide (numericShortKey w = b10955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10955 : (mixedCheck b10955 || distinguishes numericPairs b10955) = true := by
  rw [show mixedCheck b10955 = true from (numericMixedCheck_eq b10955).symm.trans (by decide +kernel : numericMixedCheck b10955 = true), Bool.true_or]

private theorem pass10955 : (mixedCheck b10955 || distinguishes numericPairs b10955 || distinguishes area38Feature b10955) = true := by
  rw [baseline10955, Bool.true_or]

def b10956 : Bucket := ([6779, 395, 1527], [[8, 7, 7, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs10956 : b10956.2.all (fun w => decide (numericShortKey w = b10956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10956 : (mixedCheck b10956 || distinguishes numericPairs b10956) = true := by
  rw [show mixedCheck b10956 = true from (numericMixedCheck_eq b10956).symm.trans (by decide +kernel : numericMixedCheck b10956 = true), Bool.true_or]

private theorem pass10956 : (mixedCheck b10956 || distinguishes numericPairs b10956 || distinguishes area38Feature b10956) = true := by
  rw [baseline10956, Bool.true_or]

def b10957 : Bucket := ([6780, 400, 1583], [[7, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10957 : b10957.2.all (fun w => decide (numericShortKey w = b10957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10957 : (mixedCheck b10957 || distinguishes numericPairs b10957) = true := by
  rw [show mixedCheck b10957 = true from (numericMixedCheck_eq b10957).symm.trans (by decide +kernel : numericMixedCheck b10957 = true), Bool.true_or]

private theorem pass10957 : (mixedCheck b10957 || distinguishes numericPairs b10957 || distinguishes area38Feature b10957) = true := by
  rw [baseline10957, Bool.true_or]

def b10958 : Bucket := ([6780, 407, 1619], [[9, 7, 6, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10958 : b10958.2.all (fun w => decide (numericShortKey w = b10958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10958 : (mixedCheck b10958 || distinguishes numericPairs b10958) = true := by
  rw [show mixedCheck b10958 = true from (numericMixedCheck_eq b10958).symm.trans (by decide +kernel : numericMixedCheck b10958 = true), Bool.true_or]

private theorem pass10958 : (mixedCheck b10958 || distinguishes numericPairs b10958 || distinguishes area38Feature b10958) = true := by
  rw [baseline10958, Bool.true_or]

def b10959 : Bucket := ([6780, 416, 1700], [[9, 9, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10959 : b10959.2.all (fun w => decide (numericShortKey w = b10959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10959 : (mixedCheck b10959 || distinguishes numericPairs b10959) = true := by
  rw [show mixedCheck b10959 = true from (numericMixedCheck_eq b10959).symm.trans (by decide +kernel : numericMixedCheck b10959 = true), Bool.true_or]

private theorem pass10959 : (mixedCheck b10959 || distinguishes numericPairs b10959 || distinguishes area38Feature b10959) = true := by
  rw [baseline10959, Bool.true_or]

def b10960 : Bucket := ([6780, 419, 1750], [[9, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10960 : b10960.2.all (fun w => decide (numericShortKey w = b10960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10960 : (mixedCheck b10960 || distinguishes numericPairs b10960) = true := by
  rw [show mixedCheck b10960 = true from (numericMixedCheck_eq b10960).symm.trans (by decide +kernel : numericMixedCheck b10960 = true), Bool.true_or]

private theorem pass10960 : (mixedCheck b10960 || distinguishes numericPairs b10960 || distinguishes area38Feature b10960) = true := by
  rw [baseline10960, Bool.true_or]

def b10961 : Bucket := ([6780, 428, 1810], [[11, 8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10961 : b10961.2.all (fun w => decide (numericShortKey w = b10961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10961 : (mixedCheck b10961 || distinguishes numericPairs b10961) = true := by
  rw [show mixedCheck b10961 = true from (numericMixedCheck_eq b10961).symm.trans (by decide +kernel : numericMixedCheck b10961 = true), Bool.true_or]

private theorem pass10961 : (mixedCheck b10961 || distinguishes numericPairs b10961 || distinguishes area38Feature b10961) = true := by
  rw [baseline10961, Bool.true_or]

def b10962 : Bucket := ([6782, 430, 1831], [[11, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10962 : b10962.2.all (fun w => decide (numericShortKey w = b10962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10962 : (mixedCheck b10962 || distinguishes numericPairs b10962) = true := by
  rw [show mixedCheck b10962 = true from (numericMixedCheck_eq b10962).symm.trans (by decide +kernel : numericMixedCheck b10962 = true), Bool.true_or]

private theorem pass10962 : (mixedCheck b10962 || distinguishes numericPairs b10962 || distinguishes area38Feature b10962) = true := by
  rw [baseline10962, Bool.true_or]

def b10963 : Bucket := ([6783, 418, 1744], [[11, 7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10963 : b10963.2.all (fun w => decide (numericShortKey w = b10963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10963 : (mixedCheck b10963 || distinguishes numericPairs b10963) = true := by
  rw [show mixedCheck b10963 = true from (numericMixedCheck_eq b10963).symm.trans (by decide +kernel : numericMixedCheck b10963 = true), Bool.true_or]

private theorem pass10963 : (mixedCheck b10963 || distinguishes numericPairs b10963 || distinguishes area38Feature b10963) = true := by
  rw [baseline10963, Bool.true_or]

def b10964 : Bucket := ([6785, 386, 1502], [[8, 6, 6, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs10964 : b10964.2.all (fun w => decide (numericShortKey w = b10964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10964 : (mixedCheck b10964 || distinguishes numericPairs b10964) = true := by
  rw [show mixedCheck b10964 = true from (numericMixedCheck_eq b10964).symm.trans (by decide +kernel : numericMixedCheck b10964 = true), Bool.true_or]

private theorem pass10964 : (mixedCheck b10964 || distinguishes numericPairs b10964 || distinguishes area38Feature b10964) = true := by
  rw [baseline10964, Bool.true_or]

def b10965 : Bucket := ([6785, 411, 1688], [[8, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10965 : b10965.2.all (fun w => decide (numericShortKey w = b10965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10965 : (mixedCheck b10965 || distinguishes numericPairs b10965) = true := by
  rw [show mixedCheck b10965 = true from (numericMixedCheck_eq b10965).symm.trans (by decide +kernel : numericMixedCheck b10965 = true), Bool.true_or]

private theorem pass10965 : (mixedCheck b10965 || distinguishes numericPairs b10965 || distinguishes area38Feature b10965) = true := by
  rw [baseline10965, Bool.true_or]

def b10966 : Bucket := ([6785, 416, 1715], [[10, 9, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10966 : b10966.2.all (fun w => decide (numericShortKey w = b10966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10966 : (mixedCheck b10966 || distinguishes numericPairs b10966) = true := by
  rw [show mixedCheck b10966 = true from (numericMixedCheck_eq b10966).symm.trans (by decide +kernel : numericMixedCheck b10966 = true), Bool.true_or]

private theorem pass10966 : (mixedCheck b10966 || distinguishes numericPairs b10966 || distinguishes area38Feature b10966) = true := by
  rw [baseline10966, Bool.true_or]

def b10967 : Bucket := ([6785, 424, 1782], [[11, 9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10967 : b10967.2.all (fun w => decide (numericShortKey w = b10967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10967 : (mixedCheck b10967 || distinguishes numericPairs b10967) = true := by
  rw [show mixedCheck b10967 = true from (numericMixedCheck_eq b10967).symm.trans (by decide +kernel : numericMixedCheck b10967 = true), Bool.true_or]

private theorem pass10967 : (mixedCheck b10967 || distinguishes numericPairs b10967 || distinguishes area38Feature b10967) = true := by
  rw [baseline10967, Bool.true_or]

def b10968 : Bucket := ([6786, 403, 1632], [[10, 5, 5, 5, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs10968 : b10968.2.all (fun w => decide (numericShortKey w = b10968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10968 : (mixedCheck b10968 || distinguishes numericPairs b10968) = true := by
  rw [show mixedCheck b10968 = true from (numericMixedCheck_eq b10968).symm.trans (by decide +kernel : numericMixedCheck b10968 = true), Bool.true_or]

private theorem pass10968 : (mixedCheck b10968 || distinguishes numericPairs b10968 || distinguishes area38Feature b10968) = true := by
  rw [baseline10968, Bool.true_or]

def b10969 : Bucket := ([6786, 408, 1654], [[8, 8, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10969 : b10969.2.all (fun w => decide (numericShortKey w = b10969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10969 : (mixedCheck b10969 || distinguishes numericPairs b10969) = true := by
  rw [show mixedCheck b10969 = true from (numericMixedCheck_eq b10969).symm.trans (by decide +kernel : numericMixedCheck b10969 = true), Bool.true_or]

private theorem pass10969 : (mixedCheck b10969 || distinguishes numericPairs b10969 || distinguishes area38Feature b10969) = true := by
  rw [baseline10969, Bool.true_or]

def b10970 : Bucket := ([6787, 417, 1735], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10970 : b10970.2.all (fun w => decide (numericShortKey w = b10970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10970 : (mixedCheck b10970 || distinguishes numericPairs b10970) = true := by
  rw [show mixedCheck b10970 = true from (numericMixedCheck_eq b10970).symm.trans (by decide +kernel : numericMixedCheck b10970 = true), Bool.true_or]

private theorem pass10970 : (mixedCheck b10970 || distinguishes numericPairs b10970 || distinguishes area38Feature b10970) = true := by
  rw [baseline10970, Bool.true_or]

def b10971 : Bucket := ([6787, 432, 1846], [[12, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10971 : b10971.2.all (fun w => decide (numericShortKey w = b10971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10971 : (mixedCheck b10971 || distinguishes numericPairs b10971) = true := by
  rw [show mixedCheck b10971 = true from (numericMixedCheck_eq b10971).symm.trans (by decide +kernel : numericMixedCheck b10971 = true), Bool.true_or]

private theorem pass10971 : (mixedCheck b10971 || distinguishes numericPairs b10971 || distinguishes area38Feature b10971) = true := by
  rw [baseline10971, Bool.true_or]

def b10972 : Bucket := ([6789, 404, 1621], [[10, 8, 8, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10972 : b10972.2.all (fun w => decide (numericShortKey w = b10972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10972 : (mixedCheck b10972 || distinguishes numericPairs b10972) = true := by
  rw [show mixedCheck b10972 = true from (numericMixedCheck_eq b10972).symm.trans (by decide +kernel : numericMixedCheck b10972 = true), Bool.true_or]

private theorem pass10972 : (mixedCheck b10972 || distinguishes numericPairs b10972 || distinguishes area38Feature b10972) = true := by
  rw [baseline10972, Bool.true_or]

def b10973 : Bucket := ([6789, 411, 1658], [[8, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10973 : b10973.2.all (fun w => decide (numericShortKey w = b10973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10973 : (mixedCheck b10973 || distinguishes numericPairs b10973) = true := by
  rw [show mixedCheck b10973 = true from (numericMixedCheck_eq b10973).symm.trans (by decide +kernel : numericMixedCheck b10973 = true), Bool.true_or]

private theorem pass10973 : (mixedCheck b10973 || distinguishes numericPairs b10973 || distinguishes area38Feature b10973) = true := by
  rw [baseline10973, Bool.true_or]

def b10974 : Bucket := ([6791, 393, 1553], [[8, 6, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs10974 : b10974.2.all (fun w => decide (numericShortKey w = b10974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10974 : (mixedCheck b10974 || distinguishes numericPairs b10974) = true := by
  rw [show mixedCheck b10974 = true from (numericMixedCheck_eq b10974).symm.trans (by decide +kernel : numericMixedCheck b10974 = true), Bool.true_or]

private theorem pass10974 : (mixedCheck b10974 || distinguishes numericPairs b10974 || distinguishes area38Feature b10974) = true := by
  rw [baseline10974, Bool.true_or]

def b10975 : Bucket := ([6791, 403, 1639], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10975 : b10975.2.all (fun w => decide (numericShortKey w = b10975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10975 : (mixedCheck b10975 || distinguishes numericPairs b10975) = true := by
  rw [show mixedCheck b10975 = true from (numericMixedCheck_eq b10975).symm.trans (by decide +kernel : numericMixedCheck b10975 = true), Bool.true_or]

private theorem pass10975 : (mixedCheck b10975 || distinguishes numericPairs b10975 || distinguishes area38Feature b10975) = true := by
  rw [baseline10975, Bool.true_or]

def b10976 : Bucket := ([6791, 417, 1739], [[10, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10976 : b10976.2.all (fun w => decide (numericShortKey w = b10976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10976 : (mixedCheck b10976 || distinguishes numericPairs b10976) = true := by
  rw [show mixedCheck b10976 = true from (numericMixedCheck_eq b10976).symm.trans (by decide +kernel : numericMixedCheck b10976 = true), Bool.true_or]

private theorem pass10976 : (mixedCheck b10976 || distinguishes numericPairs b10976 || distinguishes area38Feature b10976) = true := by
  rw [baseline10976, Bool.true_or]

def b10977 : Bucket := ([6791, 426, 1775], [[10, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10977 : b10977.2.all (fun w => decide (numericShortKey w = b10977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10977 : (mixedCheck b10977 || distinguishes numericPairs b10977) = true := by
  rw [show mixedCheck b10977 = true from (numericMixedCheck_eq b10977).symm.trans (by decide +kernel : numericMixedCheck b10977 = true), Bool.true_or]

private theorem pass10977 : (mixedCheck b10977 || distinguishes numericPairs b10977 || distinguishes area38Feature b10977) = true := by
  rw [baseline10977, Bool.true_or]

def b10978 : Bucket := ([6792, 402, 1628], [[8, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10978 : b10978.2.all (fun w => decide (numericShortKey w = b10978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10978 : (mixedCheck b10978 || distinguishes numericPairs b10978) = true := by
  rw [show mixedCheck b10978 = true from (numericMixedCheck_eq b10978).symm.trans (by decide +kernel : numericMixedCheck b10978 = true), Bool.true_or]

private theorem pass10978 : (mixedCheck b10978 || distinguishes numericPairs b10978 || distinguishes area38Feature b10978) = true := by
  rw [baseline10978, Bool.true_or]

def b10979 : Bucket := ([6794, 386, 1500], [[8, 7, 6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs10979 : b10979.2.all (fun w => decide (numericShortKey w = b10979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10979 : (mixedCheck b10979 || distinguishes numericPairs b10979) = true := by
  rw [show mixedCheck b10979 = true from (numericMixedCheck_eq b10979).symm.trans (by decide +kernel : numericMixedCheck b10979 = true), Bool.true_or]

private theorem pass10979 : (mixedCheck b10979 || distinguishes numericPairs b10979 || distinguishes area38Feature b10979) = true := by
  rw [baseline10979, Bool.true_or]

def b10980 : Bucket := ([6794, 409, 1638], [[8, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10980 : b10980.2.all (fun w => decide (numericShortKey w = b10980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10980 : (mixedCheck b10980 || distinguishes numericPairs b10980) = true := by
  rw [show mixedCheck b10980 = true from (numericMixedCheck_eq b10980).symm.trans (by decide +kernel : numericMixedCheck b10980 = true), Bool.true_or]

private theorem pass10980 : (mixedCheck b10980 || distinguishes numericPairs b10980 || distinguishes area38Feature b10980) = true := by
  rw [baseline10980, Bool.true_or]

def b10981 : Bucket := ([6794, 409, 1662], [[9, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10981 : b10981.2.all (fun w => decide (numericShortKey w = b10981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10981 : (mixedCheck b10981 || distinguishes numericPairs b10981) = true := by
  rw [show mixedCheck b10981 = true from (numericMixedCheck_eq b10981).symm.trans (by decide +kernel : numericMixedCheck b10981 = true), Bool.true_or]

private theorem pass10981 : (mixedCheck b10981 || distinguishes numericPairs b10981 || distinguishes area38Feature b10981) = true := by
  rw [baseline10981, Bool.true_or]

def b10982 : Bucket := ([6794, 422, 1775], [[11, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10982 : b10982.2.all (fun w => decide (numericShortKey w = b10982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10982 : (mixedCheck b10982 || distinguishes numericPairs b10982) = true := by
  rw [show mixedCheck b10982 = true from (numericMixedCheck_eq b10982).symm.trans (by decide +kernel : numericMixedCheck b10982 = true), Bool.true_or]

private theorem pass10982 : (mixedCheck b10982 || distinguishes numericPairs b10982 || distinguishes area38Feature b10982) = true := by
  rw [baseline10982, Bool.true_or]

def b10983 : Bucket := ([6795, 396, 1590], [[9, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10983 : b10983.2.all (fun w => decide (numericShortKey w = b10983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10983 : (mixedCheck b10983 || distinguishes numericPairs b10983) = true := by
  rw [show mixedCheck b10983 = true from (numericMixedCheck_eq b10983).symm.trans (by decide +kernel : numericMixedCheck b10983 = true), Bool.true_or]

private theorem pass10983 : (mixedCheck b10983 || distinguishes numericPairs b10983 || distinguishes area38Feature b10983) = true := by
  rw [baseline10983, Bool.true_or]

def b10984 : Bucket := ([6795, 416, 1735], [[9, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10984 : b10984.2.all (fun w => decide (numericShortKey w = b10984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10984 : (mixedCheck b10984 || distinguishes numericPairs b10984) = true := by
  rw [show mixedCheck b10984 = true from (numericMixedCheck_eq b10984).symm.trans (by decide +kernel : numericMixedCheck b10984 = true), Bool.true_or]

private theorem pass10984 : (mixedCheck b10984 || distinguishes numericPairs b10984 || distinguishes area38Feature b10984) = true := by
  rw [baseline10984, Bool.true_or]

def b10985 : Bucket := ([6795, 425, 1796], [[11, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10985 : b10985.2.all (fun w => decide (numericShortKey w = b10985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10985 : (mixedCheck b10985 || distinguishes numericPairs b10985) = true := by
  rw [show mixedCheck b10985 = true from (numericMixedCheck_eq b10985).symm.trans (by decide +kernel : numericMixedCheck b10985 = true), Bool.true_or]

private theorem pass10985 : (mixedCheck b10985 || distinguishes numericPairs b10985 || distinguishes area38Feature b10985) = true := by
  rw [baseline10985, Bool.true_or]

def b10986 : Bucket := ([6796, 397, 1600], [[10, 6, 6, 4, 4, 4, 1, 1, 1, 1], [10, 6, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs10986 : b10986.2.all (fun w => decide (numericShortKey w = b10986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10986 : (mixedCheck b10986 || distinguishes numericPairs b10986) = true := by
  rw [show mixedCheck b10986 = true from (numericMixedCheck_eq b10986).symm.trans (by decide +kernel : numericMixedCheck b10986 = true), Bool.true_or]

private theorem pass10986 : (mixedCheck b10986 || distinguishes numericPairs b10986 || distinguishes area38Feature b10986) = true := by
  rw [baseline10986, Bool.true_or]

def b10987 : Bucket := ([6796, 432, 1845], [[13, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10987 : b10987.2.all (fun w => decide (numericShortKey w = b10987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10987 : (mixedCheck b10987 || distinguishes numericPairs b10987) = true := by
  rw [show mixedCheck b10987 = true from (numericMixedCheck_eq b10987).symm.trans (by decide +kernel : numericMixedCheck b10987 = true), Bool.true_or]

private theorem pass10987 : (mixedCheck b10987 || distinguishes numericPairs b10987 || distinguishes area38Feature b10987) = true := by
  rw [baseline10987, Bool.true_or]

def b10988 : Bucket := ([6796, 433, 1848], [[12, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10988 : b10988.2.all (fun w => decide (numericShortKey w = b10988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10988 : (mixedCheck b10988 || distinguishes numericPairs b10988) = true := by
  rw [show mixedCheck b10988 = true from (numericMixedCheck_eq b10988).symm.trans (by decide +kernel : numericMixedCheck b10988 = true), Bool.true_or]

private theorem pass10988 : (mixedCheck b10988 || distinguishes numericPairs b10988 || distinguishes area38Feature b10988) = true := by
  rw [baseline10988, Bool.true_or]

def b10989 : Bucket := ([6797, 397, 1567], [[8, 6, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10989 : b10989.2.all (fun w => decide (numericShortKey w = b10989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10989 : (mixedCheck b10989 || distinguishes numericPairs b10989) = true := by
  rw [show mixedCheck b10989 = true from (numericMixedCheck_eq b10989).symm.trans (by decide +kernel : numericMixedCheck b10989 = true), Bool.true_or]

private theorem pass10989 : (mixedCheck b10989 || distinguishes numericPairs b10989 || distinguishes area38Feature b10989) = true := by
  rw [baseline10989, Bool.true_or]

def b10990 : Bucket := ([6797, 399, 1588], [[9, 7, 7, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs10990 : b10990.2.all (fun w => decide (numericShortKey w = b10990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10990 : (mixedCheck b10990 || distinguishes numericPairs b10990) = true := by
  rw [show mixedCheck b10990 = true from (numericMixedCheck_eq b10990).symm.trans (by decide +kernel : numericMixedCheck b10990 = true), Bool.true_or]

private theorem pass10990 : (mixedCheck b10990 || distinguishes numericPairs b10990 || distinguishes area38Feature b10990) = true := by
  rw [baseline10990, Bool.true_or]

def b10991 : Bucket := ([6799, 401, 1600], [[9, 9, 7, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10991 : b10991.2.all (fun w => decide (numericShortKey w = b10991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10991 : (mixedCheck b10991 || distinguishes numericPairs b10991) = true := by
  rw [show mixedCheck b10991 = true from (numericMixedCheck_eq b10991).symm.trans (by decide +kernel : numericMixedCheck b10991 = true), Bool.true_or]

private theorem pass10991 : (mixedCheck b10991 || distinguishes numericPairs b10991 || distinguishes area38Feature b10991) = true := by
  rw [baseline10991, Bool.true_or]

def b10992 : Bucket := ([6799, 411, 1688], [[8, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10992 : b10992.2.all (fun w => decide (numericShortKey w = b10992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10992 : (mixedCheck b10992 || distinguishes numericPairs b10992) = true := by
  rw [show mixedCheck b10992 = true from (numericMixedCheck_eq b10992).symm.trans (by decide +kernel : numericMixedCheck b10992 = true), Bool.true_or]

private theorem pass10992 : (mixedCheck b10992 || distinguishes numericPairs b10992 || distinguishes area38Feature b10992) = true := by
  rw [baseline10992, Bool.true_or]

def b10993 : Bucket := ([6799, 423, 1760], [[10, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10993 : b10993.2.all (fun w => decide (numericShortKey w = b10993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10993 : (mixedCheck b10993 || distinguishes numericPairs b10993) = true := by
  rw [show mixedCheck b10993 = true from (numericMixedCheck_eq b10993).symm.trans (by decide +kernel : numericMixedCheck b10993 = true), Bool.true_or]

private theorem pass10993 : (mixedCheck b10993 || distinguishes numericPairs b10993 || distinguishes area38Feature b10993) = true := by
  rw [baseline10993, Bool.true_or]

def b10994 : Bucket := ([6800, 410, 1656], [[8, 8, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10994 : b10994.2.all (fun w => decide (numericShortKey w = b10994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10994 : (mixedCheck b10994 || distinguishes numericPairs b10994) = true := by
  rw [show mixedCheck b10994 = true from (numericMixedCheck_eq b10994).symm.trans (by decide +kernel : numericMixedCheck b10994 = true), Bool.true_or]

private theorem pass10994 : (mixedCheck b10994 || distinguishes numericPairs b10994 || distinguishes area38Feature b10994) = true := by
  rw [baseline10994, Bool.true_or]

def b10995 : Bucket := ([6800, 416, 1691], [[8, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10995 : b10995.2.all (fun w => decide (numericShortKey w = b10995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10995 : (mixedCheck b10995 || distinguishes numericPairs b10995) = true := by
  rw [show mixedCheck b10995 = true from (numericMixedCheck_eq b10995).symm.trans (by decide +kernel : numericMixedCheck b10995 = true), Bool.true_or]

private theorem pass10995 : (mixedCheck b10995 || distinguishes numericPairs b10995 || distinguishes area38Feature b10995) = true := by
  rw [baseline10995, Bool.true_or]

def b10996 : Bucket := ([6802, 394, 1581], [[10, 6, 5, 5, 5, 3, 1, 1, 1, 1], [10, 6, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs10996 : b10996.2.all (fun w => decide (numericShortKey w = b10996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10996 : (mixedCheck b10996 || distinguishes numericPairs b10996) = true := by
  rw [show mixedCheck b10996 = true from (numericMixedCheck_eq b10996).symm.trans (by decide +kernel : numericMixedCheck b10996 = true), Bool.true_or]

private theorem pass10996 : (mixedCheck b10996 || distinguishes numericPairs b10996 || distinguishes area38Feature b10996) = true := by
  rw [baseline10996, Bool.true_or]

def b10997 : Bucket := ([6802, 410, 1656], [[8, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10997 : b10997.2.all (fun w => decide (numericShortKey w = b10997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10997 : (mixedCheck b10997 || distinguishes numericPairs b10997) = true := by
  rw [show mixedCheck b10997 = true from (numericMixedCheck_eq b10997).symm.trans (by decide +kernel : numericMixedCheck b10997 = true), Bool.true_or]

private theorem pass10997 : (mixedCheck b10997 || distinguishes numericPairs b10997 || distinguishes area38Feature b10997) = true := by
  rw [baseline10997, Bool.true_or]

def b10998 : Bucket := ([6803, 393, 1541], [[8, 8, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs10998 : b10998.2.all (fun w => decide (numericShortKey w = b10998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10998 : (mixedCheck b10998 || distinguishes numericPairs b10998) = true := by
  rw [show mixedCheck b10998 = true from (numericMixedCheck_eq b10998).symm.trans (by decide +kernel : numericMixedCheck b10998 = true), Bool.true_or]

private theorem pass10998 : (mixedCheck b10998 || distinguishes numericPairs b10998 || distinguishes area38Feature b10998) = true := by
  rw [baseline10998, Bool.true_or]

def b10999 : Bucket := ([6803, 412, 1706], [[10, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10999 : b10999.2.all (fun w => decide (numericShortKey w = b10999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10999 : (mixedCheck b10999 || distinguishes numericPairs b10999) = true := by
  rw [show mixedCheck b10999 = true from (numericMixedCheck_eq b10999).symm.trans (by decide +kernel : numericMixedCheck b10999 = true), Bool.true_or]

private theorem pass10999 : (mixedCheck b10999 || distinguishes numericPairs b10999 || distinguishes area38Feature b10999) = true := by
  rw [baseline10999, Bool.true_or]

def b11000 : Bucket := ([6804, 386, 1500], [[8, 6, 5, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs11000 : b11000.2.all (fun w => decide (numericShortKey w = b11000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11000 : (mixedCheck b11000 || distinguishes numericPairs b11000) = true := by
  rw [show mixedCheck b11000 = true from (numericMixedCheck_eq b11000).symm.trans (by decide +kernel : numericMixedCheck b11000 = true), Bool.true_or]

private theorem pass11000 : (mixedCheck b11000 || distinguishes numericPairs b11000 || distinguishes area38Feature b11000) = true := by
  rw [baseline11000, Bool.true_or]

def b11001 : Bucket := ([6804, 408, 1657], [[8, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11001 : b11001.2.all (fun w => decide (numericShortKey w = b11001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11001 : (mixedCheck b11001 || distinguishes numericPairs b11001) = true := by
  rw [show mixedCheck b11001 = true from (numericMixedCheck_eq b11001).symm.trans (by decide +kernel : numericMixedCheck b11001 = true), Bool.true_or]

private theorem pass11001 : (mixedCheck b11001 || distinguishes numericPairs b11001 || distinguishes area38Feature b11001) = true := by
  rw [baseline11001, Bool.true_or]

def b11002 : Bucket := ([6804, 408, 1678], [[10, 8, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11002 : b11002.2.all (fun w => decide (numericShortKey w = b11002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11002 : (mixedCheck b11002 || distinguishes numericPairs b11002) = true := by
  rw [show mixedCheck b11002 = true from (numericMixedCheck_eq b11002).symm.trans (by decide +kernel : numericMixedCheck b11002 = true), Bool.true_or]

private theorem pass11002 : (mixedCheck b11002 || distinguishes numericPairs b11002 || distinguishes area38Feature b11002) = true := by
  rw [baseline11002, Bool.true_or]

def b11003 : Bucket := ([6804, 411, 1688], [[9, 8, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11003 : b11003.2.all (fun w => decide (numericShortKey w = b11003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11003 : (mixedCheck b11003 || distinguishes numericPairs b11003) = true := by
  rw [show mixedCheck b11003 = true from (numericMixedCheck_eq b11003).symm.trans (by decide +kernel : numericMixedCheck b11003 = true), Bool.true_or]

private theorem pass11003 : (mixedCheck b11003 || distinguishes numericPairs b11003 || distinguishes area38Feature b11003) = true := by
  rw [baseline11003, Bool.true_or]

def b11004 : Bucket := ([6804, 414, 1690], [[8, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11004 : b11004.2.all (fun w => decide (numericShortKey w = b11004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11004 : (mixedCheck b11004 || distinguishes numericPairs b11004) = true := by
  rw [show mixedCheck b11004 = true from (numericMixedCheck_eq b11004).symm.trans (by decide +kernel : numericMixedCheck b11004 = true), Bool.true_or]

private theorem pass11004 : (mixedCheck b11004 || distinguishes numericPairs b11004 || distinguishes area38Feature b11004) = true := by
  rw [baseline11004, Bool.true_or]

def b11005 : Bucket := ([6805, 405, 1634], [[9, 9, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11005 : b11005.2.all (fun w => decide (numericShortKey w = b11005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11005 : (mixedCheck b11005 || distinguishes numericPairs b11005) = true := by
  rw [show mixedCheck b11005 = true from (numericMixedCheck_eq b11005).symm.trans (by decide +kernel : numericMixedCheck b11005 = true), Bool.true_or]

private theorem pass11005 : (mixedCheck b11005 || distinguishes numericPairs b11005 || distinguishes area38Feature b11005) = true := by
  rw [baseline11005, Bool.true_or]

def b11006 : Bucket := ([6805, 422, 1787], [[10, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11006 : b11006.2.all (fun w => decide (numericShortKey w = b11006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11006 : (mixedCheck b11006 || distinguishes numericPairs b11006) = true := by
  rw [show mixedCheck b11006 = true from (numericMixedCheck_eq b11006).symm.trans (by decide +kernel : numericMixedCheck b11006 = true), Bool.true_or]

private theorem pass11006 : (mixedCheck b11006 || distinguishes numericPairs b11006 || distinguishes area38Feature b11006) = true := by
  rw [baseline11006, Bool.true_or]

def b11007 : Bucket := ([6806, 390, 1515], [[8, 6, 5, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs11007 : b11007.2.all (fun w => decide (numericShortKey w = b11007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11007 : (mixedCheck b11007 || distinguishes numericPairs b11007) = true := by
  rw [show mixedCheck b11007 = true from (numericMixedCheck_eq b11007).symm.trans (by decide +kernel : numericMixedCheck b11007 = true), Bool.true_or]

private theorem pass11007 : (mixedCheck b11007 || distinguishes numericPairs b11007 || distinguishes area38Feature b11007) = true := by
  rw [baseline11007, Bool.true_or]

def chunk85 : List Bucket := [b10880, b10881, b10882, b10883, b10884, b10885, b10886, b10887, b10888, b10889, b10890, b10891, b10892, b10893, b10894, b10895, b10896, b10897, b10898, b10899, b10900, b10901, b10902, b10903, b10904, b10905, b10906, b10907, b10908, b10909, b10910, b10911, b10912, b10913, b10914, b10915, b10916, b10917, b10918, b10919, b10920, b10921, b10922, b10923, b10924, b10925, b10926, b10927, b10928, b10929, b10930, b10931, b10932, b10933, b10934, b10935, b10936, b10937, b10938, b10939, b10940, b10941, b10942, b10943, b10944, b10945, b10946, b10947, b10948, b10949, b10950, b10951, b10952, b10953, b10954, b10955, b10956, b10957, b10958, b10959, b10960, b10961, b10962, b10963, b10964, b10965, b10966, b10967, b10968, b10969, b10970, b10971, b10972, b10973, b10974, b10975, b10976, b10977, b10978, b10979, b10980, b10981, b10982, b10983, b10984, b10985, b10986, b10987, b10988, b10989, b10990, b10991, b10992, b10993, b10994, b10995, b10996, b10997, b10998, b10999, b11000, b11001, b11002, b11003, b11004, b11005, b11006, b11007]

theorem chunk85_checks : chunk85.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk85, List.all_cons, List.all_nil, Bool.true_and, pass10880, pass10881, pass10882, pass10883, pass10884, pass10885, pass10886, pass10887, pass10888, pass10889, pass10890, pass10891, pass10892, pass10893, pass10894, pass10895, pass10896, pass10897, pass10898, pass10899, pass10900, pass10901, pass10902, pass10903, pass10904, pass10905, pass10906, pass10907, pass10908, pass10909, pass10910, pass10911, pass10912, pass10913, pass10914, pass10915, pass10916, pass10917, pass10918, pass10919, pass10920, pass10921, pass10922, pass10923, pass10924, pass10925, pass10926, pass10927, pass10928, pass10929, pass10930, pass10931, pass10932, pass10933, pass10934, pass10935, pass10936, pass10937, pass10938, pass10939, pass10940, pass10941, pass10942, pass10943, pass10944, pass10945, pass10946, pass10947, pass10948, pass10949, pass10950, pass10951, pass10952, pass10953, pass10954, pass10955, pass10956, pass10957, pass10958, pass10959, pass10960, pass10961, pass10962, pass10963, pass10964, pass10965, pass10966, pass10967, pass10968, pass10969, pass10970, pass10971, pass10972, pass10973, pass10974, pass10975, pass10976, pass10977, pass10978, pass10979, pass10980, pass10981, pass10982, pass10983, pass10984, pass10985, pass10986, pass10987, pass10988, pass10989, pass10990, pass10991, pass10992, pass10993, pass10994, pass10995, pass10996, pass10997, pass10998, pass10999, pass11000, pass11001, pass11002, pass11003, pass11004, pass11005, pass11006, pass11007]

theorem chunk85_keys : chunk85.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk85, List.all_cons, List.all_nil, Bool.true_and, hs10880, hs10881, hs10882, hs10883, hs10884, hs10885, hs10886, hs10887, hs10888, hs10889, hs10890, hs10891, hs10892, hs10893, hs10894, hs10895, hs10896, hs10897, hs10898, hs10899, hs10900, hs10901, hs10902, hs10903, hs10904, hs10905, hs10906, hs10907, hs10908, hs10909, hs10910, hs10911, hs10912, hs10913, hs10914, hs10915, hs10916, hs10917, hs10918, hs10919, hs10920, hs10921, hs10922, hs10923, hs10924, hs10925, hs10926, hs10927, hs10928, hs10929, hs10930, hs10931, hs10932, hs10933, hs10934, hs10935, hs10936, hs10937, hs10938, hs10939, hs10940, hs10941, hs10942, hs10943, hs10944, hs10945, hs10946, hs10947, hs10948, hs10949, hs10950, hs10951, hs10952, hs10953, hs10954, hs10955, hs10956, hs10957, hs10958, hs10959, hs10960, hs10961, hs10962, hs10963, hs10964, hs10965, hs10966, hs10967, hs10968, hs10969, hs10970, hs10971, hs10972, hs10973, hs10974, hs10975, hs10976, hs10977, hs10978, hs10979, hs10980, hs10981, hs10982, hs10983, hs10984, hs10985, hs10986, hs10987, hs10988, hs10989, hs10990, hs10991, hs10992, hs10993, hs10994, hs10995, hs10996, hs10997, hs10998, hs10999, hs11000, hs11001, hs11002, hs11003, hs11004, hs11005, hs11006, hs11007]

end AllDiagrams.NumericCompact38
