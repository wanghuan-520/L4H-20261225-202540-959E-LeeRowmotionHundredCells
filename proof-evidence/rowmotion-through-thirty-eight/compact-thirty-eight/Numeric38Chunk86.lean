import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11008 : Bucket := ([6806, 406, 1627], [[8, 7, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11008 : b11008.2.all (fun w => decide (numericShortKey w = b11008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11008 : (mixedCheck b11008 || distinguishes numericPairs b11008) = true := by
  rw [show mixedCheck b11008 = true from (numericMixedCheck_eq b11008).symm.trans (by decide +kernel : numericMixedCheck b11008 = true), Bool.true_or]

private theorem pass11008 : (mixedCheck b11008 || distinguishes numericPairs b11008 || distinguishes area38Feature b11008) = true := by
  rw [baseline11008, Bool.true_or]

def b11009 : Bucket := ([6806, 429, 1817], [[11, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11009 : b11009.2.all (fun w => decide (numericShortKey w = b11009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11009 : (mixedCheck b11009 || distinguishes numericPairs b11009) = true := by
  rw [show mixedCheck b11009 = true from (numericMixedCheck_eq b11009).symm.trans (by decide +kernel : numericMixedCheck b11009 = true), Bool.true_or]

private theorem pass11009 : (mixedCheck b11009 || distinguishes numericPairs b11009 || distinguishes area38Feature b11009) = true := by
  rw [baseline11009, Bool.true_or]

def b11010 : Bucket := ([6807, 383, 1483], [[8, 6, 5, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs11010 : b11010.2.all (fun w => decide (numericShortKey w = b11010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11010 : (mixedCheck b11010 || distinguishes numericPairs b11010) = true := by
  rw [show mixedCheck b11010 = true from (numericMixedCheck_eq b11010).symm.trans (by decide +kernel : numericMixedCheck b11010 = true), Bool.true_or]

private theorem pass11010 : (mixedCheck b11010 || distinguishes numericPairs b11010 || distinguishes area38Feature b11010) = true := by
  rw [baseline11010, Bool.true_or]

def b11011 : Bucket := ([6807, 411, 1672], [[8, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11011 : b11011.2.all (fun w => decide (numericShortKey w = b11011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11011 : (mixedCheck b11011 || distinguishes numericPairs b11011) = true := by
  rw [show mixedCheck b11011 = true from (numericMixedCheck_eq b11011).symm.trans (by decide +kernel : numericMixedCheck b11011 = true), Bool.true_or]

private theorem pass11011 : (mixedCheck b11011 || distinguishes numericPairs b11011 || distinguishes area38Feature b11011) = true := by
  rw [baseline11011, Bool.true_or]

def b11012 : Bucket := ([6808, 404, 1608], [[7, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11012 : b11012.2.all (fun w => decide (numericShortKey w = b11012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11012 : (mixedCheck b11012 || distinguishes numericPairs b11012) = true := by
  rw [show mixedCheck b11012 = true from (numericMixedCheck_eq b11012).symm.trans (by decide +kernel : numericMixedCheck b11012 = true), Bool.true_or]

private theorem pass11012 : (mixedCheck b11012 || distinguishes numericPairs b11012 || distinguishes area38Feature b11012) = true := by
  rw [baseline11012, Bool.true_or]

def b11013 : Bucket := ([6809, 409, 1629], [[9, 8, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11013 : b11013.2.all (fun w => decide (numericShortKey w = b11013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11013 : (mixedCheck b11013 || distinguishes numericPairs b11013) = true := by
  rw [show mixedCheck b11013 = true from (numericMixedCheck_eq b11013).symm.trans (by decide +kernel : numericMixedCheck b11013 = true), Bool.true_or]

private theorem pass11013 : (mixedCheck b11013 || distinguishes numericPairs b11013 || distinguishes area38Feature b11013) = true := by
  rw [baseline11013, Bool.true_or]

def b11014 : Bucket := ([6809, 413, 1659], [[8, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11014 : b11014.2.all (fun w => decide (numericShortKey w = b11014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11014 : (mixedCheck b11014 || distinguishes numericPairs b11014) = true := by
  rw [show mixedCheck b11014 = true from (numericMixedCheck_eq b11014).symm.trans (by decide +kernel : numericMixedCheck b11014 = true), Bool.true_or]

private theorem pass11014 : (mixedCheck b11014 || distinguishes numericPairs b11014 || distinguishes area38Feature b11014) = true := by
  rw [baseline11014, Bool.true_or]

def b11015 : Bucket := ([6810, 419, 1714], [[9, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11015 : b11015.2.all (fun w => decide (numericShortKey w = b11015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11015 : (mixedCheck b11015 || distinguishes numericPairs b11015) = true := by
  rw [show mixedCheck b11015 = true from (numericMixedCheck_eq b11015).symm.trans (by decide +kernel : numericMixedCheck b11015 = true), Bool.true_or]

private theorem pass11015 : (mixedCheck b11015 || distinguishes numericPairs b11015 || distinguishes area38Feature b11015) = true := by
  rw [baseline11015, Bool.true_or]

def b11016 : Bucket := ([6812, 402, 1594], [[7, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11016 : b11016.2.all (fun w => decide (numericShortKey w = b11016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11016 : (mixedCheck b11016 || distinguishes numericPairs b11016) = true := by
  rw [show mixedCheck b11016 = true from (numericMixedCheck_eq b11016).symm.trans (by decide +kernel : numericMixedCheck b11016 = true), Bool.true_or]

private theorem pass11016 : (mixedCheck b11016 || distinguishes numericPairs b11016 || distinguishes area38Feature b11016) = true := by
  rw [baseline11016, Bool.true_or]

def b11017 : Bucket := ([6814, 413, 1678], [[8, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11017 : b11017.2.all (fun w => decide (numericShortKey w = b11017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11017 : (mixedCheck b11017 || distinguishes numericPairs b11017) = true := by
  rw [show mixedCheck b11017 = true from (numericMixedCheck_eq b11017).symm.trans (by decide +kernel : numericMixedCheck b11017 = true), Bool.true_or]

private theorem pass11017 : (mixedCheck b11017 || distinguishes numericPairs b11017 || distinguishes area38Feature b11017) = true := by
  rw [baseline11017, Bool.true_or]

def b11018 : Bucket := ([6815, 411, 1697], [[9, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11018 : b11018.2.all (fun w => decide (numericShortKey w = b11018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11018 : (mixedCheck b11018 || distinguishes numericPairs b11018) = true := by
  rw [show mixedCheck b11018 = true from (numericMixedCheck_eq b11018).symm.trans (by decide +kernel : numericMixedCheck b11018 = true), Bool.true_or]

private theorem pass11018 : (mixedCheck b11018 || distinguishes numericPairs b11018 || distinguishes area38Feature b11018) = true := by
  rw [baseline11018, Bool.true_or]

def b11019 : Bucket := ([6817, 408, 1643], [[8, 8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11019 : b11019.2.all (fun w => decide (numericShortKey w = b11019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11019 : (mixedCheck b11019 || distinguishes numericPairs b11019) = true := by
  rw [show mixedCheck b11019 = true from (numericMixedCheck_eq b11019).symm.trans (by decide +kernel : numericMixedCheck b11019 = true), Bool.true_or]

private theorem pass11019 : (mixedCheck b11019 || distinguishes numericPairs b11019 || distinguishes area38Feature b11019) = true := by
  rw [baseline11019, Bool.true_or]

def b11020 : Bucket := ([6817, 410, 1655], [[8, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11020 : b11020.2.all (fun w => decide (numericShortKey w = b11020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11020 : (mixedCheck b11020 || distinguishes numericPairs b11020) = true := by
  rw [show mixedCheck b11020 = true from (numericMixedCheck_eq b11020).symm.trans (by decide +kernel : numericMixedCheck b11020 = true), Bool.true_or]

private theorem pass11020 : (mixedCheck b11020 || distinguishes numericPairs b11020 || distinguishes area38Feature b11020) = true := by
  rw [baseline11020, Bool.true_or]

def b11021 : Bucket := ([6817, 416, 1701], [[8, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11021 : b11021.2.all (fun w => decide (numericShortKey w = b11021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11021 : (mixedCheck b11021 || distinguishes numericPairs b11021) = true := by
  rw [show mixedCheck b11021 = true from (numericMixedCheck_eq b11021).symm.trans (by decide +kernel : numericMixedCheck b11021 = true), Bool.true_or]

private theorem pass11021 : (mixedCheck b11021 || distinguishes numericPairs b11021 || distinguishes area38Feature b11021) = true := by
  rw [baseline11021, Bool.true_or]

def b11022 : Bucket := ([6818, 417, 1697], [[10, 10, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11022 : b11022.2.all (fun w => decide (numericShortKey w = b11022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11022 : (mixedCheck b11022 || distinguishes numericPairs b11022) = true := by
  rw [show mixedCheck b11022 = true from (numericMixedCheck_eq b11022).symm.trans (by decide +kernel : numericMixedCheck b11022 = true), Bool.true_or]

private theorem pass11022 : (mixedCheck b11022 || distinguishes numericPairs b11022 || distinguishes area38Feature b11022) = true := by
  rw [baseline11022, Bool.true_or]

def b11023 : Bucket := ([6819, 388, 1529], [[8, 6, 5, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs11023 : b11023.2.all (fun w => decide (numericShortKey w = b11023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11023 : (mixedCheck b11023 || distinguishes numericPairs b11023) = true := by
  rw [show mixedCheck b11023 = true from (numericMixedCheck_eq b11023).symm.trans (by decide +kernel : numericMixedCheck b11023 = true), Bool.true_or]

private theorem pass11023 : (mixedCheck b11023 || distinguishes numericPairs b11023 || distinguishes area38Feature b11023) = true := by
  rw [baseline11023, Bool.true_or]

def b11024 : Bucket := ([6819, 393, 1541], [[8, 8, 7, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs11024 : b11024.2.all (fun w => decide (numericShortKey w = b11024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11024 : (mixedCheck b11024 || distinguishes numericPairs b11024) = true := by
  rw [show mixedCheck b11024 = true from (numericMixedCheck_eq b11024).symm.trans (by decide +kernel : numericMixedCheck b11024 = true), Bool.true_or]

private theorem pass11024 : (mixedCheck b11024 || distinguishes numericPairs b11024 || distinguishes area38Feature b11024) = true := by
  rw [baseline11024, Bool.true_or]

def b11025 : Bucket := ([6819, 402, 1599], [[7, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11025 : b11025.2.all (fun w => decide (numericShortKey w = b11025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11025 : (mixedCheck b11025 || distinguishes numericPairs b11025) = true := by
  rw [show mixedCheck b11025 = true from (numericMixedCheck_eq b11025).symm.trans (by decide +kernel : numericMixedCheck b11025 = true), Bool.true_or]

private theorem pass11025 : (mixedCheck b11025 || distinguishes numericPairs b11025 || distinguishes area38Feature b11025) = true := by
  rw [baseline11025, Bool.true_or]

def b11026 : Bucket := ([6821, 408, 1684], [[10, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11026 : b11026.2.all (fun w => decide (numericShortKey w = b11026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11026 : (mixedCheck b11026 || distinguishes numericPairs b11026) = true := by
  rw [show mixedCheck b11026 = true from (numericMixedCheck_eq b11026).symm.trans (by decide +kernel : numericMixedCheck b11026 = true), Bool.true_or]

private theorem pass11026 : (mixedCheck b11026 || distinguishes numericPairs b11026 || distinguishes area38Feature b11026) = true := by
  rw [baseline11026, Bool.true_or]

def b11027 : Bucket := ([6821, 420, 1745], [[9, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11027 : b11027.2.all (fun w => decide (numericShortKey w = b11027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11027 : (mixedCheck b11027 || distinguishes numericPairs b11027) = true := by
  rw [show mixedCheck b11027 = true from (numericMixedCheck_eq b11027).symm.trans (by decide +kernel : numericMixedCheck b11027 = true), Bool.true_or]

private theorem pass11027 : (mixedCheck b11027 || distinguishes numericPairs b11027 || distinguishes area38Feature b11027) = true := by
  rw [baseline11027, Bool.true_or]

def b11028 : Bucket := ([6822, 408, 1651], [[8, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11028 : b11028.2.all (fun w => decide (numericShortKey w = b11028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11028 : (mixedCheck b11028 || distinguishes numericPairs b11028) = true := by
  rw [show mixedCheck b11028 = true from (numericMixedCheck_eq b11028).symm.trans (by decide +kernel : numericMixedCheck b11028 = true), Bool.true_or]

private theorem pass11028 : (mixedCheck b11028 || distinguishes numericPairs b11028 || distinguishes area38Feature b11028) = true := by
  rw [baseline11028, Bool.true_or]

def b11029 : Bucket := ([6823, 416, 1710], [[10, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11029 : b11029.2.all (fun w => decide (numericShortKey w = b11029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11029 : (mixedCheck b11029 || distinguishes numericPairs b11029) = true := by
  rw [show mixedCheck b11029 = true from (numericMixedCheck_eq b11029).symm.trans (by decide +kernel : numericMixedCheck b11029 = true), Bool.true_or]

private theorem pass11029 : (mixedCheck b11029 || distinguishes numericPairs b11029 || distinguishes area38Feature b11029) = true := by
  rw [baseline11029, Bool.true_or]

def b11030 : Bucket := ([6824, 409, 1682], [[9, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11030 : b11030.2.all (fun w => decide (numericShortKey w = b11030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11030 : (mixedCheck b11030 || distinguishes numericPairs b11030) = true := by
  rw [show mixedCheck b11030 = true from (numericMixedCheck_eq b11030).symm.trans (by decide +kernel : numericMixedCheck b11030 = true), Bool.true_or]

private theorem pass11030 : (mixedCheck b11030 || distinguishes numericPairs b11030 || distinguishes area38Feature b11030) = true := by
  rw [baseline11030, Bool.true_or]

def b11031 : Bucket := ([6825, 404, 1618], [[9, 8, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs11031 : b11031.2.all (fun w => decide (numericShortKey w = b11031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11031 : (mixedCheck b11031 || distinguishes numericPairs b11031) = true := by
  rw [show mixedCheck b11031 = true from (numericMixedCheck_eq b11031).symm.trans (by decide +kernel : numericMixedCheck b11031 = true), Bool.true_or]

private theorem pass11031 : (mixedCheck b11031 || distinguishes numericPairs b11031 || distinguishes area38Feature b11031) = true := by
  rw [baseline11031, Bool.true_or]

def b11032 : Bucket := ([6825, 422, 1731], [[10, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11032 : b11032.2.all (fun w => decide (numericShortKey w = b11032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11032 : (mixedCheck b11032 || distinguishes numericPairs b11032) = true := by
  rw [show mixedCheck b11032 = true from (numericMixedCheck_eq b11032).symm.trans (by decide +kernel : numericMixedCheck b11032 = true), Bool.true_or]

private theorem pass11032 : (mixedCheck b11032 || distinguishes numericPairs b11032 || distinguishes area38Feature b11032) = true := by
  rw [baseline11032, Bool.true_or]

def b11033 : Bucket := ([6825, 429, 1807], [[11, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11033 : b11033.2.all (fun w => decide (numericShortKey w = b11033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11033 : (mixedCheck b11033 || distinguishes numericPairs b11033) = true := by
  rw [show mixedCheck b11033 = true from (numericMixedCheck_eq b11033).symm.trans (by decide +kernel : numericMixedCheck b11033 = true), Bool.true_or]

private theorem pass11033 : (mixedCheck b11033 || distinguishes numericPairs b11033 || distinguishes area38Feature b11033) = true := by
  rw [baseline11033, Bool.true_or]

def b11034 : Bucket := ([6826, 395, 1588], [[10, 6, 5, 5, 4, 4, 1, 1, 1, 1], [10, 6, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs11034 : b11034.2.all (fun w => decide (numericShortKey w = b11034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11034 : (mixedCheck b11034 || distinguishes numericPairs b11034) = true := by
  rw [show mixedCheck b11034 = true from (numericMixedCheck_eq b11034).symm.trans (by decide +kernel : numericMixedCheck b11034 = true), Bool.true_or]

private theorem pass11034 : (mixedCheck b11034 || distinguishes numericPairs b11034 || distinguishes area38Feature b11034) = true := by
  rw [baseline11034, Bool.true_or]

def b11035 : Bucket := ([6826, 408, 1642], [[7, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11035 : b11035.2.all (fun w => decide (numericShortKey w = b11035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11035 : (mixedCheck b11035 || distinguishes numericPairs b11035) = true := by
  rw [show mixedCheck b11035 = true from (numericMixedCheck_eq b11035).symm.trans (by decide +kernel : numericMixedCheck b11035 = true), Bool.true_or]

private theorem pass11035 : (mixedCheck b11035 || distinguishes numericPairs b11035 || distinguishes area38Feature b11035) = true := by
  rw [baseline11035, Bool.true_or]

def b11036 : Bucket := ([6827, 385, 1501], [[9, 6, 5, 5, 4, 4, 2, 2, 1], [9, 8, 6, 6, 4, 2, 1, 1, 1]])

private theorem hs11036 : b11036.2.all (fun w => decide (numericShortKey w = b11036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11036 : (mixedCheck b11036 || distinguishes numericPairs b11036) = true := by
  rw [show mixedCheck b11036 = true from (numericMixedCheck_eq b11036).symm.trans (by decide +kernel : numericMixedCheck b11036 = true), Bool.true_or]

private theorem pass11036 : (mixedCheck b11036 || distinguishes numericPairs b11036 || distinguishes area38Feature b11036) = true := by
  rw [baseline11036, Bool.true_or]

def b11037 : Bucket := ([6827, 405, 1628], [[8, 8, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11037 : b11037.2.all (fun w => decide (numericShortKey w = b11037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11037 : (mixedCheck b11037 || distinguishes numericPairs b11037) = true := by
  rw [show mixedCheck b11037 = true from (numericMixedCheck_eq b11037).symm.trans (by decide +kernel : numericMixedCheck b11037 = true), Bool.true_or]

private theorem pass11037 : (mixedCheck b11037 || distinguishes numericPairs b11037 || distinguishes area38Feature b11037) = true := by
  rw [baseline11037, Bool.true_or]

def b11038 : Bucket := ([6832, 407, 1636], [[10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs11038 : b11038.2.all (fun w => decide (numericShortKey w = b11038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11038 : (mixedCheck b11038 || distinguishes numericPairs b11038) = true := by
  rw [show mixedCheck b11038 = true from (numericMixedCheck_eq b11038).symm.trans (by decide +kernel : numericMixedCheck b11038 = true), Bool.true_or]

private theorem pass11038 : (mixedCheck b11038 || distinguishes numericPairs b11038 || distinguishes area38Feature b11038) = true := by
  rw [baseline11038, Bool.true_or]

def b11039 : Bucket := ([6833, 405, 1655], [[10, 7, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11039 : b11039.2.all (fun w => decide (numericShortKey w = b11039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11039 : (mixedCheck b11039 || distinguishes numericPairs b11039) = true := by
  rw [show mixedCheck b11039 = true from (numericMixedCheck_eq b11039).symm.trans (by decide +kernel : numericMixedCheck b11039 = true), Bool.true_or]

private theorem pass11039 : (mixedCheck b11039 || distinguishes numericPairs b11039 || distinguishes area38Feature b11039) = true := by
  rw [baseline11039, Bool.true_or]

def b11040 : Bucket := ([6833, 406, 1648], [[8, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11040 : b11040.2.all (fun w => decide (numericShortKey w = b11040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11040 : (mixedCheck b11040 || distinguishes numericPairs b11040) = true := by
  rw [show mixedCheck b11040 = true from (numericMixedCheck_eq b11040).symm.trans (by decide +kernel : numericMixedCheck b11040 = true), Bool.true_or]

private theorem pass11040 : (mixedCheck b11040 || distinguishes numericPairs b11040 || distinguishes area38Feature b11040) = true := by
  rw [baseline11040, Bool.true_or]

def b11041 : Bucket := ([6834, 390, 1527], [[9, 6, 5, 4, 4, 3, 3, 2, 2], [9, 9, 7, 5, 3, 2, 1, 1, 1]])

private theorem hs11041 : b11041.2.all (fun w => decide (numericShortKey w = b11041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11041 : (mixedCheck b11041 || distinguishes numericPairs b11041) = true := by
  rw [show mixedCheck b11041 = true from (numericMixedCheck_eq b11041).symm.trans (by decide +kernel : numericMixedCheck b11041 = true), Bool.true_or]

private theorem pass11041 : (mixedCheck b11041 || distinguishes numericPairs b11041 || distinguishes area38Feature b11041) = true := by
  rw [baseline11041, Bool.true_or]

def b11042 : Bucket := ([6834, 400, 1601], [[9, 7, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11042 : b11042.2.all (fun w => decide (numericShortKey w = b11042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11042 : (mixedCheck b11042 || distinguishes numericPairs b11042) = true := by
  rw [show mixedCheck b11042 = true from (numericMixedCheck_eq b11042).symm.trans (by decide +kernel : numericMixedCheck b11042 = true), Bool.true_or]

private theorem pass11042 : (mixedCheck b11042 || distinguishes numericPairs b11042 || distinguishes area38Feature b11042) = true := by
  rw [baseline11042, Bool.true_or]

def b11043 : Bucket := ([6834, 412, 1686], [[8, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11043 : b11043.2.all (fun w => decide (numericShortKey w = b11043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11043 : (mixedCheck b11043 || distinguishes numericPairs b11043) = true := by
  rw [show mixedCheck b11043 = true from (numericMixedCheck_eq b11043).symm.trans (by decide +kernel : numericMixedCheck b11043 = true), Bool.true_or]

private theorem pass11043 : (mixedCheck b11043 || distinguishes numericPairs b11043 || distinguishes area38Feature b11043) = true := by
  rw [baseline11043, Bool.true_or]

def b11044 : Bucket := ([6834, 415, 1711], [[11, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11044 : b11044.2.all (fun w => decide (numericShortKey w = b11044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11044 : (mixedCheck b11044 || distinguishes numericPairs b11044) = true := by
  rw [show mixedCheck b11044 = true from (numericMixedCheck_eq b11044).symm.trans (by decide +kernel : numericMixedCheck b11044 = true), Bool.true_or]

private theorem pass11044 : (mixedCheck b11044 || distinguishes numericPairs b11044 || distinguishes area38Feature b11044) = true := by
  rw [baseline11044, Bool.true_or]

def b11045 : Bucket := ([6834, 422, 1771], [[11, 9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11045 : b11045.2.all (fun w => decide (numericShortKey w = b11045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11045 : (mixedCheck b11045 || distinguishes numericPairs b11045) = true := by
  rw [show mixedCheck b11045 = true from (numericMixedCheck_eq b11045).symm.trans (by decide +kernel : numericMixedCheck b11045 = true), Bool.true_or]

private theorem pass11045 : (mixedCheck b11045 || distinguishes numericPairs b11045 || distinguishes area38Feature b11045) = true := by
  rw [baseline11045, Bool.true_or]

def b11046 : Bucket := ([6835, 401, 1600], [[10, 7, 4, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11046 : b11046.2.all (fun w => decide (numericShortKey w = b11046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11046 : (mixedCheck b11046 || distinguishes numericPairs b11046) = true := by
  rw [show mixedCheck b11046 = true from (numericMixedCheck_eq b11046).symm.trans (by decide +kernel : numericMixedCheck b11046 = true), Bool.true_or]

private theorem pass11046 : (mixedCheck b11046 || distinguishes numericPairs b11046 || distinguishes area38Feature b11046) = true := by
  rw [baseline11046, Bool.true_or]

def b11047 : Bucket := ([6835, 409, 1658], [[8, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11047 : b11047.2.all (fun w => decide (numericShortKey w = b11047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11047 : (mixedCheck b11047 || distinguishes numericPairs b11047) = true := by
  rw [show mixedCheck b11047 = true from (numericMixedCheck_eq b11047).symm.trans (by decide +kernel : numericMixedCheck b11047 = true), Bool.true_or]

private theorem pass11047 : (mixedCheck b11047 || distinguishes numericPairs b11047 || distinguishes area38Feature b11047) = true := by
  rw [baseline11047, Bool.true_or]

def b11048 : Bucket := ([6837, 395, 1580], [[8, 6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11048 : b11048.2.all (fun w => decide (numericShortKey w = b11048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11048 : (mixedCheck b11048 || distinguishes numericPairs b11048) = true := by
  rw [show mixedCheck b11048 = true from (numericMixedCheck_eq b11048).symm.trans (by decide +kernel : numericMixedCheck b11048 = true), Bool.true_or]

private theorem pass11048 : (mixedCheck b11048 || distinguishes numericPairs b11048 || distinguishes area38Feature b11048) = true := by
  rw [baseline11048, Bool.true_or]

def b11049 : Bucket := ([6837, 402, 1612], [[8, 8, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs11049 : b11049.2.all (fun w => decide (numericShortKey w = b11049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11049 : (mixedCheck b11049 || distinguishes numericPairs b11049) = true := by
  rw [show mixedCheck b11049 = true from (numericMixedCheck_eq b11049).symm.trans (by decide +kernel : numericMixedCheck b11049 = true), Bool.true_or]

private theorem pass11049 : (mixedCheck b11049 || distinguishes numericPairs b11049 || distinguishes area38Feature b11049) = true := by
  rw [baseline11049, Bool.true_or]

def b11050 : Bucket := ([6838, 390, 1548], [[9, 7, 5, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs11050 : b11050.2.all (fun w => decide (numericShortKey w = b11050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11050 : (mixedCheck b11050 || distinguishes numericPairs b11050) = true := by
  rw [show mixedCheck b11050 = true from (numericMixedCheck_eq b11050).symm.trans (by decide +kernel : numericMixedCheck b11050 = true), Bool.true_or]

private theorem pass11050 : (mixedCheck b11050 || distinguishes numericPairs b11050 || distinguishes area38Feature b11050) = true := by
  rw [baseline11050, Bool.true_or]

def b11051 : Bucket := ([6839, 417, 1754], [[11, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11051 : b11051.2.all (fun w => decide (numericShortKey w = b11051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11051 : (mixedCheck b11051 || distinguishes numericPairs b11051) = true := by
  rw [show mixedCheck b11051 = true from (numericMixedCheck_eq b11051).symm.trans (by decide +kernel : numericMixedCheck b11051 = true), Bool.true_or]

private theorem pass11051 : (mixedCheck b11051 || distinguishes numericPairs b11051 || distinguishes area38Feature b11051) = true := by
  rw [baseline11051, Bool.true_or]

def b11052 : Bucket := ([6839, 421, 1736], [[9, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11052 : b11052.2.all (fun w => decide (numericShortKey w = b11052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11052 : (mixedCheck b11052 || distinguishes numericPairs b11052) = true := by
  rw [show mixedCheck b11052 = true from (numericMixedCheck_eq b11052).symm.trans (by decide +kernel : numericMixedCheck b11052 = true), Bool.true_or]

private theorem pass11052 : (mixedCheck b11052 || distinguishes numericPairs b11052 || distinguishes area38Feature b11052) = true := by
  rw [baseline11052, Bool.true_or]

def b11053 : Bucket := ([6839, 427, 1825], [[11, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11053 : b11053.2.all (fun w => decide (numericShortKey w = b11053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11053 : (mixedCheck b11053 || distinguishes numericPairs b11053) = true := by
  rw [show mixedCheck b11053 = true from (numericMixedCheck_eq b11053).symm.trans (by decide +kernel : numericMixedCheck b11053 = true), Bool.true_or]

private theorem pass11053 : (mixedCheck b11053 || distinguishes numericPairs b11053 || distinguishes area38Feature b11053) = true := by
  rw [baseline11053, Bool.true_or]

def b11054 : Bucket := ([6841, 416, 1744], [[10, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11054 : b11054.2.all (fun w => decide (numericShortKey w = b11054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11054 : (mixedCheck b11054 || distinguishes numericPairs b11054) = true := by
  rw [show mixedCheck b11054 = true from (numericMixedCheck_eq b11054).symm.trans (by decide +kernel : numericMixedCheck b11054 = true), Bool.true_or]

private theorem pass11054 : (mixedCheck b11054 || distinguishes numericPairs b11054 || distinguishes area38Feature b11054) = true := by
  rw [baseline11054, Bool.true_or]

def b11055 : Bucket := ([6841, 427, 1806], [[12, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11055 : b11055.2.all (fun w => decide (numericShortKey w = b11055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11055 : (mixedCheck b11055 || distinguishes numericPairs b11055) = true := by
  rw [show mixedCheck b11055 = true from (numericMixedCheck_eq b11055).symm.trans (by decide +kernel : numericMixedCheck b11055 = true), Bool.true_or]

private theorem pass11055 : (mixedCheck b11055 || distinguishes numericPairs b11055 || distinguishes area38Feature b11055) = true := by
  rw [baseline11055, Bool.true_or]

def b11056 : Bucket := ([6843, 399, 1588], [[7, 7, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11056 : b11056.2.all (fun w => decide (numericShortKey w = b11056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11056 : (mixedCheck b11056 || distinguishes numericPairs b11056) = true := by
  rw [show mixedCheck b11056 = true from (numericMixedCheck_eq b11056).symm.trans (by decide +kernel : numericMixedCheck b11056 = true), Bool.true_or]

private theorem pass11056 : (mixedCheck b11056 || distinguishes numericPairs b11056 || distinguishes area38Feature b11056) = true := by
  rw [baseline11056, Bool.true_or]

def b11057 : Bucket := ([6843, 406, 1620], [[7, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11057 : b11057.2.all (fun w => decide (numericShortKey w = b11057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11057 : (mixedCheck b11057 || distinguishes numericPairs b11057) = true := by
  rw [show mixedCheck b11057 = true from (numericMixedCheck_eq b11057).symm.trans (by decide +kernel : numericMixedCheck b11057 = true), Bool.true_or]

private theorem pass11057 : (mixedCheck b11057 || distinguishes numericPairs b11057 || distinguishes area38Feature b11057) = true := by
  rw [baseline11057, Bool.true_or]

def b11058 : Bucket := ([6843, 420, 1750], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11058 : b11058.2.all (fun w => decide (numericShortKey w = b11058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11058 : (mixedCheck b11058 || distinguishes numericPairs b11058) = true := by
  rw [show mixedCheck b11058 = true from (numericMixedCheck_eq b11058).symm.trans (by decide +kernel : numericMixedCheck b11058 = true), Bool.true_or]

private theorem pass11058 : (mixedCheck b11058 || distinguishes numericPairs b11058 || distinguishes area38Feature b11058) = true := by
  rw [baseline11058, Bool.true_or]

def b11059 : Bucket := ([6845, 393, 1535], [[8, 7, 7, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs11059 : b11059.2.all (fun w => decide (numericShortKey w = b11059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11059 : (mixedCheck b11059 || distinguishes numericPairs b11059) = true := by
  rw [show mixedCheck b11059 = true from (numericMixedCheck_eq b11059).symm.trans (by decide +kernel : numericMixedCheck b11059 = true), Bool.true_or]

private theorem pass11059 : (mixedCheck b11059 || distinguishes numericPairs b11059 || distinguishes area38Feature b11059) = true := by
  rw [baseline11059, Bool.true_or]

def b11060 : Bucket := ([6845, 419, 1709], [[9, 9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11060 : b11060.2.all (fun w => decide (numericShortKey w = b11060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11060 : (mixedCheck b11060 || distinguishes numericPairs b11060) = true := by
  rw [show mixedCheck b11060 = true from (numericMixedCheck_eq b11060).symm.trans (by decide +kernel : numericMixedCheck b11060 = true), Bool.true_or]

private theorem pass11060 : (mixedCheck b11060 || distinguishes numericPairs b11060 || distinguishes area38Feature b11060) = true := by
  rw [baseline11060, Bool.true_or]

def b11061 : Bucket := ([6846, 395, 1568], [[9, 8, 5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs11061 : b11061.2.all (fun w => decide (numericShortKey w = b11061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11061 : (mixedCheck b11061 || distinguishes numericPairs b11061) = true := by
  rw [show mixedCheck b11061 = true from (numericMixedCheck_eq b11061).symm.trans (by decide +kernel : numericMixedCheck b11061 = true), Bool.true_or]

private theorem pass11061 : (mixedCheck b11061 || distinguishes numericPairs b11061 || distinguishes area38Feature b11061) = true := by
  rw [baseline11061, Bool.true_or]

def b11062 : Bucket := ([6846, 403, 1593], [[9, 7, 6, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs11062 : b11062.2.all (fun w => decide (numericShortKey w = b11062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11062 : (mixedCheck b11062 || distinguishes numericPairs b11062) = true := by
  rw [show mixedCheck b11062 = true from (numericMixedCheck_eq b11062).symm.trans (by decide +kernel : numericMixedCheck b11062 = true), Bool.true_or]

private theorem pass11062 : (mixedCheck b11062 || distinguishes numericPairs b11062 || distinguishes area38Feature b11062) = true := by
  rw [baseline11062, Bool.true_or]

def b11063 : Bucket := ([6846, 421, 1745], [[9, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11063 : b11063.2.all (fun w => decide (numericShortKey w = b11063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11063 : (mixedCheck b11063 || distinguishes numericPairs b11063) = true := by
  rw [show mixedCheck b11063 = true from (numericMixedCheck_eq b11063).symm.trans (by decide +kernel : numericMixedCheck b11063 = true), Bool.true_or]

private theorem pass11063 : (mixedCheck b11063 || distinguishes numericPairs b11063 || distinguishes area38Feature b11063) = true := by
  rw [baseline11063, Bool.true_or]

def b11064 : Bucket := ([6847, 392, 1549], [[8, 7, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs11064 : b11064.2.all (fun w => decide (numericShortKey w = b11064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11064 : (mixedCheck b11064 || distinguishes numericPairs b11064) = true := by
  rw [show mixedCheck b11064 = true from (numericMixedCheck_eq b11064).symm.trans (by decide +kernel : numericMixedCheck b11064 = true), Bool.true_or]

private theorem pass11064 : (mixedCheck b11064 || distinguishes numericPairs b11064 || distinguishes area38Feature b11064) = true := by
  rw [baseline11064, Bool.true_or]

def b11065 : Bucket := ([6848, 407, 1628], [[7, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11065 : b11065.2.all (fun w => decide (numericShortKey w = b11065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11065 : (mixedCheck b11065 || distinguishes numericPairs b11065) = true := by
  rw [show mixedCheck b11065 = true from (numericMixedCheck_eq b11065).symm.trans (by decide +kernel : numericMixedCheck b11065 = true), Bool.true_or]

private theorem pass11065 : (mixedCheck b11065 || distinguishes numericPairs b11065 || distinguishes area38Feature b11065) = true := by
  rw [baseline11065, Bool.true_or]

def b11066 : Bucket := ([6848, 422, 1788], [[10, 7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11066 : b11066.2.all (fun w => decide (numericShortKey w = b11066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11066 : (mixedCheck b11066 || distinguishes numericPairs b11066) = true := by
  rw [show mixedCheck b11066 = true from (numericMixedCheck_eq b11066).symm.trans (by decide +kernel : numericMixedCheck b11066 = true), Bool.true_or]

private theorem pass11066 : (mixedCheck b11066 || distinguishes numericPairs b11066 || distinguishes area38Feature b11066) = true := by
  rw [baseline11066, Bool.true_or]

def b11067 : Bucket := ([6849, 414, 1692], [[9, 9, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11067 : b11067.2.all (fun w => decide (numericShortKey w = b11067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11067 : (mixedCheck b11067 || distinguishes numericPairs b11067) = true := by
  rw [show mixedCheck b11067 = true from (numericMixedCheck_eq b11067).symm.trans (by decide +kernel : numericMixedCheck b11067 = true), Bool.true_or]

private theorem pass11067 : (mixedCheck b11067 || distinguishes numericPairs b11067 || distinguishes area38Feature b11067) = true := by
  rw [baseline11067, Bool.true_or]

def b11068 : Bucket := ([6849, 418, 1716], [[11, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11068 : b11068.2.all (fun w => decide (numericShortKey w = b11068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11068 : (mixedCheck b11068 || distinguishes numericPairs b11068) = true := by
  rw [show mixedCheck b11068 = true from (numericMixedCheck_eq b11068).symm.trans (by decide +kernel : numericMixedCheck b11068 = true), Bool.true_or]

private theorem pass11068 : (mixedCheck b11068 || distinguishes numericPairs b11068 || distinguishes area38Feature b11068) = true := by
  rw [baseline11068, Bool.true_or]

def b11069 : Bucket := ([6850, 390, 1527], [[9, 6, 6, 5, 3, 3, 3, 2, 1], [9, 8, 7, 4, 4, 3, 1, 1, 1]])

private theorem hs11069 : b11069.2.all (fun w => decide (numericShortKey w = b11069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11069 : (mixedCheck b11069 || distinguishes numericPairs b11069) = true := by
  rw [show mixedCheck b11069 = true from (numericMixedCheck_eq b11069).symm.trans (by decide +kernel : numericMixedCheck b11069 = true), Bool.true_or]

private theorem pass11069 : (mixedCheck b11069 || distinguishes numericPairs b11069 || distinguishes area38Feature b11069) = true := by
  rw [baseline11069, Bool.true_or]

def b11070 : Bucket := ([6850, 393, 1545], [[9, 6, 6, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 3, 3, 1, 1, 1]])

private theorem hs11070 : b11070.2.all (fun w => decide (numericShortKey w = b11070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11070 : (mixedCheck b11070 || distinguishes numericPairs b11070) = true := by
  rw [show mixedCheck b11070 = true from (numericMixedCheck_eq b11070).symm.trans (by decide +kernel : numericMixedCheck b11070 = true), Bool.true_or]

private theorem pass11070 : (mixedCheck b11070 || distinguishes numericPairs b11070 || distinguishes area38Feature b11070) = true := by
  rw [baseline11070, Bool.true_or]

def b11071 : Bucket := ([6851, 405, 1601], [[9, 8, 5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs11071 : b11071.2.all (fun w => decide (numericShortKey w = b11071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11071 : (mixedCheck b11071 || distinguishes numericPairs b11071) = true := by
  rw [show mixedCheck b11071 = true from (numericMixedCheck_eq b11071).symm.trans (by decide +kernel : numericMixedCheck b11071 = true), Bool.true_or]

private theorem pass11071 : (mixedCheck b11071 || distinguishes numericPairs b11071 || distinguishes area38Feature b11071) = true := by
  rw [baseline11071, Bool.true_or]

def b11072 : Bucket := ([6852, 406, 1640], [[9, 7, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11072 : b11072.2.all (fun w => decide (numericShortKey w = b11072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11072 : (mixedCheck b11072 || distinguishes numericPairs b11072) = true := by
  rw [show mixedCheck b11072 = true from (numericMixedCheck_eq b11072).symm.trans (by decide +kernel : numericMixedCheck b11072 = true), Bool.true_or]

private theorem pass11072 : (mixedCheck b11072 || distinguishes numericPairs b11072 || distinguishes area38Feature b11072) = true := by
  rw [baseline11072, Bool.true_or]

def b11073 : Bucket := ([6852, 415, 1699], [[9, 8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11073 : b11073.2.all (fun w => decide (numericShortKey w = b11073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11073 : (mixedCheck b11073 || distinguishes numericPairs b11073) = true := by
  rw [show mixedCheck b11073 = true from (numericMixedCheck_eq b11073).symm.trans (by decide +kernel : numericMixedCheck b11073 = true), Bool.true_or]

private theorem pass11073 : (mixedCheck b11073 || distinguishes numericPairs b11073 || distinguishes area38Feature b11073) = true := by
  rw [baseline11073, Bool.true_or]

def b11074 : Bucket := ([6852, 422, 1775], [[11, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11074 : b11074.2.all (fun w => decide (numericShortKey w = b11074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11074 : (mixedCheck b11074 || distinguishes numericPairs b11074) = true := by
  rw [show mixedCheck b11074 = true from (numericMixedCheck_eq b11074).symm.trans (by decide +kernel : numericMixedCheck b11074 = true), Bool.true_or]

private theorem pass11074 : (mixedCheck b11074 || distinguishes numericPairs b11074 || distinguishes area38Feature b11074) = true := by
  rw [baseline11074, Bool.true_or]

def b11075 : Bucket := ([6853, 386, 1492], [[8, 8, 6, 5, 4, 3, 2, 1, 1]])

private theorem hs11075 : b11075.2.all (fun w => decide (numericShortKey w = b11075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11075 : (mixedCheck b11075 || distinguishes numericPairs b11075) = true := by
  rw [show mixedCheck b11075 = true from (numericMixedCheck_eq b11075).symm.trans (by decide +kernel : numericMixedCheck b11075 = true), Bool.true_or]

private theorem pass11075 : (mixedCheck b11075 || distinguishes numericPairs b11075 || distinguishes area38Feature b11075) = true := by
  rw [baseline11075, Bool.true_or]

def b11076 : Bucket := ([6853, 410, 1683], [[10, 9, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11076 : b11076.2.all (fun w => decide (numericShortKey w = b11076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11076 : (mixedCheck b11076 || distinguishes numericPairs b11076) = true := by
  rw [show mixedCheck b11076 = true from (numericMixedCheck_eq b11076).symm.trans (by decide +kernel : numericMixedCheck b11076 = true), Bool.true_or]

private theorem pass11076 : (mixedCheck b11076 || distinguishes numericPairs b11076 || distinguishes area38Feature b11076) = true := by
  rw [baseline11076, Bool.true_or]

def b11077 : Bucket := ([6855, 402, 1605], [[9, 9, 7, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11077 : b11077.2.all (fun w => decide (numericShortKey w = b11077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11077 : (mixedCheck b11077 || distinguishes numericPairs b11077) = true := by
  rw [show mixedCheck b11077 = true from (numericMixedCheck_eq b11077).symm.trans (by decide +kernel : numericMixedCheck b11077 = true), Bool.true_or]

private theorem pass11077 : (mixedCheck b11077 || distinguishes numericPairs b11077 || distinguishes area38Feature b11077) = true := by
  rw [baseline11077, Bool.true_or]

def b11078 : Bucket := ([6855, 410, 1635], [[10, 8, 5, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11078 : b11078.2.all (fun w => decide (numericShortKey w = b11078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11078 : (mixedCheck b11078 || distinguishes numericPairs b11078) = true := by
  rw [show mixedCheck b11078 = true from (numericMixedCheck_eq b11078).symm.trans (by decide +kernel : numericMixedCheck b11078 = true), Bool.true_or]

private theorem pass11078 : (mixedCheck b11078 || distinguishes numericPairs b11078 || distinguishes area38Feature b11078) = true := by
  rw [baseline11078, Bool.true_or]

def b11079 : Bucket := ([6856, 391, 1554], [[9, 7, 5, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs11079 : b11079.2.all (fun w => decide (numericShortKey w = b11079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11079 : (mixedCheck b11079 || distinguishes numericPairs b11079) = true := by
  rw [show mixedCheck b11079 = true from (numericMixedCheck_eq b11079).symm.trans (by decide +kernel : numericMixedCheck b11079 = true), Bool.true_or]

private theorem pass11079 : (mixedCheck b11079 || distinguishes numericPairs b11079 || distinguishes area38Feature b11079) = true := by
  rw [baseline11079, Bool.true_or]

def b11080 : Bucket := ([6857, 426, 1805], [[12, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], [12, 9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11080 : b11080.2.all (fun w => decide (numericShortKey w = b11080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11080 : (mixedCheck b11080 || distinguishes numericPairs b11080) = true := by
  rw [show mixedCheck b11080 = true from (numericMixedCheck_eq b11080).symm.trans (by decide +kernel : numericMixedCheck b11080 = true), Bool.true_or]

private theorem pass11080 : (mixedCheck b11080 || distinguishes numericPairs b11080 || distinguishes area38Feature b11080) = true := by
  rw [baseline11080, Bool.true_or]

def b11081 : Bucket := ([6858, 385, 1501], [[8, 7, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs11081 : b11081.2.all (fun w => decide (numericShortKey w = b11081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11081 : (mixedCheck b11081 || distinguishes numericPairs b11081) = true := by
  rw [show mixedCheck b11081 = true from (numericMixedCheck_eq b11081).symm.trans (by decide +kernel : numericMixedCheck b11081 = true), Bool.true_or]

private theorem pass11081 : (mixedCheck b11081 || distinguishes numericPairs b11081 || distinguishes area38Feature b11081) = true := by
  rw [baseline11081, Bool.true_or]

def b11082 : Bucket := ([6859, 406, 1627], [[7, 7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11082 : b11082.2.all (fun w => decide (numericShortKey w = b11082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11082 : (mixedCheck b11082 || distinguishes numericPairs b11082) = true := by
  rw [show mixedCheck b11082 = true from (numericMixedCheck_eq b11082).symm.trans (by decide +kernel : numericMixedCheck b11082 = true), Bool.true_or]

private theorem pass11082 : (mixedCheck b11082 || distinguishes numericPairs b11082 || distinguishes area38Feature b11082) = true := by
  rw [baseline11082, Bool.true_or]

def b11083 : Bucket := ([6860, 405, 1650], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11083 : b11083.2.all (fun w => decide (numericShortKey w = b11083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11083 : (mixedCheck b11083 || distinguishes numericPairs b11083) = true := by
  rw [show mixedCheck b11083 = true from (numericMixedCheck_eq b11083).symm.trans (by decide +kernel : numericMixedCheck b11083 = true), Bool.true_or]

private theorem pass11083 : (mixedCheck b11083 || distinguishes numericPairs b11083 || distinguishes area38Feature b11083) = true := by
  rw [baseline11083, Bool.true_or]

def b11084 : Bucket := ([6860, 418, 1713], [[9, 9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11084 : b11084.2.all (fun w => decide (numericShortKey w = b11084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11084 : (mixedCheck b11084 || distinguishes numericPairs b11084) = true := by
  rw [show mixedCheck b11084 = true from (numericMixedCheck_eq b11084).symm.trans (by decide +kernel : numericMixedCheck b11084 = true), Bool.true_or]

private theorem pass11084 : (mixedCheck b11084 || distinguishes numericPairs b11084 || distinguishes area38Feature b11084) = true := by
  rw [baseline11084, Bool.true_or]

def b11085 : Bucket := ([6861, 395, 1564], [[9, 7, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs11085 : b11085.2.all (fun w => decide (numericShortKey w = b11085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11085 : (mixedCheck b11085 || distinguishes numericPairs b11085) = true := by
  rw [show mixedCheck b11085 = true from (numericMixedCheck_eq b11085).symm.trans (by decide +kernel : numericMixedCheck b11085 = true), Bool.true_or]

private theorem pass11085 : (mixedCheck b11085 || distinguishes numericPairs b11085 || distinguishes area38Feature b11085) = true := by
  rw [baseline11085, Bool.true_or]

def b11086 : Bucket := ([6861, 429, 1810], [[11, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11086 : b11086.2.all (fun w => decide (numericShortKey w = b11086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11086 : (mixedCheck b11086 || distinguishes numericPairs b11086) = true := by
  rw [show mixedCheck b11086 = true from (numericMixedCheck_eq b11086).symm.trans (by decide +kernel : numericMixedCheck b11086 = true), Bool.true_or]

private theorem pass11086 : (mixedCheck b11086 || distinguishes numericPairs b11086 || distinguishes area38Feature b11086) = true := by
  rw [baseline11086, Bool.true_or]

def b11087 : Bucket := ([6861, 432, 1830], [[12, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11087 : b11087.2.all (fun w => decide (numericShortKey w = b11087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11087 : (mixedCheck b11087 || distinguishes numericPairs b11087) = true := by
  rw [show mixedCheck b11087 = true from (numericMixedCheck_eq b11087).symm.trans (by decide +kernel : numericMixedCheck b11087 = true), Bool.true_or]

private theorem pass11087 : (mixedCheck b11087 || distinguishes numericPairs b11087 || distinguishes area38Feature b11087) = true := by
  rw [baseline11087, Bool.true_or]

def b11088 : Bucket := ([6861, 433, 1822], [[12, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11088 : b11088.2.all (fun w => decide (numericShortKey w = b11088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11088 : (mixedCheck b11088 || distinguishes numericPairs b11088) = true := by
  rw [show mixedCheck b11088 = true from (numericMixedCheck_eq b11088).symm.trans (by decide +kernel : numericMixedCheck b11088 = true), Bool.true_or]

private theorem pass11088 : (mixedCheck b11088 || distinguishes numericPairs b11088 || distinguishes area38Feature b11088) = true := by
  rw [baseline11088, Bool.true_or]

def b11089 : Bucket := ([6863, 413, 1680], [[8, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11089 : b11089.2.all (fun w => decide (numericShortKey w = b11089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11089 : (mixedCheck b11089 || distinguishes numericPairs b11089) = true := by
  rw [show mixedCheck b11089 = true from (numericMixedCheck_eq b11089).symm.trans (by decide +kernel : numericMixedCheck b11089 = true), Bool.true_or]

private theorem pass11089 : (mixedCheck b11089 || distinguishes numericPairs b11089 || distinguishes area38Feature b11089) = true := by
  rw [baseline11089, Bool.true_or]

def b11090 : Bucket := ([6863, 422, 1782], [[10, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11090 : b11090.2.all (fun w => decide (numericShortKey w = b11090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11090 : (mixedCheck b11090 || distinguishes numericPairs b11090) = true := by
  rw [show mixedCheck b11090 = true from (numericMixedCheck_eq b11090).symm.trans (by decide +kernel : numericMixedCheck b11090 = true), Bool.true_or]

private theorem pass11090 : (mixedCheck b11090 || distinguishes numericPairs b11090 || distinguishes area38Feature b11090) = true := by
  rw [baseline11090, Bool.true_or]

def b11091 : Bucket := ([6864, 386, 1507], [[9, 6, 6, 5, 4, 3, 3, 1, 1], [9, 7, 7, 5, 4, 3, 1, 1, 1]])

private theorem hs11091 : b11091.2.all (fun w => decide (numericShortKey w = b11091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11091 : (mixedCheck b11091 || distinguishes numericPairs b11091) = true := by
  rw [show mixedCheck b11091 = true from (numericMixedCheck_eq b11091).symm.trans (by decide +kernel : numericMixedCheck b11091 = true), Bool.true_or]

private theorem pass11091 : (mixedCheck b11091 || distinguishes numericPairs b11091 || distinguishes area38Feature b11091) = true := by
  rw [baseline11091, Bool.true_or]

def b11092 : Bucket := ([6864, 402, 1617], [[9, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11092 : b11092.2.all (fun w => decide (numericShortKey w = b11092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11092 : (mixedCheck b11092 || distinguishes numericPairs b11092) = true := by
  rw [show mixedCheck b11092 = true from (numericMixedCheck_eq b11092).symm.trans (by decide +kernel : numericMixedCheck b11092 = true), Bool.true_or]

private theorem pass11092 : (mixedCheck b11092 || distinguishes numericPairs b11092 || distinguishes area38Feature b11092) = true := by
  rw [baseline11092, Bool.true_or]

def b11093 : Bucket := ([6864, 409, 1654], [[8, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11093 : b11093.2.all (fun w => decide (numericShortKey w = b11093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11093 : (mixedCheck b11093 || distinguishes numericPairs b11093) = true := by
  rw [show mixedCheck b11093 = true from (numericMixedCheck_eq b11093).symm.trans (by decide +kernel : numericMixedCheck b11093 = true), Bool.true_or]

private theorem pass11093 : (mixedCheck b11093 || distinguishes numericPairs b11093 || distinguishes area38Feature b11093) = true := by
  rw [baseline11093, Bool.true_or]

def b11094 : Bucket := ([6866, 402, 1643], [[10, 5, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11094 : b11094.2.all (fun w => decide (numericShortKey w = b11094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11094 : (mixedCheck b11094 || distinguishes numericPairs b11094) = true := by
  rw [show mixedCheck b11094 = true from (numericMixedCheck_eq b11094).symm.trans (by decide +kernel : numericMixedCheck b11094 = true), Bool.true_or]

private theorem pass11094 : (mixedCheck b11094 || distinguishes numericPairs b11094 || distinguishes area38Feature b11094) = true := by
  rw [baseline11094, Bool.true_or]

def b11095 : Bucket := ([6867, 396, 1566], [[9, 7, 5, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs11095 : b11095.2.all (fun w => decide (numericShortKey w = b11095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11095 : (mixedCheck b11095 || distinguishes numericPairs b11095) = true := by
  rw [show mixedCheck b11095 = true from (numericMixedCheck_eq b11095).symm.trans (by decide +kernel : numericMixedCheck b11095 = true), Bool.true_or]

private theorem pass11095 : (mixedCheck b11095 || distinguishes numericPairs b11095 || distinguishes area38Feature b11095) = true := by
  rw [baseline11095, Bool.true_or]

def b11096 : Bucket := ([6868, 409, 1670], [[8, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11096 : b11096.2.all (fun w => decide (numericShortKey w = b11096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11096 : (mixedCheck b11096 || distinguishes numericPairs b11096) = true := by
  rw [show mixedCheck b11096 = true from (numericMixedCheck_eq b11096).symm.trans (by decide +kernel : numericMixedCheck b11096 = true), Bool.true_or]

private theorem pass11096 : (mixedCheck b11096 || distinguishes numericPairs b11096 || distinguishes area38Feature b11096) = true := by
  rw [baseline11096, Bool.true_or]

def b11097 : Bucket := ([6868, 426, 1778], [[10, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11097 : b11097.2.all (fun w => decide (numericShortKey w = b11097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11097 : (mixedCheck b11097 || distinguishes numericPairs b11097) = true := by
  rw [show mixedCheck b11097 = true from (numericMixedCheck_eq b11097).symm.trans (by decide +kernel : numericMixedCheck b11097 = true), Bool.true_or]

private theorem pass11097 : (mixedCheck b11097 || distinguishes numericPairs b11097 || distinguishes area38Feature b11097) = true := by
  rw [baseline11097, Bool.true_or]

def b11098 : Bucket := ([6869, 407, 1649], [[8, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11098 : b11098.2.all (fun w => decide (numericShortKey w = b11098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11098 : (mixedCheck b11098 || distinguishes numericPairs b11098) = true := by
  rw [show mixedCheck b11098 = true from (numericMixedCheck_eq b11098).symm.trans (by decide +kernel : numericMixedCheck b11098 = true), Bool.true_or]

private theorem pass11098 : (mixedCheck b11098 || distinguishes numericPairs b11098 || distinguishes area38Feature b11098) = true := by
  rw [baseline11098, Bool.true_or]

def b11099 : Bucket := ([6870, 396, 1542], [[9, 7, 7, 4, 3, 2, 2, 2, 2], [9, 9, 5, 4, 3, 3, 3, 1, 1]])

private theorem hs11099 : b11099.2.all (fun w => decide (numericShortKey w = b11099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11099 : (mixedCheck b11099 || distinguishes numericPairs b11099) = true := by
  rw [show mixedCheck b11099 = true from (numericMixedCheck_eq b11099).symm.trans (by decide +kernel : numericMixedCheck b11099 = true), Bool.true_or]

private theorem pass11099 : (mixedCheck b11099 || distinguishes numericPairs b11099 || distinguishes area38Feature b11099) = true := by
  rw [baseline11099, Bool.true_or]

def b11100 : Bucket := ([6870, 400, 1595], [[7, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11100 : b11100.2.all (fun w => decide (numericShortKey w = b11100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11100 : (mixedCheck b11100 || distinguishes numericPairs b11100) = true := by
  rw [show mixedCheck b11100 = true from (numericMixedCheck_eq b11100).symm.trans (by decide +kernel : numericMixedCheck b11100 = true), Bool.true_or]

private theorem pass11100 : (mixedCheck b11100 || distinguishes numericPairs b11100 || distinguishes area38Feature b11100) = true := by
  rw [baseline11100, Bool.true_or]

def b11101 : Bucket := ([6871, 407, 1672], [[10, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11101 : b11101.2.all (fun w => decide (numericShortKey w = b11101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11101 : (mixedCheck b11101 || distinguishes numericPairs b11101) = true := by
  rw [show mixedCheck b11101 = true from (numericMixedCheck_eq b11101).symm.trans (by decide +kernel : numericMixedCheck b11101 = true), Bool.true_or]

private theorem pass11101 : (mixedCheck b11101 || distinguishes numericPairs b11101 || distinguishes area38Feature b11101) = true := by
  rw [baseline11101, Bool.true_or]

def b11102 : Bucket := ([6872, 411, 1646], [[9, 9, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11102 : b11102.2.all (fun w => decide (numericShortKey w = b11102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11102 : (mixedCheck b11102 || distinguishes numericPairs b11102) = true := by
  rw [show mixedCheck b11102 = true from (numericMixedCheck_eq b11102).symm.trans (by decide +kernel : numericMixedCheck b11102 = true), Bool.true_or]

private theorem pass11102 : (mixedCheck b11102 || distinguishes numericPairs b11102 || distinguishes area38Feature b11102) = true := by
  rw [baseline11102, Bool.true_or]

def b11103 : Bucket := ([6872, 412, 1687], [[11, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1], [11, 10, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11103 : b11103.2.all (fun w => decide (numericShortKey w = b11103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11103 : (mixedCheck b11103 || distinguishes numericPairs b11103) = true := by
  rw [show mixedCheck b11103 = true from (numericMixedCheck_eq b11103).symm.trans (by decide +kernel : numericMixedCheck b11103 = true), Bool.true_or]

private theorem pass11103 : (mixedCheck b11103 || distinguishes numericPairs b11103 || distinguishes area38Feature b11103) = true := by
  rw [baseline11103, Bool.true_or]

def b11104 : Bucket := ([6872, 424, 1796], [[11, 8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11104 : b11104.2.all (fun w => decide (numericShortKey w = b11104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11104 : (mixedCheck b11104 || distinguishes numericPairs b11104) = true := by
  rw [show mixedCheck b11104 = true from (numericMixedCheck_eq b11104).symm.trans (by decide +kernel : numericMixedCheck b11104 = true), Bool.true_or]

private theorem pass11104 : (mixedCheck b11104 || distinguishes numericPairs b11104 || distinguishes area38Feature b11104) = true := by
  rw [baseline11104, Bool.true_or]

def b11105 : Bucket := ([6873, 402, 1590], [[9, 7, 7, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11105 : b11105.2.all (fun w => decide (numericShortKey w = b11105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11105 : (mixedCheck b11105 || distinguishes numericPairs b11105) = true := by
  rw [show mixedCheck b11105 = true from (numericMixedCheck_eq b11105).symm.trans (by decide +kernel : numericMixedCheck b11105 = true), Bool.true_or]

private theorem pass11105 : (mixedCheck b11105 || distinguishes numericPairs b11105 || distinguishes area38Feature b11105) = true := by
  rw [baseline11105, Bool.true_or]

def b11106 : Bucket := ([6875, 407, 1623], [[8, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11106 : b11106.2.all (fun w => decide (numericShortKey w = b11106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11106 : (mixedCheck b11106 || distinguishes numericPairs b11106) = true := by
  rw [show mixedCheck b11106 = true from (numericMixedCheck_eq b11106).symm.trans (by decide +kernel : numericMixedCheck b11106 = true), Bool.true_or]

private theorem pass11106 : (mixedCheck b11106 || distinguishes numericPairs b11106 || distinguishes area38Feature b11106) = true := by
  rw [baseline11106, Bool.true_or]

def b11107 : Bucket := ([6875, 417, 1705], [[8, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11107 : b11107.2.all (fun w => decide (numericShortKey w = b11107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11107 : (mixedCheck b11107 || distinguishes numericPairs b11107) = true := by
  rw [show mixedCheck b11107 = true from (numericMixedCheck_eq b11107).symm.trans (by decide +kernel : numericMixedCheck b11107 = true), Bool.true_or]

private theorem pass11107 : (mixedCheck b11107 || distinguishes numericPairs b11107 || distinguishes area38Feature b11107) = true := by
  rw [baseline11107, Bool.true_or]

def b11108 : Bucket := ([6875, 430, 1836], [[11, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11108 : b11108.2.all (fun w => decide (numericShortKey w = b11108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11108 : (mixedCheck b11108 || distinguishes numericPairs b11108) = true := by
  rw [show mixedCheck b11108 = true from (numericMixedCheck_eq b11108).symm.trans (by decide +kernel : numericMixedCheck b11108 = true), Bool.true_or]

private theorem pass11108 : (mixedCheck b11108 || distinguishes numericPairs b11108 || distinguishes area38Feature b11108) = true := by
  rw [baseline11108, Bool.true_or]

def b11109 : Bucket := ([6876, 389, 1518], [[8, 7, 7, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs11109 : b11109.2.all (fun w => decide (numericShortKey w = b11109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11109 : (mixedCheck b11109 || distinguishes numericPairs b11109) = true := by
  rw [show mixedCheck b11109 = true from (numericMixedCheck_eq b11109).symm.trans (by decide +kernel : numericMixedCheck b11109 = true), Bool.true_or]

private theorem pass11109 : (mixedCheck b11109 || distinguishes numericPairs b11109 || distinguishes area38Feature b11109) = true := by
  rw [baseline11109, Bool.true_or]

def b11110 : Bucket := ([6880, 399, 1616], [[9, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11110 : b11110.2.all (fun w => decide (numericShortKey w = b11110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11110 : (mixedCheck b11110 || distinguishes numericPairs b11110) = true := by
  rw [show mixedCheck b11110 = true from (numericMixedCheck_eq b11110).symm.trans (by decide +kernel : numericMixedCheck b11110 = true), Bool.true_or]

private theorem pass11110 : (mixedCheck b11110 || distinguishes numericPairs b11110 || distinguishes area38Feature b11110) = true := by
  rw [baseline11110, Bool.true_or]

def b11111 : Bucket := ([6880, 412, 1680], [[8, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11111 : b11111.2.all (fun w => decide (numericShortKey w = b11111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11111 : (mixedCheck b11111 || distinguishes numericPairs b11111) = true := by
  rw [show mixedCheck b11111 = true from (numericMixedCheck_eq b11111).symm.trans (by decide +kernel : numericMixedCheck b11111 = true), Bool.true_or]

private theorem pass11111 : (mixedCheck b11111 || distinguishes numericPairs b11111 || distinguishes area38Feature b11111) = true := by
  rw [baseline11111, Bool.true_or]

def b11112 : Bucket := ([6880, 418, 1709], [[8, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11112 : b11112.2.all (fun w => decide (numericShortKey w = b11112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11112 : (mixedCheck b11112 || distinguishes numericPairs b11112) = true := by
  rw [show mixedCheck b11112 = true from (numericMixedCheck_eq b11112).symm.trans (by decide +kernel : numericMixedCheck b11112 = true), Bool.true_or]

private theorem pass11112 : (mixedCheck b11112 || distinguishes numericPairs b11112 || distinguishes area38Feature b11112) = true := by
  rw [baseline11112, Bool.true_or]

def b11113 : Bucket := ([6881, 426, 1814], [[12, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], [12, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11113 : b11113.2.all (fun w => decide (numericShortKey w = b11113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11113 : (mixedCheck b11113 || distinguishes numericPairs b11113) = true := by
  rw [show mixedCheck b11113 = true from (numericMixedCheck_eq b11113).symm.trans (by decide +kernel : numericMixedCheck b11113 = true), Bool.true_or]

private theorem pass11113 : (mixedCheck b11113 || distinguishes numericPairs b11113 || distinguishes area38Feature b11113) = true := by
  rw [baseline11113, Bool.true_or]

def b11114 : Bucket := ([6881, 429, 1824], [[12, 8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11114 : b11114.2.all (fun w => decide (numericShortKey w = b11114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11114 : (mixedCheck b11114 || distinguishes numericPairs b11114) = true := by
  rw [show mixedCheck b11114 = true from (numericMixedCheck_eq b11114).symm.trans (by decide +kernel : numericMixedCheck b11114 = true), Bool.true_or]

private theorem pass11114 : (mixedCheck b11114 || distinguishes numericPairs b11114 || distinguishes area38Feature b11114) = true := by
  rw [baseline11114, Bool.true_or]

def b11115 : Bucket := ([6882, 396, 1598], [[9, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs11115 : b11115.2.all (fun w => decide (numericShortKey w = b11115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11115 : (mixedCheck b11115 || distinguishes numericPairs b11115) = true := by
  rw [show mixedCheck b11115 = true from (numericMixedCheck_eq b11115).symm.trans (by decide +kernel : numericMixedCheck b11115 = true), Bool.true_or]

private theorem pass11115 : (mixedCheck b11115 || distinguishes numericPairs b11115 || distinguishes area38Feature b11115) = true := by
  rw [baseline11115, Bool.true_or]

def b11116 : Bucket := ([6882, 434, 1862], [[12, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11116 : b11116.2.all (fun w => decide (numericShortKey w = b11116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11116 : (mixedCheck b11116 || distinguishes numericPairs b11116) = true := by
  rw [show mixedCheck b11116 = true from (numericMixedCheck_eq b11116).symm.trans (by decide +kernel : numericMixedCheck b11116 = true), Bool.true_or]

private theorem pass11116 : (mixedCheck b11116 || distinguishes numericPairs b11116 || distinguishes area38Feature b11116) = true := by
  rw [baseline11116, Bool.true_or]

def b11117 : Bucket := ([6883, 395, 1552], [[8, 8, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs11117 : b11117.2.all (fun w => decide (numericShortKey w = b11117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11117 : (mixedCheck b11117 || distinguishes numericPairs b11117) = true := by
  rw [show mixedCheck b11117 = true from (numericMixedCheck_eq b11117).symm.trans (by decide +kernel : numericMixedCheck b11117 = true), Bool.true_or]

private theorem pass11117 : (mixedCheck b11117 || distinguishes numericPairs b11117 || distinguishes area38Feature b11117) = true := by
  rw [baseline11117, Bool.true_or]

def b11118 : Bucket := ([6884, 390, 1517], [[8, 7, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs11118 : b11118.2.all (fun w => decide (numericShortKey w = b11118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11118 : (mixedCheck b11118 || distinguishes numericPairs b11118) = true := by
  rw [show mixedCheck b11118 = true from (numericMixedCheck_eq b11118).symm.trans (by decide +kernel : numericMixedCheck b11118 = true), Bool.true_or]

private theorem pass11118 : (mixedCheck b11118 || distinguishes numericPairs b11118 || distinguishes area38Feature b11118) = true := by
  rw [baseline11118, Bool.true_or]

def b11119 : Bucket := ([6884, 399, 1604], [[8, 5, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11119 : b11119.2.all (fun w => decide (numericShortKey w = b11119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11119 : (mixedCheck b11119 || distinguishes numericPairs b11119) = true := by
  rw [show mixedCheck b11119 = true from (numericMixedCheck_eq b11119).symm.trans (by decide +kernel : numericMixedCheck b11119 = true), Bool.true_or]

private theorem pass11119 : (mixedCheck b11119 || distinguishes numericPairs b11119 || distinguishes area38Feature b11119) = true := by
  rw [baseline11119, Bool.true_or]

def b11120 : Bucket := ([6886, 389, 1518], [[8, 6, 5, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs11120 : b11120.2.all (fun w => decide (numericShortKey w = b11120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11120 : (mixedCheck b11120 || distinguishes numericPairs b11120) = true := by
  rw [show mixedCheck b11120 = true from (numericMixedCheck_eq b11120).symm.trans (by decide +kernel : numericMixedCheck b11120 = true), Bool.true_or]

private theorem pass11120 : (mixedCheck b11120 || distinguishes numericPairs b11120 || distinguishes area38Feature b11120) = true := by
  rw [baseline11120, Bool.true_or]

def b11121 : Bucket := ([6886, 398, 1584], [[7, 7, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11121 : b11121.2.all (fun w => decide (numericShortKey w = b11121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11121 : (mixedCheck b11121 || distinguishes numericPairs b11121) = true := by
  rw [show mixedCheck b11121 = true from (numericMixedCheck_eq b11121).symm.trans (by decide +kernel : numericMixedCheck b11121 = true), Bool.true_or]

private theorem pass11121 : (mixedCheck b11121 || distinguishes numericPairs b11121 || distinguishes area38Feature b11121) = true := by
  rw [baseline11121, Bool.true_or]

def b11122 : Bucket := ([6888, 383, 1489], [[8, 6, 5, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs11122 : b11122.2.all (fun w => decide (numericShortKey w = b11122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11122 : (mixedCheck b11122 || distinguishes numericPairs b11122) = true := by
  rw [show mixedCheck b11122 = true from (numericMixedCheck_eq b11122).symm.trans (by decide +kernel : numericMixedCheck b11122 = true), Bool.true_or]

private theorem pass11122 : (mixedCheck b11122 || distinguishes numericPairs b11122 || distinguishes area38Feature b11122) = true := by
  rw [baseline11122, Bool.true_or]

def b11123 : Bucket := ([6888, 396, 1567], [[8, 8, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs11123 : b11123.2.all (fun w => decide (numericShortKey w = b11123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11123 : (mixedCheck b11123 || distinguishes numericPairs b11123) = true := by
  rw [show mixedCheck b11123 = true from (numericMixedCheck_eq b11123).symm.trans (by decide +kernel : numericMixedCheck b11123 = true), Bool.true_or]

private theorem pass11123 : (mixedCheck b11123 || distinguishes numericPairs b11123 || distinguishes area38Feature b11123) = true := by
  rw [baseline11123, Bool.true_or]

def b11124 : Bucket := ([6889, 404, 1619], [[7, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11124 : b11124.2.all (fun w => decide (numericShortKey w = b11124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11124 : (mixedCheck b11124 || distinguishes numericPairs b11124) = true := by
  rw [show mixedCheck b11124 = true from (numericMixedCheck_eq b11124).symm.trans (by decide +kernel : numericMixedCheck b11124 = true), Bool.true_or]

private theorem pass11124 : (mixedCheck b11124 || distinguishes numericPairs b11124 || distinguishes area38Feature b11124) = true := by
  rw [baseline11124, Bool.true_or]

def b11125 : Bucket := ([6890, 420, 1729], [[10, 9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11125 : b11125.2.all (fun w => decide (numericShortKey w = b11125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11125 : (mixedCheck b11125 || distinguishes numericPairs b11125) = true := by
  rw [show mixedCheck b11125 = true from (numericMixedCheck_eq b11125).symm.trans (by decide +kernel : numericMixedCheck b11125 = true), Bool.true_or]

private theorem pass11125 : (mixedCheck b11125 || distinguishes numericPairs b11125 || distinguishes area38Feature b11125) = true := by
  rw [baseline11125, Bool.true_or]

def b11126 : Bucket := ([6892, 397, 1595], [[8, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11126 : b11126.2.all (fun w => decide (numericShortKey w = b11126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11126 : (mixedCheck b11126 || distinguishes numericPairs b11126) = true := by
  rw [show mixedCheck b11126 = true from (numericMixedCheck_eq b11126).symm.trans (by decide +kernel : numericMixedCheck b11126 = true), Bool.true_or]

private theorem pass11126 : (mixedCheck b11126 || distinguishes numericPairs b11126 || distinguishes area38Feature b11126) = true := by
  rw [baseline11126, Bool.true_or]

def b11127 : Bucket := ([6892, 422, 1781], [[11, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11127 : b11127.2.all (fun w => decide (numericShortKey w = b11127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11127 : (mixedCheck b11127 || distinguishes numericPairs b11127) = true := by
  rw [show mixedCheck b11127 = true from (numericMixedCheck_eq b11127).symm.trans (by decide +kernel : numericMixedCheck b11127 = true), Bool.true_or]

private theorem pass11127 : (mixedCheck b11127 || distinguishes numericPairs b11127 || distinguishes area38Feature b11127) = true := by
  rw [baseline11127, Bool.true_or]

def b11128 : Bucket := ([6893, 395, 1558], [[7, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11128 : b11128.2.all (fun w => decide (numericShortKey w = b11128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11128 : (mixedCheck b11128 || distinguishes numericPairs b11128) = true := by
  rw [show mixedCheck b11128 = true from (numericMixedCheck_eq b11128).symm.trans (by decide +kernel : numericMixedCheck b11128 = true), Bool.true_or]

private theorem pass11128 : (mixedCheck b11128 || distinguishes numericPairs b11128 || distinguishes area38Feature b11128) = true := by
  rw [baseline11128, Bool.true_or]

def b11129 : Bucket := ([6893, 409, 1660], [[9, 9, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11129 : b11129.2.all (fun w => decide (numericShortKey w = b11129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11129 : (mixedCheck b11129 || distinguishes numericPairs b11129) = true := by
  rw [show mixedCheck b11129 = true from (numericMixedCheck_eq b11129).symm.trans (by decide +kernel : numericMixedCheck b11129 = true), Bool.true_or]

private theorem pass11129 : (mixedCheck b11129 || distinguishes numericPairs b11129 || distinguishes area38Feature b11129) = true := by
  rw [baseline11129, Bool.true_or]

def b11130 : Bucket := ([6893, 421, 1774], [[10, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11130 : b11130.2.all (fun w => decide (numericShortKey w = b11130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11130 : (mixedCheck b11130 || distinguishes numericPairs b11130) = true := by
  rw [show mixedCheck b11130 = true from (numericMixedCheck_eq b11130).symm.trans (by decide +kernel : numericMixedCheck b11130 = true), Bool.true_or]

private theorem pass11130 : (mixedCheck b11130 || distinguishes numericPairs b11130 || distinguishes area38Feature b11130) = true := by
  rw [baseline11130, Bool.true_or]

def b11131 : Bucket := ([6894, 418, 1745], [[9, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11131 : b11131.2.all (fun w => decide (numericShortKey w = b11131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11131 : (mixedCheck b11131 || distinguishes numericPairs b11131) = true := by
  rw [show mixedCheck b11131 = true from (numericMixedCheck_eq b11131).symm.trans (by decide +kernel : numericMixedCheck b11131 = true), Bool.true_or]

private theorem pass11131 : (mixedCheck b11131 || distinguishes numericPairs b11131 || distinguishes area38Feature b11131) = true := by
  rw [baseline11131, Bool.true_or]

def b11132 : Bucket := ([6896, 418, 1702], [[10, 10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11132 : b11132.2.all (fun w => decide (numericShortKey w = b11132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11132 : (mixedCheck b11132 || distinguishes numericPairs b11132) = true := by
  rw [show mixedCheck b11132 = true from (numericMixedCheck_eq b11132).symm.trans (by decide +kernel : numericMixedCheck b11132 = true), Bool.true_or]

private theorem pass11132 : (mixedCheck b11132 || distinguishes numericPairs b11132 || distinguishes area38Feature b11132) = true := by
  rw [baseline11132, Bool.true_or]

def b11133 : Bucket := ([6897, 402, 1620], [[8, 6, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11133 : b11133.2.all (fun w => decide (numericShortKey w = b11133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11133 : (mixedCheck b11133 || distinguishes numericPairs b11133) = true := by
  rw [show mixedCheck b11133 = true from (numericMixedCheck_eq b11133).symm.trans (by decide +kernel : numericMixedCheck b11133 = true), Bool.true_or]

private theorem pass11133 : (mixedCheck b11133 || distinguishes numericPairs b11133 || distinguishes area38Feature b11133) = true := by
  rw [baseline11133, Bool.true_or]

def b11134 : Bucket := ([6897, 424, 1785], [[10, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11134 : b11134.2.all (fun w => decide (numericShortKey w = b11134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11134 : (mixedCheck b11134 || distinguishes numericPairs b11134) = true := by
  rw [show mixedCheck b11134 = true from (numericMixedCheck_eq b11134).symm.trans (by decide +kernel : numericMixedCheck b11134 = true), Bool.true_or]

private theorem pass11134 : (mixedCheck b11134 || distinguishes numericPairs b11134 || distinguishes area38Feature b11134) = true := by
  rw [baseline11134, Bool.true_or]

def b11135 : Bucket := ([6899, 397, 1558], [[8, 8, 7, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs11135 : b11135.2.all (fun w => decide (numericShortKey w = b11135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11135 : (mixedCheck b11135 || distinguishes numericPairs b11135) = true := by
  rw [show mixedCheck b11135 = true from (numericMixedCheck_eq b11135).symm.trans (by decide +kernel : numericMixedCheck b11135 = true), Bool.true_or]

private theorem pass11135 : (mixedCheck b11135 || distinguishes numericPairs b11135 || distinguishes area38Feature b11135) = true := by
  rw [baseline11135, Bool.true_or]

def chunk86 : List Bucket := [b11008, b11009, b11010, b11011, b11012, b11013, b11014, b11015, b11016, b11017, b11018, b11019, b11020, b11021, b11022, b11023, b11024, b11025, b11026, b11027, b11028, b11029, b11030, b11031, b11032, b11033, b11034, b11035, b11036, b11037, b11038, b11039, b11040, b11041, b11042, b11043, b11044, b11045, b11046, b11047, b11048, b11049, b11050, b11051, b11052, b11053, b11054, b11055, b11056, b11057, b11058, b11059, b11060, b11061, b11062, b11063, b11064, b11065, b11066, b11067, b11068, b11069, b11070, b11071, b11072, b11073, b11074, b11075, b11076, b11077, b11078, b11079, b11080, b11081, b11082, b11083, b11084, b11085, b11086, b11087, b11088, b11089, b11090, b11091, b11092, b11093, b11094, b11095, b11096, b11097, b11098, b11099, b11100, b11101, b11102, b11103, b11104, b11105, b11106, b11107, b11108, b11109, b11110, b11111, b11112, b11113, b11114, b11115, b11116, b11117, b11118, b11119, b11120, b11121, b11122, b11123, b11124, b11125, b11126, b11127, b11128, b11129, b11130, b11131, b11132, b11133, b11134, b11135]

theorem chunk86_checks : chunk86.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk86, List.all_cons, List.all_nil, Bool.true_and, pass11008, pass11009, pass11010, pass11011, pass11012, pass11013, pass11014, pass11015, pass11016, pass11017, pass11018, pass11019, pass11020, pass11021, pass11022, pass11023, pass11024, pass11025, pass11026, pass11027, pass11028, pass11029, pass11030, pass11031, pass11032, pass11033, pass11034, pass11035, pass11036, pass11037, pass11038, pass11039, pass11040, pass11041, pass11042, pass11043, pass11044, pass11045, pass11046, pass11047, pass11048, pass11049, pass11050, pass11051, pass11052, pass11053, pass11054, pass11055, pass11056, pass11057, pass11058, pass11059, pass11060, pass11061, pass11062, pass11063, pass11064, pass11065, pass11066, pass11067, pass11068, pass11069, pass11070, pass11071, pass11072, pass11073, pass11074, pass11075, pass11076, pass11077, pass11078, pass11079, pass11080, pass11081, pass11082, pass11083, pass11084, pass11085, pass11086, pass11087, pass11088, pass11089, pass11090, pass11091, pass11092, pass11093, pass11094, pass11095, pass11096, pass11097, pass11098, pass11099, pass11100, pass11101, pass11102, pass11103, pass11104, pass11105, pass11106, pass11107, pass11108, pass11109, pass11110, pass11111, pass11112, pass11113, pass11114, pass11115, pass11116, pass11117, pass11118, pass11119, pass11120, pass11121, pass11122, pass11123, pass11124, pass11125, pass11126, pass11127, pass11128, pass11129, pass11130, pass11131, pass11132, pass11133, pass11134, pass11135]

theorem chunk86_keys : chunk86.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk86, List.all_cons, List.all_nil, Bool.true_and, hs11008, hs11009, hs11010, hs11011, hs11012, hs11013, hs11014, hs11015, hs11016, hs11017, hs11018, hs11019, hs11020, hs11021, hs11022, hs11023, hs11024, hs11025, hs11026, hs11027, hs11028, hs11029, hs11030, hs11031, hs11032, hs11033, hs11034, hs11035, hs11036, hs11037, hs11038, hs11039, hs11040, hs11041, hs11042, hs11043, hs11044, hs11045, hs11046, hs11047, hs11048, hs11049, hs11050, hs11051, hs11052, hs11053, hs11054, hs11055, hs11056, hs11057, hs11058, hs11059, hs11060, hs11061, hs11062, hs11063, hs11064, hs11065, hs11066, hs11067, hs11068, hs11069, hs11070, hs11071, hs11072, hs11073, hs11074, hs11075, hs11076, hs11077, hs11078, hs11079, hs11080, hs11081, hs11082, hs11083, hs11084, hs11085, hs11086, hs11087, hs11088, hs11089, hs11090, hs11091, hs11092, hs11093, hs11094, hs11095, hs11096, hs11097, hs11098, hs11099, hs11100, hs11101, hs11102, hs11103, hs11104, hs11105, hs11106, hs11107, hs11108, hs11109, hs11110, hs11111, hs11112, hs11113, hs11114, hs11115, hs11116, hs11117, hs11118, hs11119, hs11120, hs11121, hs11122, hs11123, hs11124, hs11125, hs11126, hs11127, hs11128, hs11129, hs11130, hs11131, hs11132, hs11133, hs11134, hs11135]

end AllDiagrams.NumericCompact38
