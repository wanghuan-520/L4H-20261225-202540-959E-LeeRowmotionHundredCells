import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11136 : Bucket := ([6899, 402, 1605], [[9, 7, 6, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs11136 : b11136.2.all (fun w => decide (numericShortKey w = b11136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11136 : (mixedCheck b11136 || distinguishes numericPairs b11136) = true := by
  rw [show mixedCheck b11136 = true from (numericMixedCheck_eq b11136).symm.trans (by decide +kernel : numericMixedCheck b11136 = true), Bool.true_or]

private theorem pass11136 : (mixedCheck b11136 || distinguishes numericPairs b11136 || distinguishes area38Feature b11136) = true := by
  rw [baseline11136, Bool.true_or]

def b11137 : Bucket := ([6899, 415, 1690], [[8, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11137 : b11137.2.all (fun w => decide (numericShortKey w = b11137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11137 : (mixedCheck b11137 || distinguishes numericPairs b11137) = true := by
  rw [show mixedCheck b11137 = true from (numericMixedCheck_eq b11137).symm.trans (by decide +kernel : numericMixedCheck b11137 = true), Bool.true_or]

private theorem pass11137 : (mixedCheck b11137 || distinguishes numericPairs b11137 || distinguishes area38Feature b11137) = true := by
  rw [baseline11137, Bool.true_or]

def b11138 : Bucket := ([6899, 425, 1797], [[10, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11138 : b11138.2.all (fun w => decide (numericShortKey w = b11138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11138 : (mixedCheck b11138 || distinguishes numericPairs b11138) = true := by
  rw [show mixedCheck b11138 = true from (numericMixedCheck_eq b11138).symm.trans (by decide +kernel : numericMixedCheck b11138 = true), Bool.true_or]

private theorem pass11138 : (mixedCheck b11138 || distinguishes numericPairs b11138 || distinguishes area38Feature b11138) = true := by
  rw [baseline11138, Bool.true_or]

def b11139 : Bucket := ([6900, 400, 1608], [[9, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs11139 : b11139.2.all (fun w => decide (numericShortKey w = b11139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11139 : (mixedCheck b11139 || distinguishes numericPairs b11139) = true := by
  rw [show mixedCheck b11139 = true from (numericMixedCheck_eq b11139).symm.trans (by decide +kernel : numericMixedCheck b11139 = true), Bool.true_or]

private theorem pass11139 : (mixedCheck b11139 || distinguishes numericPairs b11139 || distinguishes area38Feature b11139) = true := by
  rw [baseline11139, Bool.true_or]

def b11140 : Bucket := ([6901, 427, 1815], [[12, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11140 : b11140.2.all (fun w => decide (numericShortKey w = b11140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11140 : (mixedCheck b11140 || distinguishes numericPairs b11140) = true := by
  rw [show mixedCheck b11140 = true from (numericMixedCheck_eq b11140).symm.trans (by decide +kernel : numericMixedCheck b11140 = true), Bool.true_or]

private theorem pass11140 : (mixedCheck b11140 || distinguishes numericPairs b11140 || distinguishes area38Feature b11140) = true := by
  rw [baseline11140, Bool.true_or]

def b11141 : Bucket := ([6902, 434, 1864], [[12, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11141 : b11141.2.all (fun w => decide (numericShortKey w = b11141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11141 : (mixedCheck b11141 || distinguishes numericPairs b11141) = true := by
  rw [show mixedCheck b11141 = true from (numericMixedCheck_eq b11141).symm.trans (by decide +kernel : numericMixedCheck b11141 = true), Bool.true_or]

private theorem pass11141 : (mixedCheck b11141 || distinguishes numericPairs b11141 || distinguishes area38Feature b11141) = true := by
  rw [baseline11141, Bool.true_or]

def b11142 : Bucket := ([6904, 391, 1546], [[8, 6, 6, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11142 : b11142.2.all (fun w => decide (numericShortKey w = b11142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11142 : (mixedCheck b11142 || distinguishes numericPairs b11142) = true := by
  rw [show mixedCheck b11142 = true from (numericMixedCheck_eq b11142).symm.trans (by decide +kernel : numericMixedCheck b11142 = true), Bool.true_or]

private theorem pass11142 : (mixedCheck b11142 || distinguishes numericPairs b11142 || distinguishes area38Feature b11142) = true := by
  rw [baseline11142, Bool.true_or]

def b11143 : Bucket := ([6904, 404, 1644], [[8, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11143 : b11143.2.all (fun w => decide (numericShortKey w = b11143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11143 : (mixedCheck b11143 || distinguishes numericPairs b11143) = true := by
  rw [show mixedCheck b11143 = true from (numericMixedCheck_eq b11143).symm.trans (by decide +kernel : numericMixedCheck b11143 = true), Bool.true_or]

private theorem pass11143 : (mixedCheck b11143 || distinguishes numericPairs b11143 || distinguishes area38Feature b11143) = true := by
  rw [baseline11143, Bool.true_or]

def b11144 : Bucket := ([6904, 432, 1849], [[12, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11144 : b11144.2.all (fun w => decide (numericShortKey w = b11144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11144 : (mixedCheck b11144 || distinguishes numericPairs b11144) = true := by
  rw [show mixedCheck b11144 = true from (numericMixedCheck_eq b11144).symm.trans (by decide +kernel : numericMixedCheck b11144 = true), Bool.true_or]

private theorem pass11144 : (mixedCheck b11144 || distinguishes numericPairs b11144 || distinguishes area38Feature b11144) = true := by
  rw [baseline11144, Bool.true_or]

def b11145 : Bucket := ([6905, 402, 1616], [[9, 9, 6, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs11145 : b11145.2.all (fun w => decide (numericShortKey w = b11145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11145 : (mixedCheck b11145 || distinguishes numericPairs b11145) = true := by
  rw [show mixedCheck b11145 = true from (numericMixedCheck_eq b11145).symm.trans (by decide +kernel : numericMixedCheck b11145 = true), Bool.true_or]

private theorem pass11145 : (mixedCheck b11145 || distinguishes numericPairs b11145 || distinguishes area38Feature b11145) = true := by
  rw [baseline11145, Bool.true_or]

def b11146 : Bucket := ([6905, 413, 1680], [[8, 8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11146 : b11146.2.all (fun w => decide (numericShortKey w = b11146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11146 : (mixedCheck b11146 || distinguishes numericPairs b11146) = true := by
  rw [show mixedCheck b11146 = true from (numericMixedCheck_eq b11146).symm.trans (by decide +kernel : numericMixedCheck b11146 = true), Bool.true_or]

private theorem pass11146 : (mixedCheck b11146 || distinguishes numericPairs b11146 || distinguishes area38Feature b11146) = true := by
  rw [baseline11146, Bool.true_or]

def b11147 : Bucket := ([6905, 425, 1760], [[10, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11147 : b11147.2.all (fun w => decide (numericShortKey w = b11147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11147 : (mixedCheck b11147 || distinguishes numericPairs b11147) = true := by
  rw [show mixedCheck b11147 = true from (numericMixedCheck_eq b11147).symm.trans (by decide +kernel : numericMixedCheck b11147 = true), Bool.true_or]

private theorem pass11147 : (mixedCheck b11147 || distinguishes numericPairs b11147 || distinguishes area38Feature b11147) = true := by
  rw [baseline11147, Bool.true_or]

def b11148 : Bucket := ([6906, 386, 1504], [[9, 7, 5, 4, 4, 4, 3, 1, 1], [9, 7, 7, 6, 3, 2, 2, 1, 1]])

private theorem hs11148 : b11148.2.all (fun w => decide (numericShortKey w = b11148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11148 : (mixedCheck b11148 || distinguishes numericPairs b11148) = true := by
  rw [show mixedCheck b11148 = true from (numericMixedCheck_eq b11148).symm.trans (by decide +kernel : numericMixedCheck b11148 = true), Bool.true_or]

private theorem pass11148 : (mixedCheck b11148 || distinguishes numericPairs b11148 || distinguishes area38Feature b11148) = true := by
  rw [baseline11148, Bool.true_or]

def b11149 : Bucket := ([6906, 428, 1834], [[12, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11149 : b11149.2.all (fun w => decide (numericShortKey w = b11149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11149 : (mixedCheck b11149 || distinguishes numericPairs b11149) = true := by
  rw [show mixedCheck b11149 = true from (numericMixedCheck_eq b11149).symm.trans (by decide +kernel : numericMixedCheck b11149 = true), Bool.true_or]

private theorem pass11149 : (mixedCheck b11149 || distinguishes numericPairs b11149 || distinguishes area38Feature b11149) = true := by
  rw [baseline11149, Bool.true_or]

def b11150 : Bucket := ([6907, 413, 1680], [[8, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11150 : b11150.2.all (fun w => decide (numericShortKey w = b11150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11150 : (mixedCheck b11150 || distinguishes numericPairs b11150) = true := by
  rw [show mixedCheck b11150 = true from (numericMixedCheck_eq b11150).symm.trans (by decide +kernel : numericMixedCheck b11150 = true), Bool.true_or]

private theorem pass11150 : (mixedCheck b11150 || distinguishes numericPairs b11150 || distinguishes area38Feature b11150) = true := by
  rw [baseline11150, Bool.true_or]

def b11151 : Bucket := ([6908, 400, 1590], [[7, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11151 : b11151.2.all (fun w => decide (numericShortKey w = b11151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11151 : (mixedCheck b11151 || distinguishes numericPairs b11151) = true := by
  rw [show mixedCheck b11151 = true from (numericMixedCheck_eq b11151).symm.trans (by decide +kernel : numericMixedCheck b11151 = true), Bool.true_or]

private theorem pass11151 : (mixedCheck b11151 || distinguishes numericPairs b11151 || distinguishes area38Feature b11151) = true := by
  rw [baseline11151, Bool.true_or]

def b11152 : Bucket := ([6908, 415, 1675], [[8, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11152 : b11152.2.all (fun w => decide (numericShortKey w = b11152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11152 : (mixedCheck b11152 || distinguishes numericPairs b11152) = true := by
  rw [show mixedCheck b11152 = true from (numericMixedCheck_eq b11152).symm.trans (by decide +kernel : numericMixedCheck b11152 = true), Bool.true_or]

private theorem pass11152 : (mixedCheck b11152 || distinguishes numericPairs b11152 || distinguishes area38Feature b11152) = true := by
  rw [baseline11152, Bool.true_or]

def b11153 : Bucket := ([6909, 384, 1496], [[8, 6, 5, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs11153 : b11153.2.all (fun w => decide (numericShortKey w = b11153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11153 : (mixedCheck b11153 || distinguishes numericPairs b11153) = true := by
  rw [show mixedCheck b11153 = true from (numericMixedCheck_eq b11153).symm.trans (by decide +kernel : numericMixedCheck b11153 = true), Bool.true_or]

private theorem pass11153 : (mixedCheck b11153 || distinguishes numericPairs b11153 || distinguishes area38Feature b11153) = true := by
  rw [baseline11153, Bool.true_or]

def b11154 : Bucket := ([6909, 390, 1539], [[9, 7, 7, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs11154 : b11154.2.all (fun w => decide (numericShortKey w = b11154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11154 : (mixedCheck b11154 || distinguishes numericPairs b11154) = true := by
  rw [show mixedCheck b11154 = true from (numericMixedCheck_eq b11154).symm.trans (by decide +kernel : numericMixedCheck b11154 = true), Bool.true_or]

private theorem pass11154 : (mixedCheck b11154 || distinguishes numericPairs b11154 || distinguishes area38Feature b11154) = true := by
  rw [baseline11154, Bool.true_or]

def b11155 : Bucket := ([6909, 391, 1535], [[9, 6, 5, 5, 4, 3, 2, 2, 2], [9, 9, 6, 5, 4, 2, 1, 1, 1]])

private theorem hs11155 : b11155.2.all (fun w => decide (numericShortKey w = b11155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11155 : (mixedCheck b11155 || distinguishes numericPairs b11155) = true := by
  rw [show mixedCheck b11155 = true from (numericMixedCheck_eq b11155).symm.trans (by decide +kernel : numericMixedCheck b11155 = true), Bool.true_or]

private theorem pass11155 : (mixedCheck b11155 || distinguishes numericPairs b11155 || distinguishes area38Feature b11155) = true := by
  rw [baseline11155, Bool.true_or]

def b11156 : Bucket := ([6909, 396, 1590], [[8, 6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11156 : b11156.2.all (fun w => decide (numericShortKey w = b11156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11156 : (mixedCheck b11156 || distinguishes numericPairs b11156) = true := by
  rw [show mixedCheck b11156 = true from (numericMixedCheck_eq b11156).symm.trans (by decide +kernel : numericMixedCheck b11156 = true), Bool.true_or]

private theorem pass11156 : (mixedCheck b11156 || distinguishes numericPairs b11156 || distinguishes area38Feature b11156) = true := by
  rw [baseline11156, Bool.true_or]

def b11157 : Bucket := ([6909, 406, 1624], [[8, 7, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11157 : b11157.2.all (fun w => decide (numericShortKey w = b11157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11157 : (mixedCheck b11157 || distinguishes numericPairs b11157) = true := by
  rw [show mixedCheck b11157 = true from (numericMixedCheck_eq b11157).symm.trans (by decide +kernel : numericMixedCheck b11157 = true), Bool.true_or]

private theorem pass11157 : (mixedCheck b11157 || distinguishes numericPairs b11157 || distinguishes area38Feature b11157) = true := by
  rw [baseline11157, Bool.true_or]

def b11158 : Bucket := ([6910, 410, 1664], [[8, 8, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11158 : b11158.2.all (fun w => decide (numericShortKey w = b11158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11158 : (mixedCheck b11158 || distinguishes numericPairs b11158) = true := by
  rw [show mixedCheck b11158 = true from (numericMixedCheck_eq b11158).symm.trans (by decide +kernel : numericMixedCheck b11158 = true), Bool.true_or]

private theorem pass11158 : (mixedCheck b11158 || distinguishes numericPairs b11158 || distinguishes area38Feature b11158) = true := by
  rw [baseline11158, Bool.true_or]

def b11159 : Bucket := ([6910, 411, 1680], [[8, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11159 : b11159.2.all (fun w => decide (numericShortKey w = b11159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11159 : (mixedCheck b11159 || distinguishes numericPairs b11159) = true := by
  rw [show mixedCheck b11159 = true from (numericMixedCheck_eq b11159).symm.trans (by decide +kernel : numericMixedCheck b11159 = true), Bool.true_or]

private theorem pass11159 : (mixedCheck b11159 || distinguishes numericPairs b11159 || distinguishes area38Feature b11159) = true := by
  rw [baseline11159, Bool.true_or]

def b11160 : Bucket := ([6911, 399, 1594], [[9, 9, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs11160 : b11160.2.all (fun w => decide (numericShortKey w = b11160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11160 : (mixedCheck b11160 || distinguishes numericPairs b11160) = true := by
  rw [show mixedCheck b11160 = true from (numericMixedCheck_eq b11160).symm.trans (by decide +kernel : numericMixedCheck b11160 = true), Bool.true_or]

private theorem pass11160 : (mixedCheck b11160 || distinguishes numericPairs b11160 || distinguishes area38Feature b11160) = true := by
  rw [baseline11160, Bool.true_or]

def b11161 : Bucket := ([6911, 432, 1844], [[12, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11161 : b11161.2.all (fun w => decide (numericShortKey w = b11161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11161 : (mixedCheck b11161 || distinguishes numericPairs b11161) = true := by
  rw [show mixedCheck b11161 = true from (numericMixedCheck_eq b11161).symm.trans (by decide +kernel : numericMixedCheck b11161 = true), Bool.true_or]

private theorem pass11161 : (mixedCheck b11161 || distinguishes numericPairs b11161 || distinguishes area38Feature b11161) = true := by
  rw [baseline11161, Bool.true_or]

def b11162 : Bucket := ([6911, 434, 1842], [[13, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11162 : b11162.2.all (fun w => decide (numericShortKey w = b11162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11162 : (mixedCheck b11162 || distinguishes numericPairs b11162) = true := by
  rw [show mixedCheck b11162 = true from (numericMixedCheck_eq b11162).symm.trans (by decide +kernel : numericMixedCheck b11162 = true), Bool.true_or]

private theorem pass11162 : (mixedCheck b11162 || distinguishes numericPairs b11162 || distinguishes area38Feature b11162) = true := by
  rw [baseline11162, Bool.true_or]

def b11163 : Bucket := ([6913, 408, 1676], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11163 : b11163.2.all (fun w => decide (numericShortKey w = b11163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11163 : (mixedCheck b11163 || distinguishes numericPairs b11163) = true := by
  rw [show mixedCheck b11163 = true from (numericMixedCheck_eq b11163).symm.trans (by decide +kernel : numericMixedCheck b11163 = true), Bool.true_or]

private theorem pass11163 : (mixedCheck b11163 || distinguishes numericPairs b11163 || distinguishes area38Feature b11163) = true := by
  rw [baseline11163, Bool.true_or]

def b11164 : Bucket := ([6914, 433, 1864], [[12, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11164 : b11164.2.all (fun w => decide (numericShortKey w = b11164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11164 : (mixedCheck b11164 || distinguishes numericPairs b11164) = true := by
  rw [show mixedCheck b11164 = true from (numericMixedCheck_eq b11164).symm.trans (by decide +kernel : numericMixedCheck b11164 = true), Bool.true_or]

private theorem pass11164 : (mixedCheck b11164 || distinguishes numericPairs b11164 || distinguishes area38Feature b11164) = true := by
  rw [baseline11164, Bool.true_or]

def b11165 : Bucket := ([6915, 389, 1520], [[8, 6, 6, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs11165 : b11165.2.all (fun w => decide (numericShortKey w = b11165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11165 : (mixedCheck b11165 || distinguishes numericPairs b11165) = true := by
  rw [show mixedCheck b11165 = true from (numericMixedCheck_eq b11165).symm.trans (by decide +kernel : numericMixedCheck b11165 = true), Bool.true_or]

private theorem pass11165 : (mixedCheck b11165 || distinguishes numericPairs b11165 || distinguishes area38Feature b11165) = true := by
  rw [baseline11165, Bool.true_or]

def b11166 : Bucket := ([6915, 404, 1647], [[8, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11166 : b11166.2.all (fun w => decide (numericShortKey w = b11166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11166 : (mixedCheck b11166 || distinguishes numericPairs b11166) = true := by
  rw [show mixedCheck b11166 = true from (numericMixedCheck_eq b11166).symm.trans (by decide +kernel : numericMixedCheck b11166 = true), Bool.true_or]

private theorem pass11166 : (mixedCheck b11166 || distinguishes numericPairs b11166 || distinguishes area38Feature b11166) = true := by
  rw [baseline11166, Bool.true_or]

def b11167 : Bucket := ([6915, 406, 1664], [[9, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11167 : b11167.2.all (fun w => decide (numericShortKey w = b11167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11167 : (mixedCheck b11167 || distinguishes numericPairs b11167) = true := by
  rw [show mixedCheck b11167 = true from (numericMixedCheck_eq b11167).symm.trans (by decide +kernel : numericMixedCheck b11167 = true), Bool.true_or]

private theorem pass11167 : (mixedCheck b11167 || distinguishes numericPairs b11167 || distinguishes area38Feature b11167) = true := by
  rw [baseline11167, Bool.true_or]

def b11168 : Bucket := ([6915, 421, 1729], [[9, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11168 : b11168.2.all (fun w => decide (numericShortKey w = b11168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11168 : (mixedCheck b11168 || distinguishes numericPairs b11168) = true := by
  rw [show mixedCheck b11168 = true from (numericMixedCheck_eq b11168).symm.trans (by decide +kernel : numericMixedCheck b11168 = true), Bool.true_or]

private theorem pass11168 : (mixedCheck b11168 || distinguishes numericPairs b11168 || distinguishes area38Feature b11168) = true := by
  rw [baseline11168, Bool.true_or]

def b11169 : Bucket := ([6916, 428, 1809], [[11, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11169 : b11169.2.all (fun w => decide (numericShortKey w = b11169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11169 : (mixedCheck b11169 || distinguishes numericPairs b11169) = true := by
  rw [show mixedCheck b11169 = true from (numericMixedCheck_eq b11169).symm.trans (by decide +kernel : numericMixedCheck b11169 = true), Bool.true_or]

private theorem pass11169 : (mixedCheck b11169 || distinguishes numericPairs b11169 || distinguishes area38Feature b11169) = true := by
  rw [baseline11169, Bool.true_or]

def b11170 : Bucket := ([6917, 395, 1552], [[8, 8, 7, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs11170 : b11170.2.all (fun w => decide (numericShortKey w = b11170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11170 : (mixedCheck b11170 || distinguishes numericPairs b11170) = true := by
  rw [show mixedCheck b11170 = true from (numericMixedCheck_eq b11170).symm.trans (by decide +kernel : numericMixedCheck b11170 = true), Bool.true_or]

private theorem pass11170 : (mixedCheck b11170 || distinguishes numericPairs b11170 || distinguishes area38Feature b11170) = true := by
  rw [baseline11170, Bool.true_or]

def b11171 : Bucket := ([6919, 406, 1640], [[8, 7, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11171 : b11171.2.all (fun w => decide (numericShortKey w = b11171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11171 : (mixedCheck b11171 || distinguishes numericPairs b11171) = true := by
  rw [show mixedCheck b11171 = true from (numericMixedCheck_eq b11171).symm.trans (by decide +kernel : numericMixedCheck b11171 = true), Bool.true_or]

private theorem pass11171 : (mixedCheck b11171 || distinguishes numericPairs b11171 || distinguishes area38Feature b11171) = true := by
  rw [baseline11171, Bool.true_or]

def b11172 : Bucket := ([6920, 414, 1700], [[8, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11172 : b11172.2.all (fun w => decide (numericShortKey w = b11172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11172 : (mixedCheck b11172 || distinguishes numericPairs b11172) = true := by
  rw [show mixedCheck b11172 = true from (numericMixedCheck_eq b11172).symm.trans (by decide +kernel : numericMixedCheck b11172 = true), Bool.true_or]

private theorem pass11172 : (mixedCheck b11172 || distinguishes numericPairs b11172 || distinguishes area38Feature b11172) = true := by
  rw [baseline11172, Bool.true_or]

def b11173 : Bucket := ([6921, 391, 1527], [[8, 6, 6, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs11173 : b11173.2.all (fun w => decide (numericShortKey w = b11173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11173 : (mixedCheck b11173 || distinguishes numericPairs b11173) = true := by
  rw [show mixedCheck b11173 = true from (numericMixedCheck_eq b11173).symm.trans (by decide +kernel : numericMixedCheck b11173 = true), Bool.true_or]

private theorem pass11173 : (mixedCheck b11173 || distinguishes numericPairs b11173 || distinguishes area38Feature b11173) = true := by
  rw [baseline11173, Bool.true_or]

def b11174 : Bucket := ([6921, 402, 1619], [[9, 8, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11174 : b11174.2.all (fun w => decide (numericShortKey w = b11174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11174 : (mixedCheck b11174 || distinguishes numericPairs b11174) = true := by
  rw [show mixedCheck b11174 = true from (numericMixedCheck_eq b11174).symm.trans (by decide +kernel : numericMixedCheck b11174 = true), Bool.true_or]

private theorem pass11174 : (mixedCheck b11174 || distinguishes numericPairs b11174 || distinguishes area38Feature b11174) = true := by
  rw [baseline11174, Bool.true_or]

def b11175 : Bucket := ([6921, 410, 1643], [[10, 8, 4, 3, 3, 2, 2, 2, 2, 2], [10, 10, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11175 : b11175.2.all (fun w => decide (numericShortKey w = b11175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11175 : (mixedCheck b11175 || distinguishes numericPairs b11175) = true := by
  rw [show mixedCheck b11175 = true from (numericMixedCheck_eq b11175).symm.trans (by decide +kernel : numericMixedCheck b11175 = true), Bool.true_or]

private theorem pass11175 : (mixedCheck b11175 || distinguishes numericPairs b11175 || distinguishes area38Feature b11175) = true := by
  rw [baseline11175, Bool.true_or]

def b11176 : Bucket := ([6923, 407, 1618], [[9, 9, 5, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11176 : b11176.2.all (fun w => decide (numericShortKey w = b11176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11176 : (mixedCheck b11176 || distinguishes numericPairs b11176) = true := by
  rw [show mixedCheck b11176 = true from (numericMixedCheck_eq b11176).symm.trans (by decide +kernel : numericMixedCheck b11176 = true), Bool.true_or]

private theorem pass11176 : (mixedCheck b11176 || distinguishes numericPairs b11176 || distinguishes area38Feature b11176) = true := by
  rw [baseline11176, Bool.true_or]

def b11177 : Bucket := ([6923, 421, 1763], [[12, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1], [12, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11177 : b11177.2.all (fun w => decide (numericShortKey w = b11177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11177 : (mixedCheck b11177 || distinguishes numericPairs b11177) = true := by
  rw [show mixedCheck b11177 = true from (numericMixedCheck_eq b11177).symm.trans (by decide +kernel : numericMixedCheck b11177 = true), Bool.true_or]

private theorem pass11177 : (mixedCheck b11177 || distinguishes numericPairs b11177 || distinguishes area38Feature b11177) = true := by
  rw [baseline11177, Bool.true_or]

def b11178 : Bucket := ([6924, 389, 1513], [[8, 7, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs11178 : b11178.2.all (fun w => decide (numericShortKey w = b11178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11178 : (mixedCheck b11178 || distinguishes numericPairs b11178) = true := by
  rw [show mixedCheck b11178 = true from (numericMixedCheck_eq b11178).symm.trans (by decide +kernel : numericMixedCheck b11178 = true), Bool.true_or]

private theorem pass11178 : (mixedCheck b11178 || distinguishes numericPairs b11178 || distinguishes area38Feature b11178) = true := by
  rw [baseline11178, Bool.true_or]

def b11179 : Bucket := ([6924, 425, 1816], [[11, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11179 : b11179.2.all (fun w => decide (numericShortKey w = b11179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11179 : (mixedCheck b11179 || distinguishes numericPairs b11179) = true := by
  rw [show mixedCheck b11179 = true from (numericMixedCheck_eq b11179).symm.trans (by decide +kernel : numericMixedCheck b11179 = true), Bool.true_or]

private theorem pass11179 : (mixedCheck b11179 || distinguishes numericPairs b11179 || distinguishes area38Feature b11179) = true := by
  rw [baseline11179, Bool.true_or]

def b11180 : Bucket := ([6925, 401, 1608], [[9, 9, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs11180 : b11180.2.all (fun w => decide (numericShortKey w = b11180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11180 : (mixedCheck b11180 || distinguishes numericPairs b11180) = true := by
  rw [show mixedCheck b11180 = true from (numericMixedCheck_eq b11180).symm.trans (by decide +kernel : numericMixedCheck b11180 = true), Bool.true_or]

private theorem pass11180 : (mixedCheck b11180 || distinguishes numericPairs b11180 || distinguishes area38Feature b11180) = true := by
  rw [baseline11180, Bool.true_or]

def b11181 : Bucket := ([6925, 429, 1825], [[11, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11181 : b11181.2.all (fun w => decide (numericShortKey w = b11181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11181 : (mixedCheck b11181 || distinguishes numericPairs b11181) = true := by
  rw [show mixedCheck b11181 = true from (numericMixedCheck_eq b11181).symm.trans (by decide +kernel : numericMixedCheck b11181 = true), Bool.true_or]

private theorem pass11181 : (mixedCheck b11181 || distinguishes numericPairs b11181 || distinguishes area38Feature b11181) = true := by
  rw [baseline11181, Bool.true_or]

def b11182 : Bucket := ([6925, 432, 1837], [[12, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11182 : b11182.2.all (fun w => decide (numericShortKey w = b11182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11182 : (mixedCheck b11182 || distinguishes numericPairs b11182) = true := by
  rw [show mixedCheck b11182 = true from (numericMixedCheck_eq b11182).symm.trans (by decide +kernel : numericMixedCheck b11182 = true), Bool.true_or]

private theorem pass11182 : (mixedCheck b11182 || distinguishes numericPairs b11182 || distinguishes area38Feature b11182) = true := by
  rw [baseline11182, Bool.true_or]

def b11183 : Bucket := ([6926, 415, 1690], [[8, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11183 : b11183.2.all (fun w => decide (numericShortKey w = b11183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11183 : (mixedCheck b11183 || distinguishes numericPairs b11183) = true := by
  rw [show mixedCheck b11183 = true from (numericMixedCheck_eq b11183).symm.trans (by decide +kernel : numericMixedCheck b11183 = true), Bool.true_or]

private theorem pass11183 : (mixedCheck b11183 || distinguishes numericPairs b11183 || distinguishes area38Feature b11183) = true := by
  rw [baseline11183, Bool.true_or]

def b11184 : Bucket := ([6927, 418, 1760], [[11, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11184 : b11184.2.all (fun w => decide (numericShortKey w = b11184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11184 : (mixedCheck b11184 || distinguishes numericPairs b11184) = true := by
  rw [show mixedCheck b11184 = true from (numericMixedCheck_eq b11184).symm.trans (by decide +kernel : numericMixedCheck b11184 = true), Bool.true_or]

private theorem pass11184 : (mixedCheck b11184 || distinguishes numericPairs b11184 || distinguishes area38Feature b11184) = true := by
  rw [baseline11184, Bool.true_or]

def b11185 : Bucket := ([6928, 401, 1616], [[8, 7, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11185 : b11185.2.all (fun w => decide (numericShortKey w = b11185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11185 : (mixedCheck b11185 || distinguishes numericPairs b11185) = true := by
  rw [show mixedCheck b11185 = true from (numericMixedCheck_eq b11185).symm.trans (by decide +kernel : numericMixedCheck b11185 = true), Bool.true_or]

private theorem pass11185 : (mixedCheck b11185 || distinguishes numericPairs b11185 || distinguishes area38Feature b11185) = true := by
  rw [baseline11185, Bool.true_or]

def b11186 : Bucket := ([6930, 386, 1510], [[8, 7, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs11186 : b11186.2.all (fun w => decide (numericShortKey w = b11186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11186 : (mixedCheck b11186 || distinguishes numericPairs b11186) = true := by
  rw [show mixedCheck b11186 = true from (numericMixedCheck_eq b11186).symm.trans (by decide +kernel : numericMixedCheck b11186 = true), Bool.true_or]

private theorem pass11186 : (mixedCheck b11186 || distinguishes numericPairs b11186 || distinguishes area38Feature b11186) = true := by
  rw [baseline11186, Bool.true_or]

def b11187 : Bucket := ([6930, 408, 1669], [[8, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11187 : b11187.2.all (fun w => decide (numericShortKey w = b11187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11187 : (mixedCheck b11187 || distinguishes numericPairs b11187) = true := by
  rw [show mixedCheck b11187 = true from (numericMixedCheck_eq b11187).symm.trans (by decide +kernel : numericMixedCheck b11187 = true), Bool.true_or]

private theorem pass11187 : (mixedCheck b11187 || distinguishes numericPairs b11187 || distinguishes area38Feature b11187) = true := by
  rw [baseline11187, Bool.true_or]

def b11188 : Bucket := ([6931, 388, 1527], [[8, 6, 5, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs11188 : b11188.2.all (fun w => decide (numericShortKey w = b11188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11188 : (mixedCheck b11188 || distinguishes numericPairs b11188) = true := by
  rw [show mixedCheck b11188 = true from (numericMixedCheck_eq b11188).symm.trans (by decide +kernel : numericMixedCheck b11188 = true), Bool.true_or]

private theorem pass11188 : (mixedCheck b11188 || distinguishes numericPairs b11188 || distinguishes area38Feature b11188) = true := by
  rw [baseline11188, Bool.true_or]

def b11189 : Bucket := ([6932, 395, 1558], [[9, 7, 5, 5, 4, 2, 2, 2, 2], [9, 9, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs11189 : b11189.2.all (fun w => decide (numericShortKey w = b11189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11189 : (mixedCheck b11189 || distinguishes numericPairs b11189) = true := by
  rw [show mixedCheck b11189 = true from (numericMixedCheck_eq b11189).symm.trans (by decide +kernel : numericMixedCheck b11189 = true), Bool.true_or]

private theorem pass11189 : (mixedCheck b11189 || distinguishes numericPairs b11189 || distinguishes area38Feature b11189) = true := by
  rw [baseline11189, Bool.true_or]

def b11190 : Bucket := ([6932, 400, 1598], [[8, 7, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11190 : b11190.2.all (fun w => decide (numericShortKey w = b11190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11190 : (mixedCheck b11190 || distinguishes numericPairs b11190) = true := by
  rw [show mixedCheck b11190 = true from (numericMixedCheck_eq b11190).symm.trans (by decide +kernel : numericMixedCheck b11190 = true), Bool.true_or]

private theorem pass11190 : (mixedCheck b11190 || distinguishes numericPairs b11190 || distinguishes area38Feature b11190) = true := by
  rw [baseline11190, Bool.true_or]

def b11191 : Bucket := ([6933, 404, 1619], [[8, 8, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11191 : b11191.2.all (fun w => decide (numericShortKey w = b11191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11191 : (mixedCheck b11191 || distinguishes numericPairs b11191) = true := by
  rw [show mixedCheck b11191 = true from (numericMixedCheck_eq b11191).symm.trans (by decide +kernel : numericMixedCheck b11191 = true), Bool.true_or]

private theorem pass11191 : (mixedCheck b11191 || distinguishes numericPairs b11191 || distinguishes area38Feature b11191) = true := by
  rw [baseline11191, Bool.true_or]

def b11192 : Bucket := ([6933, 406, 1637], [[8, 7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11192 : b11192.2.all (fun w => decide (numericShortKey w = b11192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11192 : (mixedCheck b11192 || distinguishes numericPairs b11192) = true := by
  rw [show mixedCheck b11192 = true from (numericMixedCheck_eq b11192).symm.trans (by decide +kernel : numericMixedCheck b11192 = true), Bool.true_or]

private theorem pass11192 : (mixedCheck b11192 || distinguishes numericPairs b11192 || distinguishes area38Feature b11192) = true := by
  rw [baseline11192, Bool.true_or]

def b11193 : Bucket := ([6933, 409, 1662], [[8, 8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11193 : b11193.2.all (fun w => decide (numericShortKey w = b11193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11193 : (mixedCheck b11193 || distinguishes numericPairs b11193) = true := by
  rw [show mixedCheck b11193 = true from (numericMixedCheck_eq b11193).symm.trans (by decide +kernel : numericMixedCheck b11193 = true), Bool.true_or]

private theorem pass11193 : (mixedCheck b11193 || distinguishes numericPairs b11193 || distinguishes area38Feature b11193) = true := by
  rw [baseline11193, Bool.true_or]

def b11194 : Bucket := ([6933, 413, 1688], [[8, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11194 : b11194.2.all (fun w => decide (numericShortKey w = b11194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11194 : (mixedCheck b11194 || distinguishes numericPairs b11194) = true := by
  rw [show mixedCheck b11194 = true from (numericMixedCheck_eq b11194).symm.trans (by decide +kernel : numericMixedCheck b11194 = true), Bool.true_or]

private theorem pass11194 : (mixedCheck b11194 || distinguishes numericPairs b11194 || distinguishes area38Feature b11194) = true := by
  rw [baseline11194, Bool.true_or]

def b11195 : Bucket := ([6934, 394, 1564], [[8, 6, 6, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11195 : b11195.2.all (fun w => decide (numericShortKey w = b11195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11195 : (mixedCheck b11195 || distinguishes numericPairs b11195) = true := by
  rw [show mixedCheck b11195 = true from (numericMixedCheck_eq b11195).symm.trans (by decide +kernel : numericMixedCheck b11195 = true), Bool.true_or]

private theorem pass11195 : (mixedCheck b11195 || distinguishes numericPairs b11195 || distinguishes area38Feature b11195) = true := by
  rw [baseline11195, Bool.true_or]

def b11196 : Bucket := ([6934, 395, 1558], [[7, 6, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11196 : b11196.2.all (fun w => decide (numericShortKey w = b11196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11196 : (mixedCheck b11196 || distinguishes numericPairs b11196) = true := by
  rw [show mixedCheck b11196 = true from (numericMixedCheck_eq b11196).symm.trans (by decide +kernel : numericMixedCheck b11196 = true), Bool.true_or]

private theorem pass11196 : (mixedCheck b11196 || distinguishes numericPairs b11196 || distinguishes area38Feature b11196) = true := by
  rw [baseline11196, Bool.true_or]

def b11197 : Bucket := ([6934, 434, 1869], [[13, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11197 : b11197.2.all (fun w => decide (numericShortKey w = b11197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11197 : (mixedCheck b11197 || distinguishes numericPairs b11197) = true := by
  rw [show mixedCheck b11197 = true from (numericMixedCheck_eq b11197).symm.trans (by decide +kernel : numericMixedCheck b11197 = true), Bool.true_or]

private theorem pass11197 : (mixedCheck b11197 || distinguishes numericPairs b11197 || distinguishes area38Feature b11197) = true := by
  rw [baseline11197, Bool.true_or]

def b11198 : Bucket := ([6935, 403, 1653], [[9, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11198 : b11198.2.all (fun w => decide (numericShortKey w = b11198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11198 : (mixedCheck b11198 || distinguishes numericPairs b11198) = true := by
  rw [show mixedCheck b11198 = true from (numericMixedCheck_eq b11198).symm.trans (by decide +kernel : numericMixedCheck b11198 = true), Bool.true_or]

private theorem pass11198 : (mixedCheck b11198 || distinguishes numericPairs b11198 || distinguishes area38Feature b11198) = true := by
  rw [baseline11198, Bool.true_or]

def b11199 : Bucket := ([6935, 429, 1825], [[11, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11199 : b11199.2.all (fun w => decide (numericShortKey w = b11199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11199 : (mixedCheck b11199 || distinguishes numericPairs b11199) = true := by
  rw [show mixedCheck b11199 = true from (numericMixedCheck_eq b11199).symm.trans (by decide +kernel : numericMixedCheck b11199 = true), Bool.true_or]

private theorem pass11199 : (mixedCheck b11199 || distinguishes numericPairs b11199 || distinguishes area38Feature b11199) = true := by
  rw [baseline11199, Bool.true_or]

def b11200 : Bucket := ([6936, 420, 1731], [[9, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11200 : b11200.2.all (fun w => decide (numericShortKey w = b11200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11200 : (mixedCheck b11200 || distinguishes numericPairs b11200) = true := by
  rw [show mixedCheck b11200 = true from (numericMixedCheck_eq b11200).symm.trans (by decide +kernel : numericMixedCheck b11200 = true), Bool.true_or]

private theorem pass11200 : (mixedCheck b11200 || distinguishes numericPairs b11200 || distinguishes area38Feature b11200) = true := by
  rw [baseline11200, Bool.true_or]

def b11201 : Bucket := ([6936, 423, 1743], [[9, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11201 : b11201.2.all (fun w => decide (numericShortKey w = b11201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11201 : (mixedCheck b11201 || distinguishes numericPairs b11201) = true := by
  rw [show mixedCheck b11201 = true from (numericMixedCheck_eq b11201).symm.trans (by decide +kernel : numericMixedCheck b11201 = true), Bool.true_or]

private theorem pass11201 : (mixedCheck b11201 || distinguishes numericPairs b11201 || distinguishes area38Feature b11201) = true := by
  rw [baseline11201, Bool.true_or]

def b11202 : Bucket := ([6937, 408, 1679], [[8, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11202 : b11202.2.all (fun w => decide (numericShortKey w = b11202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11202 : (mixedCheck b11202 || distinguishes numericPairs b11202) = true := by
  rw [show mixedCheck b11202 = true from (numericMixedCheck_eq b11202).symm.trans (by decide +kernel : numericMixedCheck b11202 = true), Bool.true_or]

private theorem pass11202 : (mixedCheck b11202 || distinguishes numericPairs b11202 || distinguishes area38Feature b11202) = true := by
  rw [baseline11202, Bool.true_or]

def b11203 : Bucket := ([6937, 425, 1776], [[10, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11203 : b11203.2.all (fun w => decide (numericShortKey w = b11203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11203 : (mixedCheck b11203 || distinguishes numericPairs b11203) = true := by
  rw [show mixedCheck b11203 = true from (numericMixedCheck_eq b11203).symm.trans (by decide +kernel : numericMixedCheck b11203 = true), Bool.true_or]

private theorem pass11203 : (mixedCheck b11203 || distinguishes numericPairs b11203 || distinguishes area38Feature b11203) = true := by
  rw [baseline11203, Bool.true_or]

def b11204 : Bucket := ([6938, 390, 1550], [[9, 6, 6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs11204 : b11204.2.all (fun w => decide (numericShortKey w = b11204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11204 : (mixedCheck b11204 || distinguishes numericPairs b11204) = true := by
  rw [show mixedCheck b11204 = true from (numericMixedCheck_eq b11204).symm.trans (by decide +kernel : numericMixedCheck b11204 = true), Bool.true_or]

private theorem pass11204 : (mixedCheck b11204 || distinguishes numericPairs b11204 || distinguishes area38Feature b11204) = true := by
  rw [baseline11204, Bool.true_or]

def b11205 : Bucket := ([6938, 423, 1793], [[12, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11205 : b11205.2.all (fun w => decide (numericShortKey w = b11205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11205 : (mixedCheck b11205 || distinguishes numericPairs b11205) = true := by
  rw [show mixedCheck b11205 = true from (numericMixedCheck_eq b11205).symm.trans (by decide +kernel : numericMixedCheck b11205 = true), Bool.true_or]

private theorem pass11205 : (mixedCheck b11205 || distinguishes numericPairs b11205 || distinguishes area38Feature b11205) = true := by
  rw [baseline11205, Bool.true_or]

def b11206 : Bucket := ([6939, 394, 1550], [[8, 7, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs11206 : b11206.2.all (fun w => decide (numericShortKey w = b11206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11206 : (mixedCheck b11206 || distinguishes numericPairs b11206) = true := by
  rw [show mixedCheck b11206 = true from (numericMixedCheck_eq b11206).symm.trans (by decide +kernel : numericMixedCheck b11206 = true), Bool.true_or]

private theorem pass11206 : (mixedCheck b11206 || distinguishes numericPairs b11206 || distinguishes area38Feature b11206) = true := by
  rw [baseline11206, Bool.true_or]

def b11207 : Bucket := ([6939, 402, 1635], [[9, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11207 : b11207.2.all (fun w => decide (numericShortKey w = b11207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11207 : (mixedCheck b11207 || distinguishes numericPairs b11207) = true := by
  rw [show mixedCheck b11207 = true from (numericMixedCheck_eq b11207).symm.trans (by decide +kernel : numericMixedCheck b11207 = true), Bool.true_or]

private theorem pass11207 : (mixedCheck b11207 || distinguishes numericPairs b11207 || distinguishes area38Feature b11207) = true := by
  rw [baseline11207, Bool.true_or]

def b11208 : Bucket := ([6939, 405, 1665], [[9, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11208 : b11208.2.all (fun w => decide (numericShortKey w = b11208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11208 : (mixedCheck b11208 || distinguishes numericPairs b11208) = true := by
  rw [show mixedCheck b11208 = true from (numericMixedCheck_eq b11208).symm.trans (by decide +kernel : numericMixedCheck b11208 = true), Bool.true_or]

private theorem pass11208 : (mixedCheck b11208 || distinguishes numericPairs b11208 || distinguishes area38Feature b11208) = true := by
  rw [baseline11208, Bool.true_or]

def b11209 : Bucket := ([6940, 403, 1628], [[7, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11209 : b11209.2.all (fun w => decide (numericShortKey w = b11209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11209 : (mixedCheck b11209 || distinguishes numericPairs b11209) = true := by
  rw [show mixedCheck b11209 = true from (numericMixedCheck_eq b11209).symm.trans (by decide +kernel : numericMixedCheck b11209 = true), Bool.true_or]

private theorem pass11209 : (mixedCheck b11209 || distinguishes numericPairs b11209 || distinguishes area38Feature b11209) = true := by
  rw [baseline11209, Bool.true_or]

def b11210 : Bucket := ([6940, 431, 1846], [[11, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11210 : b11210.2.all (fun w => decide (numericShortKey w = b11210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11210 : (mixedCheck b11210 || distinguishes numericPairs b11210) = true := by
  rw [show mixedCheck b11210 = true from (numericMixedCheck_eq b11210).symm.trans (by decide +kernel : numericMixedCheck b11210 = true), Bool.true_or]

private theorem pass11210 : (mixedCheck b11210 || distinguishes numericPairs b11210 || distinguishes area38Feature b11210) = true := by
  rw [baseline11210, Bool.true_or]

def b11211 : Bucket := ([6940, 432, 1854], [[12, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11211 : b11211.2.all (fun w => decide (numericShortKey w = b11211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11211 : (mixedCheck b11211 || distinguishes numericPairs b11211) = true := by
  rw [show mixedCheck b11211 = true from (numericMixedCheck_eq b11211).symm.trans (by decide +kernel : numericMixedCheck b11211 = true), Bool.true_or]

private theorem pass11211 : (mixedCheck b11211 || distinguishes numericPairs b11211 || distinguishes area38Feature b11211) = true := by
  rw [baseline11211, Bool.true_or]

def b11212 : Bucket := ([6941, 397, 1567], [[7, 6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11212 : b11212.2.all (fun w => decide (numericShortKey w = b11212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11212 : (mixedCheck b11212 || distinguishes numericPairs b11212) = true := by
  rw [show mixedCheck b11212 = true from (numericMixedCheck_eq b11212).symm.trans (by decide +kernel : numericMixedCheck b11212 = true), Bool.true_or]

private theorem pass11212 : (mixedCheck b11212 || distinguishes numericPairs b11212 || distinguishes area38Feature b11212) = true := by
  rw [baseline11212, Bool.true_or]

def b11213 : Bucket := ([6942, 405, 1651], [[8, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11213 : b11213.2.all (fun w => decide (numericShortKey w = b11213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11213 : (mixedCheck b11213 || distinguishes numericPairs b11213) = true := by
  rw [show mixedCheck b11213 = true from (numericMixedCheck_eq b11213).symm.trans (by decide +kernel : numericMixedCheck b11213 = true), Bool.true_or]

private theorem pass11213 : (mixedCheck b11213 || distinguishes numericPairs b11213 || distinguishes area38Feature b11213) = true := by
  rw [baseline11213, Bool.true_or]

def b11214 : Bucket := ([6942, 416, 1717], [[9, 8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11214 : b11214.2.all (fun w => decide (numericShortKey w = b11214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11214 : (mixedCheck b11214 || distinguishes numericPairs b11214) = true := by
  rw [show mixedCheck b11214 = true from (numericMixedCheck_eq b11214).symm.trans (by decide +kernel : numericMixedCheck b11214 = true), Bool.true_or]

private theorem pass11214 : (mixedCheck b11214 || distinguishes numericPairs b11214 || distinguishes area38Feature b11214) = true := by
  rw [baseline11214, Bool.true_or]

def b11215 : Bucket := ([6943, 407, 1648], [[8, 8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11215 : b11215.2.all (fun w => decide (numericShortKey w = b11215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11215 : (mixedCheck b11215 || distinguishes numericPairs b11215) = true := by
  rw [show mixedCheck b11215 = true from (numericMixedCheck_eq b11215).symm.trans (by decide +kernel : numericMixedCheck b11215 = true), Bool.true_or]

private theorem pass11215 : (mixedCheck b11215 || distinguishes numericPairs b11215 || distinguishes area38Feature b11215) = true := by
  rw [baseline11215, Bool.true_or]

def b11216 : Bucket := ([6944, 388, 1514], [[8, 7, 6, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs11216 : b11216.2.all (fun w => decide (numericShortKey w = b11216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11216 : (mixedCheck b11216 || distinguishes numericPairs b11216) = true := by
  rw [show mixedCheck b11216 = true from (numericMixedCheck_eq b11216).symm.trans (by decide +kernel : numericMixedCheck b11216 = true), Bool.true_or]

private theorem pass11216 : (mixedCheck b11216 || distinguishes numericPairs b11216 || distinguishes area38Feature b11216) = true := by
  rw [baseline11216, Bool.true_or]

def b11217 : Bucket := ([6944, 425, 1811], [[11, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11217 : b11217.2.all (fun w => decide (numericShortKey w = b11217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11217 : (mixedCheck b11217 || distinguishes numericPairs b11217) = true := by
  rw [show mixedCheck b11217 = true from (numericMixedCheck_eq b11217).symm.trans (by decide +kernel : numericMixedCheck b11217 = true), Bool.true_or]

private theorem pass11217 : (mixedCheck b11217 || distinguishes numericPairs b11217 || distinguishes area38Feature b11217) = true := by
  rw [baseline11217, Bool.true_or]

def b11218 : Bucket := ([6945, 412, 1680], [[8, 8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11218 : b11218.2.all (fun w => decide (numericShortKey w = b11218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11218 : (mixedCheck b11218 || distinguishes numericPairs b11218) = true := by
  rw [show mixedCheck b11218 = true from (numericMixedCheck_eq b11218).symm.trans (by decide +kernel : numericMixedCheck b11218 = true), Bool.true_or]

private theorem pass11218 : (mixedCheck b11218 || distinguishes numericPairs b11218 || distinguishes area38Feature b11218) = true := by
  rw [baseline11218, Bool.true_or]

def b11219 : Bucket := ([6948, 416, 1709], [[8, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11219 : b11219.2.all (fun w => decide (numericShortKey w = b11219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11219 : (mixedCheck b11219 || distinguishes numericPairs b11219) = true := by
  rw [show mixedCheck b11219 = true from (numericMixedCheck_eq b11219).symm.trans (by decide +kernel : numericMixedCheck b11219 = true), Bool.true_or]

private theorem pass11219 : (mixedCheck b11219 || distinguishes numericPairs b11219 || distinguishes area38Feature b11219) = true := by
  rw [baseline11219, Bool.true_or]

def b11220 : Bucket := ([6949, 432, 1850], [[12, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11220 : b11220.2.all (fun w => decide (numericShortKey w = b11220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11220 : (mixedCheck b11220 || distinguishes numericPairs b11220) = true := by
  rw [show mixedCheck b11220 = true from (numericMixedCheck_eq b11220).symm.trans (by decide +kernel : numericMixedCheck b11220 = true), Bool.true_or]

private theorem pass11220 : (mixedCheck b11220 || distinguishes numericPairs b11220 || distinguishes area38Feature b11220) = true := by
  rw [baseline11220, Bool.true_or]

def b11221 : Bucket := ([6950, 409, 1666], [[9, 9, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11221 : b11221.2.all (fun w => decide (numericShortKey w = b11221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11221 : (mixedCheck b11221 || distinguishes numericPairs b11221) = true := by
  rw [show mixedCheck b11221 = true from (numericMixedCheck_eq b11221).symm.trans (by decide +kernel : numericMixedCheck b11221 = true), Bool.true_or]

private theorem pass11221 : (mixedCheck b11221 || distinguishes numericPairs b11221 || distinguishes area38Feature b11221) = true := by
  rw [baseline11221, Bool.true_or]

def b11222 : Bucket := ([6951, 391, 1554], [[9, 6, 6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs11222 : b11222.2.all (fun w => decide (numericShortKey w = b11222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11222 : (mixedCheck b11222 || distinguishes numericPairs b11222) = true := by
  rw [show mixedCheck b11222 = true from (numericMixedCheck_eq b11222).symm.trans (by decide +kernel : numericMixedCheck b11222 = true), Bool.true_or]

private theorem pass11222 : (mixedCheck b11222 || distinguishes numericPairs b11222 || distinguishes area38Feature b11222) = true := by
  rw [baseline11222, Bool.true_or]

def b11223 : Bucket := ([6951, 402, 1630], [[10, 5, 5, 4, 3, 3, 3, 2, 2, 1], [10, 9, 7, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs11223 : b11223.2.all (fun w => decide (numericShortKey w = b11223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11223 : (mixedCheck b11223 || distinguishes numericPairs b11223) = true := by
  rw [show mixedCheck b11223 = true from (numericMixedCheck_eq b11223).symm.trans (by decide +kernel : numericMixedCheck b11223 = true), Bool.true_or]

private theorem pass11223 : (mixedCheck b11223 || distinguishes numericPairs b11223 || distinguishes area38Feature b11223) = true := by
  rw [baseline11223, Bool.true_or]

def b11224 : Bucket := ([6951, 412, 1687], [[10, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11224 : b11224.2.all (fun w => decide (numericShortKey w = b11224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11224 : (mixedCheck b11224 || distinguishes numericPairs b11224) = true := by
  rw [show mixedCheck b11224 = true from (numericMixedCheck_eq b11224).symm.trans (by decide +kernel : numericMixedCheck b11224 = true), Bool.true_or]

private theorem pass11224 : (mixedCheck b11224 || distinguishes numericPairs b11224 || distinguishes area38Feature b11224) = true := by
  rw [baseline11224, Bool.true_or]

def b11225 : Bucket := ([6951, 426, 1816], [[10, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11225 : b11225.2.all (fun w => decide (numericShortKey w = b11225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11225 : (mixedCheck b11225 || distinguishes numericPairs b11225) = true := by
  rw [show mixedCheck b11225 = true from (numericMixedCheck_eq b11225).symm.trans (by decide +kernel : numericMixedCheck b11225 = true), Bool.true_or]

private theorem pass11225 : (mixedCheck b11225 || distinguishes numericPairs b11225 || distinguishes area38Feature b11225) = true := by
  rw [baseline11225, Bool.true_or]

def b11226 : Bucket := ([6952, 434, 1848], [[13, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11226 : b11226.2.all (fun w => decide (numericShortKey w = b11226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11226 : (mixedCheck b11226 || distinguishes numericPairs b11226) = true := by
  rw [show mixedCheck b11226 = true from (numericMixedCheck_eq b11226).symm.trans (by decide +kernel : numericMixedCheck b11226 = true), Bool.true_or]

private theorem pass11226 : (mixedCheck b11226 || distinguishes numericPairs b11226 || distinguishes area38Feature b11226) = true := by
  rw [baseline11226, Bool.true_or]

def b11227 : Bucket := ([6953, 424, 1797], [[10, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11227 : b11227.2.all (fun w => decide (numericShortKey w = b11227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11227 : (mixedCheck b11227 || distinguishes numericPairs b11227) = true := by
  rw [show mixedCheck b11227 = true from (numericMixedCheck_eq b11227).symm.trans (by decide +kernel : numericMixedCheck b11227 = true), Bool.true_or]

private theorem pass11227 : (mixedCheck b11227 || distinguishes numericPairs b11227 || distinguishes area38Feature b11227) = true := by
  rw [baseline11227, Bool.true_or]

def b11228 : Bucket := ([6954, 429, 1834], [[11, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11228 : b11228.2.all (fun w => decide (numericShortKey w = b11228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11228 : (mixedCheck b11228 || distinguishes numericPairs b11228) = true := by
  rw [show mixedCheck b11228 = true from (numericMixedCheck_eq b11228).symm.trans (by decide +kernel : numericMixedCheck b11228 = true), Bool.true_or]

private theorem pass11228 : (mixedCheck b11228 || distinguishes numericPairs b11228 || distinguishes area38Feature b11228) = true := by
  rw [baseline11228, Bool.true_or]

def b11229 : Bucket := ([6957, 420, 1766], [[11, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11229 : b11229.2.all (fun w => decide (numericShortKey w = b11229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11229 : (mixedCheck b11229 || distinguishes numericPairs b11229) = true := by
  rw [show mixedCheck b11229 = true from (numericMixedCheck_eq b11229).symm.trans (by decide +kernel : numericMixedCheck b11229 = true), Bool.true_or]

private theorem pass11229 : (mixedCheck b11229 || distinguishes numericPairs b11229 || distinguishes area38Feature b11229) = true := by
  rw [baseline11229, Bool.true_or]

def b11230 : Bucket := ([6958, 422, 1785], [[11, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11230 : b11230.2.all (fun w => decide (numericShortKey w = b11230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11230 : (mixedCheck b11230 || distinguishes numericPairs b11230) = true := by
  rw [show mixedCheck b11230 = true from (numericMixedCheck_eq b11230).symm.trans (by decide +kernel : numericMixedCheck b11230 = true), Bool.true_or]

private theorem pass11230 : (mixedCheck b11230 || distinguishes numericPairs b11230 || distinguishes area38Feature b11230) = true := by
  rw [baseline11230, Bool.true_or]

def b11231 : Bucket := ([6959, 413, 1685], [[10, 10, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11231 : b11231.2.all (fun w => decide (numericShortKey w = b11231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11231 : (mixedCheck b11231 || distinguishes numericPairs b11231) = true := by
  rw [show mixedCheck b11231 = true from (numericMixedCheck_eq b11231).symm.trans (by decide +kernel : numericMixedCheck b11231 = true), Bool.true_or]

private theorem pass11231 : (mixedCheck b11231 || distinguishes numericPairs b11231 || distinguishes area38Feature b11231) = true := by
  rw [baseline11231, Bool.true_or]

def b11232 : Bucket := ([6960, 411, 1690], [[11, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1], [11, 9, 7, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11232 : b11232.2.all (fun w => decide (numericShortKey w = b11232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11232 : (mixedCheck b11232 || distinguishes numericPairs b11232) = true := by
  rw [show mixedCheck b11232 = true from (numericMixedCheck_eq b11232).symm.trans (by decide +kernel : numericMixedCheck b11232 = true), Bool.true_or]

private theorem pass11232 : (mixedCheck b11232 || distinguishes numericPairs b11232 || distinguishes area38Feature b11232) = true := by
  rw [baseline11232, Bool.true_or]

def b11233 : Bucket := ([6960, 421, 1780], [[10, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11233 : b11233.2.all (fun w => decide (numericShortKey w = b11233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11233 : (mixedCheck b11233 || distinguishes numericPairs b11233) = true := by
  rw [show mixedCheck b11233 = true from (numericMixedCheck_eq b11233).symm.trans (by decide +kernel : numericMixedCheck b11233 = true), Bool.true_or]

private theorem pass11233 : (mixedCheck b11233 || distinguishes numericPairs b11233 || distinguishes area38Feature b11233) = true := by
  rw [baseline11233, Bool.true_or]

def b11234 : Bucket := ([6960, 425, 1796], [[12, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11234 : b11234.2.all (fun w => decide (numericShortKey w = b11234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11234 : (mixedCheck b11234 || distinguishes numericPairs b11234) = true := by
  rw [show mixedCheck b11234 = true from (numericMixedCheck_eq b11234).symm.trans (by decide +kernel : numericMixedCheck b11234 = true), Bool.true_or]

private theorem pass11234 : (mixedCheck b11234 || distinguishes numericPairs b11234 || distinguishes area38Feature b11234) = true := by
  rw [baseline11234, Bool.true_or]

def b11235 : Bucket := ([6961, 400, 1607], [[10, 6, 5, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11235 : b11235.2.all (fun w => decide (numericShortKey w = b11235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11235 : (mixedCheck b11235 || distinguishes numericPairs b11235) = true := by
  rw [show mixedCheck b11235 = true from (numericMixedCheck_eq b11235).symm.trans (by decide +kernel : numericMixedCheck b11235 = true), Bool.true_or]

private theorem pass11235 : (mixedCheck b11235 || distinguishes numericPairs b11235 || distinguishes area38Feature b11235) = true := by
  rw [baseline11235, Bool.true_or]

def b11236 : Bucket := ([6961, 414, 1675], [[10, 8, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11236 : b11236.2.all (fun w => decide (numericShortKey w = b11236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11236 : (mixedCheck b11236 || distinguishes numericPairs b11236) = true := by
  rw [show mixedCheck b11236 = true from (numericMixedCheck_eq b11236).symm.trans (by decide +kernel : numericMixedCheck b11236 = true), Bool.true_or]

private theorem pass11236 : (mixedCheck b11236 || distinguishes numericPairs b11236 || distinguishes area38Feature b11236) = true := by
  rw [baseline11236, Bool.true_or]

def b11237 : Bucket := ([6963, 406, 1672], [[10, 7, 6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11237 : b11237.2.all (fun w => decide (numericShortKey w = b11237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11237 : (mixedCheck b11237 || distinguishes numericPairs b11237) = true := by
  rw [show mixedCheck b11237 = true from (numericMixedCheck_eq b11237).symm.trans (by decide +kernel : numericMixedCheck b11237 = true), Bool.true_or]

private theorem pass11237 : (mixedCheck b11237 || distinguishes numericPairs b11237 || distinguishes area38Feature b11237) = true := by
  rw [baseline11237, Bool.true_or]

def b11238 : Bucket := ([6963, 424, 1798], [[11, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11238 : b11238.2.all (fun w => decide (numericShortKey w = b11238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11238 : (mixedCheck b11238 || distinguishes numericPairs b11238) = true := by
  rw [show mixedCheck b11238 = true from (numericMixedCheck_eq b11238).symm.trans (by decide +kernel : numericMixedCheck b11238 = true), Bool.true_or]

private theorem pass11238 : (mixedCheck b11238 || distinguishes numericPairs b11238 || distinguishes area38Feature b11238) = true := by
  rw [baseline11238, Bool.true_or]

def b11239 : Bucket := ([6965, 401, 1598], [[8, 7, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11239 : b11239.2.all (fun w => decide (numericShortKey w = b11239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11239 : (mixedCheck b11239 || distinguishes numericPairs b11239) = true := by
  rw [show mixedCheck b11239 = true from (numericMixedCheck_eq b11239).symm.trans (by decide +kernel : numericMixedCheck b11239 = true), Bool.true_or]

private theorem pass11239 : (mixedCheck b11239 || distinguishes numericPairs b11239 || distinguishes area38Feature b11239) = true := by
  rw [baseline11239, Bool.true_or]

def b11240 : Bucket := ([6966, 404, 1628], [[8, 7, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11240 : b11240.2.all (fun w => decide (numericShortKey w = b11240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11240 : (mixedCheck b11240 || distinguishes numericPairs b11240) = true := by
  rw [show mixedCheck b11240 = true from (numericMixedCheck_eq b11240).symm.trans (by decide +kernel : numericMixedCheck b11240 = true), Bool.true_or]

private theorem pass11240 : (mixedCheck b11240 || distinguishes numericPairs b11240 || distinguishes area38Feature b11240) = true := by
  rw [baseline11240, Bool.true_or]

def b11241 : Bucket := ([6966, 419, 1744], [[9, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11241 : b11241.2.all (fun w => decide (numericShortKey w = b11241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11241 : (mixedCheck b11241 || distinguishes numericPairs b11241) = true := by
  rw [show mixedCheck b11241 = true from (numericMixedCheck_eq b11241).symm.trans (by decide +kernel : numericMixedCheck b11241 = true), Bool.true_or]

private theorem pass11241 : (mixedCheck b11241 || distinguishes numericPairs b11241 || distinguishes area38Feature b11241) = true := by
  rw [baseline11241, Bool.true_or]

def b11242 : Bucket := ([6968, 399, 1580], [[9, 6, 5, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs11242 : b11242.2.all (fun w => decide (numericShortKey w = b11242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11242 : (mixedCheck b11242 || distinguishes numericPairs b11242) = true := by
  rw [show mixedCheck b11242 = true from (numericMixedCheck_eq b11242).symm.trans (by decide +kernel : numericMixedCheck b11242 = true), Bool.true_or]

private theorem pass11242 : (mixedCheck b11242 || distinguishes numericPairs b11242 || distinguishes area38Feature b11242) = true := by
  rw [baseline11242, Bool.true_or]

def b11243 : Bucket := ([6968, 408, 1670], [[8, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11243 : b11243.2.all (fun w => decide (numericShortKey w = b11243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11243 : (mixedCheck b11243 || distinguishes numericPairs b11243) = true := by
  rw [show mixedCheck b11243 = true from (numericMixedCheck_eq b11243).symm.trans (by decide +kernel : numericMixedCheck b11243 = true), Bool.true_or]

private theorem pass11243 : (mixedCheck b11243 || distinguishes numericPairs b11243 || distinguishes area38Feature b11243) = true := by
  rw [baseline11243, Bool.true_or]

def b11244 : Bucket := ([6968, 412, 1684], [[8, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11244 : b11244.2.all (fun w => decide (numericShortKey w = b11244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11244 : (mixedCheck b11244 || distinguishes numericPairs b11244) = true := by
  rw [show mixedCheck b11244 = true from (numericMixedCheck_eq b11244).symm.trans (by decide +kernel : numericMixedCheck b11244 = true), Bool.true_or]

private theorem pass11244 : (mixedCheck b11244 || distinguishes numericPairs b11244 || distinguishes area38Feature b11244) = true := by
  rw [baseline11244, Bool.true_or]

def b11245 : Bucket := ([6969, 402, 1635], [[9, 6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11245 : b11245.2.all (fun w => decide (numericShortKey w = b11245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11245 : (mixedCheck b11245 || distinguishes numericPairs b11245) = true := by
  rw [show mixedCheck b11245 = true from (numericMixedCheck_eq b11245).symm.trans (by decide +kernel : numericMixedCheck b11245 = true), Bool.true_or]

private theorem pass11245 : (mixedCheck b11245 || distinguishes numericPairs b11245 || distinguishes area38Feature b11245) = true := by
  rw [baseline11245, Bool.true_or]

def b11246 : Bucket := ([6969, 417, 1711], [[8, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11246 : b11246.2.all (fun w => decide (numericShortKey w = b11246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11246 : (mixedCheck b11246 || distinguishes numericPairs b11246) = true := by
  rw [show mixedCheck b11246 = true from (numericMixedCheck_eq b11246).symm.trans (by decide +kernel : numericMixedCheck b11246 = true), Bool.true_or]

private theorem pass11246 : (mixedCheck b11246 || distinguishes numericPairs b11246 || distinguishes area38Feature b11246) = true := by
  rw [baseline11246, Bool.true_or]

def b11247 : Bucket := ([6970, 411, 1664], [[9, 9, 6, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11247 : b11247.2.all (fun w => decide (numericShortKey w = b11247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11247 : (mixedCheck b11247 || distinguishes numericPairs b11247) = true := by
  rw [show mixedCheck b11247 = true from (numericMixedCheck_eq b11247).symm.trans (by decide +kernel : numericMixedCheck b11247 = true), Bool.true_or]

private theorem pass11247 : (mixedCheck b11247 || distinguishes numericPairs b11247 || distinguishes area38Feature b11247) = true := by
  rw [baseline11247, Bool.true_or]

def b11248 : Bucket := ([6972, 390, 1516], [[9, 7, 5, 4, 3, 3, 3, 3, 1], [9, 8, 8, 4, 3, 2, 2, 1, 1]])

private theorem hs11248 : b11248.2.all (fun w => decide (numericShortKey w = b11248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11248 : (mixedCheck b11248 || distinguishes numericPairs b11248) = true := by
  rw [show mixedCheck b11248 = true from (numericMixedCheck_eq b11248).symm.trans (by decide +kernel : numericMixedCheck b11248 = true), Bool.true_or]

private theorem pass11248 : (mixedCheck b11248 || distinguishes numericPairs b11248 || distinguishes area38Feature b11248) = true := by
  rw [baseline11248, Bool.true_or]

def b11249 : Bucket := ([6972, 409, 1641], [[9, 8, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11249 : b11249.2.all (fun w => decide (numericShortKey w = b11249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11249 : (mixedCheck b11249 || distinguishes numericPairs b11249) = true := by
  rw [show mixedCheck b11249 = true from (numericMixedCheck_eq b11249).symm.trans (by decide +kernel : numericMixedCheck b11249 = true), Bool.true_or]

private theorem pass11249 : (mixedCheck b11249 || distinguishes numericPairs b11249 || distinguishes area38Feature b11249) = true := by
  rw [baseline11249, Bool.true_or]

def b11250 : Bucket := ([6972, 426, 1810], [[11, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11250 : b11250.2.all (fun w => decide (numericShortKey w = b11250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11250 : (mixedCheck b11250 || distinguishes numericPairs b11250) = true := by
  rw [show mixedCheck b11250 = true from (numericMixedCheck_eq b11250).symm.trans (by decide +kernel : numericMixedCheck b11250 = true), Bool.true_or]

private theorem pass11250 : (mixedCheck b11250 || distinguishes numericPairs b11250 || distinguishes area38Feature b11250) = true := by
  rw [baseline11250, Bool.true_or]

def b11251 : Bucket := ([6973, 392, 1535], [[8, 6, 6, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs11251 : b11251.2.all (fun w => decide (numericShortKey w = b11251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11251 : (mixedCheck b11251 || distinguishes numericPairs b11251) = true := by
  rw [show mixedCheck b11251 = true from (numericMixedCheck_eq b11251).symm.trans (by decide +kernel : numericMixedCheck b11251 = true), Bool.true_or]

private theorem pass11251 : (mixedCheck b11251 || distinguishes numericPairs b11251 || distinguishes area38Feature b11251) = true := by
  rw [baseline11251, Bool.true_or]

def b11252 : Bucket := ([6973, 397, 1565], [[8, 6, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11252 : b11252.2.all (fun w => decide (numericShortKey w = b11252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11252 : (mixedCheck b11252 || distinguishes numericPairs b11252) = true := by
  rw [show mixedCheck b11252 = true from (numericMixedCheck_eq b11252).symm.trans (by decide +kernel : numericMixedCheck b11252 = true), Bool.true_or]

private theorem pass11252 : (mixedCheck b11252 || distinguishes numericPairs b11252 || distinguishes area38Feature b11252) = true := by
  rw [baseline11252, Bool.true_or]

def b11253 : Bucket := ([6973, 405, 1625], [[8, 8, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11253 : b11253.2.all (fun w => decide (numericShortKey w = b11253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11253 : (mixedCheck b11253 || distinguishes numericPairs b11253) = true := by
  rw [show mixedCheck b11253 = true from (numericMixedCheck_eq b11253).symm.trans (by decide +kernel : numericMixedCheck b11253 = true), Bool.true_or]

private theorem pass11253 : (mixedCheck b11253 || distinguishes numericPairs b11253 || distinguishes area38Feature b11253) = true := by
  rw [baseline11253, Bool.true_or]

def b11254 : Bucket := ([6973, 405, 1631], [[8, 8, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11254 : b11254.2.all (fun w => decide (numericShortKey w = b11254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11254 : (mixedCheck b11254 || distinguishes numericPairs b11254) = true := by
  rw [show mixedCheck b11254 = true from (numericMixedCheck_eq b11254).symm.trans (by decide +kernel : numericMixedCheck b11254 = true), Bool.true_or]

private theorem pass11254 : (mixedCheck b11254 || distinguishes numericPairs b11254 || distinguishes area38Feature b11254) = true := by
  rw [baseline11254, Bool.true_or]

def b11255 : Bucket := ([6974, 399, 1574], [[9, 8, 5, 5, 3, 2, 2, 2, 2], [9, 9, 5, 4, 4, 2, 2, 2, 1]])

private theorem hs11255 : b11255.2.all (fun w => decide (numericShortKey w = b11255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11255 : (mixedCheck b11255 || distinguishes numericPairs b11255) = true := by
  rw [show mixedCheck b11255 = true from (numericMixedCheck_eq b11255).symm.trans (by decide +kernel : numericMixedCheck b11255 = true), Bool.true_or]

private theorem pass11255 : (mixedCheck b11255 || distinguishes numericPairs b11255 || distinguishes area38Feature b11255) = true := by
  rw [baseline11255, Bool.true_or]

def b11256 : Bucket := ([6974, 430, 1834], [[11, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11256 : b11256.2.all (fun w => decide (numericShortKey w = b11256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11256 : (mixedCheck b11256 || distinguishes numericPairs b11256) = true := by
  rw [show mixedCheck b11256 = true from (numericMixedCheck_eq b11256).symm.trans (by decide +kernel : numericMixedCheck b11256 = true), Bool.true_or]

private theorem pass11256 : (mixedCheck b11256 || distinguishes numericPairs b11256 || distinguishes area38Feature b11256) = true := by
  rw [baseline11256, Bool.true_or]

def b11257 : Bucket := ([6974, 435, 1876], [[13, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11257 : b11257.2.all (fun w => decide (numericShortKey w = b11257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11257 : (mixedCheck b11257 || distinguishes numericPairs b11257) = true := by
  rw [show mixedCheck b11257 = true from (numericMixedCheck_eq b11257).symm.trans (by decide +kernel : numericMixedCheck b11257 = true), Bool.true_or]

private theorem pass11257 : (mixedCheck b11257 || distinguishes numericPairs b11257 || distinguishes area38Feature b11257) = true := by
  rw [baseline11257, Bool.true_or]

def b11258 : Bucket := ([6977, 403, 1630], [[9, 6, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs11258 : b11258.2.all (fun w => decide (numericShortKey w = b11258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11258 : (mixedCheck b11258 || distinguishes numericPairs b11258) = true := by
  rw [show mixedCheck b11258 = true from (numericMixedCheck_eq b11258).symm.trans (by decide +kernel : numericMixedCheck b11258 = true), Bool.true_or]

private theorem pass11258 : (mixedCheck b11258 || distinguishes numericPairs b11258 || distinguishes area38Feature b11258) = true := by
  rw [baseline11258, Bool.true_or]

def b11259 : Bucket := ([6977, 404, 1641], [[8, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11259 : b11259.2.all (fun w => decide (numericShortKey w = b11259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11259 : (mixedCheck b11259 || distinguishes numericPairs b11259) = true := by
  rw [show mixedCheck b11259 = true from (numericMixedCheck_eq b11259).symm.trans (by decide +kernel : numericMixedCheck b11259 = true), Bool.true_or]

private theorem pass11259 : (mixedCheck b11259 || distinguishes numericPairs b11259 || distinguishes area38Feature b11259) = true := by
  rw [baseline11259, Bool.true_or]

def b11260 : Bucket := ([6977, 423, 1748], [[9, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11260 : b11260.2.all (fun w => decide (numericShortKey w = b11260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11260 : (mixedCheck b11260 || distinguishes numericPairs b11260) = true := by
  rw [show mixedCheck b11260 = true from (numericMixedCheck_eq b11260).symm.trans (by decide +kernel : numericMixedCheck b11260 = true), Bool.true_or]

private theorem pass11260 : (mixedCheck b11260 || distinguishes numericPairs b11260 || distinguishes area38Feature b11260) = true := by
  rw [baseline11260, Bool.true_or]

def b11261 : Bucket := ([6977, 424, 1783], [[10, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11261 : b11261.2.all (fun w => decide (numericShortKey w = b11261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11261 : (mixedCheck b11261 || distinguishes numericPairs b11261) = true := by
  rw [show mixedCheck b11261 = true from (numericMixedCheck_eq b11261).symm.trans (by decide +kernel : numericMixedCheck b11261 = true), Bool.true_or]

private theorem pass11261 : (mixedCheck b11261 || distinguishes numericPairs b11261 || distinguishes area38Feature b11261) = true := by
  rw [baseline11261, Bool.true_or]

def b11262 : Bucket := ([6978, 401, 1601], [[7, 7, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11262 : b11262.2.all (fun w => decide (numericShortKey w = b11262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11262 : (mixedCheck b11262 || distinguishes numericPairs b11262) = true := by
  rw [show mixedCheck b11262 = true from (numericMixedCheck_eq b11262).symm.trans (by decide +kernel : numericMixedCheck b11262 = true), Bool.true_or]

private theorem pass11262 : (mixedCheck b11262 || distinguishes numericPairs b11262 || distinguishes area38Feature b11262) = true := by
  rw [baseline11262, Bool.true_or]

def b11263 : Bucket := ([6979, 400, 1596], [[8, 7, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11263 : b11263.2.all (fun w => decide (numericShortKey w = b11263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11263 : (mixedCheck b11263 || distinguishes numericPairs b11263) = true := by
  rw [show mixedCheck b11263 = true from (numericMixedCheck_eq b11263).symm.trans (by decide +kernel : numericMixedCheck b11263 = true), Bool.true_or]

private theorem pass11263 : (mixedCheck b11263 || distinguishes numericPairs b11263 || distinguishes area38Feature b11263) = true := by
  rw [baseline11263, Bool.true_or]

def chunk87 : List Bucket := [b11136, b11137, b11138, b11139, b11140, b11141, b11142, b11143, b11144, b11145, b11146, b11147, b11148, b11149, b11150, b11151, b11152, b11153, b11154, b11155, b11156, b11157, b11158, b11159, b11160, b11161, b11162, b11163, b11164, b11165, b11166, b11167, b11168, b11169, b11170, b11171, b11172, b11173, b11174, b11175, b11176, b11177, b11178, b11179, b11180, b11181, b11182, b11183, b11184, b11185, b11186, b11187, b11188, b11189, b11190, b11191, b11192, b11193, b11194, b11195, b11196, b11197, b11198, b11199, b11200, b11201, b11202, b11203, b11204, b11205, b11206, b11207, b11208, b11209, b11210, b11211, b11212, b11213, b11214, b11215, b11216, b11217, b11218, b11219, b11220, b11221, b11222, b11223, b11224, b11225, b11226, b11227, b11228, b11229, b11230, b11231, b11232, b11233, b11234, b11235, b11236, b11237, b11238, b11239, b11240, b11241, b11242, b11243, b11244, b11245, b11246, b11247, b11248, b11249, b11250, b11251, b11252, b11253, b11254, b11255, b11256, b11257, b11258, b11259, b11260, b11261, b11262, b11263]

theorem chunk87_checks : chunk87.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk87, List.all_cons, List.all_nil, Bool.true_and, pass11136, pass11137, pass11138, pass11139, pass11140, pass11141, pass11142, pass11143, pass11144, pass11145, pass11146, pass11147, pass11148, pass11149, pass11150, pass11151, pass11152, pass11153, pass11154, pass11155, pass11156, pass11157, pass11158, pass11159, pass11160, pass11161, pass11162, pass11163, pass11164, pass11165, pass11166, pass11167, pass11168, pass11169, pass11170, pass11171, pass11172, pass11173, pass11174, pass11175, pass11176, pass11177, pass11178, pass11179, pass11180, pass11181, pass11182, pass11183, pass11184, pass11185, pass11186, pass11187, pass11188, pass11189, pass11190, pass11191, pass11192, pass11193, pass11194, pass11195, pass11196, pass11197, pass11198, pass11199, pass11200, pass11201, pass11202, pass11203, pass11204, pass11205, pass11206, pass11207, pass11208, pass11209, pass11210, pass11211, pass11212, pass11213, pass11214, pass11215, pass11216, pass11217, pass11218, pass11219, pass11220, pass11221, pass11222, pass11223, pass11224, pass11225, pass11226, pass11227, pass11228, pass11229, pass11230, pass11231, pass11232, pass11233, pass11234, pass11235, pass11236, pass11237, pass11238, pass11239, pass11240, pass11241, pass11242, pass11243, pass11244, pass11245, pass11246, pass11247, pass11248, pass11249, pass11250, pass11251, pass11252, pass11253, pass11254, pass11255, pass11256, pass11257, pass11258, pass11259, pass11260, pass11261, pass11262, pass11263]

theorem chunk87_keys : chunk87.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk87, List.all_cons, List.all_nil, Bool.true_and, hs11136, hs11137, hs11138, hs11139, hs11140, hs11141, hs11142, hs11143, hs11144, hs11145, hs11146, hs11147, hs11148, hs11149, hs11150, hs11151, hs11152, hs11153, hs11154, hs11155, hs11156, hs11157, hs11158, hs11159, hs11160, hs11161, hs11162, hs11163, hs11164, hs11165, hs11166, hs11167, hs11168, hs11169, hs11170, hs11171, hs11172, hs11173, hs11174, hs11175, hs11176, hs11177, hs11178, hs11179, hs11180, hs11181, hs11182, hs11183, hs11184, hs11185, hs11186, hs11187, hs11188, hs11189, hs11190, hs11191, hs11192, hs11193, hs11194, hs11195, hs11196, hs11197, hs11198, hs11199, hs11200, hs11201, hs11202, hs11203, hs11204, hs11205, hs11206, hs11207, hs11208, hs11209, hs11210, hs11211, hs11212, hs11213, hs11214, hs11215, hs11216, hs11217, hs11218, hs11219, hs11220, hs11221, hs11222, hs11223, hs11224, hs11225, hs11226, hs11227, hs11228, hs11229, hs11230, hs11231, hs11232, hs11233, hs11234, hs11235, hs11236, hs11237, hs11238, hs11239, hs11240, hs11241, hs11242, hs11243, hs11244, hs11245, hs11246, hs11247, hs11248, hs11249, hs11250, hs11251, hs11252, hs11253, hs11254, hs11255, hs11256, hs11257, hs11258, hs11259, hs11260, hs11261, hs11262, hs11263]

end AllDiagrams.NumericCompact38
