import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12160 : Bucket := ([7688, 418, 1754], [[11, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12160 : b12160.2.all (fun w => decide (numericShortKey w = b12160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12160 : (mixedCheck b12160 || distinguishes numericPairs b12160) = true := by
  rw [show mixedCheck b12160 = true from (numericMixedCheck_eq b12160).symm.trans (by decide +kernel : numericMixedCheck b12160 = true), Bool.true_or]

private theorem pass12160 : (mixedCheck b12160 || distinguishes numericPairs b12160 || distinguishes area38Feature b12160) = true := by
  rw [baseline12160, Bool.true_or]

def b12161 : Bucket := ([7689, 405, 1659], [[8, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12161 : b12161.2.all (fun w => decide (numericShortKey w = b12161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12161 : (mixedCheck b12161 || distinguishes numericPairs b12161) = true := by
  rw [show mixedCheck b12161 = true from (numericMixedCheck_eq b12161).symm.trans (by decide +kernel : numericMixedCheck b12161 = true), Bool.true_or]

private theorem pass12161 : (mixedCheck b12161 || distinguishes numericPairs b12161 || distinguishes area38Feature b12161) = true := by
  rw [baseline12161, Bool.true_or]

def b12162 : Bucket := ([7690, 408, 1694], [[9, 8, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12162 : b12162.2.all (fun w => decide (numericShortKey w = b12162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12162 : (mixedCheck b12162 || distinguishes numericPairs b12162) = true := by
  rw [show mixedCheck b12162 = true from (numericMixedCheck_eq b12162).symm.trans (by decide +kernel : numericMixedCheck b12162 = true), Bool.true_or]

private theorem pass12162 : (mixedCheck b12162 || distinguishes numericPairs b12162 || distinguishes area38Feature b12162) = true := by
  rw [baseline12162, Bool.true_or]

def b12163 : Bucket := ([7691, 405, 1665], [[8, 7, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12163 : b12163.2.all (fun w => decide (numericShortKey w = b12163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12163 : (mixedCheck b12163 || distinguishes numericPairs b12163) = true := by
  rw [show mixedCheck b12163 = true from (numericMixedCheck_eq b12163).symm.trans (by decide +kernel : numericMixedCheck b12163 = true), Bool.true_or]

private theorem pass12163 : (mixedCheck b12163 || distinguishes numericPairs b12163 || distinguishes area38Feature b12163) = true := by
  rw [baseline12163, Bool.true_or]

def b12164 : Bucket := ([7691, 412, 1708], [[8, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12164 : b12164.2.all (fun w => decide (numericShortKey w = b12164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12164 : (mixedCheck b12164 || distinguishes numericPairs b12164) = true := by
  rw [show mixedCheck b12164 = true from (numericMixedCheck_eq b12164).symm.trans (by decide +kernel : numericMixedCheck b12164 = true), Bool.true_or]

private theorem pass12164 : (mixedCheck b12164 || distinguishes numericPairs b12164 || distinguishes area38Feature b12164) = true := by
  rw [baseline12164, Bool.true_or]

def b12165 : Bucket := ([7691, 429, 1835], [[10, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12165 : b12165.2.all (fun w => decide (numericShortKey w = b12165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12165 : (mixedCheck b12165 || distinguishes numericPairs b12165) = true := by
  rw [show mixedCheck b12165 = true from (numericMixedCheck_eq b12165).symm.trans (by decide +kernel : numericMixedCheck b12165 = true), Bool.true_or]

private theorem pass12165 : (mixedCheck b12165 || distinguishes numericPairs b12165 || distinguishes area38Feature b12165) = true := by
  rw [baseline12165, Bool.true_or]

def b12166 : Bucket := ([7693, 401, 1636], [[8, 7, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12166 : b12166.2.all (fun w => decide (numericShortKey w = b12166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12166 : (mixedCheck b12166 || distinguishes numericPairs b12166) = true := by
  rw [show mixedCheck b12166 = true from (numericMixedCheck_eq b12166).symm.trans (by decide +kernel : numericMixedCheck b12166 = true), Bool.true_or]

private theorem pass12166 : (mixedCheck b12166 || distinguishes numericPairs b12166 || distinguishes area38Feature b12166) = true := by
  rw [baseline12166, Bool.true_or]

def b12167 : Bucket := ([7694, 416, 1773], [[10, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12167 : b12167.2.all (fun w => decide (numericShortKey w = b12167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12167 : (mixedCheck b12167 || distinguishes numericPairs b12167) = true := by
  rw [show mixedCheck b12167 = true from (numericMixedCheck_eq b12167).symm.trans (by decide +kernel : numericMixedCheck b12167 = true), Bool.true_or]

private theorem pass12167 : (mixedCheck b12167 || distinguishes numericPairs b12167 || distinguishes area38Feature b12167) = true := by
  rw [baseline12167, Bool.true_or]

def b12168 : Bucket := ([7698, 399, 1619], [[8, 6, 6, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12168 : b12168.2.all (fun w => decide (numericShortKey w = b12168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12168 : (mixedCheck b12168 || distinguishes numericPairs b12168) = true := by
  rw [show mixedCheck b12168 = true from (numericMixedCheck_eq b12168).symm.trans (by decide +kernel : numericMixedCheck b12168 = true), Bool.true_or]

private theorem pass12168 : (mixedCheck b12168 || distinguishes numericPairs b12168 || distinguishes area38Feature b12168) = true := by
  rw [baseline12168, Bool.true_or]

def b12169 : Bucket := ([7699, 419, 1758], [[9, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12169 : b12169.2.all (fun w => decide (numericShortKey w = b12169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12169 : (mixedCheck b12169 || distinguishes numericPairs b12169) = true := by
  rw [show mixedCheck b12169 = true from (numericMixedCheck_eq b12169).symm.trans (by decide +kernel : numericMixedCheck b12169 = true), Bool.true_or]

private theorem pass12169 : (mixedCheck b12169 || distinguishes numericPairs b12169 || distinguishes area38Feature b12169) = true := by
  rw [baseline12169, Bool.true_or]

def b12170 : Bucket := ([7700, 399, 1620], [[8, 7, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12170 : b12170.2.all (fun w => decide (numericShortKey w = b12170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12170 : (mixedCheck b12170 || distinguishes numericPairs b12170) = true := by
  rw [show mixedCheck b12170 = true from (numericMixedCheck_eq b12170).symm.trans (by decide +kernel : numericMixedCheck b12170 = true), Bool.true_or]

private theorem pass12170 : (mixedCheck b12170 || distinguishes numericPairs b12170 || distinguishes area38Feature b12170) = true := by
  rw [baseline12170, Bool.true_or]

def b12171 : Bucket := ([7700, 424, 1788], [[9, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12171 : b12171.2.all (fun w => decide (numericShortKey w = b12171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12171 : (mixedCheck b12171 || distinguishes numericPairs b12171) = true := by
  rw [show mixedCheck b12171 = true from (numericMixedCheck_eq b12171).symm.trans (by decide +kernel : numericMixedCheck b12171 = true), Bool.true_or]

private theorem pass12171 : (mixedCheck b12171 || distinguishes numericPairs b12171 || distinguishes area38Feature b12171) = true := by
  rw [baseline12171, Bool.true_or]

def b12172 : Bucket := ([7700, 426, 1838], [[12, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12172 : b12172.2.all (fun w => decide (numericShortKey w = b12172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12172 : (mixedCheck b12172 || distinguishes numericPairs b12172) = true := by
  rw [show mixedCheck b12172 = true from (numericMixedCheck_eq b12172).symm.trans (by decide +kernel : numericMixedCheck b12172 = true), Bool.true_or]

private theorem pass12172 : (mixedCheck b12172 || distinguishes numericPairs b12172 || distinguishes area38Feature b12172) = true := by
  rw [baseline12172, Bool.true_or]

def b12173 : Bucket := ([7701, 408, 1709], [[10, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12173 : b12173.2.all (fun w => decide (numericShortKey w = b12173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12173 : (mixedCheck b12173 || distinguishes numericPairs b12173) = true := by
  rw [show mixedCheck b12173 = true from (numericMixedCheck_eq b12173).symm.trans (by decide +kernel : numericMixedCheck b12173 = true), Bool.true_or]

private theorem pass12173 : (mixedCheck b12173 || distinguishes numericPairs b12173 || distinguishes area38Feature b12173) = true := by
  rw [baseline12173, Bool.true_or]

def b12174 : Bucket := ([7701, 421, 1812], [[10, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12174 : b12174.2.all (fun w => decide (numericShortKey w = b12174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12174 : (mixedCheck b12174 || distinguishes numericPairs b12174) = true := by
  rw [show mixedCheck b12174 = true from (numericMixedCheck_eq b12174).symm.trans (by decide +kernel : numericMixedCheck b12174 = true), Bool.true_or]

private theorem pass12174 : (mixedCheck b12174 || distinguishes numericPairs b12174 || distinguishes area38Feature b12174) = true := by
  rw [baseline12174, Bool.true_or]

def b12175 : Bucket := ([7702, 403, 1643], [[8, 7, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs12175 : b12175.2.all (fun w => decide (numericShortKey w = b12175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12175 : (mixedCheck b12175 || distinguishes numericPairs b12175) = true := by
  rw [show mixedCheck b12175 = true from (numericMixedCheck_eq b12175).symm.trans (by decide +kernel : numericMixedCheck b12175 = true), Bool.true_or]

private theorem pass12175 : (mixedCheck b12175 || distinguishes numericPairs b12175 || distinguishes area38Feature b12175) = true := by
  rw [baseline12175, Bool.true_or]

def b12176 : Bucket := ([7702, 408, 1692], [[10, 7, 6, 3, 3, 3, 3, 1, 1, 1], [10, 7, 7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12176 : b12176.2.all (fun w => decide (numericShortKey w = b12176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12176 : (mixedCheck b12176 || distinguishes numericPairs b12176) = true := by
  rw [show mixedCheck b12176 = true from (numericMixedCheck_eq b12176).symm.trans (by decide +kernel : numericMixedCheck b12176 = true), Bool.true_or]

private theorem pass12176 : (mixedCheck b12176 || distinguishes numericPairs b12176 || distinguishes area38Feature b12176) = true := by
  rw [baseline12176, Bool.true_or]

def b12177 : Bucket := ([7703, 431, 1858], [[12, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12177 : b12177.2.all (fun w => decide (numericShortKey w = b12177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12177 : (mixedCheck b12177 || distinguishes numericPairs b12177) = true := by
  rw [show mixedCheck b12177 = true from (numericMixedCheck_eq b12177).symm.trans (by decide +kernel : numericMixedCheck b12177 = true), Bool.true_or]

private theorem pass12177 : (mixedCheck b12177 || distinguishes numericPairs b12177 || distinguishes area38Feature b12177) = true := by
  rw [baseline12177, Bool.true_or]

def b12178 : Bucket := ([7707, 395, 1588], [[9, 7, 6, 5, 4, 2, 2, 2, 1], [9, 8, 5, 5, 4, 3, 2, 1, 1]])

private theorem hs12178 : b12178.2.all (fun w => decide (numericShortKey w = b12178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12178 : (mixedCheck b12178 || distinguishes numericPairs b12178) = true := by
  rw [show mixedCheck b12178 = true from (numericMixedCheck_eq b12178).symm.trans (by decide +kernel : numericMixedCheck b12178 = true), Bool.true_or]

private theorem pass12178 : (mixedCheck b12178 || distinguishes numericPairs b12178 || distinguishes area38Feature b12178) = true := by
  rw [baseline12178, Bool.true_or]

def b12179 : Bucket := ([7707, 413, 1717], [[9, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12179 : b12179.2.all (fun w => decide (numericShortKey w = b12179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12179 : (mixedCheck b12179 || distinguishes numericPairs b12179) = true := by
  rw [show mixedCheck b12179 = true from (numericMixedCheck_eq b12179).symm.trans (by decide +kernel : numericMixedCheck b12179 = true), Bool.true_or]

private theorem pass12179 : (mixedCheck b12179 || distinguishes numericPairs b12179 || distinguishes area38Feature b12179) = true := by
  rw [baseline12179, Bool.true_or]

def b12180 : Bucket := ([7710, 418, 1760], [[10, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12180 : b12180.2.all (fun w => decide (numericShortKey w = b12180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12180 : (mixedCheck b12180 || distinguishes numericPairs b12180) = true := by
  rw [show mixedCheck b12180 = true from (numericMixedCheck_eq b12180).symm.trans (by decide +kernel : numericMixedCheck b12180 = true), Bool.true_or]

private theorem pass12180 : (mixedCheck b12180 || distinguishes numericPairs b12180 || distinguishes area38Feature b12180) = true := by
  rw [baseline12180, Bool.true_or]

def b12181 : Bucket := ([7711, 410, 1726], [[10, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12181 : b12181.2.all (fun w => decide (numericShortKey w = b12181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12181 : (mixedCheck b12181 || distinguishes numericPairs b12181) = true := by
  rw [show mixedCheck b12181 = true from (numericMixedCheck_eq b12181).symm.trans (by decide +kernel : numericMixedCheck b12181 = true), Bool.true_or]

private theorem pass12181 : (mixedCheck b12181 || distinguishes numericPairs b12181 || distinguishes area38Feature b12181) = true := by
  rw [baseline12181, Bool.true_or]

def b12182 : Bucket := ([7711, 414, 1734], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12182 : b12182.2.all (fun w => decide (numericShortKey w = b12182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12182 : (mixedCheck b12182 || distinguishes numericPairs b12182) = true := by
  rw [show mixedCheck b12182 = true from (numericMixedCheck_eq b12182).symm.trans (by decide +kernel : numericMixedCheck b12182 = true), Bool.true_or]

private theorem pass12182 : (mixedCheck b12182 || distinguishes numericPairs b12182 || distinguishes area38Feature b12182) = true := by
  rw [baseline12182, Bool.true_or]

def b12183 : Bucket := ([7712, 410, 1687], [[9, 7, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12183 : b12183.2.all (fun w => decide (numericShortKey w = b12183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12183 : (mixedCheck b12183 || distinguishes numericPairs b12183) = true := by
  rw [show mixedCheck b12183 = true from (numericMixedCheck_eq b12183).symm.trans (by decide +kernel : numericMixedCheck b12183 = true), Bool.true_or]

private theorem pass12183 : (mixedCheck b12183 || distinguishes numericPairs b12183 || distinguishes area38Feature b12183) = true := by
  rw [baseline12183, Bool.true_or]

def b12184 : Bucket := ([7716, 416, 1750], [[10, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12184 : b12184.2.all (fun w => decide (numericShortKey w = b12184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12184 : (mixedCheck b12184 || distinguishes numericPairs b12184) = true := by
  rw [show mixedCheck b12184 = true from (numericMixedCheck_eq b12184).symm.trans (by decide +kernel : numericMixedCheck b12184 = true), Bool.true_or]

private theorem pass12184 : (mixedCheck b12184 || distinguishes numericPairs b12184 || distinguishes area38Feature b12184) = true := by
  rw [baseline12184, Bool.true_or]

def b12185 : Bucket := ([7716, 417, 1758], [[10, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12185 : b12185.2.all (fun w => decide (numericShortKey w = b12185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12185 : (mixedCheck b12185 || distinguishes numericPairs b12185) = true := by
  rw [show mixedCheck b12185 = true from (numericMixedCheck_eq b12185).symm.trans (by decide +kernel : numericMixedCheck b12185 = true), Bool.true_or]

private theorem pass12185 : (mixedCheck b12185 || distinguishes numericPairs b12185 || distinguishes area38Feature b12185) = true := by
  rw [baseline12185, Bool.true_or]

def b12186 : Bucket := ([7717, 410, 1727], [[10, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12186 : b12186.2.all (fun w => decide (numericShortKey w = b12186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12186 : (mixedCheck b12186 || distinguishes numericPairs b12186) = true := by
  rw [show mixedCheck b12186 = true from (numericMixedCheck_eq b12186).symm.trans (by decide +kernel : numericMixedCheck b12186 = true), Bool.true_or]

private theorem pass12186 : (mixedCheck b12186 || distinguishes numericPairs b12186 || distinguishes area38Feature b12186) = true := by
  rw [baseline12186, Bool.true_or]

def b12187 : Bucket := ([7718, 414, 1715], [[8, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12187 : b12187.2.all (fun w => decide (numericShortKey w = b12187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12187 : (mixedCheck b12187 || distinguishes numericPairs b12187) = true := by
  rw [show mixedCheck b12187 = true from (numericMixedCheck_eq b12187).symm.trans (by decide +kernel : numericMixedCheck b12187 = true), Bool.true_or]

private theorem pass12187 : (mixedCheck b12187 || distinguishes numericPairs b12187 || distinguishes area38Feature b12187) = true := by
  rw [baseline12187, Bool.true_or]

def b12188 : Bucket := ([7719, 394, 1582], [[8, 7, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs12188 : b12188.2.all (fun w => decide (numericShortKey w = b12188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12188 : (mixedCheck b12188 || distinguishes numericPairs b12188) = true := by
  rw [show mixedCheck b12188 = true from (numericMixedCheck_eq b12188).symm.trans (by decide +kernel : numericMixedCheck b12188 = true), Bool.true_or]

private theorem pass12188 : (mixedCheck b12188 || distinguishes numericPairs b12188 || distinguishes area38Feature b12188) = true := by
  rw [baseline12188, Bool.true_or]

def b12189 : Bucket := ([7720, 416, 1766], [[9, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12189 : b12189.2.all (fun w => decide (numericShortKey w = b12189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12189 : (mixedCheck b12189 || distinguishes numericPairs b12189) = true := by
  rw [show mixedCheck b12189 = true from (numericMixedCheck_eq b12189).symm.trans (by decide +kernel : numericMixedCheck b12189 = true), Bool.true_or]

private theorem pass12189 : (mixedCheck b12189 || distinguishes numericPairs b12189 || distinguishes area38Feature b12189) = true := by
  rw [baseline12189, Bool.true_or]

def b12190 : Bucket := ([7721, 405, 1641], [[9, 7, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs12190 : b12190.2.all (fun w => decide (numericShortKey w = b12190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12190 : (mixedCheck b12190 || distinguishes numericPairs b12190) = true := by
  rw [show mixedCheck b12190 = true from (numericMixedCheck_eq b12190).symm.trans (by decide +kernel : numericMixedCheck b12190 = true), Bool.true_or]

private theorem pass12190 : (mixedCheck b12190 || distinguishes numericPairs b12190 || distinguishes area38Feature b12190) = true := by
  rw [baseline12190, Bool.true_or]

def b12191 : Bucket := ([7721, 407, 1671], [[9, 8, 6, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs12191 : b12191.2.all (fun w => decide (numericShortKey w = b12191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12191 : (mixedCheck b12191 || distinguishes numericPairs b12191) = true := by
  rw [show mixedCheck b12191 = true from (numericMixedCheck_eq b12191).symm.trans (by decide +kernel : numericMixedCheck b12191 = true), Bool.true_or]

private theorem pass12191 : (mixedCheck b12191 || distinguishes numericPairs b12191 || distinguishes area38Feature b12191) = true := by
  rw [baseline12191, Bool.true_or]

def b12192 : Bucket := ([7721, 408, 1712], [[10, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12192 : b12192.2.all (fun w => decide (numericShortKey w = b12192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12192 : (mixedCheck b12192 || distinguishes numericPairs b12192) = true := by
  rw [show mixedCheck b12192 = true from (numericMixedCheck_eq b12192).symm.trans (by decide +kernel : numericMixedCheck b12192 = true), Bool.true_or]

private theorem pass12192 : (mixedCheck b12192 || distinguishes numericPairs b12192 || distinguishes area38Feature b12192) = true := by
  rw [baseline12192, Bool.true_or]

def b12193 : Bucket := ([7722, 392, 1568], [[8, 7, 6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs12193 : b12193.2.all (fun w => decide (numericShortKey w = b12193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12193 : (mixedCheck b12193 || distinguishes numericPairs b12193) = true := by
  rw [show mixedCheck b12193 = true from (numericMixedCheck_eq b12193).symm.trans (by decide +kernel : numericMixedCheck b12193 = true), Bool.true_or]

private theorem pass12193 : (mixedCheck b12193 || distinguishes numericPairs b12193 || distinguishes area38Feature b12193) = true := by
  rw [baseline12193, Bool.true_or]

def b12194 : Bucket := ([7725, 413, 1732], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12194 : b12194.2.all (fun w => decide (numericShortKey w = b12194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12194 : (mixedCheck b12194 || distinguishes numericPairs b12194) = true := by
  rw [show mixedCheck b12194 = true from (numericMixedCheck_eq b12194).symm.trans (by decide +kernel : numericMixedCheck b12194 = true), Bool.true_or]

private theorem pass12194 : (mixedCheck b12194 || distinguishes numericPairs b12194 || distinguishes area38Feature b12194) = true := by
  rw [baseline12194, Bool.true_or]

def b12195 : Bucket := ([7726, 418, 1788], [[11, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12195 : b12195.2.all (fun w => decide (numericShortKey w = b12195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12195 : (mixedCheck b12195 || distinguishes numericPairs b12195) = true := by
  rw [show mixedCheck b12195 = true from (numericMixedCheck_eq b12195).symm.trans (by decide +kernel : numericMixedCheck b12195 = true), Bool.true_or]

private theorem pass12195 : (mixedCheck b12195 || distinguishes numericPairs b12195 || distinguishes area38Feature b12195) = true := by
  rw [baseline12195, Bool.true_or]

def b12196 : Bucket := ([7727, 395, 1603], [[9, 6, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs12196 : b12196.2.all (fun w => decide (numericShortKey w = b12196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12196 : (mixedCheck b12196 || distinguishes numericPairs b12196) = true := by
  rw [show mixedCheck b12196 = true from (numericMixedCheck_eq b12196).symm.trans (by decide +kernel : numericMixedCheck b12196 = true), Bool.true_or]

private theorem pass12196 : (mixedCheck b12196 || distinguishes numericPairs b12196 || distinguishes area38Feature b12196) = true := by
  rw [baseline12196, Bool.true_or]

def b12197 : Bucket := ([7727, 431, 1866], [[12, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12197 : b12197.2.all (fun w => decide (numericShortKey w = b12197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12197 : (mixedCheck b12197 || distinguishes numericPairs b12197) = true := by
  rw [show mixedCheck b12197 = true from (numericMixedCheck_eq b12197).symm.trans (by decide +kernel : numericMixedCheck b12197 = true), Bool.true_or]

private theorem pass12197 : (mixedCheck b12197 || distinguishes numericPairs b12197 || distinguishes area38Feature b12197) = true := by
  rw [baseline12197, Bool.true_or]

def b12198 : Bucket := ([7728, 417, 1764], [[9, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12198 : b12198.2.all (fun w => decide (numericShortKey w = b12198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12198 : (mixedCheck b12198 || distinguishes numericPairs b12198) = true := by
  rw [show mixedCheck b12198 = true from (numericMixedCheck_eq b12198).symm.trans (by decide +kernel : numericMixedCheck b12198 = true), Bool.true_or]

private theorem pass12198 : (mixedCheck b12198 || distinguishes numericPairs b12198 || distinguishes area38Feature b12198) = true := by
  rw [baseline12198, Bool.true_or]

def b12199 : Bucket := ([7729, 415, 1729], [[10, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12199 : b12199.2.all (fun w => decide (numericShortKey w = b12199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12199 : (mixedCheck b12199 || distinguishes numericPairs b12199) = true := by
  rw [show mixedCheck b12199 = true from (numericMixedCheck_eq b12199).symm.trans (by decide +kernel : numericMixedCheck b12199 = true), Bool.true_or]

private theorem pass12199 : (mixedCheck b12199 || distinguishes numericPairs b12199 || distinguishes area38Feature b12199) = true := by
  rw [baseline12199, Bool.true_or]

def b12200 : Bucket := ([7729, 426, 1831], [[12, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1], [12, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12200 : b12200.2.all (fun w => decide (numericShortKey w = b12200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12200 : (mixedCheck b12200 || distinguishes numericPairs b12200) = true := by
  rw [show mixedCheck b12200 = true from (numericMixedCheck_eq b12200).symm.trans (by decide +kernel : numericMixedCheck b12200 = true), Bool.true_or]

private theorem pass12200 : (mixedCheck b12200 || distinguishes numericPairs b12200 || distinguishes area38Feature b12200) = true := by
  rw [baseline12200, Bool.true_or]

def b12201 : Bucket := ([7729, 428, 1827], [[10, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12201 : b12201.2.all (fun w => decide (numericShortKey w = b12201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12201 : (mixedCheck b12201 || distinguishes numericPairs b12201) = true := by
  rw [show mixedCheck b12201 = true from (numericMixedCheck_eq b12201).symm.trans (by decide +kernel : numericMixedCheck b12201 = true), Bool.true_or]

private theorem pass12201 : (mixedCheck b12201 || distinguishes numericPairs b12201 || distinguishes area38Feature b12201) = true := by
  rw [baseline12201, Bool.true_or]

def b12202 : Bucket := ([7731, 399, 1618], [[8, 6, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12202 : b12202.2.all (fun w => decide (numericShortKey w = b12202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12202 : (mixedCheck b12202 || distinguishes numericPairs b12202) = true := by
  rw [show mixedCheck b12202 = true from (numericMixedCheck_eq b12202).symm.trans (by decide +kernel : numericMixedCheck b12202 = true), Bool.true_or]

private theorem pass12202 : (mixedCheck b12202 || distinguishes numericPairs b12202 || distinguishes area38Feature b12202) = true := by
  rw [baseline12202, Bool.true_or]

def b12203 : Bucket := ([7733, 417, 1753], [[8, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12203 : b12203.2.all (fun w => decide (numericShortKey w = b12203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12203 : (mixedCheck b12203 || distinguishes numericPairs b12203) = true := by
  rw [show mixedCheck b12203 = true from (numericMixedCheck_eq b12203).symm.trans (by decide +kernel : numericMixedCheck b12203 = true), Bool.true_or]

private theorem pass12203 : (mixedCheck b12203 || distinguishes numericPairs b12203 || distinguishes area38Feature b12203) = true := by
  rw [baseline12203, Bool.true_or]

def b12204 : Bucket := ([7734, 405, 1657], [[8, 8, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12204 : b12204.2.all (fun w => decide (numericShortKey w = b12204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12204 : (mixedCheck b12204 || distinguishes numericPairs b12204) = true := by
  rw [show mixedCheck b12204 = true from (numericMixedCheck_eq b12204).symm.trans (by decide +kernel : numericMixedCheck b12204 = true), Bool.true_or]

private theorem pass12204 : (mixedCheck b12204 || distinguishes numericPairs b12204 || distinguishes area38Feature b12204) = true := by
  rw [baseline12204, Bool.true_or]

def b12205 : Bucket := ([7737, 409, 1694], [[8, 7, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12205 : b12205.2.all (fun w => decide (numericShortKey w = b12205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12205 : (mixedCheck b12205 || distinguishes numericPairs b12205) = true := by
  rw [show mixedCheck b12205 = true from (numericMixedCheck_eq b12205).symm.trans (by decide +kernel : numericMixedCheck b12205 = true), Bool.true_or]

private theorem pass12205 : (mixedCheck b12205 || distinguishes numericPairs b12205 || distinguishes area38Feature b12205) = true := by
  rw [baseline12205, Bool.true_or]

def b12206 : Bucket := ([7737, 424, 1794], [[9, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12206 : b12206.2.all (fun w => decide (numericShortKey w = b12206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12206 : (mixedCheck b12206 || distinguishes numericPairs b12206) = true := by
  rw [show mixedCheck b12206 = true from (numericMixedCheck_eq b12206).symm.trans (by decide +kernel : numericMixedCheck b12206 = true), Bool.true_or]

private theorem pass12206 : (mixedCheck b12206 || distinguishes numericPairs b12206 || distinguishes area38Feature b12206) = true := by
  rw [baseline12206, Bool.true_or]

def b12207 : Bucket := ([7741, 423, 1826], [[11, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12207 : b12207.2.all (fun w => decide (numericShortKey w = b12207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12207 : (mixedCheck b12207 || distinguishes numericPairs b12207) = true := by
  rw [show mixedCheck b12207 = true from (numericMixedCheck_eq b12207).symm.trans (by decide +kernel : numericMixedCheck b12207 = true), Bool.true_or]

private theorem pass12207 : (mixedCheck b12207 || distinguishes numericPairs b12207 || distinguishes area38Feature b12207) = true := by
  rw [baseline12207, Bool.true_or]

def b12208 : Bucket := ([7743, 413, 1743], [[9, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12208 : b12208.2.all (fun w => decide (numericShortKey w = b12208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12208 : (mixedCheck b12208 || distinguishes numericPairs b12208) = true := by
  rw [show mixedCheck b12208 = true from (numericMixedCheck_eq b12208).symm.trans (by decide +kernel : numericMixedCheck b12208 = true), Bool.true_or]

private theorem pass12208 : (mixedCheck b12208 || distinguishes numericPairs b12208 || distinguishes area38Feature b12208) = true := by
  rw [baseline12208, Bool.true_or]

def b12209 : Bucket := ([7745, 422, 1781], [[10, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12209 : b12209.2.all (fun w => decide (numericShortKey w = b12209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12209 : (mixedCheck b12209 || distinguishes numericPairs b12209) = true := by
  rw [show mixedCheck b12209 = true from (numericMixedCheck_eq b12209).symm.trans (by decide +kernel : numericMixedCheck b12209 = true), Bool.true_or]

private theorem pass12209 : (mixedCheck b12209 || distinguishes numericPairs b12209 || distinguishes area38Feature b12209) = true := by
  rw [baseline12209, Bool.true_or]

def b12210 : Bucket := ([7747, 426, 1837], [[12, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12210 : b12210.2.all (fun w => decide (numericShortKey w = b12210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12210 : (mixedCheck b12210 || distinguishes numericPairs b12210) = true := by
  rw [show mixedCheck b12210 = true from (numericMixedCheck_eq b12210).symm.trans (by decide +kernel : numericMixedCheck b12210 = true), Bool.true_or]

private theorem pass12210 : (mixedCheck b12210 || distinguishes numericPairs b12210 || distinguishes area38Feature b12210) = true := by
  rw [baseline12210, Bool.true_or]

def b12211 : Bucket := ([7748, 404, 1675], [[9, 7, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12211 : b12211.2.all (fun w => decide (numericShortKey w = b12211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12211 : (mixedCheck b12211 || distinguishes numericPairs b12211) = true := by
  rw [show mixedCheck b12211 = true from (numericMixedCheck_eq b12211).symm.trans (by decide +kernel : numericMixedCheck b12211 = true), Bool.true_or]

private theorem pass12211 : (mixedCheck b12211 || distinguishes numericPairs b12211 || distinguishes area38Feature b12211) = true := by
  rw [baseline12211, Bool.true_or]

def b12212 : Bucket := ([7748, 425, 1800], [[9, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12212 : b12212.2.all (fun w => decide (numericShortKey w = b12212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12212 : (mixedCheck b12212 || distinguishes numericPairs b12212) = true := by
  rw [show mixedCheck b12212 = true from (numericMixedCheck_eq b12212).symm.trans (by decide +kernel : numericMixedCheck b12212 = true), Bool.true_or]

private theorem pass12212 : (mixedCheck b12212 || distinguishes numericPairs b12212 || distinguishes area38Feature b12212) = true := by
  rw [baseline12212, Bool.true_or]

def b12213 : Bucket := ([7749, 396, 1590], [[8, 7, 6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs12213 : b12213.2.all (fun w => decide (numericShortKey w = b12213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12213 : (mixedCheck b12213 || distinguishes numericPairs b12213) = true := by
  rw [show mixedCheck b12213 = true from (numericMixedCheck_eq b12213).symm.trans (by decide +kernel : numericMixedCheck b12213 = true), Bool.true_or]

private theorem pass12213 : (mixedCheck b12213 || distinguishes numericPairs b12213 || distinguishes area38Feature b12213) = true := by
  rw [baseline12213, Bool.true_or]

def b12214 : Bucket := ([7749, 408, 1712], [[9, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12214 : b12214.2.all (fun w => decide (numericShortKey w = b12214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12214 : (mixedCheck b12214 || distinguishes numericPairs b12214) = true := by
  rw [show mixedCheck b12214 = true from (numericMixedCheck_eq b12214).symm.trans (by decide +kernel : numericMixedCheck b12214 = true), Bool.true_or]

private theorem pass12214 : (mixedCheck b12214 || distinguishes numericPairs b12214 || distinguishes area38Feature b12214) = true := by
  rw [baseline12214, Bool.true_or]

def b12215 : Bucket := ([7750, 412, 1740], [[9, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12215 : b12215.2.all (fun w => decide (numericShortKey w = b12215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12215 : (mixedCheck b12215 || distinguishes numericPairs b12215) = true := by
  rw [show mixedCheck b12215 = true from (numericMixedCheck_eq b12215).symm.trans (by decide +kernel : numericMixedCheck b12215 = true), Bool.true_or]

private theorem pass12215 : (mixedCheck b12215 || distinguishes numericPairs b12215 || distinguishes area38Feature b12215) = true := by
  rw [baseline12215, Bool.true_or]

def b12216 : Bucket := ([7751, 408, 1691], [[8, 7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12216 : b12216.2.all (fun w => decide (numericShortKey w = b12216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12216 : (mixedCheck b12216 || distinguishes numericPairs b12216) = true := by
  rw [show mixedCheck b12216 = true from (numericMixedCheck_eq b12216).symm.trans (by decide +kernel : numericMixedCheck b12216 = true), Bool.true_or]

private theorem pass12216 : (mixedCheck b12216 || distinguishes numericPairs b12216 || distinguishes area38Feature b12216) = true := by
  rw [baseline12216, Bool.true_or]

def b12217 : Bucket := ([7751, 428, 1834], [[10, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12217 : b12217.2.all (fun w => decide (numericShortKey w = b12217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12217 : (mixedCheck b12217 || distinguishes numericPairs b12217) = true := by
  rw [show mixedCheck b12217 = true from (numericMixedCheck_eq b12217).symm.trans (by decide +kernel : numericMixedCheck b12217 = true), Bool.true_or]

private theorem pass12217 : (mixedCheck b12217 || distinguishes numericPairs b12217 || distinguishes area38Feature b12217) = true := by
  rw [baseline12217, Bool.true_or]

def b12218 : Bucket := ([7754, 414, 1742], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12218 : b12218.2.all (fun w => decide (numericShortKey w = b12218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12218 : (mixedCheck b12218 || distinguishes numericPairs b12218) = true := by
  rw [show mixedCheck b12218 = true from (numericMixedCheck_eq b12218).symm.trans (by decide +kernel : numericMixedCheck b12218 = true), Bool.true_or]

private theorem pass12218 : (mixedCheck b12218 || distinguishes numericPairs b12218 || distinguishes area38Feature b12218) = true := by
  rw [baseline12218, Bool.true_or]

def b12219 : Bucket := ([7755, 417, 1743], [[9, 8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12219 : b12219.2.all (fun w => decide (numericShortKey w = b12219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12219 : (mixedCheck b12219 || distinguishes numericPairs b12219) = true := by
  rw [show mixedCheck b12219 = true from (numericMixedCheck_eq b12219).symm.trans (by decide +kernel : numericMixedCheck b12219 = true), Bool.true_or]

private theorem pass12219 : (mixedCheck b12219 || distinguishes numericPairs b12219 || distinguishes area38Feature b12219) = true := by
  rw [baseline12219, Bool.true_or]

def b12220 : Bucket := ([7757, 405, 1661], [[8, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12220 : b12220.2.all (fun w => decide (numericShortKey w = b12220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12220 : (mixedCheck b12220 || distinguishes numericPairs b12220) = true := by
  rw [show mixedCheck b12220 = true from (numericMixedCheck_eq b12220).symm.trans (by decide +kernel : numericMixedCheck b12220 = true), Bool.true_or]

private theorem pass12220 : (mixedCheck b12220 || distinguishes numericPairs b12220 || distinguishes area38Feature b12220) = true := by
  rw [baseline12220, Bool.true_or]

def b12221 : Bucket := ([7757, 429, 1860], [[11, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12221 : b12221.2.all (fun w => decide (numericShortKey w = b12221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12221 : (mixedCheck b12221 || distinguishes numericPairs b12221) = true := by
  rw [show mixedCheck b12221 = true from (numericMixedCheck_eq b12221).symm.trans (by decide +kernel : numericMixedCheck b12221 = true), Bool.true_or]

private theorem pass12221 : (mixedCheck b12221 || distinguishes numericPairs b12221 || distinguishes area38Feature b12221) = true := by
  rw [baseline12221, Bool.true_or]

def b12222 : Bucket := ([7758, 426, 1810], [[10, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12222 : b12222.2.all (fun w => decide (numericShortKey w = b12222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12222 : (mixedCheck b12222 || distinguishes numericPairs b12222) = true := by
  rw [show mixedCheck b12222 = true from (numericMixedCheck_eq b12222).symm.trans (by decide +kernel : numericMixedCheck b12222 = true), Bool.true_or]

private theorem pass12222 : (mixedCheck b12222 || distinguishes numericPairs b12222 || distinguishes area38Feature b12222) = true := by
  rw [baseline12222, Bool.true_or]

def b12223 : Bucket := ([7760, 401, 1642], [[9, 8, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs12223 : b12223.2.all (fun w => decide (numericShortKey w = b12223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12223 : (mixedCheck b12223 || distinguishes numericPairs b12223) = true := by
  rw [show mixedCheck b12223 = true from (numericMixedCheck_eq b12223).symm.trans (by decide +kernel : numericMixedCheck b12223 = true), Bool.true_or]

private theorem pass12223 : (mixedCheck b12223 || distinguishes numericPairs b12223 || distinguishes area38Feature b12223) = true := by
  rw [baseline12223, Bool.true_or]

def b12224 : Bucket := ([7760, 411, 1727], [[9, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12224 : b12224.2.all (fun w => decide (numericShortKey w = b12224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12224 : (mixedCheck b12224 || distinguishes numericPairs b12224) = true := by
  rw [show mixedCheck b12224 = true from (numericMixedCheck_eq b12224).symm.trans (by decide +kernel : numericMixedCheck b12224 = true), Bool.true_or]

private theorem pass12224 : (mixedCheck b12224 || distinguishes numericPairs b12224 || distinguishes area38Feature b12224) = true := by
  rw [baseline12224, Bool.true_or]

def b12225 : Bucket := ([7760, 425, 1830], [[11, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12225 : b12225.2.all (fun w => decide (numericShortKey w = b12225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12225 : (mixedCheck b12225 || distinguishes numericPairs b12225) = true := by
  rw [show mixedCheck b12225 = true from (numericMixedCheck_eq b12225).symm.trans (by decide +kernel : numericMixedCheck b12225 = true), Bool.true_or]

private theorem pass12225 : (mixedCheck b12225 || distinguishes numericPairs b12225 || distinguishes area38Feature b12225) = true := by
  rw [baseline12225, Bool.true_or]

def b12226 : Bucket := ([7762, 412, 1727], [[9, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12226 : b12226.2.all (fun w => decide (numericShortKey w = b12226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12226 : (mixedCheck b12226 || distinguishes numericPairs b12226) = true := by
  rw [show mixedCheck b12226 = true from (numericMixedCheck_eq b12226).symm.trans (by decide +kernel : numericMixedCheck b12226 = true), Bool.true_or]

private theorem pass12226 : (mixedCheck b12226 || distinguishes numericPairs b12226 || distinguishes area38Feature b12226) = true := by
  rw [baseline12226, Bool.true_or]

def b12227 : Bucket := ([7765, 423, 1820], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12227 : b12227.2.all (fun w => decide (numericShortKey w = b12227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12227 : (mixedCheck b12227 || distinguishes numericPairs b12227) = true := by
  rw [show mixedCheck b12227 = true from (numericMixedCheck_eq b12227).symm.trans (by decide +kernel : numericMixedCheck b12227 = true), Bool.true_or]

private theorem pass12227 : (mixedCheck b12227 || distinguishes numericPairs b12227 || distinguishes area38Feature b12227) = true := by
  rw [baseline12227, Bool.true_or]

def b12228 : Bucket := ([7766, 397, 1620], [[9, 7, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs12228 : b12228.2.all (fun w => decide (numericShortKey w = b12228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12228 : (mixedCheck b12228 || distinguishes numericPairs b12228) = true := by
  rw [show mixedCheck b12228 = true from (numericMixedCheck_eq b12228).symm.trans (by decide +kernel : numericMixedCheck b12228 = true), Bool.true_or]

private theorem pass12228 : (mixedCheck b12228 || distinguishes numericPairs b12228 || distinguishes area38Feature b12228) = true := by
  rw [baseline12228, Bool.true_or]

def b12229 : Bucket := ([7766, 419, 1784], [[11, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12229 : b12229.2.all (fun w => decide (numericShortKey w = b12229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12229 : (mixedCheck b12229 || distinguishes numericPairs b12229) = true := by
  rw [show mixedCheck b12229 = true from (numericMixedCheck_eq b12229).symm.trans (by decide +kernel : numericMixedCheck b12229 = true), Bool.true_or]

private theorem pass12229 : (mixedCheck b12229 || distinguishes numericPairs b12229 || distinguishes area38Feature b12229) = true := by
  rw [baseline12229, Bool.true_or]

def b12230 : Bucket := ([7767, 398, 1621], [[9, 6, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs12230 : b12230.2.all (fun w => decide (numericShortKey w = b12230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12230 : (mixedCheck b12230 || distinguishes numericPairs b12230) = true := by
  rw [show mixedCheck b12230 = true from (numericMixedCheck_eq b12230).symm.trans (by decide +kernel : numericMixedCheck b12230 = true), Bool.true_or]

private theorem pass12230 : (mixedCheck b12230 || distinguishes numericPairs b12230 || distinguishes area38Feature b12230) = true := by
  rw [baseline12230, Bool.true_or]

def b12231 : Bucket := ([7767, 421, 1784], [[9, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12231 : b12231.2.all (fun w => decide (numericShortKey w = b12231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12231 : (mixedCheck b12231 || distinguishes numericPairs b12231) = true := by
  rw [show mixedCheck b12231 = true from (numericMixedCheck_eq b12231).symm.trans (by decide +kernel : numericMixedCheck b12231 = true), Bool.true_or]

private theorem pass12231 : (mixedCheck b12231 || distinguishes numericPairs b12231 || distinguishes area38Feature b12231) = true := by
  rw [baseline12231, Bool.true_or]

def b12232 : Bucket := ([7768, 401, 1642], [[8, 6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12232 : b12232.2.all (fun w => decide (numericShortKey w = b12232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12232 : (mixedCheck b12232 || distinguishes numericPairs b12232) = true := by
  rw [show mixedCheck b12232 = true from (numericMixedCheck_eq b12232).symm.trans (by decide +kernel : numericMixedCheck b12232 = true), Bool.true_or]

private theorem pass12232 : (mixedCheck b12232 || distinguishes numericPairs b12232 || distinguishes area38Feature b12232) = true := by
  rw [baseline12232, Bool.true_or]

def b12233 : Bucket := ([7769, 418, 1749], [[9, 9, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12233 : b12233.2.all (fun w => decide (numericShortKey w = b12233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12233 : (mixedCheck b12233 || distinguishes numericPairs b12233) = true := by
  rw [show mixedCheck b12233 = true from (numericMixedCheck_eq b12233).symm.trans (by decide +kernel : numericMixedCheck b12233 = true), Bool.true_or]

private theorem pass12233 : (mixedCheck b12233 || distinguishes numericPairs b12233 || distinguishes area38Feature b12233) = true := by
  rw [baseline12233, Bool.true_or]

def b12234 : Bucket := ([7769, 419, 1773], [[9, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12234 : b12234.2.all (fun w => decide (numericShortKey w = b12234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12234 : (mixedCheck b12234 || distinguishes numericPairs b12234) = true := by
  rw [show mixedCheck b12234 = true from (numericMixedCheck_eq b12234).symm.trans (by decide +kernel : numericMixedCheck b12234 = true), Bool.true_or]

private theorem pass12234 : (mixedCheck b12234 || distinguishes numericPairs b12234 || distinguishes area38Feature b12234) = true := by
  rw [baseline12234, Bool.true_or]

def b12235 : Bucket := ([7771, 412, 1711], [[10, 7, 6, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12235 : b12235.2.all (fun w => decide (numericShortKey w = b12235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12235 : (mixedCheck b12235 || distinguishes numericPairs b12235) = true := by
  rw [show mixedCheck b12235 = true from (numericMixedCheck_eq b12235).symm.trans (by decide +kernel : numericMixedCheck b12235 = true), Bool.true_or]

private theorem pass12235 : (mixedCheck b12235 || distinguishes numericPairs b12235 || distinguishes area38Feature b12235) = true := by
  rw [baseline12235, Bool.true_or]

def b12236 : Bucket := ([7772, 409, 1683], [[10, 6, 5, 4, 3, 2, 2, 2, 2, 2], [10, 10, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12236 : b12236.2.all (fun w => decide (numericShortKey w = b12236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12236 : (mixedCheck b12236 || distinguishes numericPairs b12236) = true := by
  rw [show mixedCheck b12236 = true from (numericMixedCheck_eq b12236).symm.trans (by decide +kernel : numericMixedCheck b12236 = true), Bool.true_or]

private theorem pass12236 : (mixedCheck b12236 || distinguishes numericPairs b12236 || distinguishes area38Feature b12236) = true := by
  rw [baseline12236, Bool.true_or]

def b12237 : Bucket := ([7772, 418, 1766], [[9, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12237 : b12237.2.all (fun w => decide (numericShortKey w = b12237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12237 : (mixedCheck b12237 || distinguishes numericPairs b12237) = true := by
  rw [show mixedCheck b12237 = true from (numericMixedCheck_eq b12237).symm.trans (by decide +kernel : numericMixedCheck b12237 = true), Bool.true_or]

private theorem pass12237 : (mixedCheck b12237 || distinguishes numericPairs b12237 || distinguishes area38Feature b12237) = true := by
  rw [baseline12237, Bool.true_or]

def b12238 : Bucket := ([7774, 427, 1844], [[11, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12238 : b12238.2.all (fun w => decide (numericShortKey w = b12238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12238 : (mixedCheck b12238 || distinguishes numericPairs b12238) = true := by
  rw [show mixedCheck b12238 = true from (numericMixedCheck_eq b12238).symm.trans (by decide +kernel : numericMixedCheck b12238 = true), Bool.true_or]

private theorem pass12238 : (mixedCheck b12238 || distinguishes numericPairs b12238 || distinguishes area38Feature b12238) = true := by
  rw [baseline12238, Bool.true_or]

def b12239 : Bucket := ([7776, 408, 1695], [[9, 8, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12239 : b12239.2.all (fun w => decide (numericShortKey w = b12239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12239 : (mixedCheck b12239 || distinguishes numericPairs b12239) = true := by
  rw [show mixedCheck b12239 = true from (numericMixedCheck_eq b12239).symm.trans (by decide +kernel : numericMixedCheck b12239 = true), Bool.true_or]

private theorem pass12239 : (mixedCheck b12239 || distinguishes numericPairs b12239 || distinguishes area38Feature b12239) = true := by
  rw [baseline12239, Bool.true_or]

def b12240 : Bucket := ([7779, 425, 1836], [[11, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12240 : b12240.2.all (fun w => decide (numericShortKey w = b12240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12240 : (mixedCheck b12240 || distinguishes numericPairs b12240) = true := by
  rw [show mixedCheck b12240 = true from (numericMixedCheck_eq b12240).symm.trans (by decide +kernel : numericMixedCheck b12240 = true), Bool.true_or]

private theorem pass12240 : (mixedCheck b12240 || distinguishes numericPairs b12240 || distinguishes area38Feature b12240) = true := by
  rw [baseline12240, Bool.true_or]

def b12241 : Bucket := ([7780, 413, 1716], [[9, 8, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12241 : b12241.2.all (fun w => decide (numericShortKey w = b12241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12241 : (mixedCheck b12241 || distinguishes numericPairs b12241) = true := by
  rw [show mixedCheck b12241 = true from (numericMixedCheck_eq b12241).symm.trans (by decide +kernel : numericMixedCheck b12241 = true), Bool.true_or]

private theorem pass12241 : (mixedCheck b12241 || distinguishes numericPairs b12241 || distinguishes area38Feature b12241) = true := by
  rw [baseline12241, Bool.true_or]

def b12242 : Bucket := ([7781, 401, 1629], [[8, 6, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12242 : b12242.2.all (fun w => decide (numericShortKey w = b12242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12242 : (mixedCheck b12242 || distinguishes numericPairs b12242) = true := by
  rw [show mixedCheck b12242 = true from (numericMixedCheck_eq b12242).symm.trans (by decide +kernel : numericMixedCheck b12242 = true), Bool.true_or]

private theorem pass12242 : (mixedCheck b12242 || distinguishes numericPairs b12242 || distinguishes area38Feature b12242) = true := by
  rw [baseline12242, Bool.true_or]

def b12243 : Bucket := ([7781, 413, 1727], [[10, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12243 : b12243.2.all (fun w => decide (numericShortKey w = b12243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12243 : (mixedCheck b12243 || distinguishes numericPairs b12243) = true := by
  rw [show mixedCheck b12243 = true from (numericMixedCheck_eq b12243).symm.trans (by decide +kernel : numericMixedCheck b12243 = true), Bool.true_or]

private theorem pass12243 : (mixedCheck b12243 || distinguishes numericPairs b12243 || distinguishes area38Feature b12243) = true := by
  rw [baseline12243, Bool.true_or]

def b12244 : Bucket := ([7782, 412, 1733], [[9, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12244 : b12244.2.all (fun w => decide (numericShortKey w = b12244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12244 : (mixedCheck b12244 || distinguishes numericPairs b12244) = true := by
  rw [show mixedCheck b12244 = true from (numericMixedCheck_eq b12244).symm.trans (by decide +kernel : numericMixedCheck b12244 = true), Bool.true_or]

private theorem pass12244 : (mixedCheck b12244 || distinguishes numericPairs b12244 || distinguishes area38Feature b12244) = true := by
  rw [baseline12244, Bool.true_or]

def b12245 : Bucket := ([7783, 414, 1739], [[8, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12245 : b12245.2.all (fun w => decide (numericShortKey w = b12245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12245 : (mixedCheck b12245 || distinguishes numericPairs b12245) = true := by
  rw [show mixedCheck b12245 = true from (numericMixedCheck_eq b12245).symm.trans (by decide +kernel : numericMixedCheck b12245 = true), Bool.true_or]

private theorem pass12245 : (mixedCheck b12245 || distinguishes numericPairs b12245 || distinguishes area38Feature b12245) = true := by
  rw [baseline12245, Bool.true_or]

def b12246 : Bucket := ([7783, 421, 1802], [[11, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12246 : b12246.2.all (fun w => decide (numericShortKey w = b12246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12246 : (mixedCheck b12246 || distinguishes numericPairs b12246) = true := by
  rw [show mixedCheck b12246 = true from (numericMixedCheck_eq b12246).symm.trans (by decide +kernel : numericMixedCheck b12246 = true), Bool.true_or]

private theorem pass12246 : (mixedCheck b12246 || distinguishes numericPairs b12246 || distinguishes area38Feature b12246) = true := by
  rw [baseline12246, Bool.true_or]

def b12247 : Bucket := ([7784, 429, 1829], [[10, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12247 : b12247.2.all (fun w => decide (numericShortKey w = b12247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12247 : (mixedCheck b12247 || distinguishes numericPairs b12247) = true := by
  rw [show mixedCheck b12247 = true from (numericMixedCheck_eq b12247).symm.trans (by decide +kernel : numericMixedCheck b12247 = true), Bool.true_or]

private theorem pass12247 : (mixedCheck b12247 || distinguishes numericPairs b12247 || distinguishes area38Feature b12247) = true := by
  rw [baseline12247, Bool.true_or]

def b12248 : Bucket := ([7785, 429, 1866], [[12, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12248 : b12248.2.all (fun w => decide (numericShortKey w = b12248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12248 : (mixedCheck b12248 || distinguishes numericPairs b12248) = true := by
  rw [show mixedCheck b12248 = true from (numericMixedCheck_eq b12248).symm.trans (by decide +kernel : numericMixedCheck b12248 = true), Bool.true_or]

private theorem pass12248 : (mixedCheck b12248 || distinguishes numericPairs b12248 || distinguishes area38Feature b12248) = true := by
  rw [baseline12248, Bool.true_or]

def b12249 : Bucket := ([7789, 414, 1729], [[8, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12249 : b12249.2.all (fun w => decide (numericShortKey w = b12249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12249 : (mixedCheck b12249 || distinguishes numericPairs b12249) = true := by
  rw [show mixedCheck b12249 = true from (numericMixedCheck_eq b12249).symm.trans (by decide +kernel : numericMixedCheck b12249 = true), Bool.true_or]

private theorem pass12249 : (mixedCheck b12249 || distinguishes numericPairs b12249 || distinguishes area38Feature b12249) = true := by
  rw [baseline12249, Bool.true_or]

def b12250 : Bucket := ([7790, 404, 1673], [[9, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs12250 : b12250.2.all (fun w => decide (numericShortKey w = b12250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12250 : (mixedCheck b12250 || distinguishes numericPairs b12250) = true := by
  rw [show mixedCheck b12250 = true from (numericMixedCheck_eq b12250).symm.trans (by decide +kernel : numericMixedCheck b12250 = true), Bool.true_or]

private theorem pass12250 : (mixedCheck b12250 || distinguishes numericPairs b12250 || distinguishes area38Feature b12250) = true := by
  rw [baseline12250, Bool.true_or]

def b12251 : Bucket := ([7790, 415, 1760], [[9, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12251 : b12251.2.all (fun w => decide (numericShortKey w = b12251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12251 : (mixedCheck b12251 || distinguishes numericPairs b12251) = true := by
  rw [show mixedCheck b12251 = true from (numericMixedCheck_eq b12251).symm.trans (by decide +kernel : numericMixedCheck b12251 = true), Bool.true_or]

private theorem pass12251 : (mixedCheck b12251 || distinguishes numericPairs b12251 || distinguishes area38Feature b12251) = true := by
  rw [baseline12251, Bool.true_or]

def b12252 : Bucket := ([7794, 408, 1688], [[8, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12252 : b12252.2.all (fun w => decide (numericShortKey w = b12252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12252 : (mixedCheck b12252 || distinguishes numericPairs b12252) = true := by
  rw [show mixedCheck b12252 = true from (numericMixedCheck_eq b12252).symm.trans (by decide +kernel : numericMixedCheck b12252 = true), Bool.true_or]

private theorem pass12252 : (mixedCheck b12252 || distinguishes numericPairs b12252 || distinguishes area38Feature b12252) = true := by
  rw [baseline12252, Bool.true_or]

def b12253 : Bucket := ([7796, 405, 1659], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12253 : b12253.2.all (fun w => decide (numericShortKey w = b12253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12253 : (mixedCheck b12253 || distinguishes numericPairs b12253) = true := by
  rw [show mixedCheck b12253 = true from (numericMixedCheck_eq b12253).symm.trans (by decide +kernel : numericMixedCheck b12253 = true), Bool.true_or]

private theorem pass12253 : (mixedCheck b12253 || distinguishes numericPairs b12253 || distinguishes area38Feature b12253) = true := by
  rw [baseline12253, Bool.true_or]

def b12254 : Bucket := ([7796, 414, 1733], [[10, 8, 7, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12254 : b12254.2.all (fun w => decide (numericShortKey w = b12254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12254 : (mixedCheck b12254 || distinguishes numericPairs b12254) = true := by
  rw [show mixedCheck b12254 = true from (numericMixedCheck_eq b12254).symm.trans (by decide +kernel : numericMixedCheck b12254 = true), Bool.true_or]

private theorem pass12254 : (mixedCheck b12254 || distinguishes numericPairs b12254 || distinguishes area38Feature b12254) = true := by
  rw [baseline12254, Bool.true_or]

def b12255 : Bucket := ([7796, 424, 1818], [[10, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12255 : b12255.2.all (fun w => decide (numericShortKey w = b12255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12255 : (mixedCheck b12255 || distinguishes numericPairs b12255) = true := by
  rw [show mixedCheck b12255 = true from (numericMixedCheck_eq b12255).symm.trans (by decide +kernel : numericMixedCheck b12255 = true), Bool.true_or]

private theorem pass12255 : (mixedCheck b12255 || distinguishes numericPairs b12255 || distinguishes area38Feature b12255) = true := by
  rw [baseline12255, Bool.true_or]

def b12256 : Bucket := ([7797, 410, 1729], [[10, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12256 : b12256.2.all (fun w => decide (numericShortKey w = b12256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12256 : (mixedCheck b12256 || distinguishes numericPairs b12256) = true := by
  rw [show mixedCheck b12256 = true from (numericMixedCheck_eq b12256).symm.trans (by decide +kernel : numericMixedCheck b12256 = true), Bool.true_or]

private theorem pass12256 : (mixedCheck b12256 || distinguishes numericPairs b12256 || distinguishes area38Feature b12256) = true := by
  rw [baseline12256, Bool.true_or]

def b12257 : Bucket := ([7798, 412, 1724], [[10, 8, 4, 4, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs12257 : b12257.2.all (fun w => decide (numericShortKey w = b12257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12257 : (mixedCheck b12257 || distinguishes numericPairs b12257) = true := by
  rw [show mixedCheck b12257 = true from (numericMixedCheck_eq b12257).symm.trans (by decide +kernel : numericMixedCheck b12257 = true), Bool.true_or]

private theorem pass12257 : (mixedCheck b12257 || distinguishes numericPairs b12257 || distinguishes area38Feature b12257) = true := by
  rw [baseline12257, Bool.true_or]

def b12258 : Bucket := ([7798, 422, 1802], [[11, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12258 : b12258.2.all (fun w => decide (numericShortKey w = b12258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12258 : (mixedCheck b12258 || distinguishes numericPairs b12258) = true := by
  rw [show mixedCheck b12258 = true from (numericMixedCheck_eq b12258).symm.trans (by decide +kernel : numericMixedCheck b12258 = true), Bool.true_or]

private theorem pass12258 : (mixedCheck b12258 || distinguishes numericPairs b12258 || distinguishes area38Feature b12258) = true := by
  rw [baseline12258, Bool.true_or]

def b12259 : Bucket := ([7799, 410, 1713], [[8, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12259 : b12259.2.all (fun w => decide (numericShortKey w = b12259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12259 : (mixedCheck b12259 || distinguishes numericPairs b12259) = true := by
  rw [show mixedCheck b12259 = true from (numericMixedCheck_eq b12259).symm.trans (by decide +kernel : numericMixedCheck b12259 = true), Bool.true_or]

private theorem pass12259 : (mixedCheck b12259 || distinguishes numericPairs b12259 || distinguishes area38Feature b12259) = true := by
  rw [baseline12259, Bool.true_or]

def b12260 : Bucket := ([7800, 403, 1667], [[9, 6, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12260 : b12260.2.all (fun w => decide (numericShortKey w = b12260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12260 : (mixedCheck b12260 || distinguishes numericPairs b12260) = true := by
  rw [show mixedCheck b12260 = true from (numericMixedCheck_eq b12260).symm.trans (by decide +kernel : numericMixedCheck b12260 = true), Bool.true_or]

private theorem pass12260 : (mixedCheck b12260 || distinguishes numericPairs b12260 || distinguishes area38Feature b12260) = true := by
  rw [baseline12260, Bool.true_or]

def b12261 : Bucket := ([7801, 421, 1800], [[10, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12261 : b12261.2.all (fun w => decide (numericShortKey w = b12261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12261 : (mixedCheck b12261 || distinguishes numericPairs b12261) = true := by
  rw [show mixedCheck b12261 = true from (numericMixedCheck_eq b12261).symm.trans (by decide +kernel : numericMixedCheck b12261 = true), Bool.true_or]

private theorem pass12261 : (mixedCheck b12261 || distinguishes numericPairs b12261 || distinguishes area38Feature b12261) = true := by
  rw [baseline12261, Bool.true_or]

def b12262 : Bucket := ([7802, 432, 1876], [[11, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12262 : b12262.2.all (fun w => decide (numericShortKey w = b12262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12262 : (mixedCheck b12262 || distinguishes numericPairs b12262) = true := by
  rw [show mixedCheck b12262 = true from (numericMixedCheck_eq b12262).symm.trans (by decide +kernel : numericMixedCheck b12262 = true), Bool.true_or]

private theorem pass12262 : (mixedCheck b12262 || distinguishes numericPairs b12262 || distinguishes area38Feature b12262) = true := by
  rw [baseline12262, Bool.true_or]

def b12263 : Bucket := ([7805, 407, 1668], [[8, 8, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12263 : b12263.2.all (fun w => decide (numericShortKey w = b12263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12263 : (mixedCheck b12263 || distinguishes numericPairs b12263) = true := by
  rw [show mixedCheck b12263 = true from (numericMixedCheck_eq b12263).symm.trans (by decide +kernel : numericMixedCheck b12263 = true), Bool.true_or]

private theorem pass12263 : (mixedCheck b12263 || distinguishes numericPairs b12263 || distinguishes area38Feature b12263) = true := by
  rw [baseline12263, Bool.true_or]

def b12264 : Bucket := ([7805, 416, 1735], [[9, 9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12264 : b12264.2.all (fun w => decide (numericShortKey w = b12264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12264 : (mixedCheck b12264 || distinguishes numericPairs b12264) = true := by
  rw [show mixedCheck b12264 = true from (numericMixedCheck_eq b12264).symm.trans (by decide +kernel : numericMixedCheck b12264 = true), Bool.true_or]

private theorem pass12264 : (mixedCheck b12264 || distinguishes numericPairs b12264 || distinguishes area38Feature b12264) = true := by
  rw [baseline12264, Bool.true_or]

def b12265 : Bucket := ([7806, 399, 1629], [[9, 8, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs12265 : b12265.2.all (fun w => decide (numericShortKey w = b12265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12265 : (mixedCheck b12265 || distinguishes numericPairs b12265) = true := by
  rw [show mixedCheck b12265 = true from (numericMixedCheck_eq b12265).symm.trans (by decide +kernel : numericMixedCheck b12265 = true), Bool.true_or]

private theorem pass12265 : (mixedCheck b12265 || distinguishes numericPairs b12265 || distinguishes area38Feature b12265) = true := by
  rw [baseline12265, Bool.true_or]

def b12266 : Bucket := ([7809, 414, 1737], [[9, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12266 : b12266.2.all (fun w => decide (numericShortKey w = b12266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12266 : (mixedCheck b12266 || distinguishes numericPairs b12266) = true := by
  rw [show mixedCheck b12266 = true from (numericMixedCheck_eq b12266).symm.trans (by decide +kernel : numericMixedCheck b12266 = true), Bool.true_or]

private theorem pass12266 : (mixedCheck b12266 || distinguishes numericPairs b12266 || distinguishes area38Feature b12266) = true := by
  rw [baseline12266, Bool.true_or]

def b12267 : Bucket := ([7810, 422, 1809], [[11, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12267 : b12267.2.all (fun w => decide (numericShortKey w = b12267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12267 : (mixedCheck b12267 || distinguishes numericPairs b12267) = true := by
  rw [show mixedCheck b12267 = true from (numericMixedCheck_eq b12267).symm.trans (by decide +kernel : numericMixedCheck b12267 = true), Bool.true_or]

private theorem pass12267 : (mixedCheck b12267 || distinguishes numericPairs b12267 || distinguishes area38Feature b12267) = true := by
  rw [baseline12267, Bool.true_or]

def b12268 : Bucket := ([7811, 405, 1682], [[9, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12268 : b12268.2.all (fun w => decide (numericShortKey w = b12268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12268 : (mixedCheck b12268 || distinguishes numericPairs b12268) = true := by
  rw [show mixedCheck b12268 = true from (numericMixedCheck_eq b12268).symm.trans (by decide +kernel : numericMixedCheck b12268 = true), Bool.true_or]

private theorem pass12268 : (mixedCheck b12268 || distinguishes numericPairs b12268 || distinguishes area38Feature b12268) = true := by
  rw [baseline12268, Bool.true_or]

def b12269 : Bucket := ([7812, 413, 1732], [[9, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12269 : b12269.2.all (fun w => decide (numericShortKey w = b12269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12269 : (mixedCheck b12269 || distinguishes numericPairs b12269) = true := by
  rw [show mixedCheck b12269 = true from (numericMixedCheck_eq b12269).symm.trans (by decide +kernel : numericMixedCheck b12269 = true), Bool.true_or]

private theorem pass12269 : (mixedCheck b12269 || distinguishes numericPairs b12269 || distinguishes area38Feature b12269) = true := by
  rw [baseline12269, Bool.true_or]

def b12270 : Bucket := ([7813, 400, 1632], [[9, 7, 7, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs12270 : b12270.2.all (fun w => decide (numericShortKey w = b12270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12270 : (mixedCheck b12270 || distinguishes numericPairs b12270) = true := by
  rw [show mixedCheck b12270 = true from (numericMixedCheck_eq b12270).symm.trans (by decide +kernel : numericMixedCheck b12270 = true), Bool.true_or]

private theorem pass12270 : (mixedCheck b12270 || distinguishes numericPairs b12270 || distinguishes area38Feature b12270) = true := by
  rw [baseline12270, Bool.true_or]

def b12271 : Bucket := ([7814, 406, 1676], [[8, 7, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12271 : b12271.2.all (fun w => decide (numericShortKey w = b12271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12271 : (mixedCheck b12271 || distinguishes numericPairs b12271) = true := by
  rw [show mixedCheck b12271 = true from (numericMixedCheck_eq b12271).symm.trans (by decide +kernel : numericMixedCheck b12271 = true), Bool.true_or]

private theorem pass12271 : (mixedCheck b12271 || distinguishes numericPairs b12271 || distinguishes area38Feature b12271) = true := by
  rw [baseline12271, Bool.true_or]

def b12272 : Bucket := ([7817, 425, 1829], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12272 : b12272.2.all (fun w => decide (numericShortKey w = b12272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12272 : (mixedCheck b12272 || distinguishes numericPairs b12272) = true := by
  rw [show mixedCheck b12272 = true from (numericMixedCheck_eq b12272).symm.trans (by decide +kernel : numericMixedCheck b12272 = true), Bool.true_or]

private theorem pass12272 : (mixedCheck b12272 || distinguishes numericPairs b12272 || distinguishes area38Feature b12272) = true := by
  rw [baseline12272, Bool.true_or]

def b12273 : Bucket := ([7818, 428, 1848], [[10, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12273 : b12273.2.all (fun w => decide (numericShortKey w = b12273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12273 : (mixedCheck b12273 || distinguishes numericPairs b12273) = true := by
  rw [show mixedCheck b12273 = true from (numericMixedCheck_eq b12273).symm.trans (by decide +kernel : numericMixedCheck b12273 = true), Bool.true_or]

private theorem pass12273 : (mixedCheck b12273 || distinguishes numericPairs b12273 || distinguishes area38Feature b12273) = true := by
  rw [baseline12273, Bool.true_or]

def b12274 : Bucket := ([7818, 432, 1860], [[11, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12274 : b12274.2.all (fun w => decide (numericShortKey w = b12274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12274 : (mixedCheck b12274 || distinguishes numericPairs b12274) = true := by
  rw [show mixedCheck b12274 = true from (numericMixedCheck_eq b12274).symm.trans (by decide +kernel : numericMixedCheck b12274 = true), Bool.true_or]

private theorem pass12274 : (mixedCheck b12274 || distinguishes numericPairs b12274 || distinguishes area38Feature b12274) = true := by
  rw [baseline12274, Bool.true_or]

def b12275 : Bucket := ([7819, 396, 1594], [[8, 7, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs12275 : b12275.2.all (fun w => decide (numericShortKey w = b12275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12275 : (mixedCheck b12275 || distinguishes numericPairs b12275) = true := by
  rw [show mixedCheck b12275 = true from (numericMixedCheck_eq b12275).symm.trans (by decide +kernel : numericMixedCheck b12275 = true), Bool.true_or]

private theorem pass12275 : (mixedCheck b12275 || distinguishes numericPairs b12275 || distinguishes area38Feature b12275) = true := by
  rw [baseline12275, Bool.true_or]

def b12276 : Bucket := ([7819, 410, 1702], [[10, 7, 7, 3, 3, 2, 2, 2, 1, 1], [10, 8, 5, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs12276 : b12276.2.all (fun w => decide (numericShortKey w = b12276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12276 : (mixedCheck b12276 || distinguishes numericPairs b12276) = true := by
  rw [show mixedCheck b12276 = true from (numericMixedCheck_eq b12276).symm.trans (by decide +kernel : numericMixedCheck b12276 = true), Bool.true_or]

private theorem pass12276 : (mixedCheck b12276 || distinguishes numericPairs b12276 || distinguishes area38Feature b12276) = true := by
  rw [baseline12276, Bool.true_or]

def b12277 : Bucket := ([7821, 399, 1610], [[9, 8, 5, 4, 4, 3, 2, 2, 1], [9, 8, 6, 5, 3, 2, 2, 2, 1]])

private theorem hs12277 : b12277.2.all (fun w => decide (numericShortKey w = b12277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12277 : (mixedCheck b12277 || distinguishes numericPairs b12277) = true := by
  rw [show mixedCheck b12277 = true from (numericMixedCheck_eq b12277).symm.trans (by decide +kernel : numericMixedCheck b12277 = true), Bool.true_or]

private theorem pass12277 : (mixedCheck b12277 || distinguishes numericPairs b12277 || distinguishes area38Feature b12277) = true := by
  rw [baseline12277, Bool.true_or]

def b12278 : Bucket := ([7822, 414, 1722], [[10, 8, 5, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12278 : b12278.2.all (fun w => decide (numericShortKey w = b12278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12278 : (mixedCheck b12278 || distinguishes numericPairs b12278) = true := by
  rw [show mixedCheck b12278 = true from (numericMixedCheck_eq b12278).symm.trans (by decide +kernel : numericMixedCheck b12278 = true), Bool.true_or]

private theorem pass12278 : (mixedCheck b12278 || distinguishes numericPairs b12278 || distinguishes area38Feature b12278) = true := by
  rw [baseline12278, Bool.true_or]

def b12279 : Bucket := ([7823, 411, 1719], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12279 : b12279.2.all (fun w => decide (numericShortKey w = b12279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12279 : (mixedCheck b12279 || distinguishes numericPairs b12279) = true := by
  rw [show mixedCheck b12279 = true from (numericMixedCheck_eq b12279).symm.trans (by decide +kernel : numericMixedCheck b12279 = true), Bool.true_or]

private theorem pass12279 : (mixedCheck b12279 || distinguishes numericPairs b12279 || distinguishes area38Feature b12279) = true := by
  rw [baseline12279, Bool.true_or]

def b12280 : Bucket := ([7824, 425, 1836], [[11, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12280 : b12280.2.all (fun w => decide (numericShortKey w = b12280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12280 : (mixedCheck b12280 || distinguishes numericPairs b12280) = true := by
  rw [show mixedCheck b12280 = true from (numericMixedCheck_eq b12280).symm.trans (by decide +kernel : numericMixedCheck b12280 = true), Bool.true_or]

private theorem pass12280 : (mixedCheck b12280 || distinguishes numericPairs b12280 || distinguishes area38Feature b12280) = true := by
  rw [baseline12280, Bool.true_or]

def b12281 : Bucket := ([7825, 413, 1742], [[10, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs12281 : b12281.2.all (fun w => decide (numericShortKey w = b12281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12281 : (mixedCheck b12281 || distinguishes numericPairs b12281) = true := by
  rw [show mixedCheck b12281 = true from (numericMixedCheck_eq b12281).symm.trans (by decide +kernel : numericMixedCheck b12281 = true), Bool.true_or]

private theorem pass12281 : (mixedCheck b12281 || distinguishes numericPairs b12281 || distinguishes area38Feature b12281) = true := by
  rw [baseline12281, Bool.true_or]

def b12282 : Bucket := ([7826, 427, 1854], [[11, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12282 : b12282.2.all (fun w => decide (numericShortKey w = b12282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12282 : (mixedCheck b12282 || distinguishes numericPairs b12282) = true := by
  rw [show mixedCheck b12282 = true from (numericMixedCheck_eq b12282).symm.trans (by decide +kernel : numericMixedCheck b12282 = true), Bool.true_or]

private theorem pass12282 : (mixedCheck b12282 || distinguishes numericPairs b12282 || distinguishes area38Feature b12282) = true := by
  rw [baseline12282, Bool.true_or]

def b12283 : Bucket := ([7827, 415, 1750], [[9, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12283 : b12283.2.all (fun w => decide (numericShortKey w = b12283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12283 : (mixedCheck b12283 || distinguishes numericPairs b12283) = true := by
  rw [show mixedCheck b12283 = true from (numericMixedCheck_eq b12283).symm.trans (by decide +kernel : numericMixedCheck b12283 = true), Bool.true_or]

private theorem pass12283 : (mixedCheck b12283 || distinguishes numericPairs b12283 || distinguishes area38Feature b12283) = true := by
  rw [baseline12283, Bool.true_or]

def b12284 : Bucket := ([7830, 418, 1778], [[10, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12284 : b12284.2.all (fun w => decide (numericShortKey w = b12284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12284 : (mixedCheck b12284 || distinguishes numericPairs b12284) = true := by
  rw [show mixedCheck b12284 = true from (numericMixedCheck_eq b12284).symm.trans (by decide +kernel : numericMixedCheck b12284 = true), Bool.true_or]

private theorem pass12284 : (mixedCheck b12284 || distinguishes numericPairs b12284 || distinguishes area38Feature b12284) = true := by
  rw [baseline12284, Bool.true_or]

def b12285 : Bucket := ([7831, 414, 1732], [[10, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12285 : b12285.2.all (fun w => decide (numericShortKey w = b12285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12285 : (mixedCheck b12285 || distinguishes numericPairs b12285) = true := by
  rw [show mixedCheck b12285 = true from (numericMixedCheck_eq b12285).symm.trans (by decide +kernel : numericMixedCheck b12285 = true), Bool.true_or]

private theorem pass12285 : (mixedCheck b12285 || distinguishes numericPairs b12285 || distinguishes area38Feature b12285) = true := by
  rw [baseline12285, Bool.true_or]

def b12286 : Bucket := ([7831, 422, 1809], [[10, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12286 : b12286.2.all (fun w => decide (numericShortKey w = b12286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12286 : (mixedCheck b12286 || distinguishes numericPairs b12286) = true := by
  rw [show mixedCheck b12286 = true from (numericMixedCheck_eq b12286).symm.trans (by decide +kernel : numericMixedCheck b12286 = true), Bool.true_or]

private theorem pass12286 : (mixedCheck b12286 || distinguishes numericPairs b12286 || distinguishes area38Feature b12286) = true := by
  rw [baseline12286, Bool.true_or]

def b12287 : Bucket := ([7832, 422, 1780], [[9, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12287 : b12287.2.all (fun w => decide (numericShortKey w = b12287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12287 : (mixedCheck b12287 || distinguishes numericPairs b12287) = true := by
  rw [show mixedCheck b12287 = true from (numericMixedCheck_eq b12287).symm.trans (by decide +kernel : numericMixedCheck b12287 = true), Bool.true_or]

private theorem pass12287 : (mixedCheck b12287 || distinguishes numericPairs b12287 || distinguishes area38Feature b12287) = true := by
  rw [baseline12287, Bool.true_or]

def chunk95 : List Bucket := [b12160, b12161, b12162, b12163, b12164, b12165, b12166, b12167, b12168, b12169, b12170, b12171, b12172, b12173, b12174, b12175, b12176, b12177, b12178, b12179, b12180, b12181, b12182, b12183, b12184, b12185, b12186, b12187, b12188, b12189, b12190, b12191, b12192, b12193, b12194, b12195, b12196, b12197, b12198, b12199, b12200, b12201, b12202, b12203, b12204, b12205, b12206, b12207, b12208, b12209, b12210, b12211, b12212, b12213, b12214, b12215, b12216, b12217, b12218, b12219, b12220, b12221, b12222, b12223, b12224, b12225, b12226, b12227, b12228, b12229, b12230, b12231, b12232, b12233, b12234, b12235, b12236, b12237, b12238, b12239, b12240, b12241, b12242, b12243, b12244, b12245, b12246, b12247, b12248, b12249, b12250, b12251, b12252, b12253, b12254, b12255, b12256, b12257, b12258, b12259, b12260, b12261, b12262, b12263, b12264, b12265, b12266, b12267, b12268, b12269, b12270, b12271, b12272, b12273, b12274, b12275, b12276, b12277, b12278, b12279, b12280, b12281, b12282, b12283, b12284, b12285, b12286, b12287]

theorem chunk95_checks : chunk95.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk95, List.all_cons, List.all_nil, Bool.true_and, pass12160, pass12161, pass12162, pass12163, pass12164, pass12165, pass12166, pass12167, pass12168, pass12169, pass12170, pass12171, pass12172, pass12173, pass12174, pass12175, pass12176, pass12177, pass12178, pass12179, pass12180, pass12181, pass12182, pass12183, pass12184, pass12185, pass12186, pass12187, pass12188, pass12189, pass12190, pass12191, pass12192, pass12193, pass12194, pass12195, pass12196, pass12197, pass12198, pass12199, pass12200, pass12201, pass12202, pass12203, pass12204, pass12205, pass12206, pass12207, pass12208, pass12209, pass12210, pass12211, pass12212, pass12213, pass12214, pass12215, pass12216, pass12217, pass12218, pass12219, pass12220, pass12221, pass12222, pass12223, pass12224, pass12225, pass12226, pass12227, pass12228, pass12229, pass12230, pass12231, pass12232, pass12233, pass12234, pass12235, pass12236, pass12237, pass12238, pass12239, pass12240, pass12241, pass12242, pass12243, pass12244, pass12245, pass12246, pass12247, pass12248, pass12249, pass12250, pass12251, pass12252, pass12253, pass12254, pass12255, pass12256, pass12257, pass12258, pass12259, pass12260, pass12261, pass12262, pass12263, pass12264, pass12265, pass12266, pass12267, pass12268, pass12269, pass12270, pass12271, pass12272, pass12273, pass12274, pass12275, pass12276, pass12277, pass12278, pass12279, pass12280, pass12281, pass12282, pass12283, pass12284, pass12285, pass12286, pass12287]

theorem chunk95_keys : chunk95.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk95, List.all_cons, List.all_nil, Bool.true_and, hs12160, hs12161, hs12162, hs12163, hs12164, hs12165, hs12166, hs12167, hs12168, hs12169, hs12170, hs12171, hs12172, hs12173, hs12174, hs12175, hs12176, hs12177, hs12178, hs12179, hs12180, hs12181, hs12182, hs12183, hs12184, hs12185, hs12186, hs12187, hs12188, hs12189, hs12190, hs12191, hs12192, hs12193, hs12194, hs12195, hs12196, hs12197, hs12198, hs12199, hs12200, hs12201, hs12202, hs12203, hs12204, hs12205, hs12206, hs12207, hs12208, hs12209, hs12210, hs12211, hs12212, hs12213, hs12214, hs12215, hs12216, hs12217, hs12218, hs12219, hs12220, hs12221, hs12222, hs12223, hs12224, hs12225, hs12226, hs12227, hs12228, hs12229, hs12230, hs12231, hs12232, hs12233, hs12234, hs12235, hs12236, hs12237, hs12238, hs12239, hs12240, hs12241, hs12242, hs12243, hs12244, hs12245, hs12246, hs12247, hs12248, hs12249, hs12250, hs12251, hs12252, hs12253, hs12254, hs12255, hs12256, hs12257, hs12258, hs12259, hs12260, hs12261, hs12262, hs12263, hs12264, hs12265, hs12266, hs12267, hs12268, hs12269, hs12270, hs12271, hs12272, hs12273, hs12274, hs12275, hs12276, hs12277, hs12278, hs12279, hs12280, hs12281, hs12282, hs12283, hs12284, hs12285, hs12286, hs12287]

end AllDiagrams.NumericCompact38
