import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12288 : Bucket := ([7835, 407, 1674], [[8, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12288 : b12288.2.all (fun w => decide (numericShortKey w = b12288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12288 : (mixedCheck b12288 || distinguishes numericPairs b12288) = true := by
  rw [show mixedCheck b12288 = true from (numericMixedCheck_eq b12288).symm.trans (by decide +kernel : numericMixedCheck b12288 = true), Bool.true_or]

private theorem pass12288 : (mixedCheck b12288 || distinguishes numericPairs b12288 || distinguishes area38Feature b12288) = true := by
  rw [baseline12288, Bool.true_or]

def b12289 : Bucket := ([7835, 412, 1738], [[10, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12289 : b12289.2.all (fun w => decide (numericShortKey w = b12289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12289 : (mixedCheck b12289 || distinguishes numericPairs b12289) = true := by
  rw [show mixedCheck b12289 = true from (numericMixedCheck_eq b12289).symm.trans (by decide +kernel : numericMixedCheck b12289 = true), Bool.true_or]

private theorem pass12289 : (mixedCheck b12289 || distinguishes numericPairs b12289 || distinguishes area38Feature b12289) = true := by
  rw [baseline12289, Bool.true_or]

def b12290 : Bucket := ([7835, 419, 1789], [[9, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12290 : b12290.2.all (fun w => decide (numericShortKey w = b12290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12290 : (mixedCheck b12290 || distinguishes numericPairs b12290) = true := by
  rw [show mixedCheck b12290 = true from (numericMixedCheck_eq b12290).symm.trans (by decide +kernel : numericMixedCheck b12290 = true), Bool.true_or]

private theorem pass12290 : (mixedCheck b12290 || distinguishes numericPairs b12290 || distinguishes area38Feature b12290) = true := by
  rw [baseline12290, Bool.true_or]

def b12291 : Bucket := ([7835, 420, 1801], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12291 : b12291.2.all (fun w => decide (numericShortKey w = b12291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12291 : (mixedCheck b12291 || distinguishes numericPairs b12291) = true := by
  rw [show mixedCheck b12291 = true from (numericMixedCheck_eq b12291).symm.trans (by decide +kernel : numericMixedCheck b12291 = true), Bool.true_or]

private theorem pass12291 : (mixedCheck b12291 || distinguishes numericPairs b12291 || distinguishes area38Feature b12291) = true := by
  rw [baseline12291, Bool.true_or]

def b12292 : Bucket := ([7837, 400, 1633], [[9, 6, 6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs12292 : b12292.2.all (fun w => decide (numericShortKey w = b12292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12292 : (mixedCheck b12292 || distinguishes numericPairs b12292) = true := by
  rw [show mixedCheck b12292 = true from (numericMixedCheck_eq b12292).symm.trans (by decide +kernel : numericMixedCheck b12292 = true), Bool.true_or]

private theorem pass12292 : (mixedCheck b12292 || distinguishes numericPairs b12292 || distinguishes area38Feature b12292) = true := by
  rw [baseline12292, Bool.true_or]

def b12293 : Bucket := ([7838, 411, 1701], [[8, 8, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12293 : b12293.2.all (fun w => decide (numericShortKey w = b12293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12293 : (mixedCheck b12293 || distinguishes numericPairs b12293) = true := by
  rw [show mixedCheck b12293 = true from (numericMixedCheck_eq b12293).symm.trans (by decide +kernel : numericMixedCheck b12293 = true), Bool.true_or]

private theorem pass12293 : (mixedCheck b12293 || distinguishes numericPairs b12293 || distinguishes area38Feature b12293) = true := by
  rw [baseline12293, Bool.true_or]

def b12294 : Bucket := ([7839, 417, 1750], [[10, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12294 : b12294.2.all (fun w => decide (numericShortKey w = b12294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12294 : (mixedCheck b12294 || distinguishes numericPairs b12294) = true := by
  rw [show mixedCheck b12294 = true from (numericMixedCheck_eq b12294).symm.trans (by decide +kernel : numericMixedCheck b12294 = true), Bool.true_or]

private theorem pass12294 : (mixedCheck b12294 || distinguishes numericPairs b12294 || distinguishes area38Feature b12294) = true := by
  rw [baseline12294, Bool.true_or]

def b12295 : Bucket := ([7839, 420, 1774], [[9, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12295 : b12295.2.all (fun w => decide (numericShortKey w = b12295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12295 : (mixedCheck b12295 || distinguishes numericPairs b12295) = true := by
  rw [show mixedCheck b12295 = true from (numericMixedCheck_eq b12295).symm.trans (by decide +kernel : numericMixedCheck b12295 = true), Bool.true_or]

private theorem pass12295 : (mixedCheck b12295 || distinguishes numericPairs b12295 || distinguishes area38Feature b12295) = true := by
  rw [baseline12295, Bool.true_or]

def b12296 : Bucket := ([7839, 429, 1864], [[11, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12296 : b12296.2.all (fun w => decide (numericShortKey w = b12296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12296 : (mixedCheck b12296 || distinguishes numericPairs b12296) = true := by
  rw [show mixedCheck b12296 = true from (numericMixedCheck_eq b12296).symm.trans (by decide +kernel : numericMixedCheck b12296 = true), Bool.true_or]

private theorem pass12296 : (mixedCheck b12296 || distinguishes numericPairs b12296 || distinguishes area38Feature b12296) = true := by
  rw [baseline12296, Bool.true_or]

def b12297 : Bucket := ([7840, 401, 1638], [[9, 6, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs12297 : b12297.2.all (fun w => decide (numericShortKey w = b12297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12297 : (mixedCheck b12297 || distinguishes numericPairs b12297) = true := by
  rw [show mixedCheck b12297 = true from (numericMixedCheck_eq b12297).symm.trans (by decide +kernel : numericMixedCheck b12297 = true), Bool.true_or]

private theorem pass12297 : (mixedCheck b12297 || distinguishes numericPairs b12297 || distinguishes area38Feature b12297) = true := by
  rw [baseline12297, Bool.true_or]

def b12298 : Bucket := ([7840, 410, 1698], [[9, 9, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12298 : b12298.2.all (fun w => decide (numericShortKey w = b12298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12298 : (mixedCheck b12298 || distinguishes numericPairs b12298) = true := by
  rw [show mixedCheck b12298 = true from (numericMixedCheck_eq b12298).symm.trans (by decide +kernel : numericMixedCheck b12298 = true), Bool.true_or]

private theorem pass12298 : (mixedCheck b12298 || distinguishes numericPairs b12298 || distinguishes area38Feature b12298) = true := by
  rw [baseline12298, Bool.true_or]

def b12299 : Bucket := ([7840, 422, 1800], [[10, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12299 : b12299.2.all (fun w => decide (numericShortKey w = b12299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12299 : (mixedCheck b12299 || distinguishes numericPairs b12299) = true := by
  rw [show mixedCheck b12299 = true from (numericMixedCheck_eq b12299).symm.trans (by decide +kernel : numericMixedCheck b12299 = true), Bool.true_or]

private theorem pass12299 : (mixedCheck b12299 || distinguishes numericPairs b12299 || distinguishes area38Feature b12299) = true := by
  rw [baseline12299, Bool.true_or]

def b12300 : Bucket := ([7840, 425, 1834], [[11, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12300 : b12300.2.all (fun w => decide (numericShortKey w = b12300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12300 : (mixedCheck b12300 || distinguishes numericPairs b12300) = true := by
  rw [show mixedCheck b12300 = true from (numericMixedCheck_eq b12300).symm.trans (by decide +kernel : numericMixedCheck b12300 = true), Bool.true_or]

private theorem pass12300 : (mixedCheck b12300 || distinguishes numericPairs b12300 || distinguishes area38Feature b12300) = true := by
  rw [baseline12300, Bool.true_or]

def b12301 : Bucket := ([7841, 412, 1722], [[9, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12301 : b12301.2.all (fun w => decide (numericShortKey w = b12301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12301 : (mixedCheck b12301 || distinguishes numericPairs b12301) = true := by
  rw [show mixedCheck b12301 = true from (numericMixedCheck_eq b12301).symm.trans (by decide +kernel : numericMixedCheck b12301 = true), Bool.true_or]

private theorem pass12301 : (mixedCheck b12301 || distinguishes numericPairs b12301 || distinguishes area38Feature b12301) = true := by
  rw [baseline12301, Bool.true_or]

def b12302 : Bucket := ([7841, 431, 1877], [[12, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12302 : b12302.2.all (fun w => decide (numericShortKey w = b12302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12302 : (mixedCheck b12302 || distinguishes numericPairs b12302) = true := by
  rw [show mixedCheck b12302 = true from (numericMixedCheck_eq b12302).symm.trans (by decide +kernel : numericMixedCheck b12302 = true), Bool.true_or]

private theorem pass12302 : (mixedCheck b12302 || distinguishes numericPairs b12302 || distinguishes area38Feature b12302) = true := by
  rw [baseline12302, Bool.true_or]

def b12303 : Bucket := ([7842, 399, 1626], [[8, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12303 : b12303.2.all (fun w => decide (numericShortKey w = b12303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12303 : (mixedCheck b12303 || distinguishes numericPairs b12303) = true := by
  rw [show mixedCheck b12303 = true from (numericMixedCheck_eq b12303).symm.trans (by decide +kernel : numericMixedCheck b12303 = true), Bool.true_or]

private theorem pass12303 : (mixedCheck b12303 || distinguishes numericPairs b12303 || distinguishes area38Feature b12303) = true := by
  rw [baseline12303, Bool.true_or]

def b12304 : Bucket := ([7842, 413, 1738], [[9, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12304 : b12304.2.all (fun w => decide (numericShortKey w = b12304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12304 : (mixedCheck b12304 || distinguishes numericPairs b12304) = true := by
  rw [show mixedCheck b12304 = true from (numericMixedCheck_eq b12304).symm.trans (by decide +kernel : numericMixedCheck b12304 = true), Bool.true_or]

private theorem pass12304 : (mixedCheck b12304 || distinguishes numericPairs b12304 || distinguishes area38Feature b12304) = true := by
  rw [baseline12304, Bool.true_or]

def b12305 : Bucket := ([7844, 405, 1671], [[8, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12305 : b12305.2.all (fun w => decide (numericShortKey w = b12305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12305 : (mixedCheck b12305 || distinguishes numericPairs b12305) = true := by
  rw [show mixedCheck b12305 = true from (numericMixedCheck_eq b12305).symm.trans (by decide +kernel : numericMixedCheck b12305 = true), Bool.true_or]

private theorem pass12305 : (mixedCheck b12305 || distinguishes numericPairs b12305 || distinguishes area38Feature b12305) = true := by
  rw [baseline12305, Bool.true_or]

def b12306 : Bucket := ([7845, 423, 1791], [[11, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12306 : b12306.2.all (fun w => decide (numericShortKey w = b12306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12306 : (mixedCheck b12306 || distinguishes numericPairs b12306) = true := by
  rw [show mixedCheck b12306 = true from (numericMixedCheck_eq b12306).symm.trans (by decide +kernel : numericMixedCheck b12306 = true), Bool.true_or]

private theorem pass12306 : (mixedCheck b12306 || distinguishes numericPairs b12306 || distinguishes area38Feature b12306) = true := by
  rw [baseline12306, Bool.true_or]

def b12307 : Bucket := ([7848, 428, 1854], [[11, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12307 : b12307.2.all (fun w => decide (numericShortKey w = b12307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12307 : (mixedCheck b12307 || distinguishes numericPairs b12307) = true := by
  rw [show mixedCheck b12307 = true from (numericMixedCheck_eq b12307).symm.trans (by decide +kernel : numericMixedCheck b12307 = true), Bool.true_or]

private theorem pass12307 : (mixedCheck b12307 || distinguishes numericPairs b12307 || distinguishes area38Feature b12307) = true := by
  rw [baseline12307, Bool.true_or]

def b12308 : Bucket := ([7851, 418, 1759], [[8, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12308 : b12308.2.all (fun w => decide (numericShortKey w = b12308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12308 : (mixedCheck b12308 || distinguishes numericPairs b12308) = true := by
  rw [show mixedCheck b12308 = true from (numericMixedCheck_eq b12308).symm.trans (by decide +kernel : numericMixedCheck b12308 = true), Bool.true_or]

private theorem pass12308 : (mixedCheck b12308 || distinguishes numericPairs b12308 || distinguishes area38Feature b12308) = true := by
  rw [baseline12308, Bool.true_or]

def b12309 : Bucket := ([7852, 403, 1650], [[8, 7, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12309 : b12309.2.all (fun w => decide (numericShortKey w = b12309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12309 : (mixedCheck b12309 || distinguishes numericPairs b12309) = true := by
  rw [show mixedCheck b12309 = true from (numericMixedCheck_eq b12309).symm.trans (by decide +kernel : numericMixedCheck b12309 = true), Bool.true_or]

private theorem pass12309 : (mixedCheck b12309 || distinguishes numericPairs b12309 || distinguishes area38Feature b12309) = true := by
  rw [baseline12309, Bool.true_or]

def b12310 : Bucket := ([7852, 428, 1866], [[11, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12310 : b12310.2.all (fun w => decide (numericShortKey w = b12310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12310 : (mixedCheck b12310 || distinguishes numericPairs b12310) = true := by
  rw [show mixedCheck b12310 = true from (numericMixedCheck_eq b12310).symm.trans (by decide +kernel : numericMixedCheck b12310 = true), Bool.true_or]

private theorem pass12310 : (mixedCheck b12310 || distinguishes numericPairs b12310 || distinguishes area38Feature b12310) = true := by
  rw [baseline12310, Bool.true_or]

def b12311 : Bucket := ([7856, 410, 1701], [[8, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12311 : b12311.2.all (fun w => decide (numericShortKey w = b12311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12311 : (mixedCheck b12311 || distinguishes numericPairs b12311) = true := by
  rw [show mixedCheck b12311 = true from (numericMixedCheck_eq b12311).symm.trans (by decide +kernel : numericMixedCheck b12311 = true), Bool.true_or]

private theorem pass12311 : (mixedCheck b12311 || distinguishes numericPairs b12311 || distinguishes area38Feature b12311) = true := by
  rw [baseline12311, Bool.true_or]

def b12312 : Bucket := ([7858, 407, 1680], [[8, 7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12312 : b12312.2.all (fun w => decide (numericShortKey w = b12312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12312 : (mixedCheck b12312 || distinguishes numericPairs b12312) = true := by
  rw [show mixedCheck b12312 = true from (numericMixedCheck_eq b12312).symm.trans (by decide +kernel : numericMixedCheck b12312 = true), Bool.true_or]

private theorem pass12312 : (mixedCheck b12312 || distinguishes numericPairs b12312 || distinguishes area38Feature b12312) = true := by
  rw [baseline12312, Bool.true_or]

def b12313 : Bucket := ([7858, 426, 1838], [[11, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12313 : b12313.2.all (fun w => decide (numericShortKey w = b12313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12313 : (mixedCheck b12313 || distinguishes numericPairs b12313) = true := by
  rw [show mixedCheck b12313 = true from (numericMixedCheck_eq b12313).symm.trans (by decide +kernel : numericMixedCheck b12313 = true), Bool.true_or]

private theorem pass12313 : (mixedCheck b12313 || distinguishes numericPairs b12313 || distinguishes area38Feature b12313) = true := by
  rw [baseline12313, Bool.true_or]

def b12314 : Bucket := ([7859, 395, 1594], [[9, 7, 5, 5, 4, 3, 2, 2, 1], [9, 8, 6, 5, 4, 2, 2, 1, 1]])

private theorem hs12314 : b12314.2.all (fun w => decide (numericShortKey w = b12314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12314 : (mixedCheck b12314 || distinguishes numericPairs b12314) = true := by
  rw [show mixedCheck b12314 = true from (numericMixedCheck_eq b12314).symm.trans (by decide +kernel : numericMixedCheck b12314 = true), Bool.true_or]

private theorem pass12314 : (mixedCheck b12314 || distinguishes numericPairs b12314 || distinguishes area38Feature b12314) = true := by
  rw [baseline12314, Bool.true_or]

def b12315 : Bucket := ([7862, 399, 1629], [[8, 7, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12315 : b12315.2.all (fun w => decide (numericShortKey w = b12315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12315 : (mixedCheck b12315 || distinguishes numericPairs b12315) = true := by
  rw [show mixedCheck b12315 = true from (numericMixedCheck_eq b12315).symm.trans (by decide +kernel : numericMixedCheck b12315 = true), Bool.true_or]

private theorem pass12315 : (mixedCheck b12315 || distinguishes numericPairs b12315 || distinguishes area38Feature b12315) = true := by
  rw [baseline12315, Bool.true_or]

def b12316 : Bucket := ([7863, 397, 1614], [[9, 7, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs12316 : b12316.2.all (fun w => decide (numericShortKey w = b12316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12316 : (mixedCheck b12316 || distinguishes numericPairs b12316) = true := by
  rw [show mixedCheck b12316 = true from (numericMixedCheck_eq b12316).symm.trans (by decide +kernel : numericMixedCheck b12316 = true), Bool.true_or]

private theorem pass12316 : (mixedCheck b12316 || distinguishes numericPairs b12316 || distinguishes area38Feature b12316) = true := by
  rw [baseline12316, Bool.true_or]

def b12317 : Bucket := ([7864, 415, 1764], [[10, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12317 : b12317.2.all (fun w => decide (numericShortKey w = b12317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12317 : (mixedCheck b12317 || distinguishes numericPairs b12317) = true := by
  rw [show mixedCheck b12317 = true from (numericMixedCheck_eq b12317).symm.trans (by decide +kernel : numericMixedCheck b12317 = true), Bool.true_or]

private theorem pass12317 : (mixedCheck b12317 || distinguishes numericPairs b12317 || distinguishes area38Feature b12317) = true := by
  rw [baseline12317, Bool.true_or]

def b12318 : Bucket := ([7866, 404, 1675], [[10, 6, 5, 5, 3, 3, 3, 1, 1, 1], [10, 7, 7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs12318 : b12318.2.all (fun w => decide (numericShortKey w = b12318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12318 : (mixedCheck b12318 || distinguishes numericPairs b12318) = true := by
  rw [show mixedCheck b12318 = true from (numericMixedCheck_eq b12318).symm.trans (by decide +kernel : numericMixedCheck b12318 = true), Bool.true_or]

private theorem pass12318 : (mixedCheck b12318 || distinguishes numericPairs b12318 || distinguishes area38Feature b12318) = true := by
  rw [baseline12318, Bool.true_or]

def b12319 : Bucket := ([7866, 425, 1836], [[10, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12319 : b12319.2.all (fun w => decide (numericShortKey w = b12319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12319 : (mixedCheck b12319 || distinguishes numericPairs b12319) = true := by
  rw [show mixedCheck b12319 = true from (numericMixedCheck_eq b12319).symm.trans (by decide +kernel : numericMixedCheck b12319 = true), Bool.true_or]

private theorem pass12319 : (mixedCheck b12319 || distinguishes numericPairs b12319 || distinguishes area38Feature b12319) = true := by
  rw [baseline12319, Bool.true_or]

def b12320 : Bucket := ([7870, 400, 1649], [[9, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs12320 : b12320.2.all (fun w => decide (numericShortKey w = b12320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12320 : (mixedCheck b12320 || distinguishes numericPairs b12320) = true := by
  rw [show mixedCheck b12320 = true from (numericMixedCheck_eq b12320).symm.trans (by decide +kernel : numericMixedCheck b12320 = true), Bool.true_or]

private theorem pass12320 : (mixedCheck b12320 || distinguishes numericPairs b12320 || distinguishes area38Feature b12320) = true := by
  rw [baseline12320, Bool.true_or]

def b12321 : Bucket := ([7871, 398, 1619], [[8, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs12321 : b12321.2.all (fun w => decide (numericShortKey w = b12321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12321 : (mixedCheck b12321 || distinguishes numericPairs b12321) = true := by
  rw [show mixedCheck b12321 = true from (numericMixedCheck_eq b12321).symm.trans (by decide +kernel : numericMixedCheck b12321 = true), Bool.true_or]

private theorem pass12321 : (mixedCheck b12321 || distinguishes numericPairs b12321 || distinguishes area38Feature b12321) = true := by
  rw [baseline12321, Bool.true_or]

def b12322 : Bucket := ([7871, 413, 1735], [[10, 8, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12322 : b12322.2.all (fun w => decide (numericShortKey w = b12322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12322 : (mixedCheck b12322 || distinguishes numericPairs b12322) = true := by
  rw [show mixedCheck b12322 = true from (numericMixedCheck_eq b12322).symm.trans (by decide +kernel : numericMixedCheck b12322 = true), Bool.true_or]

private theorem pass12322 : (mixedCheck b12322 || distinguishes numericPairs b12322 || distinguishes area38Feature b12322) = true := by
  rw [baseline12322, Bool.true_or]

def b12323 : Bucket := ([7871, 414, 1753], [[10, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12323 : b12323.2.all (fun w => decide (numericShortKey w = b12323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12323 : (mixedCheck b12323 || distinguishes numericPairs b12323) = true := by
  rw [show mixedCheck b12323 = true from (numericMixedCheck_eq b12323).symm.trans (by decide +kernel : numericMixedCheck b12323 = true), Bool.true_or]

private theorem pass12323 : (mixedCheck b12323 || distinguishes numericPairs b12323 || distinguishes area38Feature b12323) = true := by
  rw [baseline12323, Bool.true_or]

def b12324 : Bucket := ([7873, 433, 1882], [[11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12324 : b12324.2.all (fun w => decide (numericShortKey w = b12324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12324 : (mixedCheck b12324 || distinguishes numericPairs b12324) = true := by
  rw [show mixedCheck b12324 = true from (numericMixedCheck_eq b12324).symm.trans (by decide +kernel : numericMixedCheck b12324 = true), Bool.true_or]

private theorem pass12324 : (mixedCheck b12324 || distinguishes numericPairs b12324 || distinguishes area38Feature b12324) = true := by
  rw [baseline12324, Bool.true_or]

def b12325 : Bucket := ([7874, 414, 1754], [[9, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12325 : b12325.2.all (fun w => decide (numericShortKey w = b12325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12325 : (mixedCheck b12325 || distinguishes numericPairs b12325) = true := by
  rw [show mixedCheck b12325 = true from (numericMixedCheck_eq b12325).symm.trans (by decide +kernel : numericMixedCheck b12325 = true), Bool.true_or]

private theorem pass12325 : (mixedCheck b12325 || distinguishes numericPairs b12325 || distinguishes area38Feature b12325) = true := by
  rw [baseline12325, Bool.true_or]

def b12326 : Bucket := ([7874, 422, 1786], [[9, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12326 : b12326.2.all (fun w => decide (numericShortKey w = b12326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12326 : (mixedCheck b12326 || distinguishes numericPairs b12326) = true := by
  rw [show mixedCheck b12326 = true from (numericMixedCheck_eq b12326).symm.trans (by decide +kernel : numericMixedCheck b12326 = true), Bool.true_or]

private theorem pass12326 : (mixedCheck b12326 || distinguishes numericPairs b12326 || distinguishes area38Feature b12326) = true := by
  rw [baseline12326, Bool.true_or]

def b12327 : Bucket := ([7874, 425, 1812], [[9, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12327 : b12327.2.all (fun w => decide (numericShortKey w = b12327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12327 : (mixedCheck b12327 || distinguishes numericPairs b12327) = true := by
  rw [show mixedCheck b12327 = true from (numericMixedCheck_eq b12327).symm.trans (by decide +kernel : numericMixedCheck b12327 = true), Bool.true_or]

private theorem pass12327 : (mixedCheck b12327 || distinguishes numericPairs b12327 || distinguishes area38Feature b12327) = true := by
  rw [baseline12327, Bool.true_or]

def b12328 : Bucket := ([7875, 431, 1875], [[12, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12328 : b12328.2.all (fun w => decide (numericShortKey w = b12328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12328 : (mixedCheck b12328 || distinguishes numericPairs b12328) = true := by
  rw [show mixedCheck b12328 = true from (numericMixedCheck_eq b12328).symm.trans (by decide +kernel : numericMixedCheck b12328 = true), Bool.true_or]

private theorem pass12328 : (mixedCheck b12328 || distinguishes numericPairs b12328 || distinguishes area38Feature b12328) = true := by
  rw [baseline12328, Bool.true_or]

def b12329 : Bucket := ([7877, 410, 1714], [[9, 7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12329 : b12329.2.all (fun w => decide (numericShortKey w = b12329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12329 : (mixedCheck b12329 || distinguishes numericPairs b12329) = true := by
  rw [show mixedCheck b12329 = true from (numericMixedCheck_eq b12329).symm.trans (by decide +kernel : numericMixedCheck b12329 = true), Bool.true_or]

private theorem pass12329 : (mixedCheck b12329 || distinguishes numericPairs b12329 || distinguishes area38Feature b12329) = true := by
  rw [baseline12329, Bool.true_or]

def b12330 : Bucket := ([7878, 400, 1638], [[9, 7, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs12330 : b12330.2.all (fun w => decide (numericShortKey w = b12330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12330 : (mixedCheck b12330 || distinguishes numericPairs b12330) = true := by
  rw [show mixedCheck b12330 = true from (numericMixedCheck_eq b12330).symm.trans (by decide +kernel : numericMixedCheck b12330 = true), Bool.true_or]

private theorem pass12330 : (mixedCheck b12330 || distinguishes numericPairs b12330 || distinguishes area38Feature b12330) = true := by
  rw [baseline12330, Bool.true_or]

def b12331 : Bucket := ([7880, 405, 1680], [[9, 6, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12331 : b12331.2.all (fun w => decide (numericShortKey w = b12331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12331 : (mixedCheck b12331 || distinguishes numericPairs b12331) = true := by
  rw [show mixedCheck b12331 = true from (numericMixedCheck_eq b12331).symm.trans (by decide +kernel : numericMixedCheck b12331 = true), Bool.true_or]

private theorem pass12331 : (mixedCheck b12331 || distinguishes numericPairs b12331 || distinguishes area38Feature b12331) = true := by
  rw [baseline12331, Bool.true_or]

def b12332 : Bucket := ([7880, 414, 1726], [[10, 8, 4, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs12332 : b12332.2.all (fun w => decide (numericShortKey w = b12332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12332 : (mixedCheck b12332 || distinguishes numericPairs b12332) = true := by
  rw [show mixedCheck b12332 = true from (numericMixedCheck_eq b12332).symm.trans (by decide +kernel : numericMixedCheck b12332 = true), Bool.true_or]

private theorem pass12332 : (mixedCheck b12332 || distinguishes numericPairs b12332 || distinguishes area38Feature b12332) = true := by
  rw [baseline12332, Bool.true_or]

def b12333 : Bucket := ([7881, 419, 1792], [[10, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12333 : b12333.2.all (fun w => decide (numericShortKey w = b12333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12333 : (mixedCheck b12333 || distinguishes numericPairs b12333) = true := by
  rw [show mixedCheck b12333 = true from (numericMixedCheck_eq b12333).symm.trans (by decide +kernel : numericMixedCheck b12333 = true), Bool.true_or]

private theorem pass12333 : (mixedCheck b12333 || distinguishes numericPairs b12333 || distinguishes area38Feature b12333) = true := by
  rw [baseline12333, Bool.true_or]

def b12334 : Bucket := ([7882, 422, 1800], [[9, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12334 : b12334.2.all (fun w => decide (numericShortKey w = b12334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12334 : (mixedCheck b12334 || distinguishes numericPairs b12334) = true := by
  rw [show mixedCheck b12334 = true from (numericMixedCheck_eq b12334).symm.trans (by decide +kernel : numericMixedCheck b12334 = true), Bool.true_or]

private theorem pass12334 : (mixedCheck b12334 || distinguishes numericPairs b12334 || distinguishes area38Feature b12334) = true := by
  rw [baseline12334, Bool.true_or]

def b12335 : Bucket := ([7883, 419, 1782], [[10, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12335 : b12335.2.all (fun w => decide (numericShortKey w = b12335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12335 : (mixedCheck b12335 || distinguishes numericPairs b12335) = true := by
  rw [show mixedCheck b12335 = true from (numericMixedCheck_eq b12335).symm.trans (by decide +kernel : numericMixedCheck b12335 = true), Bool.true_or]

private theorem pass12335 : (mixedCheck b12335 || distinguishes numericPairs b12335 || distinguishes area38Feature b12335) = true := by
  rw [baseline12335, Bool.true_or]

def b12336 : Bucket := ([7884, 418, 1777], [[9, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12336 : b12336.2.all (fun w => decide (numericShortKey w = b12336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12336 : (mixedCheck b12336 || distinguishes numericPairs b12336) = true := by
  rw [show mixedCheck b12336 = true from (numericMixedCheck_eq b12336).symm.trans (by decide +kernel : numericMixedCheck b12336 = true), Bool.true_or]

private theorem pass12336 : (mixedCheck b12336 || distinguishes numericPairs b12336 || distinguishes area38Feature b12336) = true := by
  rw [baseline12336, Bool.true_or]

def b12337 : Bucket := ([7884, 428, 1857], [[11, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12337 : b12337.2.all (fun w => decide (numericShortKey w = b12337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12337 : (mixedCheck b12337 || distinguishes numericPairs b12337) = true := by
  rw [show mixedCheck b12337 = true from (numericMixedCheck_eq b12337).symm.trans (by decide +kernel : numericMixedCheck b12337 = true), Bool.true_or]

private theorem pass12337 : (mixedCheck b12337 || distinguishes numericPairs b12337 || distinguishes area38Feature b12337) = true := by
  rw [baseline12337, Bool.true_or]

def b12338 : Bucket := ([7884, 429, 1865], [[11, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12338 : b12338.2.all (fun w => decide (numericShortKey w = b12338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12338 : (mixedCheck b12338 || distinguishes numericPairs b12338) = true := by
  rw [show mixedCheck b12338 = true from (numericMixedCheck_eq b12338).symm.trans (by decide +kernel : numericMixedCheck b12338 = true), Bool.true_or]

private theorem pass12338 : (mixedCheck b12338 || distinguishes numericPairs b12338 || distinguishes area38Feature b12338) = true := by
  rw [baseline12338, Bool.true_or]

def b12339 : Bucket := ([7885, 410, 1727], [[9, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12339 : b12339.2.all (fun w => decide (numericShortKey w = b12339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12339 : (mixedCheck b12339 || distinguishes numericPairs b12339) = true := by
  rw [show mixedCheck b12339 = true from (numericMixedCheck_eq b12339).symm.trans (by decide +kernel : numericMixedCheck b12339 = true), Bool.true_or]

private theorem pass12339 : (mixedCheck b12339 || distinguishes numericPairs b12339 || distinguishes area38Feature b12339) = true := by
  rw [baseline12339, Bool.true_or]

def b12340 : Bucket := ([7886, 430, 1852], [[10, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12340 : b12340.2.all (fun w => decide (numericShortKey w = b12340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12340 : (mixedCheck b12340 || distinguishes numericPairs b12340) = true := by
  rw [show mixedCheck b12340 = true from (numericMixedCheck_eq b12340).symm.trans (by decide +kernel : numericMixedCheck b12340 = true), Bool.true_or]

private theorem pass12340 : (mixedCheck b12340 || distinguishes numericPairs b12340 || distinguishes area38Feature b12340) = true := by
  rw [baseline12340, Bool.true_or]

def b12341 : Bucket := ([7887, 396, 1611], [[8, 6, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12341 : b12341.2.all (fun w => decide (numericShortKey w = b12341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12341 : (mixedCheck b12341 || distinguishes numericPairs b12341) = true := by
  rw [show mixedCheck b12341 = true from (numericMixedCheck_eq b12341).symm.trans (by decide +kernel : numericMixedCheck b12341 = true), Bool.true_or]

private theorem pass12341 : (mixedCheck b12341 || distinguishes numericPairs b12341 || distinguishes area38Feature b12341) = true := by
  rw [baseline12341, Bool.true_or]

def b12342 : Bucket := ([7889, 416, 1737], [[8, 8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12342 : b12342.2.all (fun w => decide (numericShortKey w = b12342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12342 : (mixedCheck b12342 || distinguishes numericPairs b12342) = true := by
  rw [show mixedCheck b12342 = true from (numericMixedCheck_eq b12342).symm.trans (by decide +kernel : numericMixedCheck b12342 = true), Bool.true_or]

private theorem pass12342 : (mixedCheck b12342 || distinguishes numericPairs b12342 || distinguishes area38Feature b12342) = true := by
  rw [baseline12342, Bool.true_or]

def b12343 : Bucket := ([7889, 427, 1854], [[10, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12343 : b12343.2.all (fun w => decide (numericShortKey w = b12343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12343 : (mixedCheck b12343 || distinguishes numericPairs b12343) = true := by
  rw [show mixedCheck b12343 = true from (numericMixedCheck_eq b12343).symm.trans (by decide +kernel : numericMixedCheck b12343 = true), Bool.true_or]

private theorem pass12343 : (mixedCheck b12343 || distinguishes numericPairs b12343 || distinguishes area38Feature b12343) = true := by
  rw [baseline12343, Bool.true_or]

def b12344 : Bucket := ([7889, 430, 1866], [[11, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12344 : b12344.2.all (fun w => decide (numericShortKey w = b12344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12344 : (mixedCheck b12344 || distinguishes numericPairs b12344) = true := by
  rw [show mixedCheck b12344 = true from (numericMixedCheck_eq b12344).symm.trans (by decide +kernel : numericMixedCheck b12344 = true), Bool.true_or]

private theorem pass12344 : (mixedCheck b12344 || distinguishes numericPairs b12344 || distinguishes area38Feature b12344) = true := by
  rw [baseline12344, Bool.true_or]

def b12345 : Bucket := ([7891, 429, 1840], [[10, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12345 : b12345.2.all (fun w => decide (numericShortKey w = b12345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12345 : (mixedCheck b12345 || distinguishes numericPairs b12345) = true := by
  rw [show mixedCheck b12345 = true from (numericMixedCheck_eq b12345).symm.trans (by decide +kernel : numericMixedCheck b12345 = true), Bool.true_or]

private theorem pass12345 : (mixedCheck b12345 || distinguishes numericPairs b12345 || distinguishes area38Feature b12345) = true := by
  rw [baseline12345, Bool.true_or]

def b12346 : Bucket := ([7892, 424, 1832], [[10, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12346 : b12346.2.all (fun w => decide (numericShortKey w = b12346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12346 : (mixedCheck b12346 || distinguishes numericPairs b12346) = true := by
  rw [show mixedCheck b12346 = true from (numericMixedCheck_eq b12346).symm.trans (by decide +kernel : numericMixedCheck b12346 = true), Bool.true_or]

private theorem pass12346 : (mixedCheck b12346 || distinguishes numericPairs b12346 || distinguishes area38Feature b12346) = true := by
  rw [baseline12346, Bool.true_or]

def b12347 : Bucket := ([7895, 422, 1809], [[10, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12347 : b12347.2.all (fun w => decide (numericShortKey w = b12347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12347 : (mixedCheck b12347 || distinguishes numericPairs b12347) = true := by
  rw [show mixedCheck b12347 = true from (numericMixedCheck_eq b12347).symm.trans (by decide +kernel : numericMixedCheck b12347 = true), Bool.true_or]

private theorem pass12347 : (mixedCheck b12347 || distinguishes numericPairs b12347 || distinguishes area38Feature b12347) = true := by
  rw [baseline12347, Bool.true_or]

def b12348 : Bucket := ([7895, 423, 1813], [[11, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12348 : b12348.2.all (fun w => decide (numericShortKey w = b12348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12348 : (mixedCheck b12348 || distinguishes numericPairs b12348) = true := by
  rw [show mixedCheck b12348 = true from (numericMixedCheck_eq b12348).symm.trans (by decide +kernel : numericMixedCheck b12348 = true), Bool.true_or]

private theorem pass12348 : (mixedCheck b12348 || distinguishes numericPairs b12348 || distinguishes area38Feature b12348) = true := by
  rw [baseline12348, Bool.true_or]

def b12349 : Bucket := ([7897, 410, 1716], [[10, 7, 6, 5, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs12349 : b12349.2.all (fun w => decide (numericShortKey w = b12349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12349 : (mixedCheck b12349 || distinguishes numericPairs b12349) = true := by
  rw [show mixedCheck b12349 = true from (numericMixedCheck_eq b12349).symm.trans (by decide +kernel : numericMixedCheck b12349 = true), Bool.true_or]

private theorem pass12349 : (mixedCheck b12349 || distinguishes numericPairs b12349 || distinguishes area38Feature b12349) = true := by
  rw [baseline12349, Bool.true_or]

def b12350 : Bucket := ([7897, 417, 1756], [[9, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12350 : b12350.2.all (fun w => decide (numericShortKey w = b12350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12350 : (mixedCheck b12350 || distinguishes numericPairs b12350) = true := by
  rw [show mixedCheck b12350 = true from (numericMixedCheck_eq b12350).symm.trans (by decide +kernel : numericMixedCheck b12350 = true), Bool.true_or]

private theorem pass12350 : (mixedCheck b12350 || distinguishes numericPairs b12350 || distinguishes area38Feature b12350) = true := by
  rw [baseline12350, Bool.true_or]

def b12351 : Bucket := ([7898, 423, 1824], [[11, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12351 : b12351.2.all (fun w => decide (numericShortKey w = b12351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12351 : (mixedCheck b12351 || distinguishes numericPairs b12351) = true := by
  rw [show mixedCheck b12351 = true from (numericMixedCheck_eq b12351).symm.trans (by decide +kernel : numericMixedCheck b12351 = true), Bool.true_or]

private theorem pass12351 : (mixedCheck b12351 || distinguishes numericPairs b12351 || distinguishes area38Feature b12351) = true := by
  rw [baseline12351, Bool.true_or]

def b12352 : Bucket := ([7899, 411, 1707], [[9, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12352 : b12352.2.all (fun w => decide (numericShortKey w = b12352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12352 : (mixedCheck b12352 || distinguishes numericPairs b12352) = true := by
  rw [show mixedCheck b12352 = true from (numericMixedCheck_eq b12352).symm.trans (by decide +kernel : numericMixedCheck b12352 = true), Bool.true_or]

private theorem pass12352 : (mixedCheck b12352 || distinguishes numericPairs b12352 || distinguishes area38Feature b12352) = true := by
  rw [baseline12352, Bool.true_or]

def b12353 : Bucket := ([7899, 413, 1738], [[8, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12353 : b12353.2.all (fun w => decide (numericShortKey w = b12353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12353 : (mixedCheck b12353 || distinguishes numericPairs b12353) = true := by
  rw [show mixedCheck b12353 = true from (numericMixedCheck_eq b12353).symm.trans (by decide +kernel : numericMixedCheck b12353 = true), Bool.true_or]

private theorem pass12353 : (mixedCheck b12353 || distinguishes numericPairs b12353 || distinguishes area38Feature b12353) = true := by
  rw [baseline12353, Bool.true_or]

def b12354 : Bucket := ([7900, 435, 1897], [[12, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12354 : b12354.2.all (fun w => decide (numericShortKey w = b12354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12354 : (mixedCheck b12354 || distinguishes numericPairs b12354) = true := by
  rw [show mixedCheck b12354 = true from (numericMixedCheck_eq b12354).symm.trans (by decide +kernel : numericMixedCheck b12354 = true), Bool.true_or]

private theorem pass12354 : (mixedCheck b12354 || distinguishes numericPairs b12354 || distinguishes area38Feature b12354) = true := by
  rw [baseline12354, Bool.true_or]

def b12355 : Bucket := ([7901, 429, 1850], [[10, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12355 : b12355.2.all (fun w => decide (numericShortKey w = b12355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12355 : (mixedCheck b12355 || distinguishes numericPairs b12355) = true := by
  rw [show mixedCheck b12355 = true from (numericMixedCheck_eq b12355).symm.trans (by decide +kernel : numericMixedCheck b12355 = true), Bool.true_or]

private theorem pass12355 : (mixedCheck b12355 || distinguishes numericPairs b12355 || distinguishes area38Feature b12355) = true := by
  rw [baseline12355, Bool.true_or]

def b12356 : Bucket := ([7904, 418, 1778], [[9, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12356 : b12356.2.all (fun w => decide (numericShortKey w = b12356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12356 : (mixedCheck b12356 || distinguishes numericPairs b12356) = true := by
  rw [show mixedCheck b12356 = true from (numericMixedCheck_eq b12356).symm.trans (by decide +kernel : numericMixedCheck b12356 = true), Bool.true_or]

private theorem pass12356 : (mixedCheck b12356 || distinguishes numericPairs b12356 || distinguishes area38Feature b12356) = true := by
  rw [baseline12356, Bool.true_or]

def b12357 : Bucket := ([7904, 428, 1863], [[11, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12357 : b12357.2.all (fun w => decide (numericShortKey w = b12357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12357 : (mixedCheck b12357 || distinguishes numericPairs b12357) = true := by
  rw [show mixedCheck b12357 = true from (numericMixedCheck_eq b12357).symm.trans (by decide +kernel : numericMixedCheck b12357 = true), Bool.true_or]

private theorem pass12357 : (mixedCheck b12357 || distinguishes numericPairs b12357 || distinguishes area38Feature b12357) = true := by
  rw [baseline12357, Bool.true_or]

def b12358 : Bucket := ([7905, 424, 1830], [[10, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12358 : b12358.2.all (fun w => decide (numericShortKey w = b12358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12358 : (mixedCheck b12358 || distinguishes numericPairs b12358) = true := by
  rw [show mixedCheck b12358 = true from (numericMixedCheck_eq b12358).symm.trans (by decide +kernel : numericMixedCheck b12358 = true), Bool.true_or]

private theorem pass12358 : (mixedCheck b12358 || distinguishes numericPairs b12358 || distinguishes area38Feature b12358) = true := by
  rw [baseline12358, Bool.true_or]

def b12359 : Bucket := ([7908, 413, 1735], [[8, 7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12359 : b12359.2.all (fun w => decide (numericShortKey w = b12359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12359 : (mixedCheck b12359 || distinguishes numericPairs b12359) = true := by
  rw [show mixedCheck b12359 = true from (numericMixedCheck_eq b12359).symm.trans (by decide +kernel : numericMixedCheck b12359 = true), Bool.true_or]

private theorem pass12359 : (mixedCheck b12359 || distinguishes numericPairs b12359 || distinguishes area38Feature b12359) = true := by
  rw [baseline12359, Bool.true_or]

def b12360 : Bucket := ([7908, 420, 1801], [[11, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12360 : b12360.2.all (fun w => decide (numericShortKey w = b12360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12360 : (mixedCheck b12360 || distinguishes numericPairs b12360) = true := by
  rw [show mixedCheck b12360 = true from (numericMixedCheck_eq b12360).symm.trans (by decide +kernel : numericMixedCheck b12360 = true), Bool.true_or]

private theorem pass12360 : (mixedCheck b12360 || distinguishes numericPairs b12360 || distinguishes area38Feature b12360) = true := by
  rw [baseline12360, Bool.true_or]

def b12361 : Bucket := ([7909, 411, 1707], [[8, 8, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12361 : b12361.2.all (fun w => decide (numericShortKey w = b12361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12361 : (mixedCheck b12361 || distinguishes numericPairs b12361) = true := by
  rw [show mixedCheck b12361 = true from (numericMixedCheck_eq b12361).symm.trans (by decide +kernel : numericMixedCheck b12361 = true), Bool.true_or]

private theorem pass12361 : (mixedCheck b12361 || distinguishes numericPairs b12361 || distinguishes area38Feature b12361) = true := by
  rw [baseline12361, Bool.true_or]

def b12362 : Bucket := ([7909, 419, 1759], [[10, 9, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12362 : b12362.2.all (fun w => decide (numericShortKey w = b12362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12362 : (mixedCheck b12362 || distinguishes numericPairs b12362) = true := by
  rw [show mixedCheck b12362 = true from (numericMixedCheck_eq b12362).symm.trans (by decide +kernel : numericMixedCheck b12362 = true), Bool.true_or]

private theorem pass12362 : (mixedCheck b12362 || distinguishes numericPairs b12362 || distinguishes area38Feature b12362) = true := by
  rw [baseline12362, Bool.true_or]

def b12363 : Bucket := ([7912, 414, 1739], [[8, 7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12363 : b12363.2.all (fun w => decide (numericShortKey w = b12363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12363 : (mixedCheck b12363 || distinguishes numericPairs b12363) = true := by
  rw [show mixedCheck b12363 = true from (numericMixedCheck_eq b12363).symm.trans (by decide +kernel : numericMixedCheck b12363 = true), Bool.true_or]

private theorem pass12363 : (mixedCheck b12363 || distinguishes numericPairs b12363 || distinguishes area38Feature b12363) = true := by
  rw [baseline12363, Bool.true_or]

def b12364 : Bucket := ([7912, 416, 1770], [[10, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12364 : b12364.2.all (fun w => decide (numericShortKey w = b12364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12364 : (mixedCheck b12364 || distinguishes numericPairs b12364) = true := by
  rw [show mixedCheck b12364 = true from (numericMixedCheck_eq b12364).symm.trans (by decide +kernel : numericMixedCheck b12364 = true), Bool.true_or]

private theorem pass12364 : (mixedCheck b12364 || distinguishes numericPairs b12364 || distinguishes area38Feature b12364) = true := by
  rw [baseline12364, Bool.true_or]

def b12365 : Bucket := ([7913, 417, 1743], [[8, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12365 : b12365.2.all (fun w => decide (numericShortKey w = b12365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12365 : (mixedCheck b12365 || distinguishes numericPairs b12365) = true := by
  rw [show mixedCheck b12365 = true from (numericMixedCheck_eq b12365).symm.trans (by decide +kernel : numericMixedCheck b12365 = true), Bool.true_or]

private theorem pass12365 : (mixedCheck b12365 || distinguishes numericPairs b12365 || distinguishes area38Feature b12365) = true := by
  rw [baseline12365, Bool.true_or]

def b12366 : Bucket := ([7914, 417, 1765], [[10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12366 : b12366.2.all (fun w => decide (numericShortKey w = b12366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12366 : (mixedCheck b12366 || distinguishes numericPairs b12366) = true := by
  rw [show mixedCheck b12366 = true from (numericMixedCheck_eq b12366).symm.trans (by decide +kernel : numericMixedCheck b12366 = true), Bool.true_or]

private theorem pass12366 : (mixedCheck b12366 || distinguishes numericPairs b12366 || distinguishes area38Feature b12366) = true := by
  rw [baseline12366, Bool.true_or]

def b12367 : Bucket := ([7914, 428, 1864], [[12, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12367 : b12367.2.all (fun w => decide (numericShortKey w = b12367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12367 : (mixedCheck b12367 || distinguishes numericPairs b12367) = true := by
  rw [show mixedCheck b12367 = true from (numericMixedCheck_eq b12367).symm.trans (by decide +kernel : numericMixedCheck b12367 = true), Bool.true_or]

private theorem pass12367 : (mixedCheck b12367 || distinguishes numericPairs b12367 || distinguishes area38Feature b12367) = true := by
  rw [baseline12367, Bool.true_or]

def b12368 : Bucket := ([7917, 405, 1652], [[8, 7, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12368 : b12368.2.all (fun w => decide (numericShortKey w = b12368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12368 : (mixedCheck b12368 || distinguishes numericPairs b12368) = true := by
  rw [show mixedCheck b12368 = true from (numericMixedCheck_eq b12368).symm.trans (by decide +kernel : numericMixedCheck b12368 = true), Bool.true_or]

private theorem pass12368 : (mixedCheck b12368 || distinguishes numericPairs b12368 || distinguishes area38Feature b12368) = true := by
  rw [baseline12368, Bool.true_or]

def b12369 : Bucket := ([7917, 420, 1780], [[9, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12369 : b12369.2.all (fun w => decide (numericShortKey w = b12369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12369 : (mixedCheck b12369 || distinguishes numericPairs b12369) = true := by
  rw [show mixedCheck b12369 = true from (numericMixedCheck_eq b12369).symm.trans (by decide +kernel : numericMixedCheck b12369 = true), Bool.true_or]

private theorem pass12369 : (mixedCheck b12369 || distinguishes numericPairs b12369 || distinguishes area38Feature b12369) = true := by
  rw [baseline12369, Bool.true_or]

def b12370 : Bucket := ([7919, 403, 1651], [[9, 6, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs12370 : b12370.2.all (fun w => decide (numericShortKey w = b12370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12370 : (mixedCheck b12370 || distinguishes numericPairs b12370) = true := by
  rw [show mixedCheck b12370 = true from (numericMixedCheck_eq b12370).symm.trans (by decide +kernel : numericMixedCheck b12370 = true), Bool.true_or]

private theorem pass12370 : (mixedCheck b12370 || distinguishes numericPairs b12370 || distinguishes area38Feature b12370) = true := by
  rw [baseline12370, Bool.true_or]

def b12371 : Bucket := ([7921, 400, 1634], [[9, 6, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs12371 : b12371.2.all (fun w => decide (numericShortKey w = b12371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12371 : (mixedCheck b12371 || distinguishes numericPairs b12371) = true := by
  rw [show mixedCheck b12371 = true from (numericMixedCheck_eq b12371).symm.trans (by decide +kernel : numericMixedCheck b12371 = true), Bool.true_or]

private theorem pass12371 : (mixedCheck b12371 || distinguishes numericPairs b12371 || distinguishes area38Feature b12371) = true := by
  rw [baseline12371, Bool.true_or]

def b12372 : Bucket := ([7922, 435, 1901], [[12, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12372 : b12372.2.all (fun w => decide (numericShortKey w = b12372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12372 : (mixedCheck b12372 || distinguishes numericPairs b12372) = true := by
  rw [show mixedCheck b12372 = true from (numericMixedCheck_eq b12372).symm.trans (by decide +kernel : numericMixedCheck b12372 = true), Bool.true_or]

private theorem pass12372 : (mixedCheck b12372 || distinguishes numericPairs b12372 || distinguishes area38Feature b12372) = true := by
  rw [baseline12372, Bool.true_or]

def b12373 : Bucket := ([7923, 428, 1827], [[10, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12373 : b12373.2.all (fun w => decide (numericShortKey w = b12373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12373 : (mixedCheck b12373 || distinguishes numericPairs b12373) = true := by
  rw [show mixedCheck b12373 = true from (numericMixedCheck_eq b12373).symm.trans (by decide +kernel : numericMixedCheck b12373 = true), Bool.true_or]

private theorem pass12373 : (mixedCheck b12373 || distinguishes numericPairs b12373 || distinguishes area38Feature b12373) = true := by
  rw [baseline12373, Bool.true_or]

def b12374 : Bucket := ([7925, 419, 1761], [[10, 9, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12374 : b12374.2.all (fun w => decide (numericShortKey w = b12374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12374 : (mixedCheck b12374 || distinguishes numericPairs b12374) = true := by
  rw [show mixedCheck b12374 = true from (numericMixedCheck_eq b12374).symm.trans (by decide +kernel : numericMixedCheck b12374 = true), Bool.true_or]

private theorem pass12374 : (mixedCheck b12374 || distinguishes numericPairs b12374 || distinguishes area38Feature b12374) = true := by
  rw [baseline12374, Bool.true_or]

def b12375 : Bucket := ([7926, 412, 1734], [[9, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12375 : b12375.2.all (fun w => decide (numericShortKey w = b12375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12375 : (mixedCheck b12375 || distinguishes numericPairs b12375) = true := by
  rw [show mixedCheck b12375 = true from (numericMixedCheck_eq b12375).symm.trans (by decide +kernel : numericMixedCheck b12375 = true), Bool.true_or]

private theorem pass12375 : (mixedCheck b12375 || distinguishes numericPairs b12375 || distinguishes area38Feature b12375) = true := by
  rw [baseline12375, Bool.true_or]

def b12376 : Bucket := ([7928, 397, 1620], [[9, 7, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs12376 : b12376.2.all (fun w => decide (numericShortKey w = b12376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12376 : (mixedCheck b12376 || distinguishes numericPairs b12376) = true := by
  rw [show mixedCheck b12376 = true from (numericMixedCheck_eq b12376).symm.trans (by decide +kernel : numericMixedCheck b12376 = true), Bool.true_or]

private theorem pass12376 : (mixedCheck b12376 || distinguishes numericPairs b12376 || distinguishes area38Feature b12376) = true := by
  rw [baseline12376, Bool.true_or]

def b12377 : Bucket := ([7929, 412, 1714], [[8, 7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12377 : b12377.2.all (fun w => decide (numericShortKey w = b12377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12377 : (mixedCheck b12377 || distinguishes numericPairs b12377) = true := by
  rw [show mixedCheck b12377 = true from (numericMixedCheck_eq b12377).symm.trans (by decide +kernel : numericMixedCheck b12377 = true), Bool.true_or]

private theorem pass12377 : (mixedCheck b12377 || distinguishes numericPairs b12377 || distinguishes area38Feature b12377) = true := by
  rw [baseline12377, Bool.true_or]

def b12378 : Bucket := ([7931, 397, 1625], [[9, 6, 6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs12378 : b12378.2.all (fun w => decide (numericShortKey w = b12378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12378 : (mixedCheck b12378 || distinguishes numericPairs b12378) = true := by
  rw [show mixedCheck b12378 = true from (numericMixedCheck_eq b12378).symm.trans (by decide +kernel : numericMixedCheck b12378 = true), Bool.true_or]

private theorem pass12378 : (mixedCheck b12378 || distinguishes numericPairs b12378 || distinguishes area38Feature b12378) = true := by
  rw [baseline12378, Bool.true_or]

def b12379 : Bucket := ([7931, 416, 1758], [[10, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12379 : b12379.2.all (fun w => decide (numericShortKey w = b12379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12379 : (mixedCheck b12379 || distinguishes numericPairs b12379) = true := by
  rw [show mixedCheck b12379 = true from (numericMixedCheck_eq b12379).symm.trans (by decide +kernel : numericMixedCheck b12379 = true), Bool.true_or]

private theorem pass12379 : (mixedCheck b12379 || distinguishes numericPairs b12379 || distinguishes area38Feature b12379) = true := by
  rw [baseline12379, Bool.true_or]

def b12380 : Bucket := ([7932, 407, 1681], [[9, 8, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12380 : b12380.2.all (fun w => decide (numericShortKey w = b12380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12380 : (mixedCheck b12380 || distinguishes numericPairs b12380) = true := by
  rw [show mixedCheck b12380 = true from (numericMixedCheck_eq b12380).symm.trans (by decide +kernel : numericMixedCheck b12380 = true), Bool.true_or]

private theorem pass12380 : (mixedCheck b12380 || distinguishes numericPairs b12380 || distinguishes area38Feature b12380) = true := by
  rw [baseline12380, Bool.true_or]

def b12381 : Bucket := ([7934, 401, 1639], [[8, 7, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12381 : b12381.2.all (fun w => decide (numericShortKey w = b12381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12381 : (mixedCheck b12381 || distinguishes numericPairs b12381) = true := by
  rw [show mixedCheck b12381 = true from (numericMixedCheck_eq b12381).symm.trans (by decide +kernel : numericMixedCheck b12381 = true), Bool.true_or]

private theorem pass12381 : (mixedCheck b12381 || distinguishes numericPairs b12381 || distinguishes area38Feature b12381) = true := by
  rw [baseline12381, Bool.true_or]

def b12382 : Bucket := ([7935, 413, 1726], [[9, 8, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12382 : b12382.2.all (fun w => decide (numericShortKey w = b12382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12382 : (mixedCheck b12382 || distinguishes numericPairs b12382) = true := by
  rw [show mixedCheck b12382 = true from (numericMixedCheck_eq b12382).symm.trans (by decide +kernel : numericMixedCheck b12382 = true), Bool.true_or]

private theorem pass12382 : (mixedCheck b12382 || distinguishes numericPairs b12382 || distinguishes area38Feature b12382) = true := by
  rw [baseline12382, Bool.true_or]

def b12383 : Bucket := ([7936, 416, 1774], [[10, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12383 : b12383.2.all (fun w => decide (numericShortKey w = b12383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12383 : (mixedCheck b12383 || distinguishes numericPairs b12383) = true := by
  rw [show mixedCheck b12383 = true from (numericMixedCheck_eq b12383).symm.trans (by decide +kernel : numericMixedCheck b12383 = true), Bool.true_or]

private theorem pass12383 : (mixedCheck b12383 || distinguishes numericPairs b12383 || distinguishes area38Feature b12383) = true := by
  rw [baseline12383, Bool.true_or]

def b12384 : Bucket := ([7937, 401, 1657], [[10, 6, 5, 4, 4, 4, 2, 1, 1, 1], [10, 7, 6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs12384 : b12384.2.all (fun w => decide (numericShortKey w = b12384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12384 : (mixedCheck b12384 || distinguishes numericPairs b12384) = true := by
  rw [show mixedCheck b12384 = true from (numericMixedCheck_eq b12384).symm.trans (by decide +kernel : numericMixedCheck b12384 = true), Bool.true_or]

private theorem pass12384 : (mixedCheck b12384 || distinguishes numericPairs b12384 || distinguishes area38Feature b12384) = true := by
  rw [baseline12384, Bool.true_or]

def b12385 : Bucket := ([7937, 409, 1713], [[8, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12385 : b12385.2.all (fun w => decide (numericShortKey w = b12385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12385 : (mixedCheck b12385 || distinguishes numericPairs b12385) = true := by
  rw [show mixedCheck b12385 = true from (numericMixedCheck_eq b12385).symm.trans (by decide +kernel : numericMixedCheck b12385 = true), Bool.true_or]

private theorem pass12385 : (mixedCheck b12385 || distinguishes numericPairs b12385 || distinguishes area38Feature b12385) = true := by
  rw [baseline12385, Bool.true_or]

def b12386 : Bucket := ([7938, 412, 1730], [[10, 8, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12386 : b12386.2.all (fun w => decide (numericShortKey w = b12386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12386 : (mixedCheck b12386 || distinguishes numericPairs b12386) = true := by
  rw [show mixedCheck b12386 = true from (numericMixedCheck_eq b12386).symm.trans (by decide +kernel : numericMixedCheck b12386 = true), Bool.true_or]

private theorem pass12386 : (mixedCheck b12386 || distinguishes numericPairs b12386 || distinguishes area38Feature b12386) = true := by
  rw [baseline12386, Bool.true_or]

def b12387 : Bucket := ([7940, 397, 1617], [[8, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12387 : b12387.2.all (fun w => decide (numericShortKey w = b12387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12387 : (mixedCheck b12387 || distinguishes numericPairs b12387) = true := by
  rw [show mixedCheck b12387 = true from (numericMixedCheck_eq b12387).symm.trans (by decide +kernel : numericMixedCheck b12387 = true), Bool.true_or]

private theorem pass12387 : (mixedCheck b12387 || distinguishes numericPairs b12387 || distinguishes area38Feature b12387) = true := by
  rw [baseline12387, Bool.true_or]

def b12388 : Bucket := ([7942, 404, 1679], [[9, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12388 : b12388.2.all (fun w => decide (numericShortKey w = b12388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12388 : (mixedCheck b12388 || distinguishes numericPairs b12388) = true := by
  rw [show mixedCheck b12388 = true from (numericMixedCheck_eq b12388).symm.trans (by decide +kernel : numericMixedCheck b12388 = true), Bool.true_or]

private theorem pass12388 : (mixedCheck b12388 || distinguishes numericPairs b12388 || distinguishes area38Feature b12388) = true := by
  rw [baseline12388, Bool.true_or]

def b12389 : Bucket := ([7942, 419, 1786], [[11, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12389 : b12389.2.all (fun w => decide (numericShortKey w = b12389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12389 : (mixedCheck b12389 || distinguishes numericPairs b12389) = true := by
  rw [show mixedCheck b12389 = true from (numericMixedCheck_eq b12389).symm.trans (by decide +kernel : numericMixedCheck b12389 = true), Bool.true_or]

private theorem pass12389 : (mixedCheck b12389 || distinguishes numericPairs b12389 || distinguishes area38Feature b12389) = true := by
  rw [baseline12389, Bool.true_or]

def b12390 : Bucket := ([7943, 406, 1691], [[9, 7, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12390 : b12390.2.all (fun w => decide (numericShortKey w = b12390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12390 : (mixedCheck b12390 || distinguishes numericPairs b12390) = true := by
  rw [show mixedCheck b12390 = true from (numericMixedCheck_eq b12390).symm.trans (by decide +kernel : numericMixedCheck b12390 = true), Bool.true_or]

private theorem pass12390 : (mixedCheck b12390 || distinguishes numericPairs b12390 || distinguishes area38Feature b12390) = true := by
  rw [baseline12390, Bool.true_or]

def b12391 : Bucket := ([7947, 417, 1757], [[10, 9, 6, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12391 : b12391.2.all (fun w => decide (numericShortKey w = b12391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12391 : (mixedCheck b12391 || distinguishes numericPairs b12391) = true := by
  rw [show mixedCheck b12391 = true from (numericMixedCheck_eq b12391).symm.trans (by decide +kernel : numericMixedCheck b12391 = true), Bool.true_or]

private theorem pass12391 : (mixedCheck b12391 || distinguishes numericPairs b12391 || distinguishes area38Feature b12391) = true := by
  rw [baseline12391, Bool.true_or]

def b12392 : Bucket := ([7947, 417, 1771], [[11, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12392 : b12392.2.all (fun w => decide (numericShortKey w = b12392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12392 : (mixedCheck b12392 || distinguishes numericPairs b12392) = true := by
  rw [show mixedCheck b12392 = true from (numericMixedCheck_eq b12392).symm.trans (by decide +kernel : numericMixedCheck b12392 = true), Bool.true_or]

private theorem pass12392 : (mixedCheck b12392 || distinguishes numericPairs b12392 || distinguishes area38Feature b12392) = true := by
  rw [baseline12392, Bool.true_or]

def b12393 : Bucket := ([7948, 421, 1816], [[10, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12393 : b12393.2.all (fun w => decide (numericShortKey w = b12393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12393 : (mixedCheck b12393 || distinguishes numericPairs b12393) = true := by
  rw [show mixedCheck b12393 = true from (numericMixedCheck_eq b12393).symm.trans (by decide +kernel : numericMixedCheck b12393 = true), Bool.true_or]

private theorem pass12393 : (mixedCheck b12393 || distinguishes numericPairs b12393 || distinguishes area38Feature b12393) = true := by
  rw [baseline12393, Bool.true_or]

def b12394 : Bucket := ([7948, 426, 1828], [[11, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12394 : b12394.2.all (fun w => decide (numericShortKey w = b12394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12394 : (mixedCheck b12394 || distinguishes numericPairs b12394) = true := by
  rw [show mixedCheck b12394 = true from (numericMixedCheck_eq b12394).symm.trans (by decide +kernel : numericMixedCheck b12394 = true), Bool.true_or]

private theorem pass12394 : (mixedCheck b12394 || distinguishes numericPairs b12394 || distinguishes area38Feature b12394) = true := by
  rw [baseline12394, Bool.true_or]

def b12395 : Bucket := ([7949, 429, 1853], [[12, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12395 : b12395.2.all (fun w => decide (numericShortKey w = b12395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12395 : (mixedCheck b12395 || distinguishes numericPairs b12395) = true := by
  rw [show mixedCheck b12395 = true from (numericMixedCheck_eq b12395).symm.trans (by decide +kernel : numericMixedCheck b12395 = true), Bool.true_or]

private theorem pass12395 : (mixedCheck b12395 || distinguishes numericPairs b12395 || distinguishes area38Feature b12395) = true := by
  rw [baseline12395, Bool.true_or]

def b12396 : Bucket := ([7951, 416, 1766], [[10, 8, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12396 : b12396.2.all (fun w => decide (numericShortKey w = b12396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12396 : (mixedCheck b12396 || distinguishes numericPairs b12396) = true := by
  rw [show mixedCheck b12396 = true from (numericMixedCheck_eq b12396).symm.trans (by decide +kernel : numericMixedCheck b12396 = true), Bool.true_or]

private theorem pass12396 : (mixedCheck b12396 || distinguishes numericPairs b12396 || distinguishes area38Feature b12396) = true := by
  rw [baseline12396, Bool.true_or]

def b12397 : Bucket := ([7951, 424, 1805], [[10, 8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12397 : b12397.2.all (fun w => decide (numericShortKey w = b12397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12397 : (mixedCheck b12397 || distinguishes numericPairs b12397) = true := by
  rw [show mixedCheck b12397 = true from (numericMixedCheck_eq b12397).symm.trans (by decide +kernel : numericMixedCheck b12397 = true), Bool.true_or]

private theorem pass12397 : (mixedCheck b12397 || distinguishes numericPairs b12397 || distinguishes area38Feature b12397) = true := by
  rw [baseline12397, Bool.true_or]

def b12398 : Bucket := ([7952, 418, 1789], [[10, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12398 : b12398.2.all (fun w => decide (numericShortKey w = b12398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12398 : (mixedCheck b12398 || distinguishes numericPairs b12398) = true := by
  rw [show mixedCheck b12398 = true from (numericMixedCheck_eq b12398).symm.trans (by decide +kernel : numericMixedCheck b12398 = true), Bool.true_or]

private theorem pass12398 : (mixedCheck b12398 || distinguishes numericPairs b12398 || distinguishes area38Feature b12398) = true := by
  rw [baseline12398, Bool.true_or]

def b12399 : Bucket := ([7954, 429, 1865], [[11, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12399 : b12399.2.all (fun w => decide (numericShortKey w = b12399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12399 : (mixedCheck b12399 || distinguishes numericPairs b12399) = true := by
  rw [show mixedCheck b12399 = true from (numericMixedCheck_eq b12399).symm.trans (by decide +kernel : numericMixedCheck b12399 = true), Bool.true_or]

private theorem pass12399 : (mixedCheck b12399 || distinguishes numericPairs b12399 || distinguishes area38Feature b12399) = true := by
  rw [baseline12399, Bool.true_or]

def b12400 : Bucket := ([7956, 417, 1782], [[10, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12400 : b12400.2.all (fun w => decide (numericShortKey w = b12400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12400 : (mixedCheck b12400 || distinguishes numericPairs b12400) = true := by
  rw [show mixedCheck b12400 = true from (numericMixedCheck_eq b12400).symm.trans (by decide +kernel : numericMixedCheck b12400 = true), Bool.true_or]

private theorem pass12400 : (mixedCheck b12400 || distinguishes numericPairs b12400 || distinguishes area38Feature b12400) = true := by
  rw [baseline12400, Bool.true_or]

def b12401 : Bucket := ([7956, 420, 1800], [[10, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12401 : b12401.2.all (fun w => decide (numericShortKey w = b12401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12401 : (mixedCheck b12401 || distinguishes numericPairs b12401) = true := by
  rw [show mixedCheck b12401 = true from (numericMixedCheck_eq b12401).symm.trans (by decide +kernel : numericMixedCheck b12401 = true), Bool.true_or]

private theorem pass12401 : (mixedCheck b12401 || distinguishes numericPairs b12401 || distinguishes area38Feature b12401) = true := by
  rw [baseline12401, Bool.true_or]

def b12402 : Bucket := ([7957, 427, 1844], [[10, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12402 : b12402.2.all (fun w => decide (numericShortKey w = b12402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12402 : (mixedCheck b12402 || distinguishes numericPairs b12402) = true := by
  rw [show mixedCheck b12402 = true from (numericMixedCheck_eq b12402).symm.trans (by decide +kernel : numericMixedCheck b12402 = true), Bool.true_or]

private theorem pass12402 : (mixedCheck b12402 || distinguishes numericPairs b12402 || distinguishes area38Feature b12402) = true := by
  rw [baseline12402, Bool.true_or]

def b12403 : Bucket := ([7959, 412, 1719], [[8, 7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12403 : b12403.2.all (fun w => decide (numericShortKey w = b12403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12403 : (mixedCheck b12403 || distinguishes numericPairs b12403) = true := by
  rw [show mixedCheck b12403 = true from (numericMixedCheck_eq b12403).symm.trans (by decide +kernel : numericMixedCheck b12403 = true), Bool.true_or]

private theorem pass12403 : (mixedCheck b12403 || distinguishes numericPairs b12403 || distinguishes area38Feature b12403) = true := by
  rw [baseline12403, Bool.true_or]

def b12404 : Bucket := ([7961, 432, 1891], [[11, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12404 : b12404.2.all (fun w => decide (numericShortKey w = b12404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12404 : (mixedCheck b12404 || distinguishes numericPairs b12404) = true := by
  rw [show mixedCheck b12404 = true from (numericMixedCheck_eq b12404).symm.trans (by decide +kernel : numericMixedCheck b12404 = true), Bool.true_or]

private theorem pass12404 : (mixedCheck b12404 || distinguishes numericPairs b12404 || distinguishes area38Feature b12404) = true := by
  rw [baseline12404, Bool.true_or]

def b12405 : Bucket := ([7964, 403, 1648], [[8, 7, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12405 : b12405.2.all (fun w => decide (numericShortKey w = b12405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12405 : (mixedCheck b12405 || distinguishes numericPairs b12405) = true := by
  rw [show mixedCheck b12405 = true from (numericMixedCheck_eq b12405).symm.trans (by decide +kernel : numericMixedCheck b12405 = true), Bool.true_or]

private theorem pass12405 : (mixedCheck b12405 || distinguishes numericPairs b12405 || distinguishes area38Feature b12405) = true := by
  rw [baseline12405, Bool.true_or]

def b12406 : Bucket := ([7964, 417, 1772], [[10, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12406 : b12406.2.all (fun w => decide (numericShortKey w = b12406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12406 : (mixedCheck b12406 || distinguishes numericPairs b12406) = true := by
  rw [show mixedCheck b12406 = true from (numericMixedCheck_eq b12406).symm.trans (by decide +kernel : numericMixedCheck b12406 = true), Bool.true_or]

private theorem pass12406 : (mixedCheck b12406 || distinguishes numericPairs b12406 || distinguishes area38Feature b12406) = true := by
  rw [baseline12406, Bool.true_or]

def b12407 : Bucket := ([7966, 406, 1690], [[10, 6, 6, 4, 3, 3, 3, 1, 1, 1], [10, 7, 7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12407 : b12407.2.all (fun w => decide (numericShortKey w = b12407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12407 : (mixedCheck b12407 || distinguishes numericPairs b12407) = true := by
  rw [show mixedCheck b12407 = true from (numericMixedCheck_eq b12407).symm.trans (by decide +kernel : numericMixedCheck b12407 = true), Bool.true_or]

private theorem pass12407 : (mixedCheck b12407 || distinguishes numericPairs b12407 || distinguishes area38Feature b12407) = true := by
  rw [baseline12407, Bool.true_or]

def b12408 : Bucket := ([7973, 414, 1738], [[9, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12408 : b12408.2.all (fun w => decide (numericShortKey w = b12408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12408 : (mixedCheck b12408 || distinguishes numericPairs b12408) = true := by
  rw [show mixedCheck b12408 = true from (numericMixedCheck_eq b12408).symm.trans (by decide +kernel : numericMixedCheck b12408 = true), Bool.true_or]

private theorem pass12408 : (mixedCheck b12408 || distinguishes numericPairs b12408 || distinguishes area38Feature b12408) = true := by
  rw [baseline12408, Bool.true_or]

def b12409 : Bucket := ([7973, 426, 1844], [[11, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12409 : b12409.2.all (fun w => decide (numericShortKey w = b12409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12409 : (mixedCheck b12409 || distinguishes numericPairs b12409) = true := by
  rw [show mixedCheck b12409 = true from (numericMixedCheck_eq b12409).symm.trans (by decide +kernel : numericMixedCheck b12409 = true), Bool.true_or]

private theorem pass12409 : (mixedCheck b12409 || distinguishes numericPairs b12409 || distinguishes area38Feature b12409) = true := by
  rw [baseline12409, Bool.true_or]

def b12410 : Bucket := ([7974, 428, 1858], [[12, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12410 : b12410.2.all (fun w => decide (numericShortKey w = b12410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12410 : (mixedCheck b12410 || distinguishes numericPairs b12410) = true := by
  rw [show mixedCheck b12410 = true from (numericMixedCheck_eq b12410).symm.trans (by decide +kernel : numericMixedCheck b12410 = true), Bool.true_or]

private theorem pass12410 : (mixedCheck b12410 || distinguishes numericPairs b12410 || distinguishes area38Feature b12410) = true := by
  rw [baseline12410, Bool.true_or]

def b12411 : Bucket := ([7975, 412, 1725], [[9, 8, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12411 : b12411.2.all (fun w => decide (numericShortKey w = b12411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12411 : (mixedCheck b12411 || distinguishes numericPairs b12411) = true := by
  rw [show mixedCheck b12411 = true from (numericMixedCheck_eq b12411).symm.trans (by decide +kernel : numericMixedCheck b12411 = true), Bool.true_or]

private theorem pass12411 : (mixedCheck b12411 || distinguishes numericPairs b12411 || distinguishes area38Feature b12411) = true := by
  rw [baseline12411, Bool.true_or]

def b12412 : Bucket := ([7976, 401, 1642], [[8, 7, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12412 : b12412.2.all (fun w => decide (numericShortKey w = b12412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12412 : (mixedCheck b12412 || distinguishes numericPairs b12412) = true := by
  rw [show mixedCheck b12412 = true from (numericMixedCheck_eq b12412).symm.trans (by decide +kernel : numericMixedCheck b12412 = true), Bool.true_or]

private theorem pass12412 : (mixedCheck b12412 || distinguishes numericPairs b12412 || distinguishes area38Feature b12412) = true := by
  rw [baseline12412, Bool.true_or]

def b12413 : Bucket := ([7977, 410, 1706], [[8, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12413 : b12413.2.all (fun w => decide (numericShortKey w = b12413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12413 : (mixedCheck b12413 || distinguishes numericPairs b12413) = true := by
  rw [show mixedCheck b12413 = true from (numericMixedCheck_eq b12413).symm.trans (by decide +kernel : numericMixedCheck b12413 = true), Bool.true_or]

private theorem pass12413 : (mixedCheck b12413 || distinguishes numericPairs b12413 || distinguishes area38Feature b12413) = true := by
  rw [baseline12413, Bool.true_or]

def b12414 : Bucket := ([7983, 431, 1873], [[11, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12414 : b12414.2.all (fun w => decide (numericShortKey w = b12414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12414 : (mixedCheck b12414 || distinguishes numericPairs b12414) = true := by
  rw [show mixedCheck b12414 = true from (numericMixedCheck_eq b12414).symm.trans (by decide +kernel : numericMixedCheck b12414 = true), Bool.true_or]

private theorem pass12414 : (mixedCheck b12414 || distinguishes numericPairs b12414 || distinguishes area38Feature b12414) = true := by
  rw [baseline12414, Bool.true_or]

def b12415 : Bucket := ([7984, 407, 1679], [[8, 7, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12415 : b12415.2.all (fun w => decide (numericShortKey w = b12415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12415 : (mixedCheck b12415 || distinguishes numericPairs b12415) = true := by
  rw [show mixedCheck b12415 = true from (numericMixedCheck_eq b12415).symm.trans (by decide +kernel : numericMixedCheck b12415 = true), Bool.true_or]

private theorem pass12415 : (mixedCheck b12415 || distinguishes numericPairs b12415 || distinguishes area38Feature b12415) = true := by
  rw [baseline12415, Bool.true_or]

def chunk96 : List Bucket := [b12288, b12289, b12290, b12291, b12292, b12293, b12294, b12295, b12296, b12297, b12298, b12299, b12300, b12301, b12302, b12303, b12304, b12305, b12306, b12307, b12308, b12309, b12310, b12311, b12312, b12313, b12314, b12315, b12316, b12317, b12318, b12319, b12320, b12321, b12322, b12323, b12324, b12325, b12326, b12327, b12328, b12329, b12330, b12331, b12332, b12333, b12334, b12335, b12336, b12337, b12338, b12339, b12340, b12341, b12342, b12343, b12344, b12345, b12346, b12347, b12348, b12349, b12350, b12351, b12352, b12353, b12354, b12355, b12356, b12357, b12358, b12359, b12360, b12361, b12362, b12363, b12364, b12365, b12366, b12367, b12368, b12369, b12370, b12371, b12372, b12373, b12374, b12375, b12376, b12377, b12378, b12379, b12380, b12381, b12382, b12383, b12384, b12385, b12386, b12387, b12388, b12389, b12390, b12391, b12392, b12393, b12394, b12395, b12396, b12397, b12398, b12399, b12400, b12401, b12402, b12403, b12404, b12405, b12406, b12407, b12408, b12409, b12410, b12411, b12412, b12413, b12414, b12415]

theorem chunk96_checks : chunk96.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk96, List.all_cons, List.all_nil, Bool.true_and, pass12288, pass12289, pass12290, pass12291, pass12292, pass12293, pass12294, pass12295, pass12296, pass12297, pass12298, pass12299, pass12300, pass12301, pass12302, pass12303, pass12304, pass12305, pass12306, pass12307, pass12308, pass12309, pass12310, pass12311, pass12312, pass12313, pass12314, pass12315, pass12316, pass12317, pass12318, pass12319, pass12320, pass12321, pass12322, pass12323, pass12324, pass12325, pass12326, pass12327, pass12328, pass12329, pass12330, pass12331, pass12332, pass12333, pass12334, pass12335, pass12336, pass12337, pass12338, pass12339, pass12340, pass12341, pass12342, pass12343, pass12344, pass12345, pass12346, pass12347, pass12348, pass12349, pass12350, pass12351, pass12352, pass12353, pass12354, pass12355, pass12356, pass12357, pass12358, pass12359, pass12360, pass12361, pass12362, pass12363, pass12364, pass12365, pass12366, pass12367, pass12368, pass12369, pass12370, pass12371, pass12372, pass12373, pass12374, pass12375, pass12376, pass12377, pass12378, pass12379, pass12380, pass12381, pass12382, pass12383, pass12384, pass12385, pass12386, pass12387, pass12388, pass12389, pass12390, pass12391, pass12392, pass12393, pass12394, pass12395, pass12396, pass12397, pass12398, pass12399, pass12400, pass12401, pass12402, pass12403, pass12404, pass12405, pass12406, pass12407, pass12408, pass12409, pass12410, pass12411, pass12412, pass12413, pass12414, pass12415]

theorem chunk96_keys : chunk96.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk96, List.all_cons, List.all_nil, Bool.true_and, hs12288, hs12289, hs12290, hs12291, hs12292, hs12293, hs12294, hs12295, hs12296, hs12297, hs12298, hs12299, hs12300, hs12301, hs12302, hs12303, hs12304, hs12305, hs12306, hs12307, hs12308, hs12309, hs12310, hs12311, hs12312, hs12313, hs12314, hs12315, hs12316, hs12317, hs12318, hs12319, hs12320, hs12321, hs12322, hs12323, hs12324, hs12325, hs12326, hs12327, hs12328, hs12329, hs12330, hs12331, hs12332, hs12333, hs12334, hs12335, hs12336, hs12337, hs12338, hs12339, hs12340, hs12341, hs12342, hs12343, hs12344, hs12345, hs12346, hs12347, hs12348, hs12349, hs12350, hs12351, hs12352, hs12353, hs12354, hs12355, hs12356, hs12357, hs12358, hs12359, hs12360, hs12361, hs12362, hs12363, hs12364, hs12365, hs12366, hs12367, hs12368, hs12369, hs12370, hs12371, hs12372, hs12373, hs12374, hs12375, hs12376, hs12377, hs12378, hs12379, hs12380, hs12381, hs12382, hs12383, hs12384, hs12385, hs12386, hs12387, hs12388, hs12389, hs12390, hs12391, hs12392, hs12393, hs12394, hs12395, hs12396, hs12397, hs12398, hs12399, hs12400, hs12401, hs12402, hs12403, hs12404, hs12405, hs12406, hs12407, hs12408, hs12409, hs12410, hs12411, hs12412, hs12413, hs12414, hs12415]

end AllDiagrams.NumericCompact38
