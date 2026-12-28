import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11264 : Bucket := ([6979, 412, 1706], [[9, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11264 : b11264.2.all (fun w => decide (numericShortKey w = b11264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11264 : (mixedCheck b11264 || distinguishes numericPairs b11264) = true := by
  rw [show mixedCheck b11264 = true from (numericMixedCheck_eq b11264).symm.trans (by decide +kernel : numericMixedCheck b11264 = true), Bool.true_or]

private theorem pass11264 : (mixedCheck b11264 || distinguishes numericPairs b11264 || distinguishes area38Feature b11264) = true := by
  rw [baseline11264, Bool.true_or]

def b11265 : Bucket := ([6980, 399, 1576], [[9, 8, 5, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 3, 2, 2, 2, 1]])

private theorem hs11265 : b11265.2.all (fun w => decide (numericShortKey w = b11265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11265 : (mixedCheck b11265 || distinguishes numericPairs b11265) = true := by
  rw [show mixedCheck b11265 = true from (numericMixedCheck_eq b11265).symm.trans (by decide +kernel : numericMixedCheck b11265 = true), Bool.true_or]

private theorem pass11265 : (mixedCheck b11265 || distinguishes numericPairs b11265 || distinguishes area38Feature b11265) = true := by
  rw [baseline11265, Bool.true_or]

def b11266 : Bucket := ([6980, 405, 1637], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11266 : b11266.2.all (fun w => decide (numericShortKey w = b11266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11266 : (mixedCheck b11266 || distinguishes numericPairs b11266) = true := by
  rw [show mixedCheck b11266 = true from (numericMixedCheck_eq b11266).symm.trans (by decide +kernel : numericMixedCheck b11266 = true), Bool.true_or]

private theorem pass11266 : (mixedCheck b11266 || distinguishes numericPairs b11266 || distinguishes area38Feature b11266) = true := by
  rw [baseline11266, Bool.true_or]

def b11267 : Bucket := ([6981, 413, 1689], [[8, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11267 : b11267.2.all (fun w => decide (numericShortKey w = b11267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11267 : (mixedCheck b11267 || distinguishes numericPairs b11267) = true := by
  rw [show mixedCheck b11267 = true from (numericMixedCheck_eq b11267).symm.trans (by decide +kernel : numericMixedCheck b11267 = true), Bool.true_or]

private theorem pass11267 : (mixedCheck b11267 || distinguishes numericPairs b11267 || distinguishes area38Feature b11267) = true := by
  rw [baseline11267, Bool.true_or]

def b11268 : Bucket := ([6981, 422, 1785], [[10, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11268 : b11268.2.all (fun w => decide (numericShortKey w = b11268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11268 : (mixedCheck b11268 || distinguishes numericPairs b11268) = true := by
  rw [show mixedCheck b11268 = true from (numericMixedCheck_eq b11268).symm.trans (by decide +kernel : numericMixedCheck b11268 = true), Bool.true_or]

private theorem pass11268 : (mixedCheck b11268 || distinguishes numericPairs b11268 || distinguishes area38Feature b11268) = true := by
  rw [baseline11268, Bool.true_or]

def b11269 : Bucket := ([6981, 425, 1803], [[10, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11269 : b11269.2.all (fun w => decide (numericShortKey w = b11269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11269 : (mixedCheck b11269 || distinguishes numericPairs b11269) = true := by
  rw [show mixedCheck b11269 = true from (numericMixedCheck_eq b11269).symm.trans (by decide +kernel : numericMixedCheck b11269 = true), Bool.true_or]

private theorem pass11269 : (mixedCheck b11269 || distinguishes numericPairs b11269 || distinguishes area38Feature b11269) = true := by
  rw [baseline11269, Bool.true_or]

def b11270 : Bucket := ([6985, 431, 1846], [[12, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11270 : b11270.2.all (fun w => decide (numericShortKey w = b11270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11270 : (mixedCheck b11270 || distinguishes numericPairs b11270) = true := by
  rw [show mixedCheck b11270 = true from (numericMixedCheck_eq b11270).symm.trans (by decide +kernel : numericMixedCheck b11270 = true), Bool.true_or]

private theorem pass11270 : (mixedCheck b11270 || distinguishes numericPairs b11270 || distinguishes area38Feature b11270) = true := by
  rw [baseline11270, Bool.true_or]

def b11271 : Bucket := ([6986, 405, 1631], [[8, 8, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11271 : b11271.2.all (fun w => decide (numericShortKey w = b11271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11271 : (mixedCheck b11271 || distinguishes numericPairs b11271) = true := by
  rw [show mixedCheck b11271 = true from (numericMixedCheck_eq b11271).symm.trans (by decide +kernel : numericMixedCheck b11271 = true), Bool.true_or]

private theorem pass11271 : (mixedCheck b11271 || distinguishes numericPairs b11271 || distinguishes area38Feature b11271) = true := by
  rw [baseline11271, Bool.true_or]

def b11272 : Bucket := ([6986, 412, 1690], [[9, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11272 : b11272.2.all (fun w => decide (numericShortKey w = b11272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11272 : (mixedCheck b11272 || distinguishes numericPairs b11272) = true := by
  rw [show mixedCheck b11272 = true from (numericMixedCheck_eq b11272).symm.trans (by decide +kernel : numericMixedCheck b11272 = true), Bool.true_or]

private theorem pass11272 : (mixedCheck b11272 || distinguishes numericPairs b11272 || distinguishes area38Feature b11272) = true := by
  rw [baseline11272, Bool.true_or]

def b11273 : Bucket := ([6987, 403, 1629], [[8, 7, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11273 : b11273.2.all (fun w => decide (numericShortKey w = b11273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11273 : (mixedCheck b11273 || distinguishes numericPairs b11273) = true := by
  rw [show mixedCheck b11273 = true from (numericMixedCheck_eq b11273).symm.trans (by decide +kernel : numericMixedCheck b11273 = true), Bool.true_or]

private theorem pass11273 : (mixedCheck b11273 || distinguishes numericPairs b11273 || distinguishes area38Feature b11273) = true := by
  rw [baseline11273, Bool.true_or]

def b11274 : Bucket := ([6989, 408, 1659], [[8, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11274 : b11274.2.all (fun w => decide (numericShortKey w = b11274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11274 : (mixedCheck b11274 || distinguishes numericPairs b11274) = true := by
  rw [show mixedCheck b11274 = true from (numericMixedCheck_eq b11274).symm.trans (by decide +kernel : numericMixedCheck b11274 = true), Bool.true_or]

private theorem pass11274 : (mixedCheck b11274 || distinguishes numericPairs b11274 || distinguishes area38Feature b11274) = true := by
  rw [baseline11274, Bool.true_or]

def b11275 : Bucket := ([6989, 422, 1781], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11275 : b11275.2.all (fun w => decide (numericShortKey w = b11275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11275 : (mixedCheck b11275 || distinguishes numericPairs b11275) = true := by
  rw [show mixedCheck b11275 = true from (numericMixedCheck_eq b11275).symm.trans (by decide +kernel : numericMixedCheck b11275 = true), Bool.true_or]

private theorem pass11275 : (mixedCheck b11275 || distinguishes numericPairs b11275 || distinguishes area38Feature b11275) = true := by
  rw [baseline11275, Bool.true_or]

def b11276 : Bucket := ([6989, 428, 1799], [[12, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11276 : b11276.2.all (fun w => decide (numericShortKey w = b11276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11276 : (mixedCheck b11276 || distinguishes numericPairs b11276) = true := by
  rw [show mixedCheck b11276 = true from (numericMixedCheck_eq b11276).symm.trans (by decide +kernel : numericMixedCheck b11276 = true), Bool.true_or]

private theorem pass11276 : (mixedCheck b11276 || distinguishes numericPairs b11276 || distinguishes area38Feature b11276) = true := by
  rw [baseline11276, Bool.true_or]

def b11277 : Bucket := ([6990, 408, 1644], [[9, 8, 7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11277 : b11277.2.all (fun w => decide (numericShortKey w = b11277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11277 : (mixedCheck b11277 || distinguishes numericPairs b11277) = true := by
  rw [show mixedCheck b11277 = true from (numericMixedCheck_eq b11277).symm.trans (by decide +kernel : numericMixedCheck b11277 = true), Bool.true_or]

private theorem pass11277 : (mixedCheck b11277 || distinguishes numericPairs b11277 || distinguishes area38Feature b11277) = true := by
  rw [baseline11277, Bool.true_or]

def b11278 : Bucket := ([6991, 395, 1580], [[9, 6, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs11278 : b11278.2.all (fun w => decide (numericShortKey w = b11278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11278 : (mixedCheck b11278 || distinguishes numericPairs b11278) = true := by
  rw [show mixedCheck b11278 = true from (numericMixedCheck_eq b11278).symm.trans (by decide +kernel : numericMixedCheck b11278 = true), Bool.true_or]

private theorem pass11278 : (mixedCheck b11278 || distinguishes numericPairs b11278 || distinguishes area38Feature b11278) = true := by
  rw [baseline11278, Bool.true_or]

def b11279 : Bucket := ([6991, 401, 1606], [[9, 9, 5, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs11279 : b11279.2.all (fun w => decide (numericShortKey w = b11279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11279 : (mixedCheck b11279 || distinguishes numericPairs b11279) = true := by
  rw [show mixedCheck b11279 = true from (numericMixedCheck_eq b11279).symm.trans (by decide +kernel : numericMixedCheck b11279 = true), Bool.true_or]

private theorem pass11279 : (mixedCheck b11279 || distinguishes numericPairs b11279 || distinguishes area38Feature b11279) = true := by
  rw [baseline11279, Bool.true_or]

def b11280 : Bucket := ([6991, 425, 1771], [[10, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11280 : b11280.2.all (fun w => decide (numericShortKey w = b11280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11280 : (mixedCheck b11280 || distinguishes numericPairs b11280) = true := by
  rw [show mixedCheck b11280 = true from (numericMixedCheck_eq b11280).symm.trans (by decide +kernel : numericMixedCheck b11280 = true), Bool.true_or]

private theorem pass11280 : (mixedCheck b11280 || distinguishes numericPairs b11280 || distinguishes area38Feature b11280) = true := by
  rw [baseline11280, Bool.true_or]

def b11281 : Bucket := ([6991, 432, 1852], [[12, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11281 : b11281.2.all (fun w => decide (numericShortKey w = b11281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11281 : (mixedCheck b11281 || distinguishes numericPairs b11281) = true := by
  rw [show mixedCheck b11281 = true from (numericMixedCheck_eq b11281).symm.trans (by decide +kernel : numericMixedCheck b11281 = true), Bool.true_or]

private theorem pass11281 : (mixedCheck b11281 || distinguishes numericPairs b11281 || distinguishes area38Feature b11281) = true := by
  rw [baseline11281, Bool.true_or]

def b11282 : Bucket := ([6992, 401, 1629], [[8, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11282 : b11282.2.all (fun w => decide (numericShortKey w = b11282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11282 : (mixedCheck b11282 || distinguishes numericPairs b11282) = true := by
  rw [show mixedCheck b11282 = true from (numericMixedCheck_eq b11282).symm.trans (by decide +kernel : numericMixedCheck b11282 = true), Bool.true_or]

private theorem pass11282 : (mixedCheck b11282 || distinguishes numericPairs b11282 || distinguishes area38Feature b11282) = true := by
  rw [baseline11282, Bool.true_or]

def b11283 : Bucket := ([6992, 417, 1713], [[8, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11283 : b11283.2.all (fun w => decide (numericShortKey w = b11283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11283 : (mixedCheck b11283 || distinguishes numericPairs b11283) = true := by
  rw [show mixedCheck b11283 = true from (numericMixedCheck_eq b11283).symm.trans (by decide +kernel : numericMixedCheck b11283 = true), Bool.true_or]

private theorem pass11283 : (mixedCheck b11283 || distinguishes numericPairs b11283 || distinguishes area38Feature b11283) = true := by
  rw [baseline11283, Bool.true_or]

def b11284 : Bucket := ([6993, 393, 1537], [[8, 7, 7, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs11284 : b11284.2.all (fun w => decide (numericShortKey w = b11284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11284 : (mixedCheck b11284 || distinguishes numericPairs b11284) = true := by
  rw [show mixedCheck b11284 = true from (numericMixedCheck_eq b11284).symm.trans (by decide +kernel : numericMixedCheck b11284 = true), Bool.true_or]

private theorem pass11284 : (mixedCheck b11284 || distinguishes numericPairs b11284 || distinguishes area38Feature b11284) = true := by
  rw [baseline11284, Bool.true_or]

def b11285 : Bucket := ([6993, 424, 1808], [[11, 7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11285 : b11285.2.all (fun w => decide (numericShortKey w = b11285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11285 : (mixedCheck b11285 || distinguishes numericPairs b11285) = true := by
  rw [show mixedCheck b11285 = true from (numericMixedCheck_eq b11285).symm.trans (by decide +kernel : numericMixedCheck b11285 = true), Bool.true_or]

private theorem pass11285 : (mixedCheck b11285 || distinguishes numericPairs b11285 || distinguishes area38Feature b11285) = true := by
  rw [baseline11285, Bool.true_or]

def b11286 : Bucket := ([6994, 388, 1520], [[8, 7, 6, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs11286 : b11286.2.all (fun w => decide (numericShortKey w = b11286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11286 : (mixedCheck b11286 || distinguishes numericPairs b11286) = true := by
  rw [show mixedCheck b11286 = true from (numericMixedCheck_eq b11286).symm.trans (by decide +kernel : numericMixedCheck b11286 = true), Bool.true_or]

private theorem pass11286 : (mixedCheck b11286 || distinguishes numericPairs b11286 || distinguishes area38Feature b11286) = true := by
  rw [baseline11286, Bool.true_or]

def b11287 : Bucket := ([6994, 396, 1596], [[8, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11287 : b11287.2.all (fun w => decide (numericShortKey w = b11287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11287 : (mixedCheck b11287 || distinguishes numericPairs b11287) = true := by
  rw [show mixedCheck b11287 = true from (numericMixedCheck_eq b11287).symm.trans (by decide +kernel : numericMixedCheck b11287 = true), Bool.true_or]

private theorem pass11287 : (mixedCheck b11287 || distinguishes numericPairs b11287 || distinguishes area38Feature b11287) = true := by
  rw [baseline11287, Bool.true_or]

def b11288 : Bucket := ([6995, 419, 1742], [[9, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11288 : b11288.2.all (fun w => decide (numericShortKey w = b11288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11288 : (mixedCheck b11288 || distinguishes numericPairs b11288) = true := by
  rw [show mixedCheck b11288 = true from (numericMixedCheck_eq b11288).symm.trans (by decide +kernel : numericMixedCheck b11288 = true), Bool.true_or]

private theorem pass11288 : (mixedCheck b11288 || distinguishes numericPairs b11288 || distinguishes area38Feature b11288) = true := by
  rw [baseline11288, Bool.true_or]

def b11289 : Bucket := ([6995, 433, 1852], [[12, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11289 : b11289.2.all (fun w => decide (numericShortKey w = b11289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11289 : (mixedCheck b11289 || distinguishes numericPairs b11289) = true := by
  rw [show mixedCheck b11289 = true from (numericMixedCheck_eq b11289).symm.trans (by decide +kernel : numericMixedCheck b11289 = true), Bool.true_or]

private theorem pass11289 : (mixedCheck b11289 || distinguishes numericPairs b11289 || distinguishes area38Feature b11289) = true := by
  rw [baseline11289, Bool.true_or]

def b11290 : Bucket := ([6996, 391, 1524], [[9, 7, 7, 4, 3, 3, 3, 1, 1]])

private theorem hs11290 : b11290.2.all (fun w => decide (numericShortKey w = b11290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11290 : (mixedCheck b11290 || distinguishes numericPairs b11290) = true := by
  rw [show mixedCheck b11290 = true from (numericMixedCheck_eq b11290).symm.trans (by decide +kernel : numericMixedCheck b11290 = true), Bool.true_or]

private theorem pass11290 : (mixedCheck b11290 || distinguishes numericPairs b11290 || distinguishes area38Feature b11290) = true := by
  rw [baseline11290, Bool.true_or]

def b11291 : Bucket := ([6996, 406, 1672], [[9, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11291 : b11291.2.all (fun w => decide (numericShortKey w = b11291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11291 : (mixedCheck b11291 || distinguishes numericPairs b11291) = true := by
  rw [show mixedCheck b11291 = true from (numericMixedCheck_eq b11291).symm.trans (by decide +kernel : numericMixedCheck b11291 = true), Bool.true_or]

private theorem pass11291 : (mixedCheck b11291 || distinguishes numericPairs b11291 || distinguishes area38Feature b11291) = true := by
  rw [baseline11291, Bool.true_or]

def b11292 : Bucket := ([6996, 420, 1749], [[9, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11292 : b11292.2.all (fun w => decide (numericShortKey w = b11292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11292 : (mixedCheck b11292 || distinguishes numericPairs b11292) = true := by
  rw [show mixedCheck b11292 = true from (numericMixedCheck_eq b11292).symm.trans (by decide +kernel : numericMixedCheck b11292 = true), Bool.true_or]

private theorem pass11292 : (mixedCheck b11292 || distinguishes numericPairs b11292 || distinguishes area38Feature b11292) = true := by
  rw [baseline11292, Bool.true_or]

def b11293 : Bucket := ([6999, 411, 1681], [[8, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11293 : b11293.2.all (fun w => decide (numericShortKey w = b11293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11293 : (mixedCheck b11293 || distinguishes numericPairs b11293) = true := by
  rw [show mixedCheck b11293 = true from (numericMixedCheck_eq b11293).symm.trans (by decide +kernel : numericMixedCheck b11293 = true), Bool.true_or]

private theorem pass11293 : (mixedCheck b11293 || distinguishes numericPairs b11293 || distinguishes area38Feature b11293) = true := by
  rw [baseline11293, Bool.true_or]

def b11294 : Bucket := ([6999, 421, 1758], [[10, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11294 : b11294.2.all (fun w => decide (numericShortKey w = b11294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11294 : (mixedCheck b11294 || distinguishes numericPairs b11294) = true := by
  rw [show mixedCheck b11294 = true from (numericMixedCheck_eq b11294).symm.trans (by decide +kernel : numericMixedCheck b11294 = true), Bool.true_or]

private theorem pass11294 : (mixedCheck b11294 || distinguishes numericPairs b11294 || distinguishes area38Feature b11294) = true := by
  rw [baseline11294, Bool.true_or]

def b11295 : Bucket := ([7000, 431, 1830], [[12, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11295 : b11295.2.all (fun w => decide (numericShortKey w = b11295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11295 : (mixedCheck b11295 || distinguishes numericPairs b11295) = true := by
  rw [show mixedCheck b11295 = true from (numericMixedCheck_eq b11295).symm.trans (by decide +kernel : numericMixedCheck b11295 = true), Bool.true_or]

private theorem pass11295 : (mixedCheck b11295 || distinguishes numericPairs b11295 || distinguishes area38Feature b11295) = true := by
  rw [baseline11295, Bool.true_or]

def b11296 : Bucket := ([7001, 393, 1567], [[9, 7, 6, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs11296 : b11296.2.all (fun w => decide (numericShortKey w = b11296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11296 : (mixedCheck b11296 || distinguishes numericPairs b11296) = true := by
  rw [show mixedCheck b11296 = true from (numericMixedCheck_eq b11296).symm.trans (by decide +kernel : numericMixedCheck b11296 = true), Bool.true_or]

private theorem pass11296 : (mixedCheck b11296 || distinguishes numericPairs b11296 || distinguishes area38Feature b11296) = true := by
  rw [baseline11296, Bool.true_or]

def b11297 : Bucket := ([7001, 394, 1554], [[9, 8, 8, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs11297 : b11297.2.all (fun w => decide (numericShortKey w = b11297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11297 : (mixedCheck b11297 || distinguishes numericPairs b11297) = true := by
  rw [show mixedCheck b11297 = true from (numericMixedCheck_eq b11297).symm.trans (by decide +kernel : numericMixedCheck b11297 = true), Bool.true_or]

private theorem pass11297 : (mixedCheck b11297 || distinguishes numericPairs b11297 || distinguishes area38Feature b11297) = true := by
  rw [baseline11297, Bool.true_or]

def b11298 : Bucket := ([7001, 395, 1559], [[7, 6, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11298 : b11298.2.all (fun w => decide (numericShortKey w = b11298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11298 : (mixedCheck b11298 || distinguishes numericPairs b11298) = true := by
  rw [show mixedCheck b11298 = true from (numericMixedCheck_eq b11298).symm.trans (by decide +kernel : numericMixedCheck b11298 = true), Bool.true_or]

private theorem pass11298 : (mixedCheck b11298 || distinguishes numericPairs b11298 || distinguishes area38Feature b11298) = true := by
  rw [baseline11298, Bool.true_or]

def b11299 : Bucket := ([7001, 423, 1795], [[12, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11299 : b11299.2.all (fun w => decide (numericShortKey w = b11299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11299 : (mixedCheck b11299 || distinguishes numericPairs b11299) = true := by
  rw [show mixedCheck b11299 = true from (numericMixedCheck_eq b11299).symm.trans (by decide +kernel : numericMixedCheck b11299 = true), Bool.true_or]

private theorem pass11299 : (mixedCheck b11299 || distinguishes numericPairs b11299 || distinguishes area38Feature b11299) = true := by
  rw [baseline11299, Bool.true_or]

def b11300 : Bucket := ([7001, 426, 1805], [[12, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11300 : b11300.2.all (fun w => decide (numericShortKey w = b11300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11300 : (mixedCheck b11300 || distinguishes numericPairs b11300) = true := by
  rw [show mixedCheck b11300 = true from (numericMixedCheck_eq b11300).symm.trans (by decide +kernel : numericMixedCheck b11300 = true), Bool.true_or]

private theorem pass11300 : (mixedCheck b11300 || distinguishes numericPairs b11300 || distinguishes area38Feature b11300) = true := by
  rw [baseline11300, Bool.true_or]

def b11301 : Bucket := ([7004, 424, 1798], [[11, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11301 : b11301.2.all (fun w => decide (numericShortKey w = b11301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11301 : (mixedCheck b11301 || distinguishes numericPairs b11301) = true := by
  rw [show mixedCheck b11301 = true from (numericMixedCheck_eq b11301).symm.trans (by decide +kernel : numericMixedCheck b11301 = true), Bool.true_or]

private theorem pass11301 : (mixedCheck b11301 || distinguishes numericPairs b11301 || distinguishes area38Feature b11301) = true := by
  rw [baseline11301, Bool.true_or]

def b11302 : Bucket := ([7005, 393, 1568], [[8, 6, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs11302 : b11302.2.all (fun w => decide (numericShortKey w = b11302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11302 : (mixedCheck b11302 || distinguishes numericPairs b11302) = true := by
  rw [show mixedCheck b11302 = true from (numericMixedCheck_eq b11302).symm.trans (by decide +kernel : numericMixedCheck b11302 = true), Bool.true_or]

private theorem pass11302 : (mixedCheck b11302 || distinguishes numericPairs b11302 || distinguishes area38Feature b11302) = true := by
  rw [baseline11302, Bool.true_or]

def b11303 : Bucket := ([7005, 401, 1619], [[9, 7, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11303 : b11303.2.all (fun w => decide (numericShortKey w = b11303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11303 : (mixedCheck b11303 || distinguishes numericPairs b11303) = true := by
  rw [show mixedCheck b11303 = true from (numericMixedCheck_eq b11303).symm.trans (by decide +kernel : numericMixedCheck b11303 = true), Bool.true_or]

private theorem pass11303 : (mixedCheck b11303 || distinguishes numericPairs b11303 || distinguishes area38Feature b11303) = true := by
  rw [baseline11303, Bool.true_or]

def b11304 : Bucket := ([7005, 422, 1749], [[10, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11304 : b11304.2.all (fun w => decide (numericShortKey w = b11304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11304 : (mixedCheck b11304 || distinguishes numericPairs b11304) = true := by
  rw [show mixedCheck b11304 = true from (numericMixedCheck_eq b11304).symm.trans (by decide +kernel : numericMixedCheck b11304 = true), Bool.true_or]

private theorem pass11304 : (mixedCheck b11304 || distinguishes numericPairs b11304 || distinguishes area38Feature b11304) = true := by
  rw [baseline11304, Bool.true_or]

def b11305 : Bucket := ([7006, 401, 1635], [[10, 5, 5, 5, 4, 3, 2, 2, 1, 1], [10, 8, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs11305 : b11305.2.all (fun w => decide (numericShortKey w = b11305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11305 : (mixedCheck b11305 || distinguishes numericPairs b11305) = true := by
  rw [show mixedCheck b11305 = true from (numericMixedCheck_eq b11305).symm.trans (by decide +kernel : numericMixedCheck b11305 = true), Bool.true_or]

private theorem pass11305 : (mixedCheck b11305 || distinguishes numericPairs b11305 || distinguishes area38Feature b11305) = true := by
  rw [baseline11305, Bool.true_or]

def b11306 : Bucket := ([7007, 395, 1575], [[8, 7, 6, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs11306 : b11306.2.all (fun w => decide (numericShortKey w = b11306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11306 : (mixedCheck b11306 || distinguishes numericPairs b11306) = true := by
  rw [show mixedCheck b11306 = true from (numericMixedCheck_eq b11306).symm.trans (by decide +kernel : numericMixedCheck b11306 = true), Bool.true_or]

private theorem pass11306 : (mixedCheck b11306 || distinguishes numericPairs b11306 || distinguishes area38Feature b11306) = true := by
  rw [baseline11306, Bool.true_or]

def b11307 : Bucket := ([7007, 396, 1588], [[9, 7, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs11307 : b11307.2.all (fun w => decide (numericShortKey w = b11307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11307 : (mixedCheck b11307 || distinguishes numericPairs b11307) = true := by
  rw [show mixedCheck b11307 = true from (numericMixedCheck_eq b11307).symm.trans (by decide +kernel : numericMixedCheck b11307 = true), Bool.true_or]

private theorem pass11307 : (mixedCheck b11307 || distinguishes numericPairs b11307 || distinguishes area38Feature b11307) = true := by
  rw [baseline11307, Bool.true_or]

def b11308 : Bucket := ([7007, 422, 1761], [[9, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11308 : b11308.2.all (fun w => decide (numericShortKey w = b11308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11308 : (mixedCheck b11308 || distinguishes numericPairs b11308) = true := by
  rw [show mixedCheck b11308 = true from (numericMixedCheck_eq b11308).symm.trans (by decide +kernel : numericMixedCheck b11308 = true), Bool.true_or]

private theorem pass11308 : (mixedCheck b11308 || distinguishes numericPairs b11308 || distinguishes area38Feature b11308) = true := by
  rw [baseline11308, Bool.true_or]

def b11309 : Bucket := ([7008, 429, 1840], [[11, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11309 : b11309.2.all (fun w => decide (numericShortKey w = b11309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11309 : (mixedCheck b11309 || distinguishes numericPairs b11309) = true := by
  rw [show mixedCheck b11309 = true from (numericMixedCheck_eq b11309).symm.trans (by decide +kernel : numericMixedCheck b11309 = true), Bool.true_or]

private theorem pass11309 : (mixedCheck b11309 || distinguishes numericPairs b11309 || distinguishes area38Feature b11309) = true := by
  rw [baseline11309, Bool.true_or]

def b11310 : Bucket := ([7010, 390, 1534], [[9, 6, 6, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 3, 3, 1, 1, 1]])

private theorem hs11310 : b11310.2.all (fun w => decide (numericShortKey w = b11310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11310 : (mixedCheck b11310 || distinguishes numericPairs b11310) = true := by
  rw [show mixedCheck b11310 = true from (numericMixedCheck_eq b11310).symm.trans (by decide +kernel : numericMixedCheck b11310 = true), Bool.true_or]

private theorem pass11310 : (mixedCheck b11310 || distinguishes numericPairs b11310 || distinguishes area38Feature b11310) = true := by
  rw [baseline11310, Bool.true_or]

def b11311 : Bucket := ([7010, 432, 1857], [[12, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11311 : b11311.2.all (fun w => decide (numericShortKey w = b11311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11311 : (mixedCheck b11311 || distinguishes numericPairs b11311) = true := by
  rw [show mixedCheck b11311 = true from (numericMixedCheck_eq b11311).symm.trans (by decide +kernel : numericMixedCheck b11311 = true), Bool.true_or]

private theorem pass11311 : (mixedCheck b11311 || distinguishes numericPairs b11311 || distinguishes area38Feature b11311) = true := by
  rw [baseline11311, Bool.true_or]

def b11312 : Bucket := ([7011, 411, 1675], [[10, 10, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11312 : b11312.2.all (fun w => decide (numericShortKey w = b11312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11312 : (mixedCheck b11312 || distinguishes numericPairs b11312) = true := by
  rw [show mixedCheck b11312 = true from (numericMixedCheck_eq b11312).symm.trans (by decide +kernel : numericMixedCheck b11312 = true), Bool.true_or]

private theorem pass11312 : (mixedCheck b11312 || distinguishes numericPairs b11312 || distinguishes area38Feature b11312) = true := by
  rw [baseline11312, Bool.true_or]

def b11313 : Bucket := ([7011, 426, 1813], [[11, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11313 : b11313.2.all (fun w => decide (numericShortKey w = b11313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11313 : (mixedCheck b11313 || distinguishes numericPairs b11313) = true := by
  rw [show mixedCheck b11313 = true from (numericMixedCheck_eq b11313).symm.trans (by decide +kernel : numericMixedCheck b11313 = true), Bool.true_or]

private theorem pass11313 : (mixedCheck b11313 || distinguishes numericPairs b11313 || distinguishes area38Feature b11313) = true := by
  rw [baseline11313, Bool.true_or]

def b11314 : Bucket := ([7012, 413, 1696], [[8, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11314 : b11314.2.all (fun w => decide (numericShortKey w = b11314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11314 : (mixedCheck b11314 || distinguishes numericPairs b11314) = true := by
  rw [show mixedCheck b11314 = true from (numericMixedCheck_eq b11314).symm.trans (by decide +kernel : numericMixedCheck b11314 = true), Bool.true_or]

private theorem pass11314 : (mixedCheck b11314 || distinguishes numericPairs b11314 || distinguishes area38Feature b11314) = true := by
  rw [baseline11314, Bool.true_or]

def b11315 : Bucket := ([7013, 413, 1709], [[10, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11315 : b11315.2.all (fun w => decide (numericShortKey w = b11315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11315 : (mixedCheck b11315 || distinguishes numericPairs b11315) = true := by
  rw [show mixedCheck b11315 = true from (numericMixedCheck_eq b11315).symm.trans (by decide +kernel : numericMixedCheck b11315 = true), Bool.true_or]

private theorem pass11315 : (mixedCheck b11315 || distinguishes numericPairs b11315 || distinguishes area38Feature b11315) = true := by
  rw [baseline11315, Bool.true_or]

def b11316 : Bucket := ([7013, 421, 1743], [[9, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11316 : b11316.2.all (fun w => decide (numericShortKey w = b11316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11316 : (mixedCheck b11316 || distinguishes numericPairs b11316) = true := by
  rw [show mixedCheck b11316 = true from (numericMixedCheck_eq b11316).symm.trans (by decide +kernel : numericMixedCheck b11316 = true), Bool.true_or]

private theorem pass11316 : (mixedCheck b11316 || distinguishes numericPairs b11316 || distinguishes area38Feature b11316) = true := by
  rw [baseline11316, Bool.true_or]

def b11317 : Bucket := ([7014, 389, 1539], [[8, 6, 5, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11317 : b11317.2.all (fun w => decide (numericShortKey w = b11317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11317 : (mixedCheck b11317 || distinguishes numericPairs b11317) = true := by
  rw [show mixedCheck b11317 = true from (numericMixedCheck_eq b11317).symm.trans (by decide +kernel : numericMixedCheck b11317 = true), Bool.true_or]

private theorem pass11317 : (mixedCheck b11317 || distinguishes numericPairs b11317 || distinguishes area38Feature b11317) = true := by
  rw [baseline11317, Bool.true_or]

def b11318 : Bucket := ([7014, 393, 1551], [[7, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11318 : b11318.2.all (fun w => decide (numericShortKey w = b11318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11318 : (mixedCheck b11318 || distinguishes numericPairs b11318) = true := by
  rw [show mixedCheck b11318 = true from (numericMixedCheck_eq b11318).symm.trans (by decide +kernel : numericMixedCheck b11318 = true), Bool.true_or]

private theorem pass11318 : (mixedCheck b11318 || distinguishes numericPairs b11318 || distinguishes area38Feature b11318) = true := by
  rw [baseline11318, Bool.true_or]

def b11319 : Bucket := ([7014, 404, 1645], [[8, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11319 : b11319.2.all (fun w => decide (numericShortKey w = b11319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11319 : (mixedCheck b11319 || distinguishes numericPairs b11319) = true := by
  rw [show mixedCheck b11319 = true from (numericMixedCheck_eq b11319).symm.trans (by decide +kernel : numericMixedCheck b11319 = true), Bool.true_or]

private theorem pass11319 : (mixedCheck b11319 || distinguishes numericPairs b11319 || distinguishes area38Feature b11319) = true := by
  rw [baseline11319, Bool.true_or]

def b11320 : Bucket := ([7014, 408, 1670], [[8, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11320 : b11320.2.all (fun w => decide (numericShortKey w = b11320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11320 : (mixedCheck b11320 || distinguishes numericPairs b11320) = true := by
  rw [show mixedCheck b11320 = true from (numericMixedCheck_eq b11320).symm.trans (by decide +kernel : numericMixedCheck b11320 = true), Bool.true_or]

private theorem pass11320 : (mixedCheck b11320 || distinguishes numericPairs b11320 || distinguishes area38Feature b11320) = true := by
  rw [baseline11320, Bool.true_or]

def b11321 : Bucket := ([7014, 421, 1725], [[9, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11321 : b11321.2.all (fun w => decide (numericShortKey w = b11321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11321 : (mixedCheck b11321 || distinguishes numericPairs b11321) = true := by
  rw [show mixedCheck b11321 = true from (numericMixedCheck_eq b11321).symm.trans (by decide +kernel : numericMixedCheck b11321 = true), Bool.true_or]

private theorem pass11321 : (mixedCheck b11321 || distinguishes numericPairs b11321 || distinguishes area38Feature b11321) = true := by
  rw [baseline11321, Bool.true_or]

def b11322 : Bucket := ([7015, 392, 1550], [[7, 6, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11322 : b11322.2.all (fun w => decide (numericShortKey w = b11322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11322 : (mixedCheck b11322 || distinguishes numericPairs b11322) = true := by
  rw [show mixedCheck b11322 = true from (numericMixedCheck_eq b11322).symm.trans (by decide +kernel : numericMixedCheck b11322 = true), Bool.true_or]

private theorem pass11322 : (mixedCheck b11322 || distinguishes numericPairs b11322 || distinguishes area38Feature b11322) = true := by
  rw [baseline11322, Bool.true_or]

def b11323 : Bucket := ([7015, 410, 1689], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11323 : b11323.2.all (fun w => decide (numericShortKey w = b11323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11323 : (mixedCheck b11323 || distinguishes numericPairs b11323) = true := by
  rw [show mixedCheck b11323 = true from (numericMixedCheck_eq b11323).symm.trans (by decide +kernel : numericMixedCheck b11323 = true), Bool.true_or]

private theorem pass11323 : (mixedCheck b11323 || distinguishes numericPairs b11323 || distinguishes area38Feature b11323) = true := by
  rw [baseline11323, Bool.true_or]

def b11324 : Bucket := ([7015, 431, 1855], [[11, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11324 : b11324.2.all (fun w => decide (numericShortKey w = b11324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11324 : (mixedCheck b11324 || distinguishes numericPairs b11324) = true := by
  rw [show mixedCheck b11324 = true from (numericMixedCheck_eq b11324).symm.trans (by decide +kernel : numericMixedCheck b11324 = true), Bool.true_or]

private theorem pass11324 : (mixedCheck b11324 || distinguishes numericPairs b11324 || distinguishes area38Feature b11324) = true := by
  rw [baseline11324, Bool.true_or]

def b11325 : Bucket := ([7016, 406, 1638], [[7, 7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11325 : b11325.2.all (fun w => decide (numericShortKey w = b11325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11325 : (mixedCheck b11325 || distinguishes numericPairs b11325) = true := by
  rw [show mixedCheck b11325 = true from (numericMixedCheck_eq b11325).symm.trans (by decide +kernel : numericMixedCheck b11325 = true), Bool.true_or]

private theorem pass11325 : (mixedCheck b11325 || distinguishes numericPairs b11325 || distinguishes area38Feature b11325) = true := by
  rw [baseline11325, Bool.true_or]

def b11326 : Bucket := ([7019, 409, 1673], [[8, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11326 : b11326.2.all (fun w => decide (numericShortKey w = b11326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11326 : (mixedCheck b11326 || distinguishes numericPairs b11326) = true := by
  rw [show mixedCheck b11326 = true from (numericMixedCheck_eq b11326).symm.trans (by decide +kernel : numericMixedCheck b11326 = true), Bool.true_or]

private theorem pass11326 : (mixedCheck b11326 || distinguishes numericPairs b11326 || distinguishes area38Feature b11326) = true := by
  rw [baseline11326, Bool.true_or]

def b11327 : Bucket := ([7020, 406, 1637], [[9, 6, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11327 : b11327.2.all (fun w => decide (numericShortKey w = b11327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11327 : (mixedCheck b11327 || distinguishes numericPairs b11327) = true := by
  rw [show mixedCheck b11327 = true from (numericMixedCheck_eq b11327).symm.trans (by decide +kernel : numericMixedCheck b11327 = true), Bool.true_or]

private theorem pass11327 : (mixedCheck b11327 || distinguishes numericPairs b11327 || distinguishes area38Feature b11327) = true := by
  rw [baseline11327, Bool.true_or]

def b11328 : Bucket := ([7020, 423, 1738], [[9, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11328 : b11328.2.all (fun w => decide (numericShortKey w = b11328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11328 : (mixedCheck b11328 || distinguishes numericPairs b11328) = true := by
  rw [show mixedCheck b11328 = true from (numericMixedCheck_eq b11328).symm.trans (by decide +kernel : numericMixedCheck b11328 = true), Bool.true_or]

private theorem pass11328 : (mixedCheck b11328 || distinguishes numericPairs b11328 || distinguishes area38Feature b11328) = true := by
  rw [baseline11328, Bool.true_or]

def b11329 : Bucket := ([7022, 392, 1560], [[9, 6, 5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs11329 : b11329.2.all (fun w => decide (numericShortKey w = b11329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11329 : (mixedCheck b11329 || distinguishes numericPairs b11329) = true := by
  rw [show mixedCheck b11329 = true from (numericMixedCheck_eq b11329).symm.trans (by decide +kernel : numericMixedCheck b11329 = true), Bool.true_or]

private theorem pass11329 : (mixedCheck b11329 || distinguishes numericPairs b11329 || distinguishes area38Feature b11329) = true := by
  rw [baseline11329, Bool.true_or]

def b11330 : Bucket := ([7022, 411, 1703], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11330 : b11330.2.all (fun w => decide (numericShortKey w = b11330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11330 : (mixedCheck b11330 || distinguishes numericPairs b11330) = true := by
  rw [show mixedCheck b11330 = true from (numericMixedCheck_eq b11330).symm.trans (by decide +kernel : numericMixedCheck b11330 = true), Bool.true_or]

private theorem pass11330 : (mixedCheck b11330 || distinguishes numericPairs b11330 || distinguishes area38Feature b11330) = true := by
  rw [baseline11330, Bool.true_or]

def b11331 : Bucket := ([7022, 411, 1707], [[9, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11331 : b11331.2.all (fun w => decide (numericShortKey w = b11331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11331 : (mixedCheck b11331 || distinguishes numericPairs b11331) = true := by
  rw [show mixedCheck b11331 = true from (numericMixedCheck_eq b11331).symm.trans (by decide +kernel : numericMixedCheck b11331 = true), Bool.true_or]

private theorem pass11331 : (mixedCheck b11331 || distinguishes numericPairs b11331 || distinguishes area38Feature b11331) = true := by
  rw [baseline11331, Bool.true_or]

def b11332 : Bucket := ([7022, 414, 1707], [[11, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11332 : b11332.2.all (fun w => decide (numericShortKey w = b11332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11332 : (mixedCheck b11332 || distinguishes numericPairs b11332) = true := by
  rw [show mixedCheck b11332 = true from (numericMixedCheck_eq b11332).symm.trans (by decide +kernel : numericMixedCheck b11332 = true), Bool.true_or]

private theorem pass11332 : (mixedCheck b11332 || distinguishes numericPairs b11332 || distinguishes area38Feature b11332) = true := by
  rw [baseline11332, Bool.true_or]

def b11333 : Bucket := ([7023, 401, 1629], [[8, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11333 : b11333.2.all (fun w => decide (numericShortKey w = b11333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11333 : (mixedCheck b11333 || distinguishes numericPairs b11333) = true := by
  rw [show mixedCheck b11333 = true from (numericMixedCheck_eq b11333).symm.trans (by decide +kernel : numericMixedCheck b11333 = true), Bool.true_or]

private theorem pass11333 : (mixedCheck b11333 || distinguishes numericPairs b11333 || distinguishes area38Feature b11333) = true := by
  rw [baseline11333, Bool.true_or]

def b11334 : Bucket := ([7024, 414, 1722], [[9, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11334 : b11334.2.all (fun w => decide (numericShortKey w = b11334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11334 : (mixedCheck b11334 || distinguishes numericPairs b11334) = true := by
  rw [show mixedCheck b11334 = true from (numericMixedCheck_eq b11334).symm.trans (by decide +kernel : numericMixedCheck b11334 = true), Bool.true_or]

private theorem pass11334 : (mixedCheck b11334 || distinguishes numericPairs b11334 || distinguishes area38Feature b11334) = true := by
  rw [baseline11334, Bool.true_or]

def b11335 : Bucket := ([7024, 419, 1755], [[10, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11335 : b11335.2.all (fun w => decide (numericShortKey w = b11335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11335 : (mixedCheck b11335 || distinguishes numericPairs b11335) = true := by
  rw [show mixedCheck b11335 = true from (numericMixedCheck_eq b11335).symm.trans (by decide +kernel : numericMixedCheck b11335 = true), Bool.true_or]

private theorem pass11335 : (mixedCheck b11335 || distinguishes numericPairs b11335 || distinguishes area38Feature b11335) = true := by
  rw [baseline11335, Bool.true_or]

def b11336 : Bucket := ([7025, 425, 1757], [[10, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11336 : b11336.2.all (fun w => decide (numericShortKey w = b11336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11336 : (mixedCheck b11336 || distinguishes numericPairs b11336) = true := by
  rw [show mixedCheck b11336 = true from (numericMixedCheck_eq b11336).symm.trans (by decide +kernel : numericMixedCheck b11336 = true), Bool.true_or]

private theorem pass11336 : (mixedCheck b11336 || distinguishes numericPairs b11336 || distinguishes area38Feature b11336) = true := by
  rw [baseline11336, Bool.true_or]

def b11337 : Bucket := ([7026, 410, 1706], [[9, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11337 : b11337.2.all (fun w => decide (numericShortKey w = b11337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11337 : (mixedCheck b11337 || distinguishes numericPairs b11337) = true := by
  rw [show mixedCheck b11337 = true from (numericMixedCheck_eq b11337).symm.trans (by decide +kernel : numericMixedCheck b11337 = true), Bool.true_or]

private theorem pass11337 : (mixedCheck b11337 || distinguishes numericPairs b11337 || distinguishes area38Feature b11337) = true := by
  rw [baseline11337, Bool.true_or]

def b11338 : Bucket := ([7026, 433, 1861], [[13, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11338 : b11338.2.all (fun w => decide (numericShortKey w = b11338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11338 : (mixedCheck b11338 || distinguishes numericPairs b11338) = true := by
  rw [show mixedCheck b11338 = true from (numericMixedCheck_eq b11338).symm.trans (by decide +kernel : numericMixedCheck b11338 = true), Bool.true_or]

private theorem pass11338 : (mixedCheck b11338 || distinguishes numericPairs b11338 || distinguishes area38Feature b11338) = true := by
  rw [baseline11338, Bool.true_or]

def b11339 : Bucket := ([7028, 399, 1602], [[9, 8, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs11339 : b11339.2.all (fun w => decide (numericShortKey w = b11339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11339 : (mixedCheck b11339 || distinguishes numericPairs b11339) = true := by
  rw [show mixedCheck b11339 = true from (numericMixedCheck_eq b11339).symm.trans (by decide +kernel : numericMixedCheck b11339 = true), Bool.true_or]

private theorem pass11339 : (mixedCheck b11339 || distinguishes numericPairs b11339 || distinguishes area38Feature b11339) = true := by
  rw [baseline11339, Bool.true_or]

def b11340 : Bucket := ([7028, 402, 1610], [[9, 7, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs11340 : b11340.2.all (fun w => decide (numericShortKey w = b11340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11340 : (mixedCheck b11340 || distinguishes numericPairs b11340) = true := by
  rw [show mixedCheck b11340 = true from (numericMixedCheck_eq b11340).symm.trans (by decide +kernel : numericMixedCheck b11340 = true), Bool.true_or]

private theorem pass11340 : (mixedCheck b11340 || distinguishes numericPairs b11340 || distinguishes area38Feature b11340) = true := by
  rw [baseline11340, Bool.true_or]

def b11341 : Bucket := ([7029, 404, 1660], [[9, 5, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11341 : b11341.2.all (fun w => decide (numericShortKey w = b11341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11341 : (mixedCheck b11341 || distinguishes numericPairs b11341) = true := by
  rw [show mixedCheck b11341 = true from (numericMixedCheck_eq b11341).symm.trans (by decide +kernel : numericMixedCheck b11341 = true), Bool.true_or]

private theorem pass11341 : (mixedCheck b11341 || distinguishes numericPairs b11341 || distinguishes area38Feature b11341) = true := by
  rw [baseline11341, Bool.true_or]

def b11342 : Bucket := ([7030, 397, 1594], [[8, 7, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs11342 : b11342.2.all (fun w => decide (numericShortKey w = b11342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11342 : (mixedCheck b11342 || distinguishes numericPairs b11342) = true := by
  rw [show mixedCheck b11342 = true from (numericMixedCheck_eq b11342).symm.trans (by decide +kernel : numericMixedCheck b11342 = true), Bool.true_or]

private theorem pass11342 : (mixedCheck b11342 || distinguishes numericPairs b11342 || distinguishes area38Feature b11342) = true := by
  rw [baseline11342, Bool.true_or]

def b11343 : Bucket := ([7031, 399, 1589], [[9, 6, 5, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs11343 : b11343.2.all (fun w => decide (numericShortKey w = b11343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11343 : (mixedCheck b11343 || distinguishes numericPairs b11343) = true := by
  rw [show mixedCheck b11343 = true from (numericMixedCheck_eq b11343).symm.trans (by decide +kernel : numericMixedCheck b11343 = true), Bool.true_or]

private theorem pass11343 : (mixedCheck b11343 || distinguishes numericPairs b11343 || distinguishes area38Feature b11343) = true := by
  rw [baseline11343, Bool.true_or]

def b11344 : Bucket := ([7032, 429, 1834], [[11, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11344 : b11344.2.all (fun w => decide (numericShortKey w = b11344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11344 : (mixedCheck b11344 || distinguishes numericPairs b11344) = true := by
  rw [show mixedCheck b11344 = true from (numericMixedCheck_eq b11344).symm.trans (by decide +kernel : numericMixedCheck b11344 = true), Bool.true_or]

private theorem pass11344 : (mixedCheck b11344 || distinguishes numericPairs b11344 || distinguishes area38Feature b11344) = true := by
  rw [baseline11344, Bool.true_or]

def b11345 : Bucket := ([7033, 408, 1651], [[8, 7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11345 : b11345.2.all (fun w => decide (numericShortKey w = b11345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11345 : (mixedCheck b11345 || distinguishes numericPairs b11345) = true := by
  rw [show mixedCheck b11345 = true from (numericMixedCheck_eq b11345).symm.trans (by decide +kernel : numericMixedCheck b11345 = true), Bool.true_or]

private theorem pass11345 : (mixedCheck b11345 || distinguishes numericPairs b11345 || distinguishes area38Feature b11345) = true := by
  rw [baseline11345, Bool.true_or]

def b11346 : Bucket := ([7034, 391, 1532], [[8, 7, 7, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs11346 : b11346.2.all (fun w => decide (numericShortKey w = b11346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11346 : (mixedCheck b11346 || distinguishes numericPairs b11346) = true := by
  rw [show mixedCheck b11346 = true from (numericMixedCheck_eq b11346).symm.trans (by decide +kernel : numericMixedCheck b11346 = true), Bool.true_or]

private theorem pass11346 : (mixedCheck b11346 || distinguishes numericPairs b11346 || distinguishes area38Feature b11346) = true := by
  rw [baseline11346, Bool.true_or]

def b11347 : Bucket := ([7034, 400, 1578], [[8, 8, 6, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs11347 : b11347.2.all (fun w => decide (numericShortKey w = b11347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11347 : (mixedCheck b11347 || distinguishes numericPairs b11347) = true := by
  rw [show mixedCheck b11347 = true from (numericMixedCheck_eq b11347).symm.trans (by decide +kernel : numericMixedCheck b11347 = true), Bool.true_or]

private theorem pass11347 : (mixedCheck b11347 || distinguishes numericPairs b11347 || distinguishes area38Feature b11347) = true := by
  rw [baseline11347, Bool.true_or]

def b11348 : Bucket := ([7034, 413, 1703], [[10, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11348 : b11348.2.all (fun w => decide (numericShortKey w = b11348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11348 : (mixedCheck b11348 || distinguishes numericPairs b11348) = true := by
  rw [show mixedCheck b11348 = true from (numericMixedCheck_eq b11348).symm.trans (by decide +kernel : numericMixedCheck b11348 = true), Bool.true_or]

private theorem pass11348 : (mixedCheck b11348 || distinguishes numericPairs b11348 || distinguishes area38Feature b11348) = true := by
  rw [baseline11348, Bool.true_or]

def b11349 : Bucket := ([7035, 414, 1720], [[11, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1], [11, 9, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11349 : b11349.2.all (fun w => decide (numericShortKey w = b11349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11349 : (mixedCheck b11349 || distinguishes numericPairs b11349) = true := by
  rw [show mixedCheck b11349 = true from (numericMixedCheck_eq b11349).symm.trans (by decide +kernel : numericMixedCheck b11349 = true), Bool.true_or]

private theorem pass11349 : (mixedCheck b11349 || distinguishes numericPairs b11349 || distinguishes area38Feature b11349) = true := by
  rw [baseline11349, Bool.true_or]

def b11350 : Bucket := ([7035, 429, 1846], [[11, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11350 : b11350.2.all (fun w => decide (numericShortKey w = b11350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11350 : (mixedCheck b11350 || distinguishes numericPairs b11350) = true := by
  rw [show mixedCheck b11350 = true from (numericMixedCheck_eq b11350).symm.trans (by decide +kernel : numericMixedCheck b11350 = true), Bool.true_or]

private theorem pass11350 : (mixedCheck b11350 || distinguishes numericPairs b11350 || distinguishes area38Feature b11350) = true := by
  rw [baseline11350, Bool.true_or]

def b11351 : Bucket := ([7037, 400, 1627], [[8, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11351 : b11351.2.all (fun w => decide (numericShortKey w = b11351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11351 : (mixedCheck b11351 || distinguishes numericPairs b11351) = true := by
  rw [show mixedCheck b11351 = true from (numericMixedCheck_eq b11351).symm.trans (by decide +kernel : numericMixedCheck b11351 = true), Bool.true_or]

private theorem pass11351 : (mixedCheck b11351 || distinguishes numericPairs b11351 || distinguishes area38Feature b11351) = true := by
  rw [baseline11351, Bool.true_or]

def b11352 : Bucket := ([7039, 399, 1608], [[8, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11352 : b11352.2.all (fun w => decide (numericShortKey w = b11352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11352 : (mixedCheck b11352 || distinguishes numericPairs b11352) = true := by
  rw [show mixedCheck b11352 = true from (numericMixedCheck_eq b11352).symm.trans (by decide +kernel : numericMixedCheck b11352 = true), Bool.true_or]

private theorem pass11352 : (mixedCheck b11352 || distinguishes numericPairs b11352 || distinguishes area38Feature b11352) = true := by
  rw [baseline11352, Bool.true_or]

def b11353 : Bucket := ([7040, 415, 1723], [[9, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11353 : b11353.2.all (fun w => decide (numericShortKey w = b11353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11353 : (mixedCheck b11353 || distinguishes numericPairs b11353) = true := by
  rw [show mixedCheck b11353 = true from (numericMixedCheck_eq b11353).symm.trans (by decide +kernel : numericMixedCheck b11353 = true), Bool.true_or]

private theorem pass11353 : (mixedCheck b11353 || distinguishes numericPairs b11353 || distinguishes area38Feature b11353) = true := by
  rw [baseline11353, Bool.true_or]

def b11354 : Bucket := ([7041, 415, 1698], [[9, 9, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11354 : b11354.2.all (fun w => decide (numericShortKey w = b11354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11354 : (mixedCheck b11354 || distinguishes numericPairs b11354) = true := by
  rw [show mixedCheck b11354 = true from (numericMixedCheck_eq b11354).symm.trans (by decide +kernel : numericMixedCheck b11354 = true), Bool.true_or]

private theorem pass11354 : (mixedCheck b11354 || distinguishes numericPairs b11354 || distinguishes area38Feature b11354) = true := by
  rw [baseline11354, Bool.true_or]

def b11355 : Bucket := ([7042, 400, 1626], [[10, 5, 5, 4, 4, 3, 3, 2, 1, 1], [10, 8, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs11355 : b11355.2.all (fun w => decide (numericShortKey w = b11355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11355 : (mixedCheck b11355 || distinguishes numericPairs b11355) = true := by
  rw [show mixedCheck b11355 = true from (numericMixedCheck_eq b11355).symm.trans (by decide +kernel : numericMixedCheck b11355 = true), Bool.true_or]

private theorem pass11355 : (mixedCheck b11355 || distinguishes numericPairs b11355 || distinguishes area38Feature b11355) = true := by
  rw [baseline11355, Bool.true_or]

def b11356 : Bucket := ([7043, 399, 1577], [[8, 6, 6, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11356 : b11356.2.all (fun w => decide (numericShortKey w = b11356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11356 : (mixedCheck b11356 || distinguishes numericPairs b11356) = true := by
  rw [show mixedCheck b11356 = true from (numericMixedCheck_eq b11356).symm.trans (by decide +kernel : numericMixedCheck b11356 = true), Bool.true_or]

private theorem pass11356 : (mixedCheck b11356 || distinguishes numericPairs b11356 || distinguishes area38Feature b11356) = true := by
  rw [baseline11356, Bool.true_or]

def b11357 : Bucket := ([7043, 417, 1739], [[11, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11357 : b11357.2.all (fun w => decide (numericShortKey w = b11357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11357 : (mixedCheck b11357 || distinguishes numericPairs b11357) = true := by
  rw [show mixedCheck b11357 = true from (numericMixedCheck_eq b11357).symm.trans (by decide +kernel : numericMixedCheck b11357 = true), Bool.true_or]

private theorem pass11357 : (mixedCheck b11357 || distinguishes numericPairs b11357 || distinguishes area38Feature b11357) = true := by
  rw [baseline11357, Bool.true_or]

def b11358 : Bucket := ([7044, 399, 1611], [[9, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11358 : b11358.2.all (fun w => decide (numericShortKey w = b11358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11358 : (mixedCheck b11358 || distinguishes numericPairs b11358) = true := by
  rw [show mixedCheck b11358 = true from (numericMixedCheck_eq b11358).symm.trans (by decide +kernel : numericMixedCheck b11358 = true), Bool.true_or]

private theorem pass11358 : (mixedCheck b11358 || distinguishes numericPairs b11358 || distinguishes area38Feature b11358) = true := by
  rw [baseline11358, Bool.true_or]

def b11359 : Bucket := ([7044, 413, 1695], [[8, 8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11359 : b11359.2.all (fun w => decide (numericShortKey w = b11359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11359 : (mixedCheck b11359 || distinguishes numericPairs b11359) = true := by
  rw [show mixedCheck b11359 = true from (numericMixedCheck_eq b11359).symm.trans (by decide +kernel : numericMixedCheck b11359 = true), Bool.true_or]

private theorem pass11359 : (mixedCheck b11359 || distinguishes numericPairs b11359 || distinguishes area38Feature b11359) = true := by
  rw [baseline11359, Bool.true_or]

def b11360 : Bucket := ([7044, 427, 1818], [[11, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11360 : b11360.2.all (fun w => decide (numericShortKey w = b11360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11360 : (mixedCheck b11360 || distinguishes numericPairs b11360) = true := by
  rw [show mixedCheck b11360 = true from (numericMixedCheck_eq b11360).symm.trans (by decide +kernel : numericMixedCheck b11360 = true), Bool.true_or]

private theorem pass11360 : (mixedCheck b11360 || distinguishes numericPairs b11360 || distinguishes area38Feature b11360) = true := by
  rw [baseline11360, Bool.true_or]

def b11361 : Bucket := ([7045, 406, 1635], [[9, 9, 6, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs11361 : b11361.2.all (fun w => decide (numericShortKey w = b11361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11361 : (mixedCheck b11361 || distinguishes numericPairs b11361) = true := by
  rw [show mixedCheck b11361 = true from (numericMixedCheck_eq b11361).symm.trans (by decide +kernel : numericMixedCheck b11361 = true), Bool.true_or]

private theorem pass11361 : (mixedCheck b11361 || distinguishes numericPairs b11361 || distinguishes area38Feature b11361) = true := by
  rw [baseline11361, Bool.true_or]

def b11362 : Bucket := ([7046, 413, 1713], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11362 : b11362.2.all (fun w => decide (numericShortKey w = b11362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11362 : (mixedCheck b11362 || distinguishes numericPairs b11362) = true := by
  rw [show mixedCheck b11362 = true from (numericMixedCheck_eq b11362).symm.trans (by decide +kernel : numericMixedCheck b11362 = true), Bool.true_or]

private theorem pass11362 : (mixedCheck b11362 || distinguishes numericPairs b11362 || distinguishes area38Feature b11362) = true := by
  rw [baseline11362, Bool.true_or]

def b11363 : Bucket := ([7046, 417, 1729], [[11, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11363 : b11363.2.all (fun w => decide (numericShortKey w = b11363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11363 : (mixedCheck b11363 || distinguishes numericPairs b11363) = true := by
  rw [show mixedCheck b11363 = true from (numericMixedCheck_eq b11363).symm.trans (by decide +kernel : numericMixedCheck b11363 = true), Bool.true_or]

private theorem pass11363 : (mixedCheck b11363 || distinguishes numericPairs b11363 || distinguishes area38Feature b11363) = true := by
  rw [baseline11363, Bool.true_or]

def b11364 : Bucket := ([7047, 405, 1672], [[10, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs11364 : b11364.2.all (fun w => decide (numericShortKey w = b11364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11364 : (mixedCheck b11364 || distinguishes numericPairs b11364) = true := by
  rw [show mixedCheck b11364 = true from (numericMixedCheck_eq b11364).symm.trans (by decide +kernel : numericMixedCheck b11364 = true), Bool.true_or]

private theorem pass11364 : (mixedCheck b11364 || distinguishes numericPairs b11364 || distinguishes area38Feature b11364) = true := by
  rw [baseline11364, Bool.true_or]

def b11365 : Bucket := ([7049, 410, 1665], [[7, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11365 : b11365.2.all (fun w => decide (numericShortKey w = b11365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11365 : (mixedCheck b11365 || distinguishes numericPairs b11365) = true := by
  rw [show mixedCheck b11365 = true from (numericMixedCheck_eq b11365).symm.trans (by decide +kernel : numericMixedCheck b11365 = true), Bool.true_or]

private theorem pass11365 : (mixedCheck b11365 || distinguishes numericPairs b11365 || distinguishes area38Feature b11365) = true := by
  rw [baseline11365, Bool.true_or]

def b11366 : Bucket := ([7049, 416, 1691], [[10, 9, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11366 : b11366.2.all (fun w => decide (numericShortKey w = b11366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11366 : (mixedCheck b11366 || distinguishes numericPairs b11366) = true := by
  rw [show mixedCheck b11366 = true from (numericMixedCheck_eq b11366).symm.trans (by decide +kernel : numericMixedCheck b11366 = true), Bool.true_or]

private theorem pass11366 : (mixedCheck b11366 || distinguishes numericPairs b11366 || distinguishes area38Feature b11366) = true := by
  rw [baseline11366, Bool.true_or]

def b11367 : Bucket := ([7050, 391, 1533], [[8, 7, 7, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs11367 : b11367.2.all (fun w => decide (numericShortKey w = b11367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11367 : (mixedCheck b11367 || distinguishes numericPairs b11367) = true := by
  rw [show mixedCheck b11367 = true from (numericMixedCheck_eq b11367).symm.trans (by decide +kernel : numericMixedCheck b11367 = true), Bool.true_or]

private theorem pass11367 : (mixedCheck b11367 || distinguishes numericPairs b11367 || distinguishes area38Feature b11367) = true := by
  rw [baseline11367, Bool.true_or]

def b11368 : Bucket := ([7050, 418, 1717], [[9, 9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11368 : b11368.2.all (fun w => decide (numericShortKey w = b11368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11368 : (mixedCheck b11368 || distinguishes numericPairs b11368) = true := by
  rw [show mixedCheck b11368 = true from (numericMixedCheck_eq b11368).symm.trans (by decide +kernel : numericMixedCheck b11368 = true), Bool.true_or]

private theorem pass11368 : (mixedCheck b11368 || distinguishes numericPairs b11368 || distinguishes area38Feature b11368) = true := by
  rw [baseline11368, Bool.true_or]

def b11369 : Bucket := ([7052, 397, 1576], [[8, 6, 5, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs11369 : b11369.2.all (fun w => decide (numericShortKey w = b11369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11369 : (mixedCheck b11369 || distinguishes numericPairs b11369) = true := by
  rw [show mixedCheck b11369 = true from (numericMixedCheck_eq b11369).symm.trans (by decide +kernel : numericMixedCheck b11369 = true), Bool.true_or]

private theorem pass11369 : (mixedCheck b11369 || distinguishes numericPairs b11369 || distinguishes area38Feature b11369) = true := by
  rw [baseline11369, Bool.true_or]

def b11370 : Bucket := ([7053, 399, 1606], [[10, 6, 4, 4, 3, 3, 3, 3, 1, 1], [10, 8, 8, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11370 : b11370.2.all (fun w => decide (numericShortKey w = b11370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11370 : (mixedCheck b11370 || distinguishes numericPairs b11370) = true := by
  rw [show mixedCheck b11370 = true from (numericMixedCheck_eq b11370).symm.trans (by decide +kernel : numericMixedCheck b11370 = true), Bool.true_or]

private theorem pass11370 : (mixedCheck b11370 || distinguishes numericPairs b11370 || distinguishes area38Feature b11370) = true := by
  rw [baseline11370, Bool.true_or]

def b11371 : Bucket := ([7054, 401, 1634], [[10, 6, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs11371 : b11371.2.all (fun w => decide (numericShortKey w = b11371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11371 : (mixedCheck b11371 || distinguishes numericPairs b11371) = true := by
  rw [show mixedCheck b11371 = true from (numericMixedCheck_eq b11371).symm.trans (by decide +kernel : numericMixedCheck b11371 = true), Bool.true_or]

private theorem pass11371 : (mixedCheck b11371 || distinguishes numericPairs b11371 || distinguishes area38Feature b11371) = true := by
  rw [baseline11371, Bool.true_or]

def b11372 : Bucket := ([7054, 415, 1710], [[10, 9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11372 : b11372.2.all (fun w => decide (numericShortKey w = b11372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11372 : (mixedCheck b11372 || distinguishes numericPairs b11372) = true := by
  rw [show mixedCheck b11372 = true from (numericMixedCheck_eq b11372).symm.trans (by decide +kernel : numericMixedCheck b11372 = true), Bool.true_or]

private theorem pass11372 : (mixedCheck b11372 || distinguishes numericPairs b11372 || distinguishes area38Feature b11372) = true := by
  rw [baseline11372, Bool.true_or]

def b11373 : Bucket := ([7055, 415, 1706], [[8, 8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11373 : b11373.2.all (fun w => decide (numericShortKey w = b11373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11373 : (mixedCheck b11373 || distinguishes numericPairs b11373) = true := by
  rw [show mixedCheck b11373 = true from (numericMixedCheck_eq b11373).symm.trans (by decide +kernel : numericMixedCheck b11373 = true), Bool.true_or]

private theorem pass11373 : (mixedCheck b11373 || distinguishes numericPairs b11373 || distinguishes area38Feature b11373) = true := by
  rw [baseline11373, Bool.true_or]

def b11374 : Bucket := ([7055, 417, 1731], [[11, 8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11374 : b11374.2.all (fun w => decide (numericShortKey w = b11374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11374 : (mixedCheck b11374 || distinguishes numericPairs b11374) = true := by
  rw [show mixedCheck b11374 = true from (numericMixedCheck_eq b11374).symm.trans (by decide +kernel : numericMixedCheck b11374 = true), Bool.true_or]

private theorem pass11374 : (mixedCheck b11374 || distinguishes numericPairs b11374 || distinguishes area38Feature b11374) = true := by
  rw [baseline11374, Bool.true_or]

def b11375 : Bucket := ([7055, 423, 1739], [[9, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11375 : b11375.2.all (fun w => decide (numericShortKey w = b11375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11375 : (mixedCheck b11375 || distinguishes numericPairs b11375) = true := by
  rw [show mixedCheck b11375 = true from (numericMixedCheck_eq b11375).symm.trans (by decide +kernel : numericMixedCheck b11375 = true), Bool.true_or]

private theorem pass11375 : (mixedCheck b11375 || distinguishes numericPairs b11375 || distinguishes area38Feature b11375) = true := by
  rw [baseline11375, Bool.true_or]

def b11376 : Bucket := ([7056, 402, 1614], [[9, 8, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11376 : b11376.2.all (fun w => decide (numericShortKey w = b11376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11376 : (mixedCheck b11376 || distinguishes numericPairs b11376) = true := by
  rw [show mixedCheck b11376 = true from (numericMixedCheck_eq b11376).symm.trans (by decide +kernel : numericMixedCheck b11376 = true), Bool.true_or]

private theorem pass11376 : (mixedCheck b11376 || distinguishes numericPairs b11376 || distinguishes area38Feature b11376) = true := by
  rw [baseline11376, Bool.true_or]

def b11377 : Bucket := ([7056, 403, 1630], [[8, 7, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11377 : b11377.2.all (fun w => decide (numericShortKey w = b11377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11377 : (mixedCheck b11377 || distinguishes numericPairs b11377) = true := by
  rw [show mixedCheck b11377 = true from (numericMixedCheck_eq b11377).symm.trans (by decide +kernel : numericMixedCheck b11377 = true), Bool.true_or]

private theorem pass11377 : (mixedCheck b11377 || distinguishes numericPairs b11377 || distinguishes area38Feature b11377) = true := by
  rw [baseline11377, Bool.true_or]

def b11378 : Bucket := ([7056, 408, 1652], [[10, 7, 4, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11378 : b11378.2.all (fun w => decide (numericShortKey w = b11378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11378 : (mixedCheck b11378 || distinguishes numericPairs b11378) = true := by
  rw [show mixedCheck b11378 = true from (numericMixedCheck_eq b11378).symm.trans (by decide +kernel : numericMixedCheck b11378 = true), Bool.true_or]

private theorem pass11378 : (mixedCheck b11378 || distinguishes numericPairs b11378 || distinguishes area38Feature b11378) = true := by
  rw [baseline11378, Bool.true_or]

def b11379 : Bucket := ([7056, 421, 1745], [[9, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11379 : b11379.2.all (fun w => decide (numericShortKey w = b11379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11379 : (mixedCheck b11379 || distinguishes numericPairs b11379) = true := by
  rw [show mixedCheck b11379 = true from (numericMixedCheck_eq b11379).symm.trans (by decide +kernel : numericMixedCheck b11379 = true), Bool.true_or]

private theorem pass11379 : (mixedCheck b11379 || distinguishes numericPairs b11379 || distinguishes area38Feature b11379) = true := by
  rw [baseline11379, Bool.true_or]

def b11380 : Bucket := ([7057, 400, 1598], [[7, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11380 : b11380.2.all (fun w => decide (numericShortKey w = b11380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11380 : (mixedCheck b11380 || distinguishes numericPairs b11380) = true := by
  rw [show mixedCheck b11380 = true from (numericMixedCheck_eq b11380).symm.trans (by decide +kernel : numericMixedCheck b11380 = true), Bool.true_or]

private theorem pass11380 : (mixedCheck b11380 || distinguishes numericPairs b11380 || distinguishes area38Feature b11380) = true := by
  rw [baseline11380, Bool.true_or]

def b11381 : Bucket := ([7057, 414, 1694], [[8, 8, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11381 : b11381.2.all (fun w => decide (numericShortKey w = b11381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11381 : (mixedCheck b11381 || distinguishes numericPairs b11381) = true := by
  rw [show mixedCheck b11381 = true from (numericMixedCheck_eq b11381).symm.trans (by decide +kernel : numericMixedCheck b11381 = true), Bool.true_or]

private theorem pass11381 : (mixedCheck b11381 || distinguishes numericPairs b11381 || distinguishes area38Feature b11381) = true := by
  rw [baseline11381, Bool.true_or]

def b11382 : Bucket := ([7058, 411, 1664], [[9, 9, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11382 : b11382.2.all (fun w => decide (numericShortKey w = b11382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11382 : (mixedCheck b11382 || distinguishes numericPairs b11382) = true := by
  rw [show mixedCheck b11382 = true from (numericMixedCheck_eq b11382).symm.trans (by decide +kernel : numericMixedCheck b11382 = true), Bool.true_or]

private theorem pass11382 : (mixedCheck b11382 || distinguishes numericPairs b11382 || distinguishes area38Feature b11382) = true := by
  rw [baseline11382, Bool.true_or]

def b11383 : Bucket := ([7059, 418, 1722], [[8, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11383 : b11383.2.all (fun w => decide (numericShortKey w = b11383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11383 : (mixedCheck b11383 || distinguishes numericPairs b11383) = true := by
  rw [show mixedCheck b11383 = true from (numericMixedCheck_eq b11383).symm.trans (by decide +kernel : numericMixedCheck b11383 = true), Bool.true_or]

private theorem pass11383 : (mixedCheck b11383 || distinguishes numericPairs b11383 || distinguishes area38Feature b11383) = true := by
  rw [baseline11383, Bool.true_or]

def b11384 : Bucket := ([7060, 402, 1637], [[9, 5, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11384 : b11384.2.all (fun w => decide (numericShortKey w = b11384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11384 : (mixedCheck b11384 || distinguishes numericPairs b11384) = true := by
  rw [show mixedCheck b11384 = true from (numericMixedCheck_eq b11384).symm.trans (by decide +kernel : numericMixedCheck b11384 = true), Bool.true_or]

private theorem pass11384 : (mixedCheck b11384 || distinguishes numericPairs b11384 || distinguishes area38Feature b11384) = true := by
  rw [baseline11384, Bool.true_or]

def b11385 : Bucket := ([7060, 410, 1668], [[8, 8, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11385 : b11385.2.all (fun w => decide (numericShortKey w = b11385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11385 : (mixedCheck b11385 || distinguishes numericPairs b11385) = true := by
  rw [show mixedCheck b11385 = true from (numericMixedCheck_eq b11385).symm.trans (by decide +kernel : numericMixedCheck b11385 = true), Bool.true_or]

private theorem pass11385 : (mixedCheck b11385 || distinguishes numericPairs b11385 || distinguishes area38Feature b11385) = true := by
  rw [baseline11385, Bool.true_or]

def b11386 : Bucket := ([7061, 419, 1739], [[10, 9, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11386 : b11386.2.all (fun w => decide (numericShortKey w = b11386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11386 : (mixedCheck b11386 || distinguishes numericPairs b11386) = true := by
  rw [show mixedCheck b11386 = true from (numericMixedCheck_eq b11386).symm.trans (by decide +kernel : numericMixedCheck b11386 = true), Bool.true_or]

private theorem pass11386 : (mixedCheck b11386 || distinguishes numericPairs b11386 || distinguishes area38Feature b11386) = true := by
  rw [baseline11386, Bool.true_or]

def b11387 : Bucket := ([7062, 404, 1646], [[10, 6, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs11387 : b11387.2.all (fun w => decide (numericShortKey w = b11387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11387 : (mixedCheck b11387 || distinguishes numericPairs b11387) = true := by
  rw [show mixedCheck b11387 = true from (numericMixedCheck_eq b11387).symm.trans (by decide +kernel : numericMixedCheck b11387 = true), Bool.true_or]

private theorem pass11387 : (mixedCheck b11387 || distinguishes numericPairs b11387 || distinguishes area38Feature b11387) = true := by
  rw [baseline11387, Bool.true_or]

def b11388 : Bucket := ([7063, 401, 1594], [[9, 6, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs11388 : b11388.2.all (fun w => decide (numericShortKey w = b11388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11388 : (mixedCheck b11388 || distinguishes numericPairs b11388) = true := by
  rw [show mixedCheck b11388 = true from (numericMixedCheck_eq b11388).symm.trans (by decide +kernel : numericMixedCheck b11388 = true), Bool.true_or]

private theorem pass11388 : (mixedCheck b11388 || distinguishes numericPairs b11388 || distinguishes area38Feature b11388) = true := by
  rw [baseline11388, Bool.true_or]

def b11389 : Bucket := ([7064, 412, 1691], [[9, 8, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11389 : b11389.2.all (fun w => decide (numericShortKey w = b11389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11389 : (mixedCheck b11389 || distinguishes numericPairs b11389) = true := by
  rw [show mixedCheck b11389 = true from (numericMixedCheck_eq b11389).symm.trans (by decide +kernel : numericMixedCheck b11389 = true), Bool.true_or]

private theorem pass11389 : (mixedCheck b11389 || distinguishes numericPairs b11389 || distinguishes area38Feature b11389) = true := by
  rw [baseline11389, Bool.true_or]

def b11390 : Bucket := ([7064, 416, 1697], [[8, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11390 : b11390.2.all (fun w => decide (numericShortKey w = b11390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11390 : (mixedCheck b11390 || distinguishes numericPairs b11390) = true := by
  rw [show mixedCheck b11390 = true from (numericMixedCheck_eq b11390).symm.trans (by decide +kernel : numericMixedCheck b11390 = true), Bool.true_or]

private theorem pass11390 : (mixedCheck b11390 || distinguishes numericPairs b11390 || distinguishes area38Feature b11390) = true := by
  rw [baseline11390, Bool.true_or]

def b11391 : Bucket := ([7065, 432, 1829], [[12, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11391 : b11391.2.all (fun w => decide (numericShortKey w = b11391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11391 : (mixedCheck b11391 || distinguishes numericPairs b11391) = true := by
  rw [show mixedCheck b11391 = true from (numericMixedCheck_eq b11391).symm.trans (by decide +kernel : numericMixedCheck b11391 = true), Bool.true_or]

private theorem pass11391 : (mixedCheck b11391 || distinguishes numericPairs b11391 || distinguishes area38Feature b11391) = true := by
  rw [baseline11391, Bool.true_or]

def chunk88 : List Bucket := [b11264, b11265, b11266, b11267, b11268, b11269, b11270, b11271, b11272, b11273, b11274, b11275, b11276, b11277, b11278, b11279, b11280, b11281, b11282, b11283, b11284, b11285, b11286, b11287, b11288, b11289, b11290, b11291, b11292, b11293, b11294, b11295, b11296, b11297, b11298, b11299, b11300, b11301, b11302, b11303, b11304, b11305, b11306, b11307, b11308, b11309, b11310, b11311, b11312, b11313, b11314, b11315, b11316, b11317, b11318, b11319, b11320, b11321, b11322, b11323, b11324, b11325, b11326, b11327, b11328, b11329, b11330, b11331, b11332, b11333, b11334, b11335, b11336, b11337, b11338, b11339, b11340, b11341, b11342, b11343, b11344, b11345, b11346, b11347, b11348, b11349, b11350, b11351, b11352, b11353, b11354, b11355, b11356, b11357, b11358, b11359, b11360, b11361, b11362, b11363, b11364, b11365, b11366, b11367, b11368, b11369, b11370, b11371, b11372, b11373, b11374, b11375, b11376, b11377, b11378, b11379, b11380, b11381, b11382, b11383, b11384, b11385, b11386, b11387, b11388, b11389, b11390, b11391]

theorem chunk88_checks : chunk88.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk88, List.all_cons, List.all_nil, Bool.true_and, pass11264, pass11265, pass11266, pass11267, pass11268, pass11269, pass11270, pass11271, pass11272, pass11273, pass11274, pass11275, pass11276, pass11277, pass11278, pass11279, pass11280, pass11281, pass11282, pass11283, pass11284, pass11285, pass11286, pass11287, pass11288, pass11289, pass11290, pass11291, pass11292, pass11293, pass11294, pass11295, pass11296, pass11297, pass11298, pass11299, pass11300, pass11301, pass11302, pass11303, pass11304, pass11305, pass11306, pass11307, pass11308, pass11309, pass11310, pass11311, pass11312, pass11313, pass11314, pass11315, pass11316, pass11317, pass11318, pass11319, pass11320, pass11321, pass11322, pass11323, pass11324, pass11325, pass11326, pass11327, pass11328, pass11329, pass11330, pass11331, pass11332, pass11333, pass11334, pass11335, pass11336, pass11337, pass11338, pass11339, pass11340, pass11341, pass11342, pass11343, pass11344, pass11345, pass11346, pass11347, pass11348, pass11349, pass11350, pass11351, pass11352, pass11353, pass11354, pass11355, pass11356, pass11357, pass11358, pass11359, pass11360, pass11361, pass11362, pass11363, pass11364, pass11365, pass11366, pass11367, pass11368, pass11369, pass11370, pass11371, pass11372, pass11373, pass11374, pass11375, pass11376, pass11377, pass11378, pass11379, pass11380, pass11381, pass11382, pass11383, pass11384, pass11385, pass11386, pass11387, pass11388, pass11389, pass11390, pass11391]

theorem chunk88_keys : chunk88.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk88, List.all_cons, List.all_nil, Bool.true_and, hs11264, hs11265, hs11266, hs11267, hs11268, hs11269, hs11270, hs11271, hs11272, hs11273, hs11274, hs11275, hs11276, hs11277, hs11278, hs11279, hs11280, hs11281, hs11282, hs11283, hs11284, hs11285, hs11286, hs11287, hs11288, hs11289, hs11290, hs11291, hs11292, hs11293, hs11294, hs11295, hs11296, hs11297, hs11298, hs11299, hs11300, hs11301, hs11302, hs11303, hs11304, hs11305, hs11306, hs11307, hs11308, hs11309, hs11310, hs11311, hs11312, hs11313, hs11314, hs11315, hs11316, hs11317, hs11318, hs11319, hs11320, hs11321, hs11322, hs11323, hs11324, hs11325, hs11326, hs11327, hs11328, hs11329, hs11330, hs11331, hs11332, hs11333, hs11334, hs11335, hs11336, hs11337, hs11338, hs11339, hs11340, hs11341, hs11342, hs11343, hs11344, hs11345, hs11346, hs11347, hs11348, hs11349, hs11350, hs11351, hs11352, hs11353, hs11354, hs11355, hs11356, hs11357, hs11358, hs11359, hs11360, hs11361, hs11362, hs11363, hs11364, hs11365, hs11366, hs11367, hs11368, hs11369, hs11370, hs11371, hs11372, hs11373, hs11374, hs11375, hs11376, hs11377, hs11378, hs11379, hs11380, hs11381, hs11382, hs11383, hs11384, hs11385, hs11386, hs11387, hs11388, hs11389, hs11390, hs11391]

end AllDiagrams.NumericCompact38
