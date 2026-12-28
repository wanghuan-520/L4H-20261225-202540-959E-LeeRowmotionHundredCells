import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6272 : Bucket := ([4334, 362, 1312], [[7, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6272 : b6272.2.all (fun w => decide (numericShortKey w = b6272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6272 : (mixedCheck b6272 || distinguishes numericPairs b6272) = true := by
  rw [show mixedCheck b6272 = true from (numericMixedCheck_eq b6272).symm.trans (by decide +kernel : numericMixedCheck b6272 = true), Bool.true_or]

def b6273 : Bucket := ([4335, 342, 1199], [[7, 6, 6, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs6273 : b6273.2.all (fun w => decide (numericShortKey w = b6273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6273 : (mixedCheck b6273 || distinguishes numericPairs b6273) = true := by
  rw [show mixedCheck b6273 = true from (numericMixedCheck_eq b6273).symm.trans (by decide +kernel : numericMixedCheck b6273 = true), Bool.true_or]

def b6274 : Bucket := ([4335, 343, 1200], [[7, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6274 : b6274.2.all (fun w => decide (numericShortKey w = b6274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6274 : (mixedCheck b6274 || distinguishes numericPairs b6274) = true := by
  rw [show mixedCheck b6274 = true from (numericMixedCheck_eq b6274).symm.trans (by decide +kernel : numericMixedCheck b6274 = true), Bool.true_or]

def b6275 : Bucket := ([4336, 339, 1168], [[8, 7, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs6275 : b6275.2.all (fun w => decide (numericShortKey w = b6275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6275 : (mixedCheck b6275 || distinguishes numericPairs b6275) = true := by
  rw [show mixedCheck b6275 = true from (numericMixedCheck_eq b6275).symm.trans (by decide +kernel : numericMixedCheck b6275 = true), Bool.true_or]

def b6276 : Bucket := ([4337, 357, 1268], [[7, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6276 : b6276.2.all (fun w => decide (numericShortKey w = b6276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6276 : (mixedCheck b6276 || distinguishes numericPairs b6276) = true := by
  rw [show mixedCheck b6276 = true from (numericMixedCheck_eq b6276).symm.trans (by decide +kernel : numericMixedCheck b6276 = true), Bool.true_or]

def b6277 : Bucket := ([4337, 380, 1429], [[11, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6277 : b6277.2.all (fun w => decide (numericShortKey w = b6277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6277 : (mixedCheck b6277 || distinguishes numericPairs b6277) = true := by
  rw [show mixedCheck b6277 = true from (numericMixedCheck_eq b6277).symm.trans (by decide +kernel : numericMixedCheck b6277 = true), Bool.true_or]

def b6278 : Bucket := ([4338, 339, 1175], [[8, 8, 5, 4, 4, 4, 1, 1, 1]])

private theorem hs6278 : b6278.2.all (fun w => decide (numericShortKey w = b6278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6278 : (mixedCheck b6278 || distinguishes numericPairs b6278) = true := by
  rw [show mixedCheck b6278 = true from (numericMixedCheck_eq b6278).symm.trans (by decide +kernel : numericMixedCheck b6278 = true), Bool.true_or]

def b6279 : Bucket := ([4338, 346, 1230], [[7, 7, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs6279 : b6279.2.all (fun w => decide (numericShortKey w = b6279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6279 : (mixedCheck b6279 || distinguishes numericPairs b6279) = true := by
  rw [show mixedCheck b6279 = true from (numericMixedCheck_eq b6279).symm.trans (by decide +kernel : numericMixedCheck b6279 = true), Bool.true_or]

def b6280 : Bucket := ([4338, 348, 1207], [[7, 6, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6280 : b6280.2.all (fun w => decide (numericShortKey w = b6280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6280 : (mixedCheck b6280 || distinguishes numericPairs b6280) = true := by
  rw [show mixedCheck b6280 = true from (numericMixedCheck_eq b6280).symm.trans (by decide +kernel : numericMixedCheck b6280 = true), Bool.true_or]

def b6281 : Bucket := ([4338, 359, 1304], [[8, 7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6281 : b6281.2.all (fun w => decide (numericShortKey w = b6281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6281 : (mixedCheck b6281 || distinguishes numericPairs b6281) = true := by
  rw [show mixedCheck b6281 = true from (numericMixedCheck_eq b6281).symm.trans (by decide +kernel : numericMixedCheck b6281 = true), Bool.true_or]

def b6282 : Bucket := ([4338, 366, 1318], [[7, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6282 : b6282.2.all (fun w => decide (numericShortKey w = b6282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6282 : (mixedCheck b6282 || distinguishes numericPairs b6282) = true := by
  rw [show mixedCheck b6282 = true from (numericMixedCheck_eq b6282).symm.trans (by decide +kernel : numericMixedCheck b6282 = true), Bool.true_or]

def b6283 : Bucket := ([4339, 369, 1314], [[8, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6283 : b6283.2.all (fun w => decide (numericShortKey w = b6283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6283 : (mixedCheck b6283 || distinguishes numericPairs b6283) = true := by
  rw [show mixedCheck b6283 = true from (numericMixedCheck_eq b6283).symm.trans (by decide +kernel : numericMixedCheck b6283 = true), Bool.true_or]

def b6284 : Bucket := ([4339, 369, 1396], [[10, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6284 : b6284.2.all (fun w => decide (numericShortKey w = b6284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6284 : (mixedCheck b6284 || distinguishes numericPairs b6284) = true := by
  rw [show mixedCheck b6284 = true from (numericMixedCheck_eq b6284).symm.trans (by decide +kernel : numericMixedCheck b6284 = true), Bool.true_or]

def b6285 : Bucket := ([4339, 377, 1382], [[10, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6285 : b6285.2.all (fun w => decide (numericShortKey w = b6285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6285 : (mixedCheck b6285 || distinguishes numericPairs b6285) = true := by
  rw [show mixedCheck b6285 = true from (numericMixedCheck_eq b6285).symm.trans (by decide +kernel : numericMixedCheck b6285 = true), Bool.true_or]

def b6286 : Bucket := ([4340, 336, 1152], [[7, 7, 5, 4, 4, 3, 3, 2, 1]])

private theorem hs6286 : b6286.2.all (fun w => decide (numericShortKey w = b6286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6286 : (mixedCheck b6286 || distinguishes numericPairs b6286) = true := by
  rw [show mixedCheck b6286 = true from (numericMixedCheck_eq b6286).symm.trans (by decide +kernel : numericMixedCheck b6286 = true), Bool.true_or]

def b6287 : Bucket := ([4340, 363, 1360], [[9, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6287 : b6287.2.all (fun w => decide (numericShortKey w = b6287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6287 : (mixedCheck b6287 || distinguishes numericPairs b6287) = true := by
  rw [show mixedCheck b6287 = true from (numericMixedCheck_eq b6287).symm.trans (by decide +kernel : numericMixedCheck b6287 = true), Bool.true_or]

def b6288 : Bucket := ([4340, 368, 1370], [[10, 8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6288 : b6288.2.all (fun w => decide (numericShortKey w = b6288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6288 : (mixedCheck b6288 || distinguishes numericPairs b6288) = true := by
  rw [show mixedCheck b6288 = true from (numericMixedCheck_eq b6288).symm.trans (by decide +kernel : numericMixedCheck b6288 = true), Bool.true_or]

def b6289 : Bucket := ([4340, 377, 1401], [[11, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6289 : b6289.2.all (fun w => decide (numericShortKey w = b6289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6289 : (mixedCheck b6289 || distinguishes numericPairs b6289) = true := by
  rw [show mixedCheck b6289 = true from (numericMixedCheck_eq b6289).symm.trans (by decide +kernel : numericMixedCheck b6289 = true), Bool.true_or]

def b6290 : Bucket := ([4341, 355, 1255], [[7, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6290 : b6290.2.all (fun w => decide (numericShortKey w = b6290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6290 : (mixedCheck b6290 || distinguishes numericPairs b6290) = true := by
  rw [show mixedCheck b6290 = true from (numericMixedCheck_eq b6290).symm.trans (by decide +kernel : numericMixedCheck b6290 = true), Bool.true_or]

def b6291 : Bucket := ([4341, 376, 1391], [[10, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6291 : b6291.2.all (fun w => decide (numericShortKey w = b6291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6291 : (mixedCheck b6291 || distinguishes numericPairs b6291) = true := by
  rw [show mixedCheck b6291 = true from (numericMixedCheck_eq b6291).symm.trans (by decide +kernel : numericMixedCheck b6291 = true), Bool.true_or]

def b6292 : Bucket := ([4342, 370, 1368], [[8, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6292 : b6292.2.all (fun w => decide (numericShortKey w = b6292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6292 : (mixedCheck b6292 || distinguishes numericPairs b6292) = true := by
  rw [show mixedCheck b6292 = true from (numericMixedCheck_eq b6292).symm.trans (by decide +kernel : numericMixedCheck b6292 = true), Bool.true_or]

def b6293 : Bucket := ([4343, 365, 1307], [[7, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6293 : b6293.2.all (fun w => decide (numericShortKey w = b6293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6293 : (mixedCheck b6293 || distinguishes numericPairs b6293) = true := by
  rw [show mixedCheck b6293 = true from (numericMixedCheck_eq b6293).symm.trans (by decide +kernel : numericMixedCheck b6293 = true), Bool.true_or]

def b6294 : Bucket := ([4344, 366, 1355], [[8, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6294 : b6294.2.all (fun w => decide (numericShortKey w = b6294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6294 : (mixedCheck b6294 || distinguishes numericPairs b6294) = true := by
  rw [show mixedCheck b6294 = true from (numericMixedCheck_eq b6294).symm.trans (by decide +kernel : numericMixedCheck b6294 = true), Bool.true_or]

def b6295 : Bucket := ([4345, 342, 1187], [[7, 7, 7, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs6295 : b6295.2.all (fun w => decide (numericShortKey w = b6295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6295 : (mixedCheck b6295 || distinguishes numericPairs b6295) = true := by
  rw [show mixedCheck b6295 = true from (numericMixedCheck_eq b6295).symm.trans (by decide +kernel : numericMixedCheck b6295 = true), Bool.true_or]

def b6296 : Bucket := ([4345, 344, 1205], [[7, 7, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs6296 : b6296.2.all (fun w => decide (numericShortKey w = b6296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6296 : (mixedCheck b6296 || distinguishes numericPairs b6296) = true := by
  rw [show mixedCheck b6296 = true from (numericMixedCheck_eq b6296).symm.trans (by decide +kernel : numericMixedCheck b6296 = true), Bool.true_or]

def b6297 : Bucket := ([4345, 369, 1342], [[8, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6297 : b6297.2.all (fun w => decide (numericShortKey w = b6297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6297 : (mixedCheck b6297 || distinguishes numericPairs b6297) = true := by
  rw [show mixedCheck b6297 = true from (numericMixedCheck_eq b6297).symm.trans (by decide +kernel : numericMixedCheck b6297 = true), Bool.true_or]

def b6298 : Bucket := ([4346, 350, 1236], [[6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6298 : b6298.2.all (fun w => decide (numericShortKey w = b6298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6298 : (mixedCheck b6298 || distinguishes numericPairs b6298) = true := by
  rw [show mixedCheck b6298 = true from (numericMixedCheck_eq b6298).symm.trans (by decide +kernel : numericMixedCheck b6298 = true), Bool.true_or]

def b6299 : Bucket := ([4346, 377, 1417], [[10, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6299 : b6299.2.all (fun w => decide (numericShortKey w = b6299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6299 : (mixedCheck b6299 || distinguishes numericPairs b6299) = true := by
  rw [show mixedCheck b6299 = true from (numericMixedCheck_eq b6299).symm.trans (by decide +kernel : numericMixedCheck b6299 = true), Bool.true_or]

def b6300 : Bucket := ([4346, 378, 1432], [[12, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6300 : b6300.2.all (fun w => decide (numericShortKey w = b6300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6300 : (mixedCheck b6300 || distinguishes numericPairs b6300) = true := by
  rw [show mixedCheck b6300 = true from (numericMixedCheck_eq b6300).symm.trans (by decide +kernel : numericMixedCheck b6300 = true), Bool.true_or]

def b6301 : Bucket := ([4346, 382, 1442], [[13, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6301 : b6301.2.all (fun w => decide (numericShortKey w = b6301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6301 : (mixedCheck b6301 || distinguishes numericPairs b6301) = true := by
  rw [show mixedCheck b6301 = true from (numericMixedCheck_eq b6301).symm.trans (by decide +kernel : numericMixedCheck b6301 = true), Bool.true_or]

def b6302 : Bucket := ([4347, 335, 1174], [[8, 5, 4, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs6302 : b6302.2.all (fun w => decide (numericShortKey w = b6302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6302 : (mixedCheck b6302 || distinguishes numericPairs b6302) = true := by
  rw [show mixedCheck b6302 = true from (numericMixedCheck_eq b6302).symm.trans (by decide +kernel : numericMixedCheck b6302 = true), Bool.true_or]

def b6303 : Bucket := ([4347, 339, 1180], [[7, 5, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs6303 : b6303.2.all (fun w => decide (numericShortKey w = b6303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6303 : (mixedCheck b6303 || distinguishes numericPairs b6303) = true := by
  rw [show mixedCheck b6303 = true from (numericMixedCheck_eq b6303).symm.trans (by decide +kernel : numericMixedCheck b6303 = true), Bool.true_or]

def b6304 : Bucket := ([4347, 353, 1248], [[7, 7, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6304 : b6304.2.all (fun w => decide (numericShortKey w = b6304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6304 : (mixedCheck b6304 || distinguishes numericPairs b6304) = true := by
  rw [show mixedCheck b6304 = true from (numericMixedCheck_eq b6304).symm.trans (by decide +kernel : numericMixedCheck b6304 = true), Bool.true_or]

def b6305 : Bucket := ([4347, 360, 1342], [[10, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs6305 : b6305.2.all (fun w => decide (numericShortKey w = b6305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6305 : (mixedCheck b6305 || distinguishes numericPairs b6305) = true := by
  rw [show mixedCheck b6305 = true from (numericMixedCheck_eq b6305).symm.trans (by decide +kernel : numericMixedCheck b6305 = true), Bool.true_or]

def b6306 : Bucket := ([4348, 363, 1301], [[7, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6306 : b6306.2.all (fun w => decide (numericShortKey w = b6306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6306 : (mixedCheck b6306 || distinguishes numericPairs b6306) = true := by
  rw [show mixedCheck b6306 = true from (numericMixedCheck_eq b6306).symm.trans (by decide +kernel : numericMixedCheck b6306 = true), Bool.true_or]

def b6307 : Bucket := ([4349, 334, 1144], [[8, 6, 6, 5, 4, 3, 2, 2], [8, 8, 6, 5, 4, 3, 1, 1]])

private theorem hs6307 : b6307.2.all (fun w => decide (numericShortKey w = b6307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6307 : (mixedCheck b6307 || distinguishes numericPairs b6307) = true := by
  rw [show mixedCheck b6307 = true from (numericMixedCheck_eq b6307).symm.trans (by decide +kernel : numericMixedCheck b6307 = true), Bool.true_or]

def b6308 : Bucket := ([4349, 340, 1209], [[8, 5, 4, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs6308 : b6308.2.all (fun w => decide (numericShortKey w = b6308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6308 : (mixedCheck b6308 || distinguishes numericPairs b6308) = true := by
  rw [show mixedCheck b6308 = true from (numericMixedCheck_eq b6308).symm.trans (by decide +kernel : numericMixedCheck b6308 = true), Bool.true_or]

def b6309 : Bucket := ([4349, 359, 1334], [[10, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6309 : b6309.2.all (fun w => decide (numericShortKey w = b6309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6309 : (mixedCheck b6309 || distinguishes numericPairs b6309) = true := by
  rw [show mixedCheck b6309 = true from (numericMixedCheck_eq b6309).symm.trans (by decide +kernel : numericMixedCheck b6309 = true), Bool.true_or]

def b6310 : Bucket := ([4349, 364, 1303], [[8, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6310 : b6310.2.all (fun w => decide (numericShortKey w = b6310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6310 : (mixedCheck b6310 || distinguishes numericPairs b6310) = true := by
  rw [show mixedCheck b6310 = true from (numericMixedCheck_eq b6310).symm.trans (by decide +kernel : numericMixedCheck b6310 = true), Bool.true_or]

def b6311 : Bucket := ([4349, 366, 1347], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6311 : b6311.2.all (fun w => decide (numericShortKey w = b6311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6311 : (mixedCheck b6311 || distinguishes numericPairs b6311) = true := by
  rw [show mixedCheck b6311 = true from (numericMixedCheck_eq b6311).symm.trans (by decide +kernel : numericMixedCheck b6311 = true), Bool.true_or]

def b6312 : Bucket := ([4349, 371, 1367], [[8, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6312 : b6312.2.all (fun w => decide (numericShortKey w = b6312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6312 : (mixedCheck b6312 || distinguishes numericPairs b6312) = true := by
  rw [show mixedCheck b6312 = true from (numericMixedCheck_eq b6312).symm.trans (by decide +kernel : numericMixedCheck b6312 = true), Bool.true_or]

def b6313 : Bucket := ([4349, 380, 1457], [[12, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6313 : b6313.2.all (fun w => decide (numericShortKey w = b6313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6313 : (mixedCheck b6313 || distinguishes numericPairs b6313) = true := by
  rw [show mixedCheck b6313 = true from (numericMixedCheck_eq b6313).symm.trans (by decide +kernel : numericMixedCheck b6313 = true), Bool.true_or]

def b6314 : Bucket := ([4350, 369, 1388], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6314 : b6314.2.all (fun w => decide (numericShortKey w = b6314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6314 : (mixedCheck b6314 || distinguishes numericPairs b6314) = true := by
  rw [show mixedCheck b6314 = true from (numericMixedCheck_eq b6314).symm.trans (by decide +kernel : numericMixedCheck b6314 = true), Bool.true_or]

def b6315 : Bucket := ([4350, 371, 1361], [[9, 9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6315 : b6315.2.all (fun w => decide (numericShortKey w = b6315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6315 : (mixedCheck b6315 || distinguishes numericPairs b6315) = true := by
  rw [show mixedCheck b6315 = true from (numericMixedCheck_eq b6315).symm.trans (by decide +kernel : numericMixedCheck b6315 = true), Bool.true_or]

def b6316 : Bucket := ([4351, 339, 1154], [[8, 7, 7, 4, 3, 3, 2, 2], [8, 8, 6, 4, 3, 3, 3, 1]])

private theorem hs6316 : b6316.2.all (fun w => decide (numericShortKey w = b6316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6316 : (mixedCheck b6316 || distinguishes numericPairs b6316) = true := by
  rw [show mixedCheck b6316 = true from (numericMixedCheck_eq b6316).symm.trans (by decide +kernel : numericMixedCheck b6316 = true), Bool.true_or]

def b6317 : Bucket := ([4351, 348, 1228], [[8, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6317 : b6317.2.all (fun w => decide (numericShortKey w = b6317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6317 : (mixedCheck b6317 || distinguishes numericPairs b6317) = true := by
  rw [show mixedCheck b6317 = true from (numericMixedCheck_eq b6317).symm.trans (by decide +kernel : numericMixedCheck b6317 = true), Bool.true_or]

def b6318 : Bucket := ([4353, 336, 1180], [[8, 5, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs6318 : b6318.2.all (fun w => decide (numericShortKey w = b6318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6318 : (mixedCheck b6318 || distinguishes numericPairs b6318) = true := by
  rw [show mixedCheck b6318 = true from (numericMixedCheck_eq b6318).symm.trans (by decide +kernel : numericMixedCheck b6318 = true), Bool.true_or]

def b6319 : Bucket := ([4353, 361, 1304], [[7, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6319 : b6319.2.all (fun w => decide (numericShortKey w = b6319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6319 : (mixedCheck b6319 || distinguishes numericPairs b6319) = true := by
  rw [show mixedCheck b6319 = true from (numericMixedCheck_eq b6319).symm.trans (by decide +kernel : numericMixedCheck b6319 = true), Bool.true_or]

def b6320 : Bucket := ([4354, 363, 1316], [[7, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6320 : b6320.2.all (fun w => decide (numericShortKey w = b6320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6320 : (mixedCheck b6320 || distinguishes numericPairs b6320) = true := by
  rw [show mixedCheck b6320 = true from (numericMixedCheck_eq b6320).symm.trans (by decide +kernel : numericMixedCheck b6320 = true), Bool.true_or]

def b6321 : Bucket := ([4355, 361, 1339], [[8, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6321 : b6321.2.all (fun w => decide (numericShortKey w = b6321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6321 : (mixedCheck b6321 || distinguishes numericPairs b6321) = true := by
  rw [show mixedCheck b6321 = true from (numericMixedCheck_eq b6321).symm.trans (by decide +kernel : numericMixedCheck b6321 = true), Bool.true_or]

def b6322 : Bucket := ([4356, 372, 1397], [[9, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6322 : b6322.2.all (fun w => decide (numericShortKey w = b6322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6322 : (mixedCheck b6322 || distinguishes numericPairs b6322) = true := by
  rw [show mixedCheck b6322 = true from (numericMixedCheck_eq b6322).symm.trans (by decide +kernel : numericMixedCheck b6322 = true), Bool.true_or]

def b6323 : Bucket := ([4357, 376, 1429], [[11, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6323 : b6323.2.all (fun w => decide (numericShortKey w = b6323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6323 : (mixedCheck b6323 || distinguishes numericPairs b6323) = true := by
  rw [show mixedCheck b6323 = true from (numericMixedCheck_eq b6323).symm.trans (by decide +kernel : numericMixedCheck b6323 = true), Bool.true_or]

def b6324 : Bucket := ([4359, 354, 1300], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6324 : b6324.2.all (fun w => decide (numericShortKey w = b6324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6324 : (mixedCheck b6324 || distinguishes numericPairs b6324) = true := by
  rw [show mixedCheck b6324 = true from (numericMixedCheck_eq b6324).symm.trans (by decide +kernel : numericMixedCheck b6324 = true), Bool.true_or]

def b6325 : Bucket := ([4359, 366, 1352], [[9, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6325 : b6325.2.all (fun w => decide (numericShortKey w = b6325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6325 : (mixedCheck b6325 || distinguishes numericPairs b6325) = true := by
  rw [show mixedCheck b6325 = true from (numericMixedCheck_eq b6325).symm.trans (by decide +kernel : numericMixedCheck b6325 = true), Bool.true_or]

def b6326 : Bucket := ([4359, 368, 1382], [[9, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6326 : b6326.2.all (fun w => decide (numericShortKey w = b6326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6326 : (mixedCheck b6326 || distinguishes numericPairs b6326) = true := by
  rw [show mixedCheck b6326 = true from (numericMixedCheck_eq b6326).symm.trans (by decide +kernel : numericMixedCheck b6326 = true), Bool.true_or]

def b6327 : Bucket := ([4360, 366, 1336], [[9, 9, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6327 : b6327.2.all (fun w => decide (numericShortKey w = b6327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6327 : (mixedCheck b6327 || distinguishes numericPairs b6327) = true := by
  rw [show mixedCheck b6327 = true from (numericMixedCheck_eq b6327).symm.trans (by decide +kernel : numericMixedCheck b6327 = true), Bool.true_or]

def b6328 : Bucket := ([4360, 371, 1376], [[9, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6328 : b6328.2.all (fun w => decide (numericShortKey w = b6328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6328 : (mixedCheck b6328 || distinguishes numericPairs b6328) = true := by
  rw [show mixedCheck b6328 = true from (numericMixedCheck_eq b6328).symm.trans (by decide +kernel : numericMixedCheck b6328 = true), Bool.true_or]

def b6329 : Bucket := ([4360, 379, 1456], [[11, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6329 : b6329.2.all (fun w => decide (numericShortKey w = b6329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6329 : (mixedCheck b6329 || distinguishes numericPairs b6329) = true := by
  rw [show mixedCheck b6329 = true from (numericMixedCheck_eq b6329).symm.trans (by decide +kernel : numericMixedCheck b6329 = true), Bool.true_or]

def b6330 : Bucket := ([4361, 345, 1213], [[8, 5, 5, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs6330 : b6330.2.all (fun w => decide (numericShortKey w = b6330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6330 : (mixedCheck b6330 || distinguishes numericPairs b6330) = true := by
  rw [show mixedCheck b6330 = true from (numericMixedCheck_eq b6330).symm.trans (by decide +kernel : numericMixedCheck b6330 = true), Bool.true_or]

def b6331 : Bucket := ([4361, 350, 1242], [[8, 8, 7, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs6331 : b6331.2.all (fun w => decide (numericShortKey w = b6331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6331 : (mixedCheck b6331 || distinguishes numericPairs b6331) = true := by
  rw [show mixedCheck b6331 = true from (numericMixedCheck_eq b6331).symm.trans (by decide +kernel : numericMixedCheck b6331 = true), Bool.true_or]

def b6332 : Bucket := ([4361, 370, 1388], [[9, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6332 : b6332.2.all (fun w => decide (numericShortKey w = b6332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6332 : (mixedCheck b6332 || distinguishes numericPairs b6332) = true := by
  rw [show mixedCheck b6332 = true from (numericMixedCheck_eq b6332).symm.trans (by decide +kernel : numericMixedCheck b6332 = true), Bool.true_or]

def b6333 : Bucket := ([4361, 371, 1409], [[11, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6333 : b6333.2.all (fun w => decide (numericShortKey w = b6333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6333 : (mixedCheck b6333 || distinguishes numericPairs b6333) = true := by
  rw [show mixedCheck b6333 = true from (numericMixedCheck_eq b6333).symm.trans (by decide +kernel : numericMixedCheck b6333 = true), Bool.true_or]

def b6334 : Bucket := ([4362, 330, 1124], [[8, 7, 5, 5, 4, 4, 2, 1], [8, 7, 6, 6, 4, 2, 2, 1]])

private theorem hs6334 : b6334.2.all (fun w => decide (numericShortKey w = b6334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6334 : (mixedCheck b6334 || distinguishes numericPairs b6334) = true := by
  rw [show mixedCheck b6334 = true from (numericMixedCheck_eq b6334).symm.trans (by decide +kernel : numericMixedCheck b6334 = true), Bool.true_or]

def b6335 : Bucket := ([4362, 336, 1184], [[8, 5, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs6335 : b6335.2.all (fun w => decide (numericShortKey w = b6335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6335 : (mixedCheck b6335 || distinguishes numericPairs b6335) = true := by
  rw [show mixedCheck b6335 = true from (numericMixedCheck_eq b6335).symm.trans (by decide +kernel : numericMixedCheck b6335 = true), Bool.true_or]

def b6336 : Bucket := ([4362, 349, 1229], [[7, 7, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs6336 : b6336.2.all (fun w => decide (numericShortKey w = b6336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6336 : (mixedCheck b6336 || distinguishes numericPairs b6336) = true := by
  rw [show mixedCheck b6336 = true from (numericMixedCheck_eq b6336).symm.trans (by decide +kernel : numericMixedCheck b6336 = true), Bool.true_or]

def b6337 : Bucket := ([4362, 383, 1463], [[13, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6337 : b6337.2.all (fun w => decide (numericShortKey w = b6337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6337 : (mixedCheck b6337 || distinguishes numericPairs b6337) = true := by
  rw [show mixedCheck b6337 = true from (numericMixedCheck_eq b6337).symm.trans (by decide +kernel : numericMixedCheck b6337 = true), Bool.true_or]

def b6338 : Bucket := ([4363, 363, 1350], [[8, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6338 : b6338.2.all (fun w => decide (numericShortKey w = b6338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6338 : (mixedCheck b6338 || distinguishes numericPairs b6338) = true := by
  rw [show mixedCheck b6338 = true from (numericMixedCheck_eq b6338).symm.trans (by decide +kernel : numericMixedCheck b6338 = true), Bool.true_or]

def b6339 : Bucket := ([4364, 337, 1180], [[8, 5, 4, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs6339 : b6339.2.all (fun w => decide (numericShortKey w = b6339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6339 : (mixedCheck b6339 || distinguishes numericPairs b6339) = true := by
  rw [show mixedCheck b6339 = true from (numericMixedCheck_eq b6339).symm.trans (by decide +kernel : numericMixedCheck b6339 = true), Bool.true_or]

def b6340 : Bucket := ([4365, 332, 1146], [[7, 6, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs6340 : b6340.2.all (fun w => decide (numericShortKey w = b6340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6340 : (mixedCheck b6340 || distinguishes numericPairs b6340) = true := by
  rw [show mixedCheck b6340 = true from (numericMixedCheck_eq b6340).symm.trans (by decide +kernel : numericMixedCheck b6340 = true), Bool.true_or]

def b6341 : Bucket := ([4365, 346, 1218], [[6, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6341 : b6341.2.all (fun w => decide (numericShortKey w = b6341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6341 : (mixedCheck b6341 || distinguishes numericPairs b6341) = true := by
  rw [show mixedCheck b6341 = true from (numericMixedCheck_eq b6341).symm.trans (by decide +kernel : numericMixedCheck b6341 = true), Bool.true_or]

def b6342 : Bucket := ([4365, 353, 1245], [[7, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6342 : b6342.2.all (fun w => decide (numericShortKey w = b6342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6342 : (mixedCheck b6342 || distinguishes numericPairs b6342) = true := by
  rw [show mixedCheck b6342 = true from (numericMixedCheck_eq b6342).symm.trans (by decide +kernel : numericMixedCheck b6342 = true), Bool.true_or]

def b6343 : Bucket := ([4365, 369, 1346], [[9, 9, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6343 : b6343.2.all (fun w => decide (numericShortKey w = b6343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6343 : (mixedCheck b6343 || distinguishes numericPairs b6343) = true := by
  rw [show mixedCheck b6343 = true from (numericMixedCheck_eq b6343).symm.trans (by decide +kernel : numericMixedCheck b6343 = true), Bool.true_or]

def b6344 : Bucket := ([4365, 376, 1403], [[10, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6344 : b6344.2.all (fun w => decide (numericShortKey w = b6344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6344 : (mixedCheck b6344 || distinguishes numericPairs b6344) = true := by
  rw [show mixedCheck b6344 = true from (numericMixedCheck_eq b6344).symm.trans (by decide +kernel : numericMixedCheck b6344 = true), Bool.true_or]

def b6345 : Bucket := ([4366, 360, 1304], [[7, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6345 : b6345.2.all (fun w => decide (numericShortKey w = b6345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6345 : (mixedCheck b6345 || distinguishes numericPairs b6345) = true := by
  rw [show mixedCheck b6345 = true from (numericMixedCheck_eq b6345).symm.trans (by decide +kernel : numericMixedCheck b6345 = true), Bool.true_or]

def b6346 : Bucket := ([4367, 354, 1280], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6346 : b6346.2.all (fun w => decide (numericShortKey w = b6346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6346 : (mixedCheck b6346 || distinguishes numericPairs b6346) = true := by
  rw [show mixedCheck b6346 = true from (numericMixedCheck_eq b6346).symm.trans (by decide +kernel : numericMixedCheck b6346 = true), Bool.true_or]

def b6347 : Bucket := ([4367, 382, 1461], [[12, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6347 : b6347.2.all (fun w => decide (numericShortKey w = b6347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6347 : (mixedCheck b6347 || distinguishes numericPairs b6347) = true := by
  rw [show mixedCheck b6347 = true from (numericMixedCheck_eq b6347).symm.trans (by decide +kernel : numericMixedCheck b6347 = true), Bool.true_or]

def b6348 : Bucket := ([4368, 348, 1257], [[9, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs6348 : b6348.2.all (fun w => decide (numericShortKey w = b6348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6348 : (mixedCheck b6348 || distinguishes numericPairs b6348) = true := by
  rw [show mixedCheck b6348 = true from (numericMixedCheck_eq b6348).symm.trans (by decide +kernel : numericMixedCheck b6348 = true), Bool.true_or]

def b6349 : Bucket := ([4368, 352, 1220], [[8, 7, 6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6349 : b6349.2.all (fun w => decide (numericShortKey w = b6349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6349 : (mixedCheck b6349 || distinguishes numericPairs b6349) = true := by
  rw [show mixedCheck b6349 = true from (numericMixedCheck_eq b6349).symm.trans (by decide +kernel : numericMixedCheck b6349 = true), Bool.true_or]

def b6350 : Bucket := ([4368, 381, 1446], [[12, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6350 : b6350.2.all (fun w => decide (numericShortKey w = b6350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6350 : (mixedCheck b6350 || distinguishes numericPairs b6350) = true := by
  rw [show mixedCheck b6350 = true from (numericMixedCheck_eq b6350).symm.trans (by decide +kernel : numericMixedCheck b6350 = true), Bool.true_or]

def b6351 : Bucket := ([4369, 339, 1184], [[8, 6, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs6351 : b6351.2.all (fun w => decide (numericShortKey w = b6351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6351 : (mixedCheck b6351 || distinguishes numericPairs b6351) = true := by
  rw [show mixedCheck b6351 = true from (numericMixedCheck_eq b6351).symm.trans (by decide +kernel : numericMixedCheck b6351 = true), Bool.true_or]

def b6352 : Bucket := ([4369, 351, 1215], [[8, 7, 7, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6352 : b6352.2.all (fun w => decide (numericShortKey w = b6352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6352 : (mixedCheck b6352 || distinguishes numericPairs b6352) = true := by
  rw [show mixedCheck b6352 = true from (numericMixedCheck_eq b6352).symm.trans (by decide +kernel : numericMixedCheck b6352 = true), Bool.true_or]

def b6353 : Bucket := ([4369, 375, 1381], [[9, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6353 : b6353.2.all (fun w => decide (numericShortKey w = b6353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6353 : (mixedCheck b6353 || distinguishes numericPairs b6353) = true := by
  rw [show mixedCheck b6353 = true from (numericMixedCheck_eq b6353).symm.trans (by decide +kernel : numericMixedCheck b6353 = true), Bool.true_or]

def b6354 : Bucket := ([4370, 361, 1330], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6354 : b6354.2.all (fun w => decide (numericShortKey w = b6354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6354 : (mixedCheck b6354 || distinguishes numericPairs b6354) = true := by
  rw [show mixedCheck b6354 = true from (numericMixedCheck_eq b6354).symm.trans (by decide +kernel : numericMixedCheck b6354 = true), Bool.true_or]

def b6355 : Bucket := ([4371, 338, 1196], [[9, 5, 5, 5, 4, 4, 2, 1, 1], [9, 7, 6, 6, 4, 1, 1, 1, 1]])

private theorem hs6355 : b6355.2.all (fun w => decide (numericShortKey w = b6355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6355 : (mixedCheck b6355 || distinguishes numericPairs b6355) = true := by
  rw [show mixedCheck b6355 = true from (numericMixedCheck_eq b6355).symm.trans (by decide +kernel : numericMixedCheck b6355 = true), Bool.true_or]

def b6356 : Bucket := ([4371, 342, 1201], [[8, 5, 4, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs6356 : b6356.2.all (fun w => decide (numericShortKey w = b6356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6356 : (mixedCheck b6356 || distinguishes numericPairs b6356) = true := by
  rw [show mixedCheck b6356 = true from (numericMixedCheck_eq b6356).symm.trans (by decide +kernel : numericMixedCheck b6356 = true), Bool.true_or]

def b6357 : Bucket := ([4371, 353, 1272], [[9, 9, 7, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6357 : b6357.2.all (fun w => decide (numericShortKey w = b6357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6357 : (mixedCheck b6357 || distinguishes numericPairs b6357) = true := by
  rw [show mixedCheck b6357 = true from (numericMixedCheck_eq b6357).symm.trans (by decide +kernel : numericMixedCheck b6357 = true), Bool.true_or]

def b6358 : Bucket := ([4371, 358, 1310], [[10, 6, 3, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6358 : b6358.2.all (fun w => decide (numericShortKey w = b6358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6358 : (mixedCheck b6358 || distinguishes numericPairs b6358) = true := by
  rw [show mixedCheck b6358 = true from (numericMixedCheck_eq b6358).symm.trans (by decide +kernel : numericMixedCheck b6358 = true), Bool.true_or]

def b6359 : Bucket := ([4371, 359, 1294], [[8, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6359 : b6359.2.all (fun w => decide (numericShortKey w = b6359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6359 : (mixedCheck b6359 || distinguishes numericPairs b6359) = true := by
  rw [show mixedCheck b6359 = true from (numericMixedCheck_eq b6359).symm.trans (by decide +kernel : numericMixedCheck b6359 = true), Bool.true_or]

def b6360 : Bucket := ([4375, 347, 1238], [[7, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6360 : b6360.2.all (fun w => decide (numericShortKey w = b6360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6360 : (mixedCheck b6360 || distinguishes numericPairs b6360) = true := by
  rw [show mixedCheck b6360 = true from (numericMixedCheck_eq b6360).symm.trans (by decide +kernel : numericMixedCheck b6360 = true), Bool.true_or]

def b6361 : Bucket := ([4375, 372, 1366], [[9, 9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6361 : b6361.2.all (fun w => decide (numericShortKey w = b6361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6361 : (mixedCheck b6361 || distinguishes numericPairs b6361) = true := by
  rw [show mixedCheck b6361 = true from (numericMixedCheck_eq b6361).symm.trans (by decide +kernel : numericMixedCheck b6361 = true), Bool.true_or]

def b6362 : Bucket := ([4376, 345, 1217], [[6, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6362 : b6362.2.all (fun w => decide (numericShortKey w = b6362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6362 : (mixedCheck b6362 || distinguishes numericPairs b6362) = true := by
  rw [show mixedCheck b6362 = true from (numericMixedCheck_eq b6362).symm.trans (by decide +kernel : numericMixedCheck b6362 = true), Bool.true_or]

def b6363 : Bucket := ([4376, 355, 1272], [[7, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6363 : b6363.2.all (fun w => decide (numericShortKey w = b6363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6363 : (mixedCheck b6363 || distinguishes numericPairs b6363) = true := by
  rw [show mixedCheck b6363 = true from (numericMixedCheck_eq b6363).symm.trans (by decide +kernel : numericMixedCheck b6363 = true), Bool.true_or]

def b6364 : Bucket := ([4376, 367, 1336], [[10, 10, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6364 : b6364.2.all (fun w => decide (numericShortKey w = b6364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6364 : (mixedCheck b6364 || distinguishes numericPairs b6364) = true := by
  rw [show mixedCheck b6364 = true from (numericMixedCheck_eq b6364).symm.trans (by decide +kernel : numericMixedCheck b6364 = true), Bool.true_or]

def b6365 : Bucket := ([4377, 341, 1199], [[8, 5, 4, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs6365 : b6365.2.all (fun w => decide (numericShortKey w = b6365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6365 : (mixedCheck b6365 || distinguishes numericPairs b6365) = true := by
  rw [show mixedCheck b6365 = true from (numericMixedCheck_eq b6365).symm.trans (by decide +kernel : numericMixedCheck b6365 = true), Bool.true_or]

def b6366 : Bucket := ([4377, 346, 1206], [[8, 8, 6, 3, 3, 3, 3, 1, 1]])

private theorem hs6366 : b6366.2.all (fun w => decide (numericShortKey w = b6366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6366 : (mixedCheck b6366 || distinguishes numericPairs b6366) = true := by
  rw [show mixedCheck b6366 = true from (numericMixedCheck_eq b6366).symm.trans (by decide +kernel : numericMixedCheck b6366 = true), Bool.true_or]

def b6367 : Bucket := ([4377, 360, 1324], [[10, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs6367 : b6367.2.all (fun w => decide (numericShortKey w = b6367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6367 : (mixedCheck b6367 || distinguishes numericPairs b6367) = true := by
  rw [show mixedCheck b6367 = true from (numericMixedCheck_eq b6367).symm.trans (by decide +kernel : numericMixedCheck b6367 = true), Bool.true_or]

def b6368 : Bucket := ([4377, 369, 1371], [[8, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6368 : b6368.2.all (fun w => decide (numericShortKey w = b6368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6368 : (mixedCheck b6368 || distinguishes numericPairs b6368) = true := by
  rw [show mixedCheck b6368 = true from (numericMixedCheck_eq b6368).symm.trans (by decide +kernel : numericMixedCheck b6368 = true), Bool.true_or]

def b6369 : Bucket := ([4377, 374, 1408], [[11, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6369 : b6369.2.all (fun w => decide (numericShortKey w = b6369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6369 : (mixedCheck b6369 || distinguishes numericPairs b6369) = true := by
  rw [show mixedCheck b6369 = true from (numericMixedCheck_eq b6369).symm.trans (by decide +kernel : numericMixedCheck b6369 = true), Bool.true_or]

def b6370 : Bucket := ([4378, 337, 1178], [[7, 5, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6370 : b6370.2.all (fun w => decide (numericShortKey w = b6370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6370 : (mixedCheck b6370 || distinguishes numericPairs b6370) = true := by
  rw [show mixedCheck b6370 = true from (numericMixedCheck_eq b6370).symm.trans (by decide +kernel : numericMixedCheck b6370 = true), Bool.true_or]

def b6371 : Bucket := ([4378, 342, 1200], [[7, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs6371 : b6371.2.all (fun w => decide (numericShortKey w = b6371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6371 : (mixedCheck b6371 || distinguishes numericPairs b6371) = true := by
  rw [show mixedCheck b6371 = true from (numericMixedCheck_eq b6371).symm.trans (by decide +kernel : numericMixedCheck b6371 = true), Bool.true_or]

def b6372 : Bucket := ([4378, 360, 1309], [[8, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6372 : b6372.2.all (fun w => decide (numericShortKey w = b6372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6372 : (mixedCheck b6372 || distinguishes numericPairs b6372) = true := by
  rw [show mixedCheck b6372 = true from (numericMixedCheck_eq b6372).symm.trans (by decide +kernel : numericMixedCheck b6372 = true), Bool.true_or]

def b6373 : Bucket := ([4379, 358, 1334], [[9, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6373 : b6373.2.all (fun w => decide (numericShortKey w = b6373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6373 : (mixedCheck b6373 || distinguishes numericPairs b6373) = true := by
  rw [show mixedCheck b6373 = true from (numericMixedCheck_eq b6373).symm.trans (by decide +kernel : numericMixedCheck b6373 = true), Bool.true_or]

def b6374 : Bucket := ([4379, 362, 1325], [[10, 7, 7, 2, 2, 2, 2, 2, 1, 1], [10, 8, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6374 : b6374.2.all (fun w => decide (numericShortKey w = b6374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6374 : (mixedCheck b6374 || distinguishes numericPairs b6374) = true := by
  rw [show mixedCheck b6374 = true from (numericMixedCheck_eq b6374).symm.trans (by decide +kernel : numericMixedCheck b6374 = true), Bool.true_or]

def b6375 : Bucket := ([4380, 374, 1432], [[10, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6375 : b6375.2.all (fun w => decide (numericShortKey w = b6375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6375 : (mixedCheck b6375 || distinguishes numericPairs b6375) = true := by
  rw [show mixedCheck b6375 = true from (numericMixedCheck_eq b6375).symm.trans (by decide +kernel : numericMixedCheck b6375 = true), Bool.true_or]

def b6376 : Bucket := ([4380, 378, 1448], [[12, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6376 : b6376.2.all (fun w => decide (numericShortKey w = b6376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6376 : (mixedCheck b6376 || distinguishes numericPairs b6376) = true := by
  rw [show mixedCheck b6376 = true from (numericMixedCheck_eq b6376).symm.trans (by decide +kernel : numericMixedCheck b6376 = true), Bool.true_or]

def b6377 : Bucket := ([4382, 333, 1134], [[7, 6, 6, 5, 4, 3, 2, 2, 1]])

private theorem hs6377 : b6377.2.all (fun w => decide (numericShortKey w = b6377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6377 : (mixedCheck b6377 || distinguishes numericPairs b6377) = true := by
  rw [show mixedCheck b6377 = true from (numericMixedCheck_eq b6377).symm.trans (by decide +kernel : numericMixedCheck b6377 = true), Bool.true_or]

def b6378 : Bucket := ([4382, 338, 1181], [[7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs6378 : b6378.2.all (fun w => decide (numericShortKey w = b6378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6378 : (mixedCheck b6378 || distinguishes numericPairs b6378) = true := by
  rw [show mixedCheck b6378 = true from (numericMixedCheck_eq b6378).symm.trans (by decide +kernel : numericMixedCheck b6378 = true), Bool.true_or]

def b6379 : Bucket := ([4382, 345, 1218], [[9, 6, 6, 6, 2, 2, 2, 2, 1], [9, 8, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs6379 : b6379.2.all (fun w => decide (numericShortKey w = b6379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6379 : (mixedCheck b6379 || distinguishes numericPairs b6379) = true := by
  rw [show mixedCheck b6379 = true from (numericMixedCheck_eq b6379).symm.trans (by decide +kernel : numericMixedCheck b6379 = true), Bool.true_or]

def b6380 : Bucket := ([4382, 350, 1222], [[8, 6, 6, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs6380 : b6380.2.all (fun w => decide (numericShortKey w = b6380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6380 : (mixedCheck b6380 || distinguishes numericPairs b6380) = true := by
  rw [show mixedCheck b6380 = true from (numericMixedCheck_eq b6380).symm.trans (by decide +kernel : numericMixedCheck b6380 = true), Bool.true_or]

def b6381 : Bucket := ([4382, 351, 1244], [[8, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6381 : b6381.2.all (fun w => decide (numericShortKey w = b6381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6381 : (mixedCheck b6381 || distinguishes numericPairs b6381) = true := by
  rw [show mixedCheck b6381 = true from (numericMixedCheck_eq b6381).symm.trans (by decide +kernel : numericMixedCheck b6381 = true), Bool.true_or]

def b6382 : Bucket := ([4382, 372, 1366], [[9, 9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6382 : b6382.2.all (fun w => decide (numericShortKey w = b6382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6382 : (mixedCheck b6382 || distinguishes numericPairs b6382) = true := by
  rw [show mixedCheck b6382 = true from (numericMixedCheck_eq b6382).symm.trans (by decide +kernel : numericMixedCheck b6382 = true), Bool.true_or]

def b6383 : Bucket := ([4383, 337, 1172], [[7, 6, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs6383 : b6383.2.all (fun w => decide (numericShortKey w = b6383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6383 : (mixedCheck b6383 || distinguishes numericPairs b6383) = true := by
  rw [show mixedCheck b6383 = true from (numericMixedCheck_eq b6383).symm.trans (by decide +kernel : numericMixedCheck b6383 = true), Bool.true_or]

def b6384 : Bucket := ([4383, 339, 1168], [[7, 7, 6, 5, 3, 3, 2, 2, 1]])

private theorem hs6384 : b6384.2.all (fun w => decide (numericShortKey w = b6384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6384 : (mixedCheck b6384 || distinguishes numericPairs b6384) = true := by
  rw [show mixedCheck b6384 = true from (numericMixedCheck_eq b6384).symm.trans (by decide +kernel : numericMixedCheck b6384 = true), Bool.true_or]

def b6385 : Bucket := ([4384, 356, 1268], [[7, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6385 : b6385.2.all (fun w => decide (numericShortKey w = b6385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6385 : (mixedCheck b6385 || distinguishes numericPairs b6385) = true := by
  rw [show mixedCheck b6385 = true from (numericMixedCheck_eq b6385).symm.trans (by decide +kernel : numericMixedCheck b6385 = true), Bool.true_or]

def b6386 : Bucket := ([4385, 361, 1344], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6386 : b6386.2.all (fun w => decide (numericShortKey w = b6386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6386 : (mixedCheck b6386 || distinguishes numericPairs b6386) = true := by
  rw [show mixedCheck b6386 = true from (numericMixedCheck_eq b6386).symm.trans (by decide +kernel : numericMixedCheck b6386 = true), Bool.true_or]

def b6387 : Bucket := ([4385, 363, 1304], [[7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6387 : b6387.2.all (fun w => decide (numericShortKey w = b6387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6387 : (mixedCheck b6387 || distinguishes numericPairs b6387) = true := by
  rw [show mixedCheck b6387 = true from (numericMixedCheck_eq b6387).symm.trans (by decide +kernel : numericMixedCheck b6387 = true), Bool.true_or]

def b6388 : Bucket := ([4385, 368, 1356], [[10, 9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6388 : b6388.2.all (fun w => decide (numericShortKey w = b6388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6388 : (mixedCheck b6388 || distinguishes numericPairs b6388) = true := by
  rw [show mixedCheck b6388 = true from (numericMixedCheck_eq b6388).symm.trans (by decide +kernel : numericMixedCheck b6388 = true), Bool.true_or]

def b6389 : Bucket := ([4385, 381, 1468], [[12, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6389 : b6389.2.all (fun w => decide (numericShortKey w = b6389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6389 : (mixedCheck b6389 || distinguishes numericPairs b6389) = true := by
  rw [show mixedCheck b6389 = true from (numericMixedCheck_eq b6389).symm.trans (by decide +kernel : numericMixedCheck b6389 = true), Bool.true_or]

def b6390 : Bucket := ([4385, 383, 1454], [[12, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6390 : b6390.2.all (fun w => decide (numericShortKey w = b6390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6390 : (mixedCheck b6390 || distinguishes numericPairs b6390) = true := by
  rw [show mixedCheck b6390 = true from (numericMixedCheck_eq b6390).symm.trans (by decide +kernel : numericMixedCheck b6390 = true), Bool.true_or]

def b6391 : Bucket := ([4386, 346, 1231], [[7, 7, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs6391 : b6391.2.all (fun w => decide (numericShortKey w = b6391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6391 : (mixedCheck b6391 || distinguishes numericPairs b6391) = true := by
  rw [show mixedCheck b6391 = true from (numericMixedCheck_eq b6391).symm.trans (by decide +kernel : numericMixedCheck b6391 = true), Bool.true_or]

def b6392 : Bucket := ([4386, 360, 1344], [[9, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6392 : b6392.2.all (fun w => decide (numericShortKey w = b6392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6392 : (mixedCheck b6392 || distinguishes numericPairs b6392) = true := by
  rw [show mixedCheck b6392 = true from (numericMixedCheck_eq b6392).symm.trans (by decide +kernel : numericMixedCheck b6392 = true), Bool.true_or]

def b6393 : Bucket := ([4386, 362, 1305], [[7, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6393 : b6393.2.all (fun w => decide (numericShortKey w = b6393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6393 : (mixedCheck b6393 || distinguishes numericPairs b6393) = true := by
  rw [show mixedCheck b6393 = true from (numericMixedCheck_eq b6393).symm.trans (by decide +kernel : numericMixedCheck b6393 = true), Bool.true_or]

def b6394 : Bucket := ([4386, 377, 1408], [[11, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6394 : b6394.2.all (fun w => decide (numericShortKey w = b6394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6394 : (mixedCheck b6394 || distinguishes numericPairs b6394) = true := by
  rw [show mixedCheck b6394 = true from (numericMixedCheck_eq b6394).symm.trans (by decide +kernel : numericMixedCheck b6394 = true), Bool.true_or]

def b6395 : Bucket := ([4387, 354, 1298], [[8, 6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs6395 : b6395.2.all (fun w => decide (numericShortKey w = b6395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6395 : (mixedCheck b6395 || distinguishes numericPairs b6395) = true := by
  rw [show mixedCheck b6395 = true from (numericMixedCheck_eq b6395).symm.trans (by decide +kernel : numericMixedCheck b6395 = true), Bool.true_or]

def b6396 : Bucket := ([4388, 345, 1219], [[7, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6396 : b6396.2.all (fun w => decide (numericShortKey w = b6396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6396 : (mixedCheck b6396 || distinguishes numericPairs b6396) = true := by
  rw [show mixedCheck b6396 = true from (numericMixedCheck_eq b6396).symm.trans (by decide +kernel : numericMixedCheck b6396 = true), Bool.true_or]

def b6397 : Bucket := ([4389, 360, 1288], [[8, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6397 : b6397.2.all (fun w => decide (numericShortKey w = b6397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6397 : (mixedCheck b6397 || distinguishes numericPairs b6397) = true := by
  rw [show mixedCheck b6397 = true from (numericMixedCheck_eq b6397).symm.trans (by decide +kernel : numericMixedCheck b6397 = true), Bool.true_or]

def b6398 : Bucket := ([4389, 374, 1414], [[11, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6398 : b6398.2.all (fun w => decide (numericShortKey w = b6398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6398 : (mixedCheck b6398 || distinguishes numericPairs b6398) = true := by
  rw [show mixedCheck b6398 = true from (numericMixedCheck_eq b6398).symm.trans (by decide +kernel : numericMixedCheck b6398 = true), Bool.true_or]

def b6399 : Bucket := ([4390, 341, 1197], [[7, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6399 : b6399.2.all (fun w => decide (numericShortKey w = b6399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6399 : (mixedCheck b6399 || distinguishes numericPairs b6399) = true := by
  rw [show mixedCheck b6399 = true from (numericMixedCheck_eq b6399).symm.trans (by decide +kernel : numericMixedCheck b6399 = true), Bool.true_or]

def chunk49 : List Bucket := [b6272, b6273, b6274, b6275, b6276, b6277, b6278, b6279, b6280, b6281, b6282, b6283, b6284, b6285, b6286, b6287, b6288, b6289, b6290, b6291, b6292, b6293, b6294, b6295, b6296, b6297, b6298, b6299, b6300, b6301, b6302, b6303, b6304, b6305, b6306, b6307, b6308, b6309, b6310, b6311, b6312, b6313, b6314, b6315, b6316, b6317, b6318, b6319, b6320, b6321, b6322, b6323, b6324, b6325, b6326, b6327, b6328, b6329, b6330, b6331, b6332, b6333, b6334, b6335, b6336, b6337, b6338, b6339, b6340, b6341, b6342, b6343, b6344, b6345, b6346, b6347, b6348, b6349, b6350, b6351, b6352, b6353, b6354, b6355, b6356, b6357, b6358, b6359, b6360, b6361, b6362, b6363, b6364, b6365, b6366, b6367, b6368, b6369, b6370, b6371, b6372, b6373, b6374, b6375, b6376, b6377, b6378, b6379, b6380, b6381, b6382, b6383, b6384, b6385, b6386, b6387, b6388, b6389, b6390, b6391, b6392, b6393, b6394, b6395, b6396, b6397, b6398, b6399]

theorem chunk49_checks : chunk49.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk49, List.all_cons, List.all_nil, Bool.true_and, pass6272, pass6273, pass6274, pass6275, pass6276, pass6277, pass6278, pass6279, pass6280, pass6281, pass6282, pass6283, pass6284, pass6285, pass6286, pass6287, pass6288, pass6289, pass6290, pass6291, pass6292, pass6293, pass6294, pass6295, pass6296, pass6297, pass6298, pass6299, pass6300, pass6301, pass6302, pass6303, pass6304, pass6305, pass6306, pass6307, pass6308, pass6309, pass6310, pass6311, pass6312, pass6313, pass6314, pass6315, pass6316, pass6317, pass6318, pass6319, pass6320, pass6321, pass6322, pass6323, pass6324, pass6325, pass6326, pass6327, pass6328, pass6329, pass6330, pass6331, pass6332, pass6333, pass6334, pass6335, pass6336, pass6337, pass6338, pass6339, pass6340, pass6341, pass6342, pass6343, pass6344, pass6345, pass6346, pass6347, pass6348, pass6349, pass6350, pass6351, pass6352, pass6353, pass6354, pass6355, pass6356, pass6357, pass6358, pass6359, pass6360, pass6361, pass6362, pass6363, pass6364, pass6365, pass6366, pass6367, pass6368, pass6369, pass6370, pass6371, pass6372, pass6373, pass6374, pass6375, pass6376, pass6377, pass6378, pass6379, pass6380, pass6381, pass6382, pass6383, pass6384, pass6385, pass6386, pass6387, pass6388, pass6389, pass6390, pass6391, pass6392, pass6393, pass6394, pass6395, pass6396, pass6397, pass6398, pass6399]

theorem chunk49_keys : chunk49.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk49, List.all_cons, List.all_nil, Bool.true_and, hs6272, hs6273, hs6274, hs6275, hs6276, hs6277, hs6278, hs6279, hs6280, hs6281, hs6282, hs6283, hs6284, hs6285, hs6286, hs6287, hs6288, hs6289, hs6290, hs6291, hs6292, hs6293, hs6294, hs6295, hs6296, hs6297, hs6298, hs6299, hs6300, hs6301, hs6302, hs6303, hs6304, hs6305, hs6306, hs6307, hs6308, hs6309, hs6310, hs6311, hs6312, hs6313, hs6314, hs6315, hs6316, hs6317, hs6318, hs6319, hs6320, hs6321, hs6322, hs6323, hs6324, hs6325, hs6326, hs6327, hs6328, hs6329, hs6330, hs6331, hs6332, hs6333, hs6334, hs6335, hs6336, hs6337, hs6338, hs6339, hs6340, hs6341, hs6342, hs6343, hs6344, hs6345, hs6346, hs6347, hs6348, hs6349, hs6350, hs6351, hs6352, hs6353, hs6354, hs6355, hs6356, hs6357, hs6358, hs6359, hs6360, hs6361, hs6362, hs6363, hs6364, hs6365, hs6366, hs6367, hs6368, hs6369, hs6370, hs6371, hs6372, hs6373, hs6374, hs6375, hs6376, hs6377, hs6378, hs6379, hs6380, hs6381, hs6382, hs6383, hs6384, hs6385, hs6386, hs6387, hs6388, hs6389, hs6390, hs6391, hs6392, hs6393, hs6394, hs6395, hs6396, hs6397, hs6398, hs6399]

end AllDiagrams.NumericCompact36
