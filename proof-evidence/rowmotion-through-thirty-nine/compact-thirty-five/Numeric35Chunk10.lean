import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1280 : Bucket := ([1770, 324, 906], [[11, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1280 : b1280.2.all (fun w => decide (numericShortKey w = b1280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1280 : (mixedCheck b1280 || distinguishes numericPairs b1280) = true := by
  rw [show mixedCheck b1280 = true from (numericMixedCheck_eq b1280).symm.trans (by decide +kernel : numericMixedCheck b1280 = true), Bool.true_or]

private theorem pass1280 : (mixedCheck b1280 || distinguishes numericPairs b1280 || distinguishes (singletonReturnSignature [10,15]) b1280) = true := by
  rw [baseline1280, Bool.true_or]

def b1281 : Bucket := ([1771, 267, 684], [[6, 5, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1281 : b1281.2.all (fun w => decide (numericShortKey w = b1281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1281 : (mixedCheck b1281 || distinguishes numericPairs b1281) = true := by
  rw [show mixedCheck b1281 = true from (numericMixedCheck_eq b1281).symm.trans (by decide +kernel : numericMixedCheck b1281 = true), Bool.true_or]

private theorem pass1281 : (mixedCheck b1281 || distinguishes numericPairs b1281 || distinguishes (singletonReturnSignature [10,15]) b1281) = true := by
  rw [baseline1281, Bool.true_or]

def b1282 : Bucket := ([1771, 280, 695], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs1282 : b1282.2.all (fun w => decide (numericShortKey w = b1282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1282 : (mixedCheck b1282 || distinguishes numericPairs b1282) = true := by
  rw [show mixedCheck b1282 = true from (numericMixedCheck_eq b1282).symm.trans (by decide +kernel : numericMixedCheck b1282 = true), Bool.true_or]

private theorem pass1282 : (mixedCheck b1282 || distinguishes numericPairs b1282 || distinguishes (singletonReturnSignature [10,15]) b1282) = true := by
  rw [baseline1282, Bool.true_or]

def b1283 : Bucket := ([1772, 261, 641], [[6, 5, 5, 5, 5, 4, 4, 1]])

private theorem hs1283 : b1283.2.all (fun w => decide (numericShortKey w = b1283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1283 : (mixedCheck b1283 || distinguishes numericPairs b1283) = true := by
  rw [show mixedCheck b1283 = true from (numericMixedCheck_eq b1283).symm.trans (by decide +kernel : numericMixedCheck b1283 = true), Bool.true_or]

private theorem pass1283 : (mixedCheck b1283 || distinguishes numericPairs b1283 || distinguishes (singletonReturnSignature [10,15]) b1283) = true := by
  rw [baseline1283, Bool.true_or]

def b1284 : Bucket := ([1772, 326, 920], [[10, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1284 : b1284.2.all (fun w => decide (numericShortKey w = b1284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1284 : (mixedCheck b1284 || distinguishes numericPairs b1284) = true := by
  rw [show mixedCheck b1284 = true from (numericMixedCheck_eq b1284).symm.trans (by decide +kernel : numericMixedCheck b1284 = true), Bool.true_or]

private theorem pass1284 : (mixedCheck b1284 || distinguishes numericPairs b1284 || distinguishes (singletonReturnSignature [10,15]) b1284) = true := by
  rw [baseline1284, Bool.true_or]

def b1285 : Bucket := ([1772, 341, 919], [[13, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1285 : b1285.2.all (fun w => decide (numericShortKey w = b1285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1285 : (mixedCheck b1285 || distinguishes numericPairs b1285) = true := by
  rw [show mixedCheck b1285 = true from (numericMixedCheck_eq b1285).symm.trans (by decide +kernel : numericMixedCheck b1285 = true), Bool.true_or]

private theorem pass1285 : (mixedCheck b1285 || distinguishes numericPairs b1285 || distinguishes (singletonReturnSignature [10,15]) b1285) = true := by
  rw [baseline1285, Bool.true_or]

def b1286 : Bucket := ([1774, 319, 915], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1286 : b1286.2.all (fun w => decide (numericShortKey w = b1286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1286 : (mixedCheck b1286 || distinguishes numericPairs b1286) = true := by
  rw [show mixedCheck b1286 = true from (numericMixedCheck_eq b1286).symm.trans (by decide +kernel : numericMixedCheck b1286 = true), Bool.true_or]

private theorem pass1286 : (mixedCheck b1286 || distinguishes numericPairs b1286 || distinguishes (singletonReturnSignature [10,15]) b1286) = true := by
  rw [baseline1286, Bool.true_or]

def b1287 : Bucket := ([1774, 331, 840], [[9, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1287 : b1287.2.all (fun w => decide (numericShortKey w = b1287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1287 : (mixedCheck b1287 || distinguishes numericPairs b1287) = true := by
  rw [show mixedCheck b1287 = true from (numericMixedCheck_eq b1287).symm.trans (by decide +kernel : numericMixedCheck b1287 = true), Bool.true_or]

private theorem pass1287 : (mixedCheck b1287 || distinguishes numericPairs b1287 || distinguishes (singletonReturnSignature [10,15]) b1287) = true := by
  rw [baseline1287, Bool.true_or]

def b1288 : Bucket := ([1776, 312, 820], [[5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1288 : b1288.2.all (fun w => decide (numericShortKey w = b1288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1288 : (mixedCheck b1288 || distinguishes numericPairs b1288) = true := by
  rw [show mixedCheck b1288 = true from (numericMixedCheck_eq b1288).symm.trans (by decide +kernel : numericMixedCheck b1288 = true), Bool.true_or]

private theorem pass1288 : (mixedCheck b1288 || distinguishes numericPairs b1288 || distinguishes (singletonReturnSignature [10,15]) b1288) = true := by
  rw [baseline1288, Bool.true_or]

def b1289 : Bucket := ([1777, 306, 772], [[6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1289 : b1289.2.all (fun w => decide (numericShortKey w = b1289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1289 : (mixedCheck b1289 || distinguishes numericPairs b1289) = true := by
  rw [show mixedCheck b1289 = true from (numericMixedCheck_eq b1289).symm.trans (by decide +kernel : numericMixedCheck b1289 = true), Bool.true_or]

private theorem pass1289 : (mixedCheck b1289 || distinguishes numericPairs b1289 || distinguishes (singletonReturnSignature [10,15]) b1289) = true := by
  rw [baseline1289, Bool.true_or]

def b1290 : Bucket := ([1778, 264, 666], [[6, 6, 6, 5, 5, 5, 1, 1]])

private theorem hs1290 : b1290.2.all (fun w => decide (numericShortKey w = b1290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1290 : (mixedCheck b1290 || distinguishes numericPairs b1290) = true := by
  rw [show mixedCheck b1290 = true from (numericMixedCheck_eq b1290).symm.trans (by decide +kernel : numericMixedCheck b1290 = true), Bool.true_or]

private theorem pass1290 : (mixedCheck b1290 || distinguishes numericPairs b1290 || distinguishes (singletonReturnSignature [10,15]) b1290) = true := by
  rw [baseline1290, Bool.true_or]

def b1291 : Bucket := ([1778, 277, 712], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1291 : b1291.2.all (fun w => decide (numericShortKey w = b1291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1291 : (mixedCheck b1291 || distinguishes numericPairs b1291) = true := by
  rw [show mixedCheck b1291 = true from (numericMixedCheck_eq b1291).symm.trans (by decide +kernel : numericMixedCheck b1291 = true), Bool.true_or]

private theorem pass1291 : (mixedCheck b1291 || distinguishes numericPairs b1291 || distinguishes (singletonReturnSignature [10,15]) b1291) = true := by
  rw [baseline1291, Bool.true_or]

def b1292 : Bucket := ([1778, 321, 821], [[6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1292 : b1292.2.all (fun w => decide (numericShortKey w = b1292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1292 : (mixedCheck b1292 || distinguishes numericPairs b1292) = true := by
  rw [show mixedCheck b1292 = true from (numericMixedCheck_eq b1292).symm.trans (by decide +kernel : numericMixedCheck b1292 = true), Bool.true_or]

private theorem pass1292 : (mixedCheck b1292 || distinguishes numericPairs b1292 || distinguishes (singletonReturnSignature [10,15]) b1292) = true := by
  rw [baseline1292, Bool.true_or]

def b1293 : Bucket := ([1779, 269, 679], [[6, 6, 4, 4, 4, 4, 4, 3]])

private theorem hs1293 : b1293.2.all (fun w => decide (numericShortKey w = b1293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1293 : (mixedCheck b1293 || distinguishes numericPairs b1293) = true := by
  rw [show mixedCheck b1293 = true from (numericMixedCheck_eq b1293).symm.trans (by decide +kernel : numericMixedCheck b1293 = true), Bool.true_or]

private theorem pass1293 : (mixedCheck b1293 || distinguishes numericPairs b1293 || distinguishes (singletonReturnSignature [10,15]) b1293) = true := by
  rw [baseline1293, Bool.true_or]

def b1294 : Bucket := ([1779, 303, 807], [[5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1294 : b1294.2.all (fun w => decide (numericShortKey w = b1294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1294 : (mixedCheck b1294 || distinguishes numericPairs b1294) = true := by
  rw [show mixedCheck b1294 = true from (numericMixedCheck_eq b1294).symm.trans (by decide +kernel : numericMixedCheck b1294 = true), Bool.true_or]

private theorem pass1294 : (mixedCheck b1294 || distinguishes numericPairs b1294 || distinguishes (singletonReturnSignature [10,15]) b1294) = true := by
  rw [baseline1294, Bool.true_or]

def b1295 : Bucket := ([1780, 290, 798], [[7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1295 : b1295.2.all (fun w => decide (numericShortKey w = b1295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1295 : (mixedCheck b1295 || distinguishes numericPairs b1295) = true := by
  rw [show mixedCheck b1295 = true from (numericMixedCheck_eq b1295).symm.trans (by decide +kernel : numericMixedCheck b1295 = true), Bool.true_or]

private theorem pass1295 : (mixedCheck b1295 || distinguishes numericPairs b1295 || distinguishes (singletonReturnSignature [10,15]) b1295) = true := by
  rw [baseline1295, Bool.true_or]

def b1296 : Bucket := ([1783, 321, 922], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1296 : b1296.2.all (fun w => decide (numericShortKey w = b1296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1296 : (mixedCheck b1296 || distinguishes numericPairs b1296) = true := by
  rw [show mixedCheck b1296 = true from (numericMixedCheck_eq b1296).symm.trans (by decide +kernel : numericMixedCheck b1296 = true), Bool.true_or]

private theorem pass1296 : (mixedCheck b1296 || distinguishes numericPairs b1296 || distinguishes (singletonReturnSignature [10,15]) b1296) = true := by
  rw [baseline1296, Bool.true_or]

def b1297 : Bucket := ([1786, 340, 920], [[12, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1297 : b1297.2.all (fun w => decide (numericShortKey w = b1297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1297 : (mixedCheck b1297 || distinguishes numericPairs b1297) = true := by
  rw [show mixedCheck b1297 = true from (numericMixedCheck_eq b1297).symm.trans (by decide +kernel : numericMixedCheck b1297 = true), Bool.true_or]

private theorem pass1297 : (mixedCheck b1297 || distinguishes numericPairs b1297 || distinguishes (singletonReturnSignature [10,15]) b1297) = true := by
  rw [baseline1297, Bool.true_or]

def b1298 : Bucket := ([1787, 311, 811], [[8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1298 : b1298.2.all (fun w => decide (numericShortKey w = b1298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1298 : (mixedCheck b1298 || distinguishes numericPairs b1298) = true := by
  rw [show mixedCheck b1298 = true from (numericMixedCheck_eq b1298).symm.trans (by decide +kernel : numericMixedCheck b1298 = true), Bool.true_or]

private theorem pass1298 : (mixedCheck b1298 || distinguishes numericPairs b1298 || distinguishes (singletonReturnSignature [10,15]) b1298) = true := by
  rw [baseline1298, Bool.true_or]

def b1299 : Bucket := ([1789, 310, 849], [[8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1299 : b1299.2.all (fun w => decide (numericShortKey w = b1299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1299 : (mixedCheck b1299 || distinguishes numericPairs b1299) = true := by
  rw [show mixedCheck b1299 = true from (numericMixedCheck_eq b1299).symm.trans (by decide +kernel : numericMixedCheck b1299 = true), Bool.true_or]

private theorem pass1299 : (mixedCheck b1299 || distinguishes numericPairs b1299 || distinguishes (singletonReturnSignature [10,15]) b1299) = true := by
  rw [baseline1299, Bool.true_or]

def b1300 : Bucket := ([1791, 293, 811], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1300 : b1300.2.all (fun w => decide (numericShortKey w = b1300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1300 : (mixedCheck b1300 || distinguishes numericPairs b1300) = true := by
  rw [show mixedCheck b1300 = true from (numericMixedCheck_eq b1300).symm.trans (by decide +kernel : numericMixedCheck b1300 = true), Bool.true_or]

private theorem pass1300 : (mixedCheck b1300 || distinguishes numericPairs b1300 || distinguishes (singletonReturnSignature [10,15]) b1300) = true := by
  rw [baseline1300, Bool.true_or]

def b1301 : Bucket := ([1791, 294, 761], [[6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1301 : b1301.2.all (fun w => decide (numericShortKey w = b1301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1301 : (mixedCheck b1301 || distinguishes numericPairs b1301) = true := by
  rw [show mixedCheck b1301 = true from (numericMixedCheck_eq b1301).symm.trans (by decide +kernel : numericMixedCheck b1301 = true), Bool.true_or]

private theorem pass1301 : (mixedCheck b1301 || distinguishes numericPairs b1301 || distinguishes (singletonReturnSignature [10,15]) b1301) = true := by
  rw [baseline1301, Bool.true_or]

def b1302 : Bucket := ([1792, 336, 934], [[12, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1302 : b1302.2.all (fun w => decide (numericShortKey w = b1302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1302 : (mixedCheck b1302 || distinguishes numericPairs b1302) = true := by
  rw [show mixedCheck b1302 = true from (numericMixedCheck_eq b1302).symm.trans (by decide +kernel : numericMixedCheck b1302 = true), Bool.true_or]

private theorem pass1302 : (mixedCheck b1302 || distinguishes numericPairs b1302 || distinguishes (singletonReturnSignature [10,15]) b1302) = true := by
  rw [baseline1302, Bool.true_or]

def b1303 : Bucket := ([1794, 308, 862], [[10, 3, 3, 3, 3, 3, 3, 3, 2, 2], [10, 10, 8, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1303 : b1303.2.all (fun w => decide (numericShortKey w = b1303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1303 : (mixedCheck b1303 || distinguishes numericPairs b1303) = true := by
  rw [show mixedCheck b1303 = true from (numericMixedCheck_eq b1303).symm.trans (by decide +kernel : numericMixedCheck b1303 = true), Bool.true_or]

private theorem pass1303 : (mixedCheck b1303 || distinguishes numericPairs b1303 || distinguishes (singletonReturnSignature [10,15]) b1303) = true := by
  rw [baseline1303, Bool.true_or]

def b1304 : Bucket := ([1796, 308, 804], [[5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1304 : b1304.2.all (fun w => decide (numericShortKey w = b1304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1304 : (mixedCheck b1304 || distinguishes numericPairs b1304) = true := by
  rw [show mixedCheck b1304 = true from (numericMixedCheck_eq b1304).symm.trans (by decide +kernel : numericMixedCheck b1304 = true), Bool.true_or]

private theorem pass1304 : (mixedCheck b1304 || distinguishes numericPairs b1304 || distinguishes (singletonReturnSignature [10,15]) b1304) = true := by
  rw [baseline1304, Bool.true_or]

def b1305 : Bucket := ([1797, 312, 837], [[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1305 : b1305.2.all (fun w => decide (numericShortKey w = b1305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1305 : (mixedCheck b1305 || distinguishes numericPairs b1305) = true := by
  rw [show mixedCheck b1305 = true from (numericMixedCheck_eq b1305).symm.trans (by decide +kernel : numericMixedCheck b1305 = true), Bool.true_or]

private theorem pass1305 : (mixedCheck b1305 || distinguishes numericPairs b1305 || distinguishes (singletonReturnSignature [10,15]) b1305) = true := by
  rw [baseline1305, Bool.true_or]

def b1306 : Bucket := ([1798, 298, 836], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1306 : b1306.2.all (fun w => decide (numericShortKey w = b1306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1306 : (mixedCheck b1306 || distinguishes numericPairs b1306) = true := by
  rw [show mixedCheck b1306 = true from (numericMixedCheck_eq b1306).symm.trans (by decide +kernel : numericMixedCheck b1306 = true), Bool.true_or]

private theorem pass1306 : (mixedCheck b1306 || distinguishes numericPairs b1306 || distinguishes (singletonReturnSignature [10,15]) b1306) = true := by
  rw [baseline1306, Bool.true_or]

def b1307 : Bucket := ([1799, 291, 808], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1307 : b1307.2.all (fun w => decide (numericShortKey w = b1307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1307 : (mixedCheck b1307 || distinguishes numericPairs b1307) = true := by
  rw [show mixedCheck b1307 = true from (numericMixedCheck_eq b1307).symm.trans (by decide +kernel : numericMixedCheck b1307 = true), Bool.true_or]

private theorem pass1307 : (mixedCheck b1307 || distinguishes numericPairs b1307 || distinguishes (singletonReturnSignature [10,15]) b1307) = true := by
  rw [baseline1307, Bool.true_or]

def b1308 : Bucket := ([1799, 323, 887], [[10, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1308 : b1308.2.all (fun w => decide (numericShortKey w = b1308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1308 : (mixedCheck b1308 || distinguishes numericPairs b1308) = true := by
  rw [show mixedCheck b1308 = true from (numericMixedCheck_eq b1308).symm.trans (by decide +kernel : numericMixedCheck b1308 = true), Bool.true_or]

private theorem pass1308 : (mixedCheck b1308 || distinguishes numericPairs b1308 || distinguishes (singletonReturnSignature [10,15]) b1308) = true := by
  rw [baseline1308, Bool.true_or]

def b1309 : Bucket := ([1800, 294, 770], [[7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1309 : b1309.2.all (fun w => decide (numericShortKey w = b1309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1309 : (mixedCheck b1309 || distinguishes numericPairs b1309) = true := by
  rw [show mixedCheck b1309 = true from (numericMixedCheck_eq b1309).symm.trans (by decide +kernel : numericMixedCheck b1309 = true), Bool.true_or]

private theorem pass1309 : (mixedCheck b1309 || distinguishes numericPairs b1309 || distinguishes (singletonReturnSignature [10,15]) b1309) = true := by
  rw [baseline1309, Bool.true_or]

def b1310 : Bucket := ([1800, 311, 824], [[8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1310 : b1310.2.all (fun w => decide (numericShortKey w = b1310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1310 : (mixedCheck b1310 || distinguishes numericPairs b1310) = true := by
  rw [show mixedCheck b1310 = true from (numericMixedCheck_eq b1310).symm.trans (by decide +kernel : numericMixedCheck b1310 = true), Bool.true_or]

private theorem pass1310 : (mixedCheck b1310 || distinguishes numericPairs b1310 || distinguishes (singletonReturnSignature [10,15]) b1310) = true := by
  rw [baseline1310, Bool.true_or]

def b1311 : Bucket := ([1800, 316, 786], [[7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1311 : b1311.2.all (fun w => decide (numericShortKey w = b1311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1311 : (mixedCheck b1311 || distinguishes numericPairs b1311) = true := by
  rw [show mixedCheck b1311 = true from (numericMixedCheck_eq b1311).symm.trans (by decide +kernel : numericMixedCheck b1311 = true), Bool.true_or]

private theorem pass1311 : (mixedCheck b1311 || distinguishes numericPairs b1311 || distinguishes (singletonReturnSignature [10,15]) b1311) = true := by
  rw [baseline1311, Bool.true_or]

def b1312 : Bucket := ([1801, 265, 681], [[6, 4, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1312 : b1312.2.all (fun w => decide (numericShortKey w = b1312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1312 : (mixedCheck b1312 || distinguishes numericPairs b1312) = true := by
  rw [show mixedCheck b1312 = true from (numericMixedCheck_eq b1312).symm.trans (by decide +kernel : numericMixedCheck b1312 = true), Bool.true_or]

private theorem pass1312 : (mixedCheck b1312 || distinguishes numericPairs b1312 || distinguishes (singletonReturnSignature [10,15]) b1312) = true := by
  rw [baseline1312, Bool.true_or]

def b1313 : Bucket := ([1801, 303, 829], [[6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1313 : b1313.2.all (fun w => decide (numericShortKey w = b1313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1313 : (mixedCheck b1313 || distinguishes numericPairs b1313) = true := by
  rw [show mixedCheck b1313 = true from (numericMixedCheck_eq b1313).symm.trans (by decide +kernel : numericMixedCheck b1313 = true), Bool.true_or]

private theorem pass1313 : (mixedCheck b1313 || distinguishes numericPairs b1313 || distinguishes (singletonReturnSignature [10,15]) b1313) = true := by
  rw [baseline1313, Bool.true_or]

def b1314 : Bucket := ([1801, 311, 854], [[7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1314 : b1314.2.all (fun w => decide (numericShortKey w = b1314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1314 : (mixedCheck b1314 || distinguishes numericPairs b1314) = true := by
  rw [show mixedCheck b1314 = true from (numericMixedCheck_eq b1314).symm.trans (by decide +kernel : numericMixedCheck b1314 = true), Bool.true_or]

private theorem pass1314 : (mixedCheck b1314 || distinguishes numericPairs b1314 || distinguishes (singletonReturnSignature [10,15]) b1314) = true := by
  rw [baseline1314, Bool.true_or]

def b1315 : Bucket := ([1801, 322, 849], [[9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1315 : b1315.2.all (fun w => decide (numericShortKey w = b1315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1315 : (mixedCheck b1315 || distinguishes numericPairs b1315) = true := by
  rw [show mixedCheck b1315 = true from (numericMixedCheck_eq b1315).symm.trans (by decide +kernel : numericMixedCheck b1315 = true), Bool.true_or]

private theorem pass1315 : (mixedCheck b1315 || distinguishes numericPairs b1315 || distinguishes (singletonReturnSignature [10,15]) b1315) = true := by
  rw [baseline1315, Bool.true_or]

def b1316 : Bucket := ([1801, 339, 922], [[12, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1316 : b1316.2.all (fun w => decide (numericShortKey w = b1316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1316 : (mixedCheck b1316 || distinguishes numericPairs b1316) = true := by
  rw [show mixedCheck b1316 = true from (numericMixedCheck_eq b1316).symm.trans (by decide +kernel : numericMixedCheck b1316 = true), Bool.true_or]

private theorem pass1316 : (mixedCheck b1316 || distinguishes numericPairs b1316 || distinguishes (singletonReturnSignature [10,15]) b1316) = true := by
  rw [baseline1316, Bool.true_or]

def b1317 : Bucket := ([1804, 273, 695], [[5, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs1317 : b1317.2.all (fun w => decide (numericShortKey w = b1317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1317 : (mixedCheck b1317 || distinguishes numericPairs b1317) = true := by
  rw [show mixedCheck b1317 = true from (numericMixedCheck_eq b1317).symm.trans (by decide +kernel : numericMixedCheck b1317 = true), Bool.true_or]

private theorem pass1317 : (mixedCheck b1317 || distinguishes numericPairs b1317 || distinguishes (singletonReturnSignature [10,15]) b1317) = true := by
  rw [baseline1317, Bool.true_or]

def b1318 : Bucket := ([1805, 291, 803], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1318 : b1318.2.all (fun w => decide (numericShortKey w = b1318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1318 : (mixedCheck b1318 || distinguishes numericPairs b1318) = true := by
  rw [show mixedCheck b1318 = true from (numericMixedCheck_eq b1318).symm.trans (by decide +kernel : numericMixedCheck b1318 = true), Bool.true_or]

private theorem pass1318 : (mixedCheck b1318 || distinguishes numericPairs b1318 || distinguishes (singletonReturnSignature [10,15]) b1318) = true := by
  rw [baseline1318, Bool.true_or]

def b1319 : Bucket := ([1806, 264, 659], [[6, 5, 5, 5, 5, 5, 2, 2]])

private theorem hs1319 : b1319.2.all (fun w => decide (numericShortKey w = b1319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1319 : (mixedCheck b1319 || distinguishes numericPairs b1319) = true := by
  rw [show mixedCheck b1319 = true from (numericMixedCheck_eq b1319).symm.trans (by decide +kernel : numericMixedCheck b1319 = true), Bool.true_or]

private theorem pass1319 : (mixedCheck b1319 || distinguishes numericPairs b1319 || distinguishes (singletonReturnSignature [10,15]) b1319) = true := by
  rw [baseline1319, Bool.true_or]

def b1320 : Bucket := ([1806, 292, 806], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1320 : b1320.2.all (fun w => decide (numericShortKey w = b1320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1320 : (mixedCheck b1320 || distinguishes numericPairs b1320) = true := by
  rw [show mixedCheck b1320 = true from (numericMixedCheck_eq b1320).symm.trans (by decide +kernel : numericMixedCheck b1320 = true), Bool.true_or]

private theorem pass1320 : (mixedCheck b1320 || distinguishes numericPairs b1320 || distinguishes (singletonReturnSignature [10,15]) b1320) = true := by
  rw [baseline1320, Bool.true_or]

def b1321 : Bucket := ([1806, 296, 764], [[5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1321 : b1321.2.all (fun w => decide (numericShortKey w = b1321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1321 : (mixedCheck b1321 || distinguishes numericPairs b1321) = true := by
  rw [show mixedCheck b1321 = true from (numericMixedCheck_eq b1321).symm.trans (by decide +kernel : numericMixedCheck b1321 = true), Bool.true_or]

private theorem pass1321 : (mixedCheck b1321 || distinguishes numericPairs b1321 || distinguishes (singletonReturnSignature [10,15]) b1321) = true := by
  rw [baseline1321, Bool.true_or]

def b1322 : Bucket := ([1806, 309, 776], [[7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1322 : b1322.2.all (fun w => decide (numericShortKey w = b1322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1322 : (mixedCheck b1322 || distinguishes numericPairs b1322) = true := by
  rw [show mixedCheck b1322 = true from (numericMixedCheck_eq b1322).symm.trans (by decide +kernel : numericMixedCheck b1322 = true), Bool.true_or]

private theorem pass1322 : (mixedCheck b1322 || distinguishes numericPairs b1322 || distinguishes (singletonReturnSignature [10,15]) b1322) = true := by
  rw [baseline1322, Bool.true_or]

def b1323 : Bucket := ([1807, 266, 693], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs1323 : b1323.2.all (fun w => decide (numericShortKey w = b1323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1323 : (mixedCheck b1323 || distinguishes numericPairs b1323) = true := by
  rw [show mixedCheck b1323 = true from (numericMixedCheck_eq b1323).symm.trans (by decide +kernel : numericMixedCheck b1323 = true), Bool.true_or]

private theorem pass1323 : (mixedCheck b1323 || distinguishes numericPairs b1323 || distinguishes (singletonReturnSignature [10,15]) b1323) = true := by
  rw [baseline1323, Bool.true_or]

def b1324 : Bucket := ([1808, 332, 896], [[11, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1324 : b1324.2.all (fun w => decide (numericShortKey w = b1324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1324 : (mixedCheck b1324 || distinguishes numericPairs b1324) = true := by
  rw [show mixedCheck b1324 = true from (numericMixedCheck_eq b1324).symm.trans (by decide +kernel : numericMixedCheck b1324 = true), Bool.true_or]

private theorem pass1324 : (mixedCheck b1324 || distinguishes numericPairs b1324 || distinguishes (singletonReturnSignature [10,15]) b1324) = true := by
  rw [baseline1324, Bool.true_or]

def b1325 : Bucket := ([1809, 281, 743], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1325 : b1325.2.all (fun w => decide (numericShortKey w = b1325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1325 : (mixedCheck b1325 || distinguishes numericPairs b1325) = true := by
  rw [show mixedCheck b1325 = true from (numericMixedCheck_eq b1325).symm.trans (by decide +kernel : numericMixedCheck b1325 = true), Bool.true_or]

private theorem pass1325 : (mixedCheck b1325 || distinguishes numericPairs b1325 || distinguishes (singletonReturnSignature [10,15]) b1325) = true := by
  rw [baseline1325, Bool.true_or]

def b1326 : Bucket := ([1810, 276, 728], [[8, 4, 4, 4, 4, 4, 4, 3], [8, 8, 8, 7, 1, 1, 1, 1]])

private theorem hs1326 : b1326.2.all (fun w => decide (numericShortKey w = b1326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1326 : (mixedCheck b1326 || distinguishes numericPairs b1326) = true := by
  rw [show mixedCheck b1326 = true from (numericMixedCheck_eq b1326).symm.trans (by decide +kernel : numericMixedCheck b1326 = true), Bool.true_or]

private theorem pass1326 : (mixedCheck b1326 || distinguishes numericPairs b1326 || distinguishes (singletonReturnSignature [10,15]) b1326) = true := by
  rw [baseline1326, Bool.true_or]

def b1327 : Bucket := ([1811, 307, 816], [[5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1327 : b1327.2.all (fun w => decide (numericShortKey w = b1327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1327 : (mixedCheck b1327 || distinguishes numericPairs b1327) = true := by
  rw [show mixedCheck b1327 = true from (numericMixedCheck_eq b1327).symm.trans (by decide +kernel : numericMixedCheck b1327 = true), Bool.true_or]

private theorem pass1327 : (mixedCheck b1327 || distinguishes numericPairs b1327 || distinguishes (singletonReturnSignature [10,15]) b1327) = true := by
  rw [baseline1327, Bool.true_or]

def b1328 : Bucket := ([1811, 318, 812], [[6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1328 : b1328.2.all (fun w => decide (numericShortKey w = b1328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1328 : (mixedCheck b1328 || distinguishes numericPairs b1328) = true := by
  rw [show mixedCheck b1328 = true from (numericMixedCheck_eq b1328).symm.trans (by decide +kernel : numericMixedCheck b1328 = true), Bool.true_or]

private theorem pass1328 : (mixedCheck b1328 || distinguishes numericPairs b1328 || distinguishes (singletonReturnSignature [10,15]) b1328) = true := by
  rw [baseline1328, Bool.true_or]

def b1329 : Bucket := ([1811, 335, 930], [[10, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1329 : b1329.2.all (fun w => decide (numericShortKey w = b1329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1329 : (mixedCheck b1329 || distinguishes numericPairs b1329) = true := by
  rw [show mixedCheck b1329 = true from (numericMixedCheck_eq b1329).symm.trans (by decide +kernel : numericMixedCheck b1329 = true), Bool.true_or]

private theorem pass1329 : (mixedCheck b1329 || distinguishes numericPairs b1329 || distinguishes (singletonReturnSignature [10,15]) b1329) = true := by
  rw [baseline1329, Bool.true_or]

def b1330 : Bucket := ([1814, 270, 684], [[6, 6, 6, 6, 5, 4, 1, 1]])

private theorem hs1330 : b1330.2.all (fun w => decide (numericShortKey w = b1330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1330 : (mixedCheck b1330 || distinguishes numericPairs b1330) = true := by
  rw [show mixedCheck b1330 = true from (numericMixedCheck_eq b1330).symm.trans (by decide +kernel : numericMixedCheck b1330 = true), Bool.true_or]

private theorem pass1330 : (mixedCheck b1330 || distinguishes numericPairs b1330 || distinguishes (singletonReturnSignature [10,15]) b1330) = true := by
  rw [baseline1330, Bool.true_or]

def b1331 : Bucket := ([1814, 298, 808], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1331 : b1331.2.all (fun w => decide (numericShortKey w = b1331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1331 : (mixedCheck b1331 || distinguishes numericPairs b1331) = true := by
  rw [show mixedCheck b1331 = true from (numericMixedCheck_eq b1331).symm.trans (by decide +kernel : numericMixedCheck b1331 = true), Bool.true_or]

private theorem pass1331 : (mixedCheck b1331 || distinguishes numericPairs b1331 || distinguishes (singletonReturnSignature [10,15]) b1331) = true := by
  rw [baseline1331, Bool.true_or]

def b1332 : Bucket := ([1814, 323, 875], [[7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1332 : b1332.2.all (fun w => decide (numericShortKey w = b1332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1332 : (mixedCheck b1332 || distinguishes numericPairs b1332) = true := by
  rw [show mixedCheck b1332 = true from (numericMixedCheck_eq b1332).symm.trans (by decide +kernel : numericMixedCheck b1332 = true), Bool.true_or]

private theorem pass1332 : (mixedCheck b1332 || distinguishes numericPairs b1332 || distinguishes (singletonReturnSignature [10,15]) b1332) = true := by
  rw [baseline1332, Bool.true_or]

def b1333 : Bucket := ([1817, 341, 933], [[12, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1333 : b1333.2.all (fun w => decide (numericShortKey w = b1333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1333 : (mixedCheck b1333 || distinguishes numericPairs b1333) = true := by
  rw [show mixedCheck b1333 = true from (numericMixedCheck_eq b1333).symm.trans (by decide +kernel : numericMixedCheck b1333 = true), Bool.true_or]

private theorem pass1333 : (mixedCheck b1333 || distinguishes numericPairs b1333 || distinguishes (singletonReturnSignature [10,15]) b1333) = true := by
  rw [baseline1333, Bool.true_or]

def b1334 : Bucket := ([1819, 321, 898], [[9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1334 : b1334.2.all (fun w => decide (numericShortKey w = b1334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1334 : (mixedCheck b1334 || distinguishes numericPairs b1334) = true := by
  rw [show mixedCheck b1334 = true from (numericMixedCheck_eq b1334).symm.trans (by decide +kernel : numericMixedCheck b1334 = true), Bool.true_or]

private theorem pass1334 : (mixedCheck b1334 || distinguishes numericPairs b1334 || distinguishes (singletonReturnSignature [10,15]) b1334) = true := by
  rw [baseline1334, Bool.true_or]

def b1335 : Bucket := ([1819, 331, 908], [[10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1335 : b1335.2.all (fun w => decide (numericShortKey w = b1335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1335 : (mixedCheck b1335 || distinguishes numericPairs b1335) = true := by
  rw [show mixedCheck b1335 = true from (numericMixedCheck_eq b1335).symm.trans (by decide +kernel : numericMixedCheck b1335 = true), Bool.true_or]

private theorem pass1335 : (mixedCheck b1335 || distinguishes numericPairs b1335 || distinguishes (singletonReturnSignature [10,15]) b1335) = true := by
  rw [baseline1335, Bool.true_or]

def b1336 : Bucket := ([1819, 337, 895], [[13, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1336 : b1336.2.all (fun w => decide (numericShortKey w = b1336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1336 : (mixedCheck b1336 || distinguishes numericPairs b1336) = true := by
  rw [show mixedCheck b1336 = true from (numericMixedCheck_eq b1336).symm.trans (by decide +kernel : numericMixedCheck b1336 = true), Bool.true_or]

private theorem pass1336 : (mixedCheck b1336 || distinguishes numericPairs b1336 || distinguishes (singletonReturnSignature [10,15]) b1336) = true := by
  rw [baseline1336, Bool.true_or]

def b1337 : Bucket := ([1820, 266, 668], [[6, 5, 5, 4, 4, 4, 4, 3]])

private theorem hs1337 : b1337.2.all (fun w => decide (numericShortKey w = b1337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1337 : (mixedCheck b1337 || distinguishes numericPairs b1337) = true := by
  rw [show mixedCheck b1337 = true from (numericMixedCheck_eq b1337).symm.trans (by decide +kernel : numericMixedCheck b1337 = true), Bool.true_or]

private theorem pass1337 : (mixedCheck b1337 || distinguishes numericPairs b1337 || distinguishes (singletonReturnSignature [10,15]) b1337) = true := by
  rw [baseline1337, Bool.true_or]

def b1338 : Bucket := ([1820, 292, 820], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1338 : b1338.2.all (fun w => decide (numericShortKey w = b1338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1338 : (mixedCheck b1338 || distinguishes numericPairs b1338) = true := by
  rw [show mixedCheck b1338 = true from (numericMixedCheck_eq b1338).symm.trans (by decide +kernel : numericMixedCheck b1338 = true), Bool.true_or]

private theorem pass1338 : (mixedCheck b1338 || distinguishes numericPairs b1338 || distinguishes (singletonReturnSignature [10,15]) b1338) = true := by
  rw [baseline1338, Bool.true_or]

def b1339 : Bucket := ([1820, 326, 930], [[9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1339 : b1339.2.all (fun w => decide (numericShortKey w = b1339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1339 : (mixedCheck b1339 || distinguishes numericPairs b1339) = true := by
  rw [show mixedCheck b1339 = true from (numericMixedCheck_eq b1339).symm.trans (by decide +kernel : numericMixedCheck b1339 = true), Bool.true_or]

private theorem pass1339 : (mixedCheck b1339 || distinguishes numericPairs b1339 || distinguishes (singletonReturnSignature [10,15]) b1339) = true := by
  rw [baseline1339, Bool.true_or]

def b1340 : Bucket := ([1820, 344, 946], [[14, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1340 : b1340.2.all (fun w => decide (numericShortKey w = b1340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1340 : (mixedCheck b1340 || distinguishes numericPairs b1340) = true := by
  rw [show mixedCheck b1340 = true from (numericMixedCheck_eq b1340).symm.trans (by decide +kernel : numericMixedCheck b1340 = true), Bool.true_or]

private theorem pass1340 : (mixedCheck b1340 || distinguishes numericPairs b1340 || distinguishes (singletonReturnSignature [10,15]) b1340) = true := by
  rw [baseline1340, Bool.true_or]

def b1341 : Bucket := ([1821, 275, 709], [[5, 5, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs1341 : b1341.2.all (fun w => decide (numericShortKey w = b1341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1341 : (mixedCheck b1341 || distinguishes numericPairs b1341) = true := by
  rw [show mixedCheck b1341 = true from (numericMixedCheck_eq b1341).symm.trans (by decide +kernel : numericMixedCheck b1341 = true), Bool.true_or]

private theorem pass1341 : (mixedCheck b1341 || distinguishes numericPairs b1341 || distinguishes (singletonReturnSignature [10,15]) b1341) = true := by
  rw [baseline1341, Bool.true_or]

def b1342 : Bucket := ([1821, 300, 825], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1342 : b1342.2.all (fun w => decide (numericShortKey w = b1342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1342 : (mixedCheck b1342 || distinguishes numericPairs b1342) = true := by
  rw [show mixedCheck b1342 = true from (numericMixedCheck_eq b1342).symm.trans (by decide +kernel : numericMixedCheck b1342 = true), Bool.true_or]

private theorem pass1342 : (mixedCheck b1342 || distinguishes numericPairs b1342 || distinguishes (singletonReturnSignature [10,15]) b1342) = true := by
  rw [baseline1342, Bool.true_or]

def b1343 : Bucket := ([1821, 306, 799], [[5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1343 : b1343.2.all (fun w => decide (numericShortKey w = b1343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1343 : (mixedCheck b1343 || distinguishes numericPairs b1343) = true := by
  rw [show mixedCheck b1343 = true from (numericMixedCheck_eq b1343).symm.trans (by decide +kernel : numericMixedCheck b1343 = true), Bool.true_or]

private theorem pass1343 : (mixedCheck b1343 || distinguishes numericPairs b1343 || distinguishes (singletonReturnSignature [10,15]) b1343) = true := by
  rw [baseline1343, Bool.true_or]

def b1344 : Bucket := ([1821, 309, 867], [[7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1344 : b1344.2.all (fun w => decide (numericShortKey w = b1344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1344 : (mixedCheck b1344 || distinguishes numericPairs b1344) = true := by
  rw [show mixedCheck b1344 = true from (numericMixedCheck_eq b1344).symm.trans (by decide +kernel : numericMixedCheck b1344 = true), Bool.true_or]

private theorem pass1344 : (mixedCheck b1344 || distinguishes numericPairs b1344 || distinguishes (singletonReturnSignature [10,15]) b1344) = true := by
  rw [baseline1344, Bool.true_or]

def b1345 : Bucket := ([1821, 324, 867], [[10, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1345 : b1345.2.all (fun w => decide (numericShortKey w = b1345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1345 : (mixedCheck b1345 || distinguishes numericPairs b1345) = true := by
  rw [show mixedCheck b1345 = true from (numericMixedCheck_eq b1345).symm.trans (by decide +kernel : numericMixedCheck b1345 = true), Bool.true_or]

private theorem pass1345 : (mixedCheck b1345 || distinguishes numericPairs b1345 || distinguishes (singletonReturnSignature [10,15]) b1345) = true := by
  rw [baseline1345, Bool.true_or]

def b1346 : Bucket := ([1823, 286, 763], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1346 : b1346.2.all (fun w => decide (numericShortKey w = b1346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1346 : (mixedCheck b1346 || distinguishes numericPairs b1346) = true := by
  rw [show mixedCheck b1346 = true from (numericMixedCheck_eq b1346).symm.trans (by decide +kernel : numericMixedCheck b1346 = true), Bool.true_or]

private theorem pass1346 : (mixedCheck b1346 || distinguishes numericPairs b1346 || distinguishes (singletonReturnSignature [10,15]) b1346) = true := by
  rw [baseline1346, Bool.true_or]

def b1347 : Bucket := ([1825, 280, 747], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1347 : b1347.2.all (fun w => decide (numericShortKey w = b1347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1347 : (mixedCheck b1347 || distinguishes numericPairs b1347) = true := by
  rw [show mixedCheck b1347 = true from (numericMixedCheck_eq b1347).symm.trans (by decide +kernel : numericMixedCheck b1347 = true), Bool.true_or]

private theorem pass1347 : (mixedCheck b1347 || distinguishes numericPairs b1347 || distinguishes (singletonReturnSignature [10,15]) b1347) = true := by
  rw [baseline1347, Bool.true_or]

def b1348 : Bucket := ([1826, 270, 708], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1348 : b1348.2.all (fun w => decide (numericShortKey w = b1348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1348 : (mixedCheck b1348 || distinguishes numericPairs b1348) = true := by
  rw [show mixedCheck b1348 = true from (numericMixedCheck_eq b1348).symm.trans (by decide +kernel : numericMixedCheck b1348 = true), Bool.true_or]

private theorem pass1348 : (mixedCheck b1348 || distinguishes numericPairs b1348 || distinguishes (singletonReturnSignature [10,15]) b1348) = true := by
  rw [baseline1348, Bool.true_or]

def b1349 : Bucket := ([1826, 303, 817], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1349 : b1349.2.all (fun w => decide (numericShortKey w = b1349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1349 : (mixedCheck b1349 || distinguishes numericPairs b1349) = true := by
  rw [show mixedCheck b1349 = true from (numericMixedCheck_eq b1349).symm.trans (by decide +kernel : numericMixedCheck b1349 = true), Bool.true_or]

private theorem pass1349 : (mixedCheck b1349 || distinguishes numericPairs b1349 || distinguishes (singletonReturnSignature [10,15]) b1349) = true := by
  rw [baseline1349, Bool.true_or]

def b1350 : Bucket := ([1826, 326, 904], [[9, 9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1350 : b1350.2.all (fun w => decide (numericShortKey w = b1350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1350 : (mixedCheck b1350 || distinguishes numericPairs b1350) = true := by
  rw [show mixedCheck b1350 = true from (numericMixedCheck_eq b1350).symm.trans (by decide +kernel : numericMixedCheck b1350 = true), Bool.true_or]

private theorem pass1350 : (mixedCheck b1350 || distinguishes numericPairs b1350 || distinguishes (singletonReturnSignature [10,15]) b1350) = true := by
  rw [baseline1350, Bool.true_or]

def b1351 : Bucket := ([1826, 335, 935], [[13, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [13, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1351 : b1351.2.all (fun w => decide (numericShortKey w = b1351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1351 : (mixedCheck b1351 || distinguishes numericPairs b1351) = true := by
  rw [show mixedCheck b1351 = true from (numericMixedCheck_eq b1351).symm.trans (by decide +kernel : numericMixedCheck b1351 = true), Bool.true_or]

private theorem pass1351 : (mixedCheck b1351 || distinguishes numericPairs b1351 || distinguishes (singletonReturnSignature [10,15]) b1351) = true := by
  rw [baseline1351, Bool.true_or]

def b1352 : Bucket := ([1827, 297, 822], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1352 : b1352.2.all (fun w => decide (numericShortKey w = b1352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1352 : (mixedCheck b1352 || distinguishes numericPairs b1352) = true := by
  rw [show mixedCheck b1352 = true from (numericMixedCheck_eq b1352).symm.trans (by decide +kernel : numericMixedCheck b1352 = true), Bool.true_or]

private theorem pass1352 : (mixedCheck b1352 || distinguishes numericPairs b1352 || distinguishes (singletonReturnSignature [10,15]) b1352) = true := by
  rw [baseline1352, Bool.true_or]

def b1353 : Bucket := ([1830, 274, 706], [[5, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs1353 : b1353.2.all (fun w => decide (numericShortKey w = b1353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1353 : (mixedCheck b1353 || distinguishes numericPairs b1353) = true := by
  rw [show mixedCheck b1353 = true from (numericMixedCheck_eq b1353).symm.trans (by decide +kernel : numericMixedCheck b1353 = true), Bool.true_or]

private theorem pass1353 : (mixedCheck b1353 || distinguishes numericPairs b1353 || distinguishes (singletonReturnSignature [10,15]) b1353) = true := by
  rw [baseline1353, Bool.true_or]

def b1354 : Bucket := ([1830, 300, 822], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1354 : b1354.2.all (fun w => decide (numericShortKey w = b1354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1354 : (mixedCheck b1354 || distinguishes numericPairs b1354) = true := by
  rw [show mixedCheck b1354 = true from (numericMixedCheck_eq b1354).symm.trans (by decide +kernel : numericMixedCheck b1354 = true), Bool.true_or]

private theorem pass1354 : (mixedCheck b1354 || distinguishes numericPairs b1354 || distinguishes (singletonReturnSignature [10,15]) b1354) = true := by
  rw [baseline1354, Bool.true_or]

def b1355 : Bucket := ([1831, 285, 755], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1355 : b1355.2.all (fun w => decide (numericShortKey w = b1355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1355 : (mixedCheck b1355 || distinguishes numericPairs b1355) = true := by
  rw [show mixedCheck b1355 = true from (numericMixedCheck_eq b1355).symm.trans (by decide +kernel : numericMixedCheck b1355 = true), Bool.true_or]

private theorem pass1355 : (mixedCheck b1355 || distinguishes numericPairs b1355 || distinguishes (singletonReturnSignature [10,15]) b1355) = true := by
  rw [baseline1355, Bool.true_or]

def b1356 : Bucket := ([1831, 297, 811], [[5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1356 : b1356.2.all (fun w => decide (numericShortKey w = b1356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1356 : (mixedCheck b1356 || distinguishes numericPairs b1356) = true := by
  rw [show mixedCheck b1356 = true from (numericMixedCheck_eq b1356).symm.trans (by decide +kernel : numericMixedCheck b1356 = true), Bool.true_or]

private theorem pass1356 : (mixedCheck b1356 || distinguishes numericPairs b1356 || distinguishes (singletonReturnSignature [10,15]) b1356) = true := by
  rw [baseline1356, Bool.true_or]

def b1357 : Bucket := ([1832, 341, 955], [[13, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1357 : b1357.2.all (fun w => decide (numericShortKey w = b1357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1357 : (mixedCheck b1357 || distinguishes numericPairs b1357) = true := by
  rw [show mixedCheck b1357 = true from (numericMixedCheck_eq b1357).symm.trans (by decide +kernel : numericMixedCheck b1357 = true), Bool.true_or]

private theorem pass1357 : (mixedCheck b1357 || distinguishes numericPairs b1357 || distinguishes (singletonReturnSignature [10,15]) b1357) = true := by
  rw [baseline1357, Bool.true_or]

def b1358 : Bucket := ([1834, 277, 728], [[5, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1358 : b1358.2.all (fun w => decide (numericShortKey w = b1358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1358 : (mixedCheck b1358 || distinguishes numericPairs b1358) = true := by
  rw [show mixedCheck b1358 = true from (numericMixedCheck_eq b1358).symm.trans (by decide +kernel : numericMixedCheck b1358 = true), Bool.true_or]

private theorem pass1358 : (mixedCheck b1358 || distinguishes numericPairs b1358 || distinguishes (singletonReturnSignature [10,15]) b1358) = true := by
  rw [baseline1358, Bool.true_or]

def b1359 : Bucket := ([1834, 309, 807], [[7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1359 : b1359.2.all (fun w => decide (numericShortKey w = b1359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1359 : (mixedCheck b1359 || distinguishes numericPairs b1359) = true := by
  rw [show mixedCheck b1359 = true from (numericMixedCheck_eq b1359).symm.trans (by decide +kernel : numericMixedCheck b1359 = true), Bool.true_or]

private theorem pass1359 : (mixedCheck b1359 || distinguishes numericPairs b1359 || distinguishes (singletonReturnSignature [10,15]) b1359) = true := by
  rw [baseline1359, Bool.true_or]

def b1360 : Bucket := ([1834, 333, 877], [[10, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1360 : b1360.2.all (fun w => decide (numericShortKey w = b1360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1360 : (mixedCheck b1360 || distinguishes numericPairs b1360) = true := by
  rw [show mixedCheck b1360 = true from (numericMixedCheck_eq b1360).symm.trans (by decide +kernel : numericMixedCheck b1360 = true), Bool.true_or]

private theorem pass1360 : (mixedCheck b1360 || distinguishes numericPairs b1360 || distinguishes (singletonReturnSignature [10,15]) b1360) = true := by
  rw [baseline1360, Bool.true_or]

def b1361 : Bucket := ([1834, 333, 905], [[9, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1361 : b1361.2.all (fun w => decide (numericShortKey w = b1361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1361 : (mixedCheck b1361 || distinguishes numericPairs b1361) = true := by
  rw [show mixedCheck b1361 = true from (numericMixedCheck_eq b1361).symm.trans (by decide +kernel : numericMixedCheck b1361 = true), Bool.true_or]

private theorem pass1361 : (mixedCheck b1361 || distinguishes numericPairs b1361 || distinguishes (singletonReturnSignature [10,15]) b1361) = true := by
  rw [baseline1361, Bool.true_or]

def b1362 : Bucket := ([1836, 306, 838], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1362 : b1362.2.all (fun w => decide (numericShortKey w = b1362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1362 : (mixedCheck b1362 || distinguishes numericPairs b1362) = true := by
  rw [show mixedCheck b1362 = true from (numericMixedCheck_eq b1362).symm.trans (by decide +kernel : numericMixedCheck b1362 = true), Bool.true_or]

private theorem pass1362 : (mixedCheck b1362 || distinguishes numericPairs b1362 || distinguishes (singletonReturnSignature [10,15]) b1362) = true := by
  rw [baseline1362, Bool.true_or]

def b1363 : Bucket := ([1838, 299, 782], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1363 : b1363.2.all (fun w => decide (numericShortKey w = b1363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1363 : (mixedCheck b1363 || distinguishes numericPairs b1363) = true := by
  rw [show mixedCheck b1363 = true from (numericMixedCheck_eq b1363).symm.trans (by decide +kernel : numericMixedCheck b1363 = true), Bool.true_or]

private theorem pass1363 : (mixedCheck b1363 || distinguishes numericPairs b1363 || distinguishes (singletonReturnSignature [10,15]) b1363) = true := by
  rw [baseline1363, Bool.true_or]

def b1364 : Bucket := ([1838, 308, 866], [[7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1364 : b1364.2.all (fun w => decide (numericShortKey w = b1364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1364 : (mixedCheck b1364 || distinguishes numericPairs b1364) = true := by
  rw [show mixedCheck b1364 = true from (numericMixedCheck_eq b1364).symm.trans (by decide +kernel : numericMixedCheck b1364 = true), Bool.true_or]

private theorem pass1364 : (mixedCheck b1364 || distinguishes numericPairs b1364 || distinguishes (singletonReturnSignature [10,15]) b1364) = true := by
  rw [baseline1364, Bool.true_or]

def b1365 : Bucket := ([1838, 321, 836], [[6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1365 : b1365.2.all (fun w => decide (numericShortKey w = b1365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1365 : (mixedCheck b1365 || distinguishes numericPairs b1365) = true := by
  rw [show mixedCheck b1365 = true from (numericMixedCheck_eq b1365).symm.trans (by decide +kernel : numericMixedCheck b1365 = true), Bool.true_or]

private theorem pass1365 : (mixedCheck b1365 || distinguishes numericPairs b1365 || distinguishes (singletonReturnSignature [10,15]) b1365) = true := by
  rw [baseline1365, Bool.true_or]

def b1366 : Bucket := ([1840, 274, 709], [[5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs1366 : b1366.2.all (fun w => decide (numericShortKey w = b1366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1366 : (mixedCheck b1366 || distinguishes numericPairs b1366) = true := by
  rw [show mixedCheck b1366 = true from (numericMixedCheck_eq b1366).symm.trans (by decide +kernel : numericMixedCheck b1366 = true), Bool.true_or]

private theorem pass1366 : (mixedCheck b1366 || distinguishes numericPairs b1366 || distinguishes (singletonReturnSignature [10,15]) b1366) = true := by
  rw [baseline1366, Bool.true_or]

def b1367 : Bucket := ([1841, 286, 727], [[5, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1367 : b1367.2.all (fun w => decide (numericShortKey w = b1367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1367 : (mixedCheck b1367 || distinguishes numericPairs b1367) = true := by
  rw [show mixedCheck b1367 = true from (numericMixedCheck_eq b1367).symm.trans (by decide +kernel : numericMixedCheck b1367 = true), Bool.true_or]

private theorem pass1367 : (mixedCheck b1367 || distinguishes numericPairs b1367 || distinguishes (singletonReturnSignature [10,15]) b1367) = true := by
  rw [baseline1367, Bool.true_or]

def b1368 : Bucket := ([1841, 317, 868], [[7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1368 : b1368.2.all (fun w => decide (numericShortKey w = b1368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1368 : (mixedCheck b1368 || distinguishes numericPairs b1368) = true := by
  rw [show mixedCheck b1368 = true from (numericMixedCheck_eq b1368).symm.trans (by decide +kernel : numericMixedCheck b1368 = true), Bool.true_or]

private theorem pass1368 : (mixedCheck b1368 || distinguishes numericPairs b1368 || distinguishes (singletonReturnSignature [10,15]) b1368) = true := by
  rw [baseline1368, Bool.true_or]

def b1369 : Bucket := ([1842, 285, 757], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1369 : b1369.2.all (fun w => decide (numericShortKey w = b1369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1369 : (mixedCheck b1369 || distinguishes numericPairs b1369) = true := by
  rw [show mixedCheck b1369 = true from (numericMixedCheck_eq b1369).symm.trans (by decide +kernel : numericMixedCheck b1369 = true), Bool.true_or]

private theorem pass1369 : (mixedCheck b1369 || distinguishes numericPairs b1369 || distinguishes (singletonReturnSignature [10,15]) b1369) = true := by
  rw [baseline1369, Bool.true_or]

def b1370 : Bucket := ([1843, 331, 867], [[9, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1370 : b1370.2.all (fun w => decide (numericShortKey w = b1370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1370 : (mixedCheck b1370 || distinguishes numericPairs b1370) = true := by
  rw [show mixedCheck b1370 = true from (numericMixedCheck_eq b1370).symm.trans (by decide +kernel : numericMixedCheck b1370 = true), Bool.true_or]

private theorem pass1370 : (mixedCheck b1370 || distinguishes numericPairs b1370 || distinguishes (singletonReturnSignature [10,15]) b1370) = true := by
  rw [baseline1370, Bool.true_or]

def b1371 : Bucket := ([1844, 302, 823], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1371 : b1371.2.all (fun w => decide (numericShortKey w = b1371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1371 : (mixedCheck b1371 || distinguishes numericPairs b1371) = true := by
  rw [show mixedCheck b1371 = true from (numericMixedCheck_eq b1371).symm.trans (by decide +kernel : numericMixedCheck b1371 = true), Bool.true_or]

private theorem pass1371 : (mixedCheck b1371 || distinguishes numericPairs b1371 || distinguishes (singletonReturnSignature [10,15]) b1371) = true := by
  rw [baseline1371, Bool.true_or]

def b1372 : Bucket := ([1844, 305, 833], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1372 : b1372.2.all (fun w => decide (numericShortKey w = b1372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1372 : (mixedCheck b1372 || distinguishes numericPairs b1372) = true := by
  rw [show mixedCheck b1372 = true from (numericMixedCheck_eq b1372).symm.trans (by decide +kernel : numericMixedCheck b1372 = true), Bool.true_or]

private theorem pass1372 : (mixedCheck b1372 || distinguishes numericPairs b1372 || distinguishes (singletonReturnSignature [10,15]) b1372) = true := by
  rw [baseline1372, Bool.true_or]

def b1373 : Bucket := ([1844, 326, 950], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1373 : b1373.2.all (fun w => decide (numericShortKey w = b1373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1373 : (mixedCheck b1373 || distinguishes numericPairs b1373) = true := by
  rw [show mixedCheck b1373 = true from (numericMixedCheck_eq b1373).symm.trans (by decide +kernel : numericMixedCheck b1373 = true), Bool.true_or]

private theorem pass1373 : (mixedCheck b1373 || distinguishes numericPairs b1373 || distinguishes (singletonReturnSignature [10,15]) b1373) = true := by
  rw [baseline1373, Bool.true_or]

def b1374 : Bucket := ([1845, 297, 832], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1374 : b1374.2.all (fun w => decide (numericShortKey w = b1374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1374 : (mixedCheck b1374 || distinguishes numericPairs b1374) = true := by
  rw [show mixedCheck b1374 = true from (numericMixedCheck_eq b1374).symm.trans (by decide +kernel : numericMixedCheck b1374 = true), Bool.true_or]

private theorem pass1374 : (mixedCheck b1374 || distinguishes numericPairs b1374 || distinguishes (singletonReturnSignature [10,15]) b1374) = true := by
  rw [baseline1374, Bool.true_or]

def b1375 : Bucket := ([1845, 306, 873], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1375 : b1375.2.all (fun w => decide (numericShortKey w = b1375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1375 : (mixedCheck b1375 || distinguishes numericPairs b1375) = true := by
  rw [show mixedCheck b1375 = true from (numericMixedCheck_eq b1375).symm.trans (by decide +kernel : numericMixedCheck b1375 = true), Bool.true_or]

private theorem pass1375 : (mixedCheck b1375 || distinguishes numericPairs b1375 || distinguishes (singletonReturnSignature [10,15]) b1375) = true := by
  rw [baseline1375, Bool.true_or]

def b1376 : Bucket := ([1846, 345, 961], [[15, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1376 : b1376.2.all (fun w => decide (numericShortKey w = b1376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1376 : (mixedCheck b1376 || distinguishes numericPairs b1376) = true := by
  rw [show mixedCheck b1376 = true from (numericMixedCheck_eq b1376).symm.trans (by decide +kernel : numericMixedCheck b1376 = true), Bool.true_or]

private theorem pass1376 : (mixedCheck b1376 || distinguishes numericPairs b1376 || distinguishes (singletonReturnSignature [10,15]) b1376) = true := by
  rw [baseline1376, Bool.true_or]

def b1377 : Bucket := ([1847, 307, 772], [[5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1377 : b1377.2.all (fun w => decide (numericShortKey w = b1377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1377 : (mixedCheck b1377 || distinguishes numericPairs b1377) = true := by
  rw [show mixedCheck b1377 = true from (numericMixedCheck_eq b1377).symm.trans (by decide +kernel : numericMixedCheck b1377 = true), Bool.true_or]

private theorem pass1377 : (mixedCheck b1377 || distinguishes numericPairs b1377 || distinguishes (singletonReturnSignature [10,15]) b1377) = true := by
  rw [baseline1377, Bool.true_or]

def b1378 : Bucket := ([1847, 329, 957], [[10, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1378 : b1378.2.all (fun w => decide (numericShortKey w = b1378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1378 : (mixedCheck b1378 || distinguishes numericPairs b1378) = true := by
  rw [show mixedCheck b1378 = true from (numericMixedCheck_eq b1378).symm.trans (by decide +kernel : numericMixedCheck b1378 = true), Bool.true_or]

private theorem pass1378 : (mixedCheck b1378 || distinguishes numericPairs b1378 || distinguishes (singletonReturnSignature [10,15]) b1378) = true := by
  rw [baseline1378, Bool.true_or]

def b1379 : Bucket := ([1848, 268, 680], [[6, 6, 6, 6, 6, 2, 2, 1]])

private theorem hs1379 : b1379.2.all (fun w => decide (numericShortKey w = b1379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1379 : (mixedCheck b1379 || distinguishes numericPairs b1379) = true := by
  rw [show mixedCheck b1379 = true from (numericMixedCheck_eq b1379).symm.trans (by decide +kernel : numericMixedCheck b1379 = true), Bool.true_or]

private theorem pass1379 : (mixedCheck b1379 || distinguishes numericPairs b1379 || distinguishes (singletonReturnSignature [10,15]) b1379) = true := by
  rw [baseline1379, Bool.true_or]

def b1380 : Bucket := ([1850, 294, 821], [[6, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1380 : b1380.2.all (fun w => decide (numericShortKey w = b1380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1380 : (mixedCheck b1380 || distinguishes numericPairs b1380) = true := by
  rw [show mixedCheck b1380 = true from (numericMixedCheck_eq b1380).symm.trans (by decide +kernel : numericMixedCheck b1380 = true), Bool.true_or]

private theorem pass1380 : (mixedCheck b1380 || distinguishes numericPairs b1380 || distinguishes (singletonReturnSignature [10,15]) b1380) = true := by
  rw [baseline1380, Bool.true_or]

def b1381 : Bucket := ([1850, 294, 824], [[6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1381 : b1381.2.all (fun w => decide (numericShortKey w = b1381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1381 : (mixedCheck b1381 || distinguishes numericPairs b1381) = true := by
  rw [show mixedCheck b1381 = true from (numericMixedCheck_eq b1381).symm.trans (by decide +kernel : numericMixedCheck b1381 = true), Bool.true_or]

private theorem pass1381 : (mixedCheck b1381 || distinguishes numericPairs b1381 || distinguishes (singletonReturnSignature [10,15]) b1381) = true := by
  rw [baseline1381, Bool.true_or]

def b1382 : Bucket := ([1850, 344, 964], [[14, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1382 : b1382.2.all (fun w => decide (numericShortKey w = b1382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1382 : (mixedCheck b1382 || distinguishes numericPairs b1382) = true := by
  rw [show mixedCheck b1382 = true from (numericMixedCheck_eq b1382).symm.trans (by decide +kernel : numericMixedCheck b1382 = true), Bool.true_or]

private theorem pass1382 : (mixedCheck b1382 || distinguishes numericPairs b1382 || distinguishes (singletonReturnSignature [10,15]) b1382) = true := by
  rw [baseline1382, Bool.true_or]

def b1383 : Bucket := ([1851, 329, 894], [[9, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1383 : b1383.2.all (fun w => decide (numericShortKey w = b1383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1383 : (mixedCheck b1383 || distinguishes numericPairs b1383) = true := by
  rw [show mixedCheck b1383 = true from (numericMixedCheck_eq b1383).symm.trans (by decide +kernel : numericMixedCheck b1383 = true), Bool.true_or]

private theorem pass1383 : (mixedCheck b1383 || distinguishes numericPairs b1383 || distinguishes (singletonReturnSignature [10,15]) b1383) = true := by
  rw [baseline1383, Bool.true_or]

def b1384 : Bucket := ([1852, 307, 789], [[5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1384 : b1384.2.all (fun w => decide (numericShortKey w = b1384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1384 : (mixedCheck b1384 || distinguishes numericPairs b1384) = true := by
  rw [show mixedCheck b1384 = true from (numericMixedCheck_eq b1384).symm.trans (by decide +kernel : numericMixedCheck b1384 = true), Bool.true_or]

private theorem pass1384 : (mixedCheck b1384 || distinguishes numericPairs b1384 || distinguishes (singletonReturnSignature [10,15]) b1384) = true := by
  rw [baseline1384, Bool.true_or]

def b1385 : Bucket := ([1852, 334, 962], [[11, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1385 : b1385.2.all (fun w => decide (numericShortKey w = b1385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1385 : (mixedCheck b1385 || distinguishes numericPairs b1385) = true := by
  rw [show mixedCheck b1385 = true from (numericMixedCheck_eq b1385).symm.trans (by decide +kernel : numericMixedCheck b1385 = true), Bool.true_or]

private theorem pass1385 : (mixedCheck b1385 || distinguishes numericPairs b1385 || distinguishes (singletonReturnSignature [10,15]) b1385) = true := by
  rw [baseline1385, Bool.true_or]

def b1386 : Bucket := ([1854, 274, 720], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1386 : b1386.2.all (fun w => decide (numericShortKey w = b1386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1386 : (mixedCheck b1386 || distinguishes numericPairs b1386) = true := by
  rw [show mixedCheck b1386 = true from (numericMixedCheck_eq b1386).symm.trans (by decide +kernel : numericMixedCheck b1386 = true), Bool.true_or]

private theorem pass1386 : (mixedCheck b1386 || distinguishes numericPairs b1386 || distinguishes (singletonReturnSignature [10,15]) b1386) = true := by
  rw [baseline1386, Bool.true_or]

def b1387 : Bucket := ([1855, 328, 871], [[9, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1387 : b1387.2.all (fun w => decide (numericShortKey w = b1387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1387 : (mixedCheck b1387 || distinguishes numericPairs b1387) = true := by
  rw [show mixedCheck b1387 = true from (numericMixedCheck_eq b1387).symm.trans (by decide +kernel : numericMixedCheck b1387 = true), Bool.true_or]

private theorem pass1387 : (mixedCheck b1387 || distinguishes numericPairs b1387 || distinguishes (singletonReturnSignature [10,15]) b1387) = true := by
  rw [baseline1387, Bool.true_or]

def b1388 : Bucket := ([1856, 279, 722], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs1388 : b1388.2.all (fun w => decide (numericShortKey w = b1388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1388 : (mixedCheck b1388 || distinguishes numericPairs b1388) = true := by
  rw [show mixedCheck b1388 = true from (numericMixedCheck_eq b1388).symm.trans (by decide +kernel : numericMixedCheck b1388 = true), Bool.true_or]

private theorem pass1388 : (mixedCheck b1388 || distinguishes numericPairs b1388 || distinguishes (singletonReturnSignature [10,15]) b1388) = true := by
  rw [baseline1388, Bool.true_or]

def b1389 : Bucket := ([1858, 331, 899], [[10, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1389 : b1389.2.all (fun w => decide (numericShortKey w = b1389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1389 : (mixedCheck b1389 || distinguishes numericPairs b1389) = true := by
  rw [show mixedCheck b1389 = true from (numericMixedCheck_eq b1389).symm.trans (by decide +kernel : numericMixedCheck b1389 = true), Bool.true_or]

private theorem pass1389 : (mixedCheck b1389 || distinguishes numericPairs b1389 || distinguishes (singletonReturnSignature [10,15]) b1389) = true := by
  rw [baseline1389, Bool.true_or]

def b1390 : Bucket := ([1859, 308, 865], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1390 : b1390.2.all (fun w => decide (numericShortKey w = b1390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1390 : (mixedCheck b1390 || distinguishes numericPairs b1390) = true := by
  rw [show mixedCheck b1390 = true from (numericMixedCheck_eq b1390).symm.trans (by decide +kernel : numericMixedCheck b1390 = true), Bool.true_or]

private theorem pass1390 : (mixedCheck b1390 || distinguishes numericPairs b1390 || distinguishes (singletonReturnSignature [10,15]) b1390) = true := by
  rw [baseline1390, Bool.true_or]

def b1391 : Bucket := ([1859, 341, 915], [[14, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1391 : b1391.2.all (fun w => decide (numericShortKey w = b1391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1391 : (mixedCheck b1391 || distinguishes numericPairs b1391) = true := by
  rw [show mixedCheck b1391 = true from (numericMixedCheck_eq b1391).symm.trans (by decide +kernel : numericMixedCheck b1391 = true), Bool.true_or]

private theorem pass1391 : (mixedCheck b1391 || distinguishes numericPairs b1391 || distinguishes (singletonReturnSignature [10,15]) b1391) = true := by
  rw [baseline1391, Bool.true_or]

def b1392 : Bucket := ([1860, 300, 852], [[9, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1392 : b1392.2.all (fun w => decide (numericShortKey w = b1392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1392 : (mixedCheck b1392 || distinguishes numericPairs b1392) = true := by
  rw [show mixedCheck b1392 = true from (numericMixedCheck_eq b1392).symm.trans (by decide +kernel : numericMixedCheck b1392 = true), Bool.true_or]

private theorem pass1392 : (mixedCheck b1392 || distinguishes numericPairs b1392 || distinguishes (singletonReturnSignature [10,15]) b1392) = true := by
  rw [baseline1392, Bool.true_or]

def b1393 : Bucket := ([1861, 281, 745], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1393 : b1393.2.all (fun w => decide (numericShortKey w = b1393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1393 : (mixedCheck b1393 || distinguishes numericPairs b1393) = true := by
  rw [show mixedCheck b1393 = true from (numericMixedCheck_eq b1393).symm.trans (by decide +kernel : numericMixedCheck b1393 = true), Bool.true_or]

private theorem pass1393 : (mixedCheck b1393 || distinguishes numericPairs b1393 || distinguishes (singletonReturnSignature [10,15]) b1393) = true := by
  rw [baseline1393, Bool.true_or]

def b1394 : Bucket := ([1861, 304, 838], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1394 : b1394.2.all (fun w => decide (numericShortKey w = b1394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1394 : (mixedCheck b1394 || distinguishes numericPairs b1394) = true := by
  rw [show mixedCheck b1394 = true from (numericMixedCheck_eq b1394).symm.trans (by decide +kernel : numericMixedCheck b1394 = true), Bool.true_or]

private theorem pass1394 : (mixedCheck b1394 || distinguishes numericPairs b1394 || distinguishes (singletonReturnSignature [10,15]) b1394) = true := by
  rw [baseline1394, Bool.true_or]

def b1395 : Bucket := ([1862, 306, 848], [[6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1395 : b1395.2.all (fun w => decide (numericShortKey w = b1395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1395 : (mixedCheck b1395 || distinguishes numericPairs b1395) = true := by
  rw [show mixedCheck b1395 = true from (numericMixedCheck_eq b1395).symm.trans (by decide +kernel : numericMixedCheck b1395 = true), Bool.true_or]

private theorem pass1395 : (mixedCheck b1395 || distinguishes numericPairs b1395 || distinguishes (singletonReturnSignature [10,15]) b1395) = true := by
  rw [baseline1395, Bool.true_or]

def b1396 : Bucket := ([1862, 344, 962], [[13, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1396 : b1396.2.all (fun w => decide (numericShortKey w = b1396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1396 : (mixedCheck b1396 || distinguishes numericPairs b1396) = true := by
  rw [show mixedCheck b1396 = true from (numericMixedCheck_eq b1396).symm.trans (by decide +kernel : numericMixedCheck b1396 = true), Bool.true_or]

private theorem pass1396 : (mixedCheck b1396 || distinguishes numericPairs b1396 || distinguishes (singletonReturnSignature [10,15]) b1396) = true := by
  rw [baseline1396, Bool.true_or]

def b1397 : Bucket := ([1866, 306, 791], [[5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1397 : b1397.2.all (fun w => decide (numericShortKey w = b1397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1397 : (mixedCheck b1397 || distinguishes numericPairs b1397) = true := by
  rw [show mixedCheck b1397 = true from (numericMixedCheck_eq b1397).symm.trans (by decide +kernel : numericMixedCheck b1397 = true), Bool.true_or]

private theorem pass1397 : (mixedCheck b1397 || distinguishes numericPairs b1397 || distinguishes (singletonReturnSignature [10,15]) b1397) = true := by
  rw [baseline1397, Bool.true_or]

def b1398 : Bucket := ([1868, 314, 834], [[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1398 : b1398.2.all (fun w => decide (numericShortKey w = b1398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1398 : (mixedCheck b1398 || distinguishes numericPairs b1398) = true := by
  rw [show mixedCheck b1398 = true from (numericMixedCheck_eq b1398).symm.trans (by decide +kernel : numericMixedCheck b1398 = true), Bool.true_or]

private theorem pass1398 : (mixedCheck b1398 || distinguishes numericPairs b1398 || distinguishes (singletonReturnSignature [10,15]) b1398) = true := by
  rw [baseline1398, Bool.true_or]

def b1399 : Bucket := ([1870, 300, 847], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1399 : b1399.2.all (fun w => decide (numericShortKey w = b1399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1399 : (mixedCheck b1399 || distinguishes numericPairs b1399) = true := by
  rw [show mixedCheck b1399 = true from (numericMixedCheck_eq b1399).symm.trans (by decide +kernel : numericMixedCheck b1399 = true), Bool.true_or]

private theorem pass1399 : (mixedCheck b1399 || distinguishes numericPairs b1399 || distinguishes (singletonReturnSignature [10,15]) b1399) = true := by
  rw [baseline1399, Bool.true_or]

def b1400 : Bucket := ([1870, 334, 960], [[12, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1400 : b1400.2.all (fun w => decide (numericShortKey w = b1400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1400 : (mixedCheck b1400 || distinguishes numericPairs b1400) = true := by
  rw [show mixedCheck b1400 = true from (numericMixedCheck_eq b1400).symm.trans (by decide +kernel : numericMixedCheck b1400 = true), Bool.true_or]

private theorem pass1400 : (mixedCheck b1400 || distinguishes numericPairs b1400 || distinguishes (singletonReturnSignature [10,15]) b1400) = true := by
  rw [baseline1400, Bool.true_or]

def b1401 : Bucket := ([1871, 274, 712], [[5, 5, 4, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs1401 : b1401.2.all (fun w => decide (numericShortKey w = b1401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1401 : (mixedCheck b1401 || distinguishes numericPairs b1401) = true := by
  rw [show mixedCheck b1401 = true from (numericMixedCheck_eq b1401).symm.trans (by decide +kernel : numericMixedCheck b1401 = true), Bool.true_or]

private theorem pass1401 : (mixedCheck b1401 || distinguishes numericPairs b1401 || distinguishes (singletonReturnSignature [10,15]) b1401) = true := by
  rw [baseline1401, Bool.true_or]

def b1402 : Bucket := ([1871, 277, 719], [[5, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs1402 : b1402.2.all (fun w => decide (numericShortKey w = b1402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1402 : (mixedCheck b1402 || distinguishes numericPairs b1402) = true := by
  rw [show mixedCheck b1402 = true from (numericMixedCheck_eq b1402).symm.trans (by decide +kernel : numericMixedCheck b1402 = true), Bool.true_or]

private theorem pass1402 : (mixedCheck b1402 || distinguishes numericPairs b1402 || distinguishes (singletonReturnSignature [10,15]) b1402) = true := by
  rw [baseline1402, Bool.true_or]

def b1403 : Bucket := ([1871, 329, 967], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1403 : b1403.2.all (fun w => decide (numericShortKey w = b1403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1403 : (mixedCheck b1403 || distinguishes numericPairs b1403) = true := by
  rw [show mixedCheck b1403 = true from (numericMixedCheck_eq b1403).symm.trans (by decide +kernel : numericMixedCheck b1403 = true), Bool.true_or]

private theorem pass1403 : (mixedCheck b1403 || distinguishes numericPairs b1403 || distinguishes (singletonReturnSignature [10,15]) b1403) = true := by
  rw [baseline1403, Bool.true_or]

def b1404 : Bucket := ([1872, 273, 683], [[6, 5, 5, 5, 5, 3, 3, 3]])

private theorem hs1404 : b1404.2.all (fun w => decide (numericShortKey w = b1404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1404 : (mixedCheck b1404 || distinguishes numericPairs b1404) = true := by
  rw [show mixedCheck b1404 = true from (numericMixedCheck_eq b1404).symm.trans (by decide +kernel : numericMixedCheck b1404 = true), Bool.true_or]

private theorem pass1404 : (mixedCheck b1404 || distinguishes numericPairs b1404 || distinguishes (singletonReturnSignature [10,15]) b1404) = true := by
  rw [baseline1404, Bool.true_or]

def b1405 : Bucket := ([1872, 331, 905], [[9, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1405 : b1405.2.all (fun w => decide (numericShortKey w = b1405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1405 : (mixedCheck b1405 || distinguishes numericPairs b1405) = true := by
  rw [show mixedCheck b1405 = true from (numericMixedCheck_eq b1405).symm.trans (by decide +kernel : numericMixedCheck b1405 = true), Bool.true_or]

private theorem pass1405 : (mixedCheck b1405 || distinguishes numericPairs b1405 || distinguishes (singletonReturnSignature [10,15]) b1405) = true := by
  rw [baseline1405, Bool.true_or]

def b1406 : Bucket := ([1874, 302, 786], [[5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1406 : b1406.2.all (fun w => decide (numericShortKey w = b1406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1406 : (mixedCheck b1406 || distinguishes numericPairs b1406) = true := by
  rw [show mixedCheck b1406 = true from (numericMixedCheck_eq b1406).symm.trans (by decide +kernel : numericMixedCheck b1406 = true), Bool.true_or]

private theorem pass1406 : (mixedCheck b1406 || distinguishes numericPairs b1406 || distinguishes (singletonReturnSignature [10,15]) b1406) = true := by
  rw [baseline1406, Bool.true_or]

def b1407 : Bucket := ([1874, 311, 890], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1407 : b1407.2.all (fun w => decide (numericShortKey w = b1407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1407 : (mixedCheck b1407 || distinguishes numericPairs b1407) = true := by
  rw [show mixedCheck b1407 = true from (numericMixedCheck_eq b1407).symm.trans (by decide +kernel : numericMixedCheck b1407 = true), Bool.true_or]

private theorem pass1407 : (mixedCheck b1407 || distinguishes numericPairs b1407 || distinguishes (singletonReturnSignature [10,15]) b1407) = true := by
  rw [baseline1407, Bool.true_or]

def chunk10 : List Bucket := [b1280, b1281, b1282, b1283, b1284, b1285, b1286, b1287, b1288, b1289, b1290, b1291, b1292, b1293, b1294, b1295, b1296, b1297, b1298, b1299, b1300, b1301, b1302, b1303, b1304, b1305, b1306, b1307, b1308, b1309, b1310, b1311, b1312, b1313, b1314, b1315, b1316, b1317, b1318, b1319, b1320, b1321, b1322, b1323, b1324, b1325, b1326, b1327, b1328, b1329, b1330, b1331, b1332, b1333, b1334, b1335, b1336, b1337, b1338, b1339, b1340, b1341, b1342, b1343, b1344, b1345, b1346, b1347, b1348, b1349, b1350, b1351, b1352, b1353, b1354, b1355, b1356, b1357, b1358, b1359, b1360, b1361, b1362, b1363, b1364, b1365, b1366, b1367, b1368, b1369, b1370, b1371, b1372, b1373, b1374, b1375, b1376, b1377, b1378, b1379, b1380, b1381, b1382, b1383, b1384, b1385, b1386, b1387, b1388, b1389, b1390, b1391, b1392, b1393, b1394, b1395, b1396, b1397, b1398, b1399, b1400, b1401, b1402, b1403, b1404, b1405, b1406, b1407]

theorem chunk10_checks : chunk10.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, Bool.true_and, pass1280, pass1281, pass1282, pass1283, pass1284, pass1285, pass1286, pass1287, pass1288, pass1289, pass1290, pass1291, pass1292, pass1293, pass1294, pass1295, pass1296, pass1297, pass1298, pass1299, pass1300, pass1301, pass1302, pass1303, pass1304, pass1305, pass1306, pass1307, pass1308, pass1309, pass1310, pass1311, pass1312, pass1313, pass1314, pass1315, pass1316, pass1317, pass1318, pass1319, pass1320, pass1321, pass1322, pass1323, pass1324, pass1325, pass1326, pass1327, pass1328, pass1329, pass1330, pass1331, pass1332, pass1333, pass1334, pass1335, pass1336, pass1337, pass1338, pass1339, pass1340, pass1341, pass1342, pass1343, pass1344, pass1345, pass1346, pass1347, pass1348, pass1349, pass1350, pass1351, pass1352, pass1353, pass1354, pass1355, pass1356, pass1357, pass1358, pass1359, pass1360, pass1361, pass1362, pass1363, pass1364, pass1365, pass1366, pass1367, pass1368, pass1369, pass1370, pass1371, pass1372, pass1373, pass1374, pass1375, pass1376, pass1377, pass1378, pass1379, pass1380, pass1381, pass1382, pass1383, pass1384, pass1385, pass1386, pass1387, pass1388, pass1389, pass1390, pass1391, pass1392, pass1393, pass1394, pass1395, pass1396, pass1397, pass1398, pass1399, pass1400, pass1401, pass1402, pass1403, pass1404, pass1405, pass1406, pass1407]

theorem chunk10_keys : chunk10.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, Bool.true_and, hs1280, hs1281, hs1282, hs1283, hs1284, hs1285, hs1286, hs1287, hs1288, hs1289, hs1290, hs1291, hs1292, hs1293, hs1294, hs1295, hs1296, hs1297, hs1298, hs1299, hs1300, hs1301, hs1302, hs1303, hs1304, hs1305, hs1306, hs1307, hs1308, hs1309, hs1310, hs1311, hs1312, hs1313, hs1314, hs1315, hs1316, hs1317, hs1318, hs1319, hs1320, hs1321, hs1322, hs1323, hs1324, hs1325, hs1326, hs1327, hs1328, hs1329, hs1330, hs1331, hs1332, hs1333, hs1334, hs1335, hs1336, hs1337, hs1338, hs1339, hs1340, hs1341, hs1342, hs1343, hs1344, hs1345, hs1346, hs1347, hs1348, hs1349, hs1350, hs1351, hs1352, hs1353, hs1354, hs1355, hs1356, hs1357, hs1358, hs1359, hs1360, hs1361, hs1362, hs1363, hs1364, hs1365, hs1366, hs1367, hs1368, hs1369, hs1370, hs1371, hs1372, hs1373, hs1374, hs1375, hs1376, hs1377, hs1378, hs1379, hs1380, hs1381, hs1382, hs1383, hs1384, hs1385, hs1386, hs1387, hs1388, hs1389, hs1390, hs1391, hs1392, hs1393, hs1394, hs1395, hs1396, hs1397, hs1398, hs1399, hs1400, hs1401, hs1402, hs1403, hs1404, hs1405, hs1406, hs1407]

end AllDiagrams.NumericCompact35
