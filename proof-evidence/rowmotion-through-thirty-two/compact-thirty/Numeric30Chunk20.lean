import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1280 : Bucket := ([1348, 241, 636], [[8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1280 : b1280.2.all (fun w => decide (numericShortKey w = b1280.1)) = true := by decide +kernel

private theorem pass1280 : (mixedCheck b1280 || distinguishes numericPairs b1280) = true := by
  rw [show mixedCheck b1280 = true from (numericMixedCheck_eq b1280).symm.trans (by decide +kernel : numericMixedCheck b1280 = true), Bool.true_or]

def b1281 : Bucket := ([1349, 216, 518], [[6, 6, 4, 3, 3, 3, 3, 2]])

private theorem hs1281 : b1281.2.all (fun w => decide (numericShortKey w = b1281.1)) = true := by decide +kernel

private theorem pass1281 : (mixedCheck b1281 || distinguishes numericPairs b1281) = true := by
  rw [show mixedCheck b1281 = true from (numericMixedCheck_eq b1281).symm.trans (by decide +kernel : numericMixedCheck b1281 = true), Bool.true_or]

def b1282 : Bucket := ([1349, 219, 538], [[6, 6, 6, 5, 3, 1, 1, 1, 1]])

private theorem hs1282 : b1282.2.all (fun w => decide (numericShortKey w = b1282.1)) = true := by decide +kernel

private theorem pass1282 : (mixedCheck b1282 || distinguishes numericPairs b1282) = true := by
  rw [show mixedCheck b1282 = true from (numericMixedCheck_eq b1282).symm.trans (by decide +kernel : numericMixedCheck b1282 = true), Bool.true_or]

def b1283 : Bucket := ([1349, 224, 562], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1283 : b1283.2.all (fun w => decide (numericShortKey w = b1283.1)) = true := by decide +kernel

private theorem pass1283 : (mixedCheck b1283 || distinguishes numericPairs b1283) = true := by
  rw [show mixedCheck b1283 = true from (numericMixedCheck_eq b1283).symm.trans (by decide +kernel : numericMixedCheck b1283 = true), Bool.true_or]

def b1284 : Bucket := ([1349, 239, 592], [[7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1284 : b1284.2.all (fun w => decide (numericShortKey w = b1284.1)) = true := by decide +kernel

private theorem pass1284 : (mixedCheck b1284 || distinguishes numericPairs b1284) = true := by
  rw [show mixedCheck b1284 = true from (numericMixedCheck_eq b1284).symm.trans (by decide +kernel : numericMixedCheck b1284 = true), Bool.true_or]

def b1285 : Bucket := ([1349, 244, 624], [[8, 8, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1285 : b1285.2.all (fun w => decide (numericShortKey w = b1285.1)) = true := by decide +kernel

private theorem pass1285 : (mixedCheck b1285 || distinguishes numericPairs b1285) = true := by
  rw [show mixedCheck b1285 = true from (numericMixedCheck_eq b1285).symm.trans (by decide +kernel : numericMixedCheck b1285 = true), Bool.true_or]

def b1286 : Bucket := ([1350, 217, 530], [[5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1286 : b1286.2.all (fun w => decide (numericShortKey w = b1286.1)) = true := by decide +kernel

private theorem pass1286 : (mixedCheck b1286 || distinguishes numericPairs b1286) = true := by
  rw [show mixedCheck b1286 = true from (numericMixedCheck_eq b1286).symm.trans (by decide +kernel : numericMixedCheck b1286 = true), Bool.true_or]

def b1287 : Bucket := ([1350, 224, 551], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1287 : b1287.2.all (fun w => decide (numericShortKey w = b1287.1)) = true := by decide +kernel

private theorem pass1287 : (mixedCheck b1287 || distinguishes numericPairs b1287) = true := by
  rw [show mixedCheck b1287 = true from (numericMixedCheck_eq b1287).symm.trans (by decide +kernel : numericMixedCheck b1287 = true), Bool.true_or]

def b1288 : Bucket := ([1350, 227, 559], [[5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1288 : b1288.2.all (fun w => decide (numericShortKey w = b1288.1)) = true := by decide +kernel

private theorem pass1288 : (mixedCheck b1288 || distinguishes numericPairs b1288) = true := by
  rw [show mixedCheck b1288 = true from (numericMixedCheck_eq b1288).symm.trans (by decide +kernel : numericMixedCheck b1288 = true), Bool.true_or]

def b1289 : Bucket := ([1350, 234, 566], [[6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1289 : b1289.2.all (fun w => decide (numericShortKey w = b1289.1)) = true := by decide +kernel

private theorem pass1289 : (mixedCheck b1289 || distinguishes numericPairs b1289) = true := by
  rw [show mixedCheck b1289 = true from (numericMixedCheck_eq b1289).symm.trans (by decide +kernel : numericMixedCheck b1289 = true), Bool.true_or]

def b1290 : Bucket := ([1350, 237, 622], [[7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1290 : b1290.2.all (fun w => decide (numericShortKey w = b1290.1)) = true := by decide +kernel

private theorem pass1290 : (mixedCheck b1290 || distinguishes numericPairs b1290) = true := by
  rw [show mixedCheck b1290 = true from (numericMixedCheck_eq b1290).symm.trans (by decide +kernel : numericMixedCheck b1290 = true), Bool.true_or]

def b1291 : Bucket := ([1350, 249, 640], [[9, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1291 : b1291.2.all (fun w => decide (numericShortKey w = b1291.1)) = true := by decide +kernel

private theorem pass1291 : (mixedCheck b1291 || distinguishes numericPairs b1291) = true := by
  rw [show mixedCheck b1291 = true from (numericMixedCheck_eq b1291).symm.trans (by decide +kernel : numericMixedCheck b1291 = true), Bool.true_or]

def b1292 : Bucket := ([1351, 221, 542], [[5, 5, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1292 : b1292.2.all (fun w => decide (numericShortKey w = b1292.1)) = true := by decide +kernel

private theorem pass1292 : (mixedCheck b1292 || distinguishes numericPairs b1292) = true := by
  rw [show mixedCheck b1292 = true from (numericMixedCheck_eq b1292).symm.trans (by decide +kernel : numericMixedCheck b1292 = true), Bool.true_or]

def b1293 : Bucket := ([1351, 230, 560], [[6, 6, 6, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1293 : b1293.2.all (fun w => decide (numericShortKey w = b1293.1)) = true := by decide +kernel

private theorem pass1293 : (mixedCheck b1293 || distinguishes numericPairs b1293) = true := by
  rw [show mixedCheck b1293 = true from (numericMixedCheck_eq b1293).symm.trans (by decide +kernel : numericMixedCheck b1293 = true), Bool.true_or]

def b1294 : Bucket := ([1351, 242, 616], [[9, 9, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1294 : b1294.2.all (fun w => decide (numericShortKey w = b1294.1)) = true := by decide +kernel

private theorem pass1294 : (mixedCheck b1294 || distinguishes numericPairs b1294) = true := by
  rw [show mixedCheck b1294 = true from (numericMixedCheck_eq b1294).symm.trans (by decide +kernel : numericMixedCheck b1294 = true), Bool.true_or]

def b1295 : Bucket := ([1351, 245, 655], [[10, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1295 : b1295.2.all (fun w => decide (numericShortKey w = b1295.1)) = true := by decide +kernel

private theorem pass1295 : (mixedCheck b1295 || distinguishes numericPairs b1295) = true := by
  rw [show mixedCheck b1295 = true from (numericMixedCheck_eq b1295).symm.trans (by decide +kernel : numericMixedCheck b1295 = true), Bool.true_or]

def b1296 : Bucket := ([1351, 249, 642], [[10, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1296 : b1296.2.all (fun w => decide (numericShortKey w = b1296.1)) = true := by decide +kernel

private theorem pass1296 : (mixedCheck b1296 || distinguishes numericPairs b1296) = true := by
  rw [show mixedCheck b1296 = true from (numericMixedCheck_eq b1296).symm.trans (by decide +kernel : numericMixedCheck b1296 = true), Bool.true_or]

def b1297 : Bucket := ([1352, 227, 572], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1297 : b1297.2.all (fun w => decide (numericShortKey w = b1297.1)) = true := by decide +kernel

private theorem pass1297 : (mixedCheck b1297 || distinguishes numericPairs b1297) = true := by
  rw [show mixedCheck b1297 = true from (numericMixedCheck_eq b1297).symm.trans (by decide +kernel : numericMixedCheck b1297 = true), Bool.true_or]

def b1298 : Bucket := ([1352, 240, 631], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1298 : b1298.2.all (fun w => decide (numericShortKey w = b1298.1)) = true := by decide +kernel

private theorem pass1298 : (mixedCheck b1298 || distinguishes numericPairs b1298) = true := by
  rw [show mixedCheck b1298 = true from (numericMixedCheck_eq b1298).symm.trans (by decide +kernel : numericMixedCheck b1298 = true), Bool.true_or]

def b1299 : Bucket := ([1352, 241, 630], [[7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1299 : b1299.2.all (fun w => decide (numericShortKey w = b1299.1)) = true := by decide +kernel

private theorem pass1299 : (mixedCheck b1299 || distinguishes numericPairs b1299) = true := by
  rw [show mixedCheck b1299 = true from (numericMixedCheck_eq b1299).symm.trans (by decide +kernel : numericMixedCheck b1299 = true), Bool.true_or]

def b1300 : Bucket := ([1352, 247, 642], [[9, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1300 : b1300.2.all (fun w => decide (numericShortKey w = b1300.1)) = true := by decide +kernel

private theorem pass1300 : (mixedCheck b1300 || distinguishes numericPairs b1300) = true := by
  rw [show mixedCheck b1300 = true from (numericMixedCheck_eq b1300).symm.trans (by decide +kernel : numericMixedCheck b1300 = true), Bool.true_or]

def b1301 : Bucket := ([1355, 218, 533], [[5, 5, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs1301 : b1301.2.all (fun w => decide (numericShortKey w = b1301.1)) = true := by decide +kernel

private theorem pass1301 : (mixedCheck b1301 || distinguishes numericPairs b1301) = true := by
  rw [show mixedCheck b1301 = true from (numericMixedCheck_eq b1301).symm.trans (by decide +kernel : numericMixedCheck b1301 = true), Bool.true_or]

def b1302 : Bucket := ([1355, 247, 627], [[8, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1302 : b1302.2.all (fun w => decide (numericShortKey w = b1302.1)) = true := by decide +kernel

private theorem pass1302 : (mixedCheck b1302 || distinguishes numericPairs b1302) = true := by
  rw [show mixedCheck b1302 = true from (numericMixedCheck_eq b1302).symm.trans (by decide +kernel : numericMixedCheck b1302 = true), Bool.true_or]

def b1303 : Bucket := ([1355, 251, 667], [[10, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1303 : b1303.2.all (fun w => decide (numericShortKey w = b1303.1)) = true := by decide +kernel

private theorem pass1303 : (mixedCheck b1303 || distinguishes numericPairs b1303) = true := by
  rw [show mixedCheck b1303 = true from (numericMixedCheck_eq b1303).symm.trans (by decide +kernel : numericMixedCheck b1303 = true), Bool.true_or]

def b1304 : Bucket := ([1355, 254, 670], [[11, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1304 : b1304.2.all (fun w => decide (numericShortKey w = b1304.1)) = true := by decide +kernel

private theorem pass1304 : (mixedCheck b1304 || distinguishes numericPairs b1304) = true := by
  rw [show mixedCheck b1304 = true from (numericMixedCheck_eq b1304).symm.trans (by decide +kernel : numericMixedCheck b1304 = true), Bool.true_or]

def b1305 : Bucket := ([1356, 227, 562], [[5, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1305 : b1305.2.all (fun w => decide (numericShortKey w = b1305.1)) = true := by decide +kernel

private theorem pass1305 : (mixedCheck b1305 || distinguishes numericPairs b1305) = true := by
  rw [show mixedCheck b1305 = true from (numericMixedCheck_eq b1305).symm.trans (by decide +kernel : numericMixedCheck b1305 = true), Bool.true_or]

def b1306 : Bucket := ([1357, 208, 496], [[6, 5, 4, 4, 4, 3, 3, 1]])

private theorem hs1306 : b1306.2.all (fun w => decide (numericShortKey w = b1306.1)) = true := by decide +kernel

private theorem pass1306 : (mixedCheck b1306 || distinguishes numericPairs b1306) = true := by
  rw [show mixedCheck b1306 = true from (numericMixedCheck_eq b1306).symm.trans (by decide +kernel : numericMixedCheck b1306 = true), Bool.true_or]

def b1307 : Bucket := ([1357, 246, 630], [[8, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1307 : b1307.2.all (fun w => decide (numericShortKey w = b1307.1)) = true := by decide +kernel

private theorem pass1307 : (mixedCheck b1307 || distinguishes numericPairs b1307) = true := by
  rw [show mixedCheck b1307 = true from (numericMixedCheck_eq b1307).symm.trans (by decide +kernel : numericMixedCheck b1307 = true), Bool.true_or]

def b1308 : Bucket := ([1358, 222, 552], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1308 : b1308.2.all (fun w => decide (numericShortKey w = b1308.1)) = true := by decide +kernel

private theorem pass1308 : (mixedCheck b1308 || distinguishes numericPairs b1308) = true := by
  rw [show mixedCheck b1308 = true from (numericMixedCheck_eq b1308).symm.trans (by decide +kernel : numericMixedCheck b1308 = true), Bool.true_or]

def b1309 : Bucket := ([1358, 234, 580], [[7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1309 : b1309.2.all (fun w => decide (numericShortKey w = b1309.1)) = true := by decide +kernel

private theorem pass1309 : (mixedCheck b1309 || distinguishes numericPairs b1309) = true := by
  rw [show mixedCheck b1309 = true from (numericMixedCheck_eq b1309).symm.trans (by decide +kernel : numericMixedCheck b1309 = true), Bool.true_or]

def b1310 : Bucket := ([1358, 240, 580], [[7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1310 : b1310.2.all (fun w => decide (numericShortKey w = b1310.1)) = true := by decide +kernel

private theorem pass1310 : (mixedCheck b1310 || distinguishes numericPairs b1310) = true := by
  rw [show mixedCheck b1310 = true from (numericMixedCheck_eq b1310).symm.trans (by decide +kernel : numericMixedCheck b1310 = true), Bool.true_or]

def b1311 : Bucket := ([1358, 246, 649], [[9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1311 : b1311.2.all (fun w => decide (numericShortKey w = b1311.1)) = true := by decide +kernel

private theorem pass1311 : (mixedCheck b1311 || distinguishes numericPairs b1311) = true := by
  rw [show mixedCheck b1311 = true from (numericMixedCheck_eq b1311).symm.trans (by decide +kernel : numericMixedCheck b1311 = true), Bool.true_or]

def b1312 : Bucket := ([1358, 251, 646], [[10, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1312 : b1312.2.all (fun w => decide (numericShortKey w = b1312.1)) = true := by decide +kernel

private theorem pass1312 : (mixedCheck b1312 || distinguishes numericPairs b1312) = true := by
  rw [show mixedCheck b1312 = true from (numericMixedCheck_eq b1312).symm.trans (by decide +kernel : numericMixedCheck b1312 = true), Bool.true_or]

def b1313 : Bucket := ([1359, 228, 550], [[7, 7, 6, 2, 2, 2, 2, 2]])

private theorem hs1313 : b1313.2.all (fun w => decide (numericShortKey w = b1313.1)) = true := by decide +kernel

private theorem pass1313 : (mixedCheck b1313 || distinguishes numericPairs b1313) = true := by
  rw [show mixedCheck b1313 = true from (numericMixedCheck_eq b1313).symm.trans (by decide +kernel : numericMixedCheck b1313 = true), Bool.true_or]

def b1314 : Bucket := ([1359, 233, 572], [[5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1314 : b1314.2.all (fun w => decide (numericShortKey w = b1314.1)) = true := by decide +kernel

private theorem pass1314 : (mixedCheck b1314 || distinguishes numericPairs b1314) = true := by
  rw [show mixedCheck b1314 = true from (numericMixedCheck_eq b1314).symm.trans (by decide +kernel : numericMixedCheck b1314 = true), Bool.true_or]

def b1315 : Bucket := ([1359, 239, 630], [[7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1315 : b1315.2.all (fun w => decide (numericShortKey w = b1315.1)) = true := by decide +kernel

private theorem pass1315 : (mixedCheck b1315 || distinguishes numericPairs b1315) = true := by
  rw [show mixedCheck b1315 = true from (numericMixedCheck_eq b1315).symm.trans (by decide +kernel : numericMixedCheck b1315 = true), Bool.true_or]

def b1316 : Bucket := ([1359, 243, 630], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1316 : b1316.2.all (fun w => decide (numericShortKey w = b1316.1)) = true := by decide +kernel

private theorem pass1316 : (mixedCheck b1316 || distinguishes numericPairs b1316) = true := by
  rw [show mixedCheck b1316 = true from (numericMixedCheck_eq b1316).symm.trans (by decide +kernel : numericMixedCheck b1316 = true), Bool.true_or]

def b1317 : Bucket := ([1359, 243, 635], [[7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1317 : b1317.2.all (fun w => decide (numericShortKey w = b1317.1)) = true := by decide +kernel

private theorem pass1317 : (mixedCheck b1317 || distinguishes numericPairs b1317) = true := by
  rw [show mixedCheck b1317 = true from (numericMixedCheck_eq b1317).symm.trans (by decide +kernel : numericMixedCheck b1317 = true), Bool.true_or]

def b1318 : Bucket := ([1360, 244, 628], [[8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1318 : b1318.2.all (fun w => decide (numericShortKey w = b1318.1)) = true := by decide +kernel

private theorem pass1318 : (mixedCheck b1318 || distinguishes numericPairs b1318) = true := by
  rw [show mixedCheck b1318 = true from (numericMixedCheck_eq b1318).symm.trans (by decide +kernel : numericMixedCheck b1318 = true), Bool.true_or]

def b1319 : Bucket := ([1361, 220, 546], [[5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1319 : b1319.2.all (fun w => decide (numericShortKey w = b1319.1)) = true := by decide +kernel

private theorem pass1319 : (mixedCheck b1319 || distinguishes numericPairs b1319) = true := by
  rw [show mixedCheck b1319 = true from (numericMixedCheck_eq b1319).symm.trans (by decide +kernel : numericMixedCheck b1319 = true), Bool.true_or]

def b1320 : Bucket := ([1361, 238, 582], [[7, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1320 : b1320.2.all (fun w => decide (numericShortKey w = b1320.1)) = true := by decide +kernel

private theorem pass1320 : (mixedCheck b1320 || distinguishes numericPairs b1320) = true := by
  rw [show mixedCheck b1320 = true from (numericMixedCheck_eq b1320).symm.trans (by decide +kernel : numericMixedCheck b1320 = true), Bool.true_or]

def b1321 : Bucket := ([1362, 234, 622], [[8, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1321 : b1321.2.all (fun w => decide (numericShortKey w = b1321.1)) = true := by decide +kernel

private theorem pass1321 : (mixedCheck b1321 || distinguishes numericPairs b1321) = true := by
  rw [show mixedCheck b1321 = true from (numericMixedCheck_eq b1321).symm.trans (by decide +kernel : numericMixedCheck b1321 = true), Bool.true_or]

def b1322 : Bucket := ([1363, 223, 563], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1322 : b1322.2.all (fun w => decide (numericShortKey w = b1322.1)) = true := by decide +kernel

private theorem pass1322 : (mixedCheck b1322 || distinguishes numericPairs b1322) = true := by
  rw [show mixedCheck b1322 = true from (numericMixedCheck_eq b1322).symm.trans (by decide +kernel : numericMixedCheck b1322 = true), Bool.true_or]

def b1323 : Bucket := ([1363, 242, 640], [[8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1323 : b1323.2.all (fun w => decide (numericShortKey w = b1323.1)) = true := by decide +kernel

private theorem pass1323 : (mixedCheck b1323 || distinguishes numericPairs b1323) = true := by
  rw [show mixedCheck b1323 = true from (numericMixedCheck_eq b1323).symm.trans (by decide +kernel : numericMixedCheck b1323 = true), Bool.true_or]

def b1324 : Bucket := ([1365, 208, 497], [[7, 6, 4, 4, 4, 4, 1], [7, 6, 6, 6, 2, 2, 1]])

private theorem hs1324 : b1324.2.all (fun w => decide (numericShortKey w = b1324.1)) = true := by decide +kernel

private theorem pass1324 : (mixedCheck b1324 || distinguishes numericPairs b1324) = true := by
  rw [show mixedCheck b1324 = true from (numericMixedCheck_eq b1324).symm.trans (by decide +kernel : numericMixedCheck b1324 = true), Bool.true_or]

def b1325 : Bucket := ([1365, 216, 527], [[6, 4, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs1325 : b1325.2.all (fun w => decide (numericShortKey w = b1325.1)) = true := by decide +kernel

private theorem pass1325 : (mixedCheck b1325 || distinguishes numericPairs b1325) = true := by
  rw [show mixedCheck b1325 = true from (numericMixedCheck_eq b1325).symm.trans (by decide +kernel : numericMixedCheck b1325 = true), Bool.true_or]

def b1326 : Bucket := ([1365, 225, 568], [[5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1326 : b1326.2.all (fun w => decide (numericShortKey w = b1326.1)) = true := by decide +kernel

private theorem pass1326 : (mixedCheck b1326 || distinguishes numericPairs b1326) = true := by
  rw [show mixedCheck b1326 = true from (numericMixedCheck_eq b1326).symm.trans (by decide +kernel : numericMixedCheck b1326 = true), Bool.true_or]

def b1327 : Bucket := ([1365, 234, 620], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1327 : b1327.2.all (fun w => decide (numericShortKey w = b1327.1)) = true := by decide +kernel

private theorem pass1327 : (mixedCheck b1327 || distinguishes numericPairs b1327) = true := by
  rw [show mixedCheck b1327 = true from (numericMixedCheck_eq b1327).symm.trans (by decide +kernel : numericMixedCheck b1327 = true), Bool.true_or]

def b1328 : Bucket := ([1365, 240, 639], [[8, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1328 : b1328.2.all (fun w => decide (numericShortKey w = b1328.1)) = true := by decide +kernel

private theorem pass1328 : (mixedCheck b1328 || distinguishes numericPairs b1328) = true := by
  rw [show mixedCheck b1328 = true from (numericMixedCheck_eq b1328).symm.trans (by decide +kernel : numericMixedCheck b1328 = true), Bool.true_or]

def b1329 : Bucket := ([1365, 244, 608], [[7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1329 : b1329.2.all (fun w => decide (numericShortKey w = b1329.1)) = true := by decide +kernel

private theorem pass1329 : (mixedCheck b1329 || distinguishes numericPairs b1329) = true := by
  rw [show mixedCheck b1329 = true from (numericMixedCheck_eq b1329).symm.trans (by decide +kernel : numericMixedCheck b1329 = true), Bool.true_or]

def b1330 : Bucket := ([1366, 219, 518], [[7, 7, 4, 3, 3, 3, 3], [7, 7, 7, 3, 2, 2, 2]])

private theorem hs1330 : b1330.2.all (fun w => decide (numericShortKey w = b1330.1)) = true := by decide +kernel

private theorem pass1330 : (mixedCheck b1330 || distinguishes numericPairs b1330) = true := by
  rw [show mixedCheck b1330 = true from (numericMixedCheck_eq b1330).symm.trans (by decide +kernel : numericMixedCheck b1330 = true), Bool.true_or]

def b1331 : Bucket := ([1367, 237, 572], [[6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1331 : b1331.2.all (fun w => decide (numericShortKey w = b1331.1)) = true := by decide +kernel

private theorem pass1331 : (mixedCheck b1331 || distinguishes numericPairs b1331) = true := by
  rw [show mixedCheck b1331 = true from (numericMixedCheck_eq b1331).symm.trans (by decide +kernel : numericMixedCheck b1331 = true), Bool.true_or]

def b1332 : Bucket := ([1367, 237, 627], [[7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1332 : b1332.2.all (fun w => decide (numericShortKey w = b1332.1)) = true := by decide +kernel

private theorem pass1332 : (mixedCheck b1332 || distinguishes numericPairs b1332) = true := by
  rw [show mixedCheck b1332 = true from (numericMixedCheck_eq b1332).symm.trans (by decide +kernel : numericMixedCheck b1332 = true), Bool.true_or]

def b1333 : Bucket := ([1368, 234, 582], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1333 : b1333.2.all (fun w => decide (numericShortKey w = b1333.1)) = true := by decide +kernel

private theorem pass1333 : (mixedCheck b1333 || distinguishes numericPairs b1333) = true := by
  rw [show mixedCheck b1333 = true from (numericMixedCheck_eq b1333).symm.trans (by decide +kernel : numericMixedCheck b1333 = true), Bool.true_or]

def b1334 : Bucket := ([1369, 209, 503], [[7, 5, 5, 5, 4, 3, 1], [7, 6, 6, 5, 4, 1, 1]])

private theorem hs1334 : b1334.2.all (fun w => decide (numericShortKey w = b1334.1)) = true := by decide +kernel

private theorem pass1334 : (mixedCheck b1334 || distinguishes numericPairs b1334) = true := by
  rw [show mixedCheck b1334 = true from (numericMixedCheck_eq b1334).symm.trans (by decide +kernel : numericMixedCheck b1334 = true), Bool.true_or]

def b1335 : Bucket := ([1369, 213, 522], [[6, 4, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs1335 : b1335.2.all (fun w => decide (numericShortKey w = b1335.1)) = true := by decide +kernel

private theorem pass1335 : (mixedCheck b1335 || distinguishes numericPairs b1335) = true := by
  rw [show mixedCheck b1335 = true from (numericMixedCheck_eq b1335).symm.trans (by decide +kernel : numericMixedCheck b1335 = true), Bool.true_or]

def b1336 : Bucket := ([1369, 225, 568], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1336 : b1336.2.all (fun w => decide (numericShortKey w = b1336.1)) = true := by decide +kernel

private theorem pass1336 : (mixedCheck b1336 || distinguishes numericPairs b1336) = true := by
  rw [show mixedCheck b1336 = true from (numericMixedCheck_eq b1336).symm.trans (by decide +kernel : numericMixedCheck b1336 = true), Bool.true_or]

def b1337 : Bucket := ([1369, 227, 566], [[5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1337 : b1337.2.all (fun w => decide (numericShortKey w = b1337.1)) = true := by decide +kernel

private theorem pass1337 : (mixedCheck b1337 || distinguishes numericPairs b1337) = true := by
  rw [show mixedCheck b1337 = true from (numericMixedCheck_eq b1337).symm.trans (by decide +kernel : numericMixedCheck b1337 = true), Bool.true_or]

def b1338 : Bucket := ([1369, 241, 635], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1338 : b1338.2.all (fun w => decide (numericShortKey w = b1338.1)) = true := by decide +kernel

private theorem pass1338 : (mixedCheck b1338 || distinguishes numericPairs b1338) = true := by
  rw [show mixedCheck b1338 = true from (numericMixedCheck_eq b1338).symm.trans (by decide +kernel : numericMixedCheck b1338 = true), Bool.true_or]

def b1339 : Bucket := ([1370, 220, 537], [[5, 5, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs1339 : b1339.2.all (fun w => decide (numericShortKey w = b1339.1)) = true := by decide +kernel

private theorem pass1339 : (mixedCheck b1339 || distinguishes numericPairs b1339) = true := by
  rw [show mixedCheck b1339 = true from (numericMixedCheck_eq b1339).symm.trans (by decide +kernel : numericMixedCheck b1339 = true), Bool.true_or]

def b1340 : Bucket := ([1370, 234, 580], [[6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1340 : b1340.2.all (fun w => decide (numericShortKey w = b1340.1)) = true := by decide +kernel

private theorem pass1340 : (mixedCheck b1340 || distinguishes numericPairs b1340) = true := by
  rw [show mixedCheck b1340 = true from (numericMixedCheck_eq b1340).symm.trans (by decide +kernel : numericMixedCheck b1340 = true), Bool.true_or]

def b1341 : Bucket := ([1371, 246, 632], [[8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1341 : b1341.2.all (fun w => decide (numericShortKey w = b1341.1)) = true := by decide +kernel

private theorem pass1341 : (mixedCheck b1341 || distinguishes numericPairs b1341) = true := by
  rw [show mixedCheck b1341 = true from (numericMixedCheck_eq b1341).symm.trans (by decide +kernel : numericMixedCheck b1341 = true), Bool.true_or]

def b1342 : Bucket := ([1372, 227, 569], [[7, 6, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs1342 : b1342.2.all (fun w => decide (numericShortKey w = b1342.1)) = true := by decide +kernel

private theorem pass1342 : (mixedCheck b1342 || distinguishes numericPairs b1342) = true := by
  rw [show mixedCheck b1342 = true from (numericMixedCheck_eq b1342).symm.trans (by decide +kernel : numericMixedCheck b1342 = true), Bool.true_or]

def b1343 : Bucket := ([1372, 242, 644], [[10, 3, 3, 3, 3, 3, 2, 1, 1, 1], [10, 7, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1343 : b1343.2.all (fun w => decide (numericShortKey w = b1343.1)) = true := by decide +kernel

private theorem pass1343 : (mixedCheck b1343 || distinguishes numericPairs b1343) = true := by
  rw [show mixedCheck b1343 = true from (numericMixedCheck_eq b1343).symm.trans (by decide +kernel : numericMixedCheck b1343 = true), Bool.true_or]

def chunk20 : List Bucket := [b1280, b1281, b1282, b1283, b1284, b1285, b1286, b1287, b1288, b1289, b1290, b1291, b1292, b1293, b1294, b1295, b1296, b1297, b1298, b1299, b1300, b1301, b1302, b1303, b1304, b1305, b1306, b1307, b1308, b1309, b1310, b1311, b1312, b1313, b1314, b1315, b1316, b1317, b1318, b1319, b1320, b1321, b1322, b1323, b1324, b1325, b1326, b1327, b1328, b1329, b1330, b1331, b1332, b1333, b1334, b1335, b1336, b1337, b1338, b1339, b1340, b1341, b1342, b1343]

theorem chunk20_checks : chunk20.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, Bool.true_and, pass1280, pass1281, pass1282, pass1283, pass1284, pass1285, pass1286, pass1287, pass1288, pass1289, pass1290, pass1291, pass1292, pass1293, pass1294, pass1295, pass1296, pass1297, pass1298, pass1299, pass1300, pass1301, pass1302, pass1303, pass1304, pass1305, pass1306, pass1307, pass1308, pass1309, pass1310, pass1311, pass1312, pass1313, pass1314, pass1315, pass1316, pass1317, pass1318, pass1319, pass1320, pass1321, pass1322, pass1323, pass1324, pass1325, pass1326, pass1327, pass1328, pass1329, pass1330, pass1331, pass1332, pass1333, pass1334, pass1335, pass1336, pass1337, pass1338, pass1339, pass1340, pass1341, pass1342, pass1343]

theorem chunk20_keys : chunk20.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, Bool.true_and, hs1280, hs1281, hs1282, hs1283, hs1284, hs1285, hs1286, hs1287, hs1288, hs1289, hs1290, hs1291, hs1292, hs1293, hs1294, hs1295, hs1296, hs1297, hs1298, hs1299, hs1300, hs1301, hs1302, hs1303, hs1304, hs1305, hs1306, hs1307, hs1308, hs1309, hs1310, hs1311, hs1312, hs1313, hs1314, hs1315, hs1316, hs1317, hs1318, hs1319, hs1320, hs1321, hs1322, hs1323, hs1324, hs1325, hs1326, hs1327, hs1328, hs1329, hs1330, hs1331, hs1332, hs1333, hs1334, hs1335, hs1336, hs1337, hs1338, hs1339, hs1340, hs1341, hs1342, hs1343]

end AllDiagrams.NumericCompact30
