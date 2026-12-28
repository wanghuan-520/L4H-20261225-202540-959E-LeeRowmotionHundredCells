import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1344 : Bucket := ([1373, 214, 524], [[6, 4, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs1344 : b1344.2.all (fun w => decide (numericShortKey w = b1344.1)) = true := by decide +kernel

private theorem pass1344 : (mixedCheck b1344 || distinguishes numericPairs b1344) = true := by
  rw [show mixedCheck b1344 = true from (numericMixedCheck_eq b1344).symm.trans (by decide +kernel : numericMixedCheck b1344 = true), Bool.true_or]

def b1345 : Bucket := ([1373, 219, 538], [[5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1345 : b1345.2.all (fun w => decide (numericShortKey w = b1345.1)) = true := by decide +kernel

private theorem pass1345 : (mixedCheck b1345 || distinguishes numericPairs b1345) = true := by
  rw [show mixedCheck b1345 = true from (numericMixedCheck_eq b1345).symm.trans (by decide +kernel : numericMixedCheck b1345 = true), Bool.true_or]

def b1346 : Bucket := ([1373, 224, 551], [[6, 6, 6, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs1346 : b1346.2.all (fun w => decide (numericShortKey w = b1346.1)) = true := by decide +kernel

private theorem pass1346 : (mixedCheck b1346 || distinguishes numericPairs b1346) = true := by
  rw [show mixedCheck b1346 = true from (numericMixedCheck_eq b1346).symm.trans (by decide +kernel : numericMixedCheck b1346 = true), Bool.true_or]

def b1347 : Bucket := ([1373, 241, 642], [[8, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1347 : b1347.2.all (fun w => decide (numericShortKey w = b1347.1)) = true := by decide +kernel

private theorem pass1347 : (mixedCheck b1347 || distinguishes numericPairs b1347) = true := by
  rw [show mixedCheck b1347 = true from (numericMixedCheck_eq b1347).symm.trans (by decide +kernel : numericMixedCheck b1347 = true), Bool.true_or]

def b1348 : Bucket := ([1374, 223, 540], [[7, 7, 3, 3, 3, 3, 3, 1]])

private theorem hs1348 : b1348.2.all (fun w => decide (numericShortKey w = b1348.1)) = true := by decide +kernel

private theorem pass1348 : (mixedCheck b1348 || distinguishes numericPairs b1348) = true := by
  rw [show mixedCheck b1348 = true from (numericMixedCheck_eq b1348).symm.trans (by decide +kernel : numericMixedCheck b1348 = true), Bool.true_or]

def b1349 : Bucket := ([1374, 243, 650], [[8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1349 : b1349.2.all (fun w => decide (numericShortKey w = b1349.1)) = true := by decide +kernel

private theorem pass1349 : (mixedCheck b1349 || distinguishes numericPairs b1349) = true := by
  rw [show mixedCheck b1349 = true from (numericMixedCheck_eq b1349).symm.trans (by decide +kernel : numericMixedCheck b1349 = true), Bool.true_or]

def b1350 : Bucket := ([1375, 243, 646], [[8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1350 : b1350.2.all (fun w => decide (numericShortKey w = b1350.1)) = true := by decide +kernel

private theorem pass1350 : (mixedCheck b1350 || distinguishes numericPairs b1350) = true := by
  rw [show mixedCheck b1350 = true from (numericMixedCheck_eq b1350).symm.trans (by decide +kernel : numericMixedCheck b1350 = true), Bool.true_or]

def b1351 : Bucket := ([1376, 223, 550], [[5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1351 : b1351.2.all (fun w => decide (numericShortKey w = b1351.1)) = true := by decide +kernel

private theorem pass1351 : (mixedCheck b1351 || distinguishes numericPairs b1351) = true := by
  rw [show mixedCheck b1351 = true from (numericMixedCheck_eq b1351).symm.trans (by decide +kernel : numericMixedCheck b1351 = true), Bool.true_or]

def b1352 : Bucket := ([1376, 225, 550], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1352 : b1352.2.all (fun w => decide (numericShortKey w = b1352.1)) = true := by decide +kernel

private theorem pass1352 : (mixedCheck b1352 || distinguishes numericPairs b1352) = true := by
  rw [show mixedCheck b1352 = true from (numericMixedCheck_eq b1352).symm.trans (by decide +kernel : numericMixedCheck b1352 = true), Bool.true_or]

def b1353 : Bucket := ([1376, 226, 564], [[8, 8, 7, 2, 1, 1, 1, 1, 1]])

private theorem hs1353 : b1353.2.all (fun w => decide (numericShortKey w = b1353.1)) = true := by decide +kernel

private theorem pass1353 : (mixedCheck b1353 || distinguishes numericPairs b1353) = true := by
  rw [show mixedCheck b1353 = true from (numericMixedCheck_eq b1353).symm.trans (by decide +kernel : numericMixedCheck b1353 = true), Bool.true_or]

def b1354 : Bucket := ([1376, 230, 569], [[5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1354 : b1354.2.all (fun w => decide (numericShortKey w = b1354.1)) = true := by decide +kernel

private theorem pass1354 : (mixedCheck b1354 || distinguishes numericPairs b1354) = true := by
  rw [show mixedCheck b1354 = true from (numericMixedCheck_eq b1354).symm.trans (by decide +kernel : numericMixedCheck b1354 = true), Bool.true_or]

def b1355 : Bucket := ([1376, 230, 575], [[5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1355 : b1355.2.all (fun w => decide (numericShortKey w = b1355.1)) = true := by decide +kernel

private theorem pass1355 : (mixedCheck b1355 || distinguishes numericPairs b1355) = true := by
  rw [show mixedCheck b1355 = true from (numericMixedCheck_eq b1355).symm.trans (by decide +kernel : numericMixedCheck b1355 = true), Bool.true_or]

def b1356 : Bucket := ([1377, 234, 586], [[6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1356 : b1356.2.all (fun w => decide (numericShortKey w = b1356.1)) = true := by decide +kernel

private theorem pass1356 : (mixedCheck b1356 || distinguishes numericPairs b1356) = true := by
  rw [show mixedCheck b1356 = true from (numericMixedCheck_eq b1356).symm.trans (by decide +kernel : numericMixedCheck b1356 = true), Bool.true_or]

def b1357 : Bucket := ([1378, 244, 614], [[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1357 : b1357.2.all (fun w => decide (numericShortKey w = b1357.1)) = true := by decide +kernel

private theorem pass1357 : (mixedCheck b1357 || distinguishes numericPairs b1357) = true := by
  rw [show mixedCheck b1357 = true from (numericMixedCheck_eq b1357).symm.trans (by decide +kernel : numericMixedCheck b1357 = true), Bool.true_or]

def b1358 : Bucket := ([1379, 236, 628], [[7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1358 : b1358.2.all (fun w => decide (numericShortKey w = b1358.1)) = true := by decide +kernel

private theorem pass1358 : (mixedCheck b1358 || distinguishes numericPairs b1358) = true := by
  rw [show mixedCheck b1358 = true from (numericMixedCheck_eq b1358).symm.trans (by decide +kernel : numericMixedCheck b1358 = true), Bool.true_or]

def b1359 : Bucket := ([1379, 253, 654], [[11, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1359 : b1359.2.all (fun w => decide (numericShortKey w = b1359.1)) = true := by decide +kernel

private theorem pass1359 : (mixedCheck b1359 || distinguishes numericPairs b1359) = true := by
  rw [show mixedCheck b1359 = true from (numericMixedCheck_eq b1359).symm.trans (by decide +kernel : numericMixedCheck b1359 = true), Bool.true_or]

def b1360 : Bucket := ([1381, 212, 511], [[6, 5, 4, 4, 3, 3, 3, 2]])

private theorem hs1360 : b1360.2.all (fun w => decide (numericShortKey w = b1360.1)) = true := by decide +kernel

private theorem pass1360 : (mixedCheck b1360 || distinguishes numericPairs b1360) = true := by
  rw [show mixedCheck b1360 = true from (numericMixedCheck_eq b1360).symm.trans (by decide +kernel : numericMixedCheck b1360 = true), Bool.true_or]

def b1361 : Bucket := ([1381, 226, 565], [[5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1361 : b1361.2.all (fun w => decide (numericShortKey w = b1361.1)) = true := by decide +kernel

private theorem pass1361 : (mixedCheck b1361 || distinguishes numericPairs b1361) = true := by
  rw [show mixedCheck b1361 = true from (numericMixedCheck_eq b1361).symm.trans (by decide +kernel : numericMixedCheck b1361 = true), Bool.true_or]

def b1362 : Bucket := ([1381, 249, 642], [[10, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1362 : b1362.2.all (fun w => decide (numericShortKey w = b1362.1)) = true := by decide +kernel

private theorem pass1362 : (mixedCheck b1362 || distinguishes numericPairs b1362) = true := by
  rw [show mixedCheck b1362 = true from (numericMixedCheck_eq b1362).symm.trans (by decide +kernel : numericMixedCheck b1362 = true), Bool.true_or]

def b1363 : Bucket := ([1382, 239, 578], [[7, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1363 : b1363.2.all (fun w => decide (numericShortKey w = b1363.1)) = true := by decide +kernel

private theorem pass1363 : (mixedCheck b1363 || distinguishes numericPairs b1363) = true := by
  rw [show mixedCheck b1363 = true from (numericMixedCheck_eq b1363).symm.trans (by decide +kernel : numericMixedCheck b1363 = true), Bool.true_or]

def b1364 : Bucket := ([1382, 239, 585], [[7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1364 : b1364.2.all (fun w => decide (numericShortKey w = b1364.1)) = true := by decide +kernel

private theorem pass1364 : (mixedCheck b1364 || distinguishes numericPairs b1364) = true := by
  rw [show mixedCheck b1364 = true from (numericMixedCheck_eq b1364).symm.trans (by decide +kernel : numericMixedCheck b1364 = true), Bool.true_or]

def b1365 : Bucket := ([1383, 231, 588], [[5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1365 : b1365.2.all (fun w => decide (numericShortKey w = b1365.1)) = true := by decide +kernel

private theorem pass1365 : (mixedCheck b1365 || distinguishes numericPairs b1365) = true := by
  rw [show mixedCheck b1365 = true from (numericMixedCheck_eq b1365).symm.trans (by decide +kernel : numericMixedCheck b1365 = true), Bool.true_or]

def b1366 : Bucket := ([1383, 254, 682], [[11, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1366 : b1366.2.all (fun w => decide (numericShortKey w = b1366.1)) = true := by decide +kernel

private theorem pass1366 : (mixedCheck b1366 || distinguishes numericPairs b1366) = true := by
  rw [show mixedCheck b1366 = true from (numericMixedCheck_eq b1366).symm.trans (by decide +kernel : numericMixedCheck b1366 = true), Bool.true_or]

def b1367 : Bucket := ([1383, 255, 683], [[12, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [12, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1367 : b1367.2.all (fun w => decide (numericShortKey w = b1367.1)) = true := by decide +kernel

private theorem pass1367 : (mixedCheck b1367 || distinguishes numericPairs b1367) = true := by
  rw [show mixedCheck b1367 = true from (numericMixedCheck_eq b1367).symm.trans (by decide +kernel : numericMixedCheck b1367 = true), Bool.true_or]

def b1368 : Bucket := ([1384, 238, 640], [[8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1368 : b1368.2.all (fun w => decide (numericShortKey w = b1368.1)) = true := by decide +kernel

private theorem pass1368 : (mixedCheck b1368 || distinguishes numericPairs b1368) = true := by
  rw [show mixedCheck b1368 = true from (numericMixedCheck_eq b1368).symm.trans (by decide +kernel : numericMixedCheck b1368 = true), Bool.true_or]

def b1369 : Bucket := ([1385, 221, 548], [[5, 5, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1369 : b1369.2.all (fun w => decide (numericShortKey w = b1369.1)) = true := by decide +kernel

private theorem pass1369 : (mixedCheck b1369 || distinguishes numericPairs b1369) = true := by
  rw [show mixedCheck b1369 = true from (numericMixedCheck_eq b1369).symm.trans (by decide +kernel : numericMixedCheck b1369 = true), Bool.true_or]

def b1370 : Bucket := ([1385, 225, 563], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1370 : b1370.2.all (fun w => decide (numericShortKey w = b1370.1)) = true := by decide +kernel

private theorem pass1370 : (mixedCheck b1370 || distinguishes numericPairs b1370) = true := by
  rw [show mixedCheck b1370 = true from (numericMixedCheck_eq b1370).symm.trans (by decide +kernel : numericMixedCheck b1370 = true), Bool.true_or]

def b1371 : Bucket := ([1385, 234, 575], [[6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1371 : b1371.2.all (fun w => decide (numericShortKey w = b1371.1)) = true := by decide +kernel

private theorem pass1371 : (mixedCheck b1371 || distinguishes numericPairs b1371) = true := by
  rw [show mixedCheck b1371 = true from (numericMixedCheck_eq b1371).symm.trans (by decide +kernel : numericMixedCheck b1371 = true), Bool.true_or]

def b1372 : Bucket := ([1386, 230, 569], [[6, 6, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1372 : b1372.2.all (fun w => decide (numericShortKey w = b1372.1)) = true := by decide +kernel

private theorem pass1372 : (mixedCheck b1372 || distinguishes numericPairs b1372) = true := by
  rw [show mixedCheck b1372 = true from (numericMixedCheck_eq b1372).symm.trans (by decide +kernel : numericMixedCheck b1372 = true), Bool.true_or]

def b1373 : Bucket := ([1386, 233, 581], [[5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1373 : b1373.2.all (fun w => decide (numericShortKey w = b1373.1)) = true := by decide +kernel

private theorem pass1373 : (mixedCheck b1373 || distinguishes numericPairs b1373) = true := by
  rw [show mixedCheck b1373 = true from (numericMixedCheck_eq b1373).symm.trans (by decide +kernel : numericMixedCheck b1373 = true), Bool.true_or]

def b1374 : Bucket := ([1387, 221, 545], [[7, 6, 3, 3, 3, 3, 3, 2]])

private theorem hs1374 : b1374.2.all (fun w => decide (numericShortKey w = b1374.1)) = true := by decide +kernel

private theorem pass1374 : (mixedCheck b1374 || distinguishes numericPairs b1374) = true := by
  rw [show mixedCheck b1374 = true from (numericMixedCheck_eq b1374).symm.trans (by decide +kernel : numericMixedCheck b1374 = true), Bool.true_or]

def b1375 : Bucket := ([1387, 234, 580], [[5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1375 : b1375.2.all (fun w => decide (numericShortKey w = b1375.1)) = true := by decide +kernel

private theorem pass1375 : (mixedCheck b1375 || distinguishes numericPairs b1375) = true := by
  rw [show mixedCheck b1375 = true from (numericMixedCheck_eq b1375).symm.trans (by decide +kernel : numericMixedCheck b1375 = true), Bool.true_or]

def b1376 : Bucket := ([1389, 222, 533], [[6, 6, 6, 3, 3, 2, 2, 2]])

private theorem hs1376 : b1376.2.all (fun w => decide (numericShortKey w = b1376.1)) = true := by decide +kernel

private theorem pass1376 : (mixedCheck b1376 || distinguishes numericPairs b1376) = true := by
  rw [show mixedCheck b1376 = true from (numericMixedCheck_eq b1376).symm.trans (by decide +kernel : numericMixedCheck b1376 = true), Bool.true_or]

def b1377 : Bucket := ([1389, 240, 628], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1377 : b1377.2.all (fun w => decide (numericShortKey w = b1377.1)) = true := by decide +kernel

private theorem pass1377 : (mixedCheck b1377 || distinguishes numericPairs b1377) = true := by
  rw [show mixedCheck b1377 = true from (numericMixedCheck_eq b1377).symm.trans (by decide +kernel : numericMixedCheck b1377 = true), Bool.true_or]

def b1378 : Bucket := ([1390, 235, 628], [[7, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1378 : b1378.2.all (fun w => decide (numericShortKey w = b1378.1)) = true := by decide +kernel

private theorem pass1378 : (mixedCheck b1378 || distinguishes numericPairs b1378) = true := by
  rw [show mixedCheck b1378 = true from (numericMixedCheck_eq b1378).symm.trans (by decide +kernel : numericMixedCheck b1378 = true), Bool.true_or]

def b1379 : Bucket := ([1391, 231, 580], [[5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1379 : b1379.2.all (fun w => decide (numericShortKey w = b1379.1)) = true := by decide +kernel

private theorem pass1379 : (mixedCheck b1379 || distinguishes numericPairs b1379) = true := by
  rw [show mixedCheck b1379 = true from (numericMixedCheck_eq b1379).symm.trans (by decide +kernel : numericMixedCheck b1379 = true), Bool.true_or]

def b1380 : Bucket := ([1391, 232, 589], [[5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1380 : b1380.2.all (fun w => decide (numericShortKey w = b1380.1)) = true := by decide +kernel

private theorem pass1380 : (mixedCheck b1380 || distinguishes numericPairs b1380) = true := by
  rw [show mixedCheck b1380 = true from (numericMixedCheck_eq b1380).symm.trans (by decide +kernel : numericMixedCheck b1380 = true), Bool.true_or]

def b1381 : Bucket := ([1391, 235, 586], [[6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1381 : b1381.2.all (fun w => decide (numericShortKey w = b1381.1)) = true := by decide +kernel

private theorem pass1381 : (mixedCheck b1381 || distinguishes numericPairs b1381) = true := by
  rw [show mixedCheck b1381 = true from (numericMixedCheck_eq b1381).symm.trans (by decide +kernel : numericMixedCheck b1381 = true), Bool.true_or]

def b1382 : Bucket := ([1394, 254, 669], [[11, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1382 : b1382.2.all (fun w => decide (numericShortKey w = b1382.1)) = true := by decide +kernel

private theorem pass1382 : (mixedCheck b1382 || distinguishes numericPairs b1382) = true := by
  rw [show mixedCheck b1382 = true from (numericMixedCheck_eq b1382).symm.trans (by decide +kernel : numericMixedCheck b1382 = true), Bool.true_or]

def b1383 : Bucket := ([1396, 213, 520], [[7, 5, 5, 5, 4, 2, 2], [7, 7, 5, 5, 4, 1, 1]])

private theorem hs1383 : b1383.2.all (fun w => decide (numericShortKey w = b1383.1)) = true := by decide +kernel

private theorem pass1383 : (mixedCheck b1383 || distinguishes numericPairs b1383) = true := by
  rw [show mixedCheck b1383 = true from (numericMixedCheck_eq b1383).symm.trans (by decide +kernel : numericMixedCheck b1383 = true), Bool.true_or]

def b1384 : Bucket := ([1396, 247, 656], [[9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1384 : b1384.2.all (fun w => decide (numericShortKey w = b1384.1)) = true := by decide +kernel

private theorem pass1384 : (mixedCheck b1384 || distinguishes numericPairs b1384) = true := by
  rw [show mixedCheck b1384 = true from (numericMixedCheck_eq b1384).symm.trans (by decide +kernel : numericMixedCheck b1384 = true), Bool.true_or]

def b1385 : Bucket := ([1397, 230, 575], [[5, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1385 : b1385.2.all (fun w => decide (numericShortKey w = b1385.1)) = true := by decide +kernel

private theorem pass1385 : (mixedCheck b1385 || distinguishes numericPairs b1385) = true := by
  rw [show mixedCheck b1385 = true from (numericMixedCheck_eq b1385).symm.trans (by decide +kernel : numericMixedCheck b1385 = true), Bool.true_or]

def b1386 : Bucket := ([1397, 253, 663], [[11, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1386 : b1386.2.all (fun w => decide (numericShortKey w = b1386.1)) = true := by decide +kernel

private theorem pass1386 : (mixedCheck b1386 || distinguishes numericPairs b1386) = true := by
  rw [show mixedCheck b1386 = true from (numericMixedCheck_eq b1386).symm.trans (by decide +kernel : numericMixedCheck b1386 = true), Bool.true_or]

def b1387 : Bucket := ([1398, 214, 518], [[7, 5, 5, 4, 3, 3, 3], [7, 7, 7, 4, 3, 1, 1]])

private theorem hs1387 : b1387.2.all (fun w => decide (numericShortKey w = b1387.1)) = true := by decide +kernel

private theorem pass1387 : (mixedCheck b1387 || distinguishes numericPairs b1387) = true := by
  rw [show mixedCheck b1387 = true from (numericMixedCheck_eq b1387).symm.trans (by decide +kernel : numericMixedCheck b1387 = true), Bool.true_or]

def b1388 : Bucket := ([1399, 236, 580], [[6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1388 : b1388.2.all (fun w => decide (numericShortKey w = b1388.1)) = true := by decide +kernel

private theorem pass1388 : (mixedCheck b1388 || distinguishes numericPairs b1388) = true := by
  rw [show mixedCheck b1388 = true from (numericMixedCheck_eq b1388).symm.trans (by decide +kernel : numericMixedCheck b1388 = true), Bool.true_or]

def b1389 : Bucket := ([1400, 210, 516], [[6, 5, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs1389 : b1389.2.all (fun w => decide (numericShortKey w = b1389.1)) = true := by decide +kernel

private theorem pass1389 : (mixedCheck b1389 || distinguishes numericPairs b1389) = true := by
  rw [show mixedCheck b1389 = true from (numericMixedCheck_eq b1389).symm.trans (by decide +kernel : numericMixedCheck b1389 = true), Bool.true_or]

def b1390 : Bucket := ([1401, 252, 656], [[10, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1390 : b1390.2.all (fun w => decide (numericShortKey w = b1390.1)) = true := by decide +kernel

private theorem pass1390 : (mixedCheck b1390 || distinguishes numericPairs b1390) = true := by
  rw [show mixedCheck b1390 = true from (numericMixedCheck_eq b1390).symm.trans (by decide +kernel : numericMixedCheck b1390 = true), Bool.true_or]

def b1391 : Bucket := ([1402, 216, 517], [[6, 5, 5, 5, 3, 2, 2, 2]])

private theorem hs1391 : b1391.2.all (fun w => decide (numericShortKey w = b1391.1)) = true := by decide +kernel

private theorem pass1391 : (mixedCheck b1391 || distinguishes numericPairs b1391) = true := by
  rw [show mixedCheck b1391 = true from (numericMixedCheck_eq b1391).symm.trans (by decide +kernel : numericMixedCheck b1391 = true), Bool.true_or]

def b1392 : Bucket := ([1402, 240, 595], [[6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1392 : b1392.2.all (fun w => decide (numericShortKey w = b1392.1)) = true := by decide +kernel

private theorem pass1392 : (mixedCheck b1392 || distinguishes numericPairs b1392) = true := by
  rw [show mixedCheck b1392 = true from (numericMixedCheck_eq b1392).symm.trans (by decide +kernel : numericMixedCheck b1392 = true), Bool.true_or]

def b1393 : Bucket := ([1403, 212, 512], [[6, 5, 5, 5, 4, 2, 2, 1]])

private theorem hs1393 : b1393.2.all (fun w => decide (numericShortKey w = b1393.1)) = true := by decide +kernel

private theorem pass1393 : (mixedCheck b1393 || distinguishes numericPairs b1393) = true := by
  rw [show mixedCheck b1393 = true from (numericMixedCheck_eq b1393).symm.trans (by decide +kernel : numericMixedCheck b1393 = true), Bool.true_or]

def b1394 : Bucket := ([1403, 223, 553], [[5, 5, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs1394 : b1394.2.all (fun w => decide (numericShortKey w = b1394.1)) = true := by decide +kernel

private theorem pass1394 : (mixedCheck b1394 || distinguishes numericPairs b1394) = true := by
  rw [show mixedCheck b1394 = true from (numericMixedCheck_eq b1394).symm.trans (by decide +kernel : numericMixedCheck b1394 = true), Bool.true_or]

def b1395 : Bucket := ([1403, 223, 556], [[5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1395 : b1395.2.all (fun w => decide (numericShortKey w = b1395.1)) = true := by decide +kernel

private theorem pass1395 : (mixedCheck b1395 || distinguishes numericPairs b1395) = true := by
  rw [show mixedCheck b1395 = true from (numericMixedCheck_eq b1395).symm.trans (by decide +kernel : numericMixedCheck b1395 = true), Bool.true_or]

def b1396 : Bucket := ([1404, 213, 517], [[6, 5, 4, 4, 4, 3, 2, 2]])

private theorem hs1396 : b1396.2.all (fun w => decide (numericShortKey w = b1396.1)) = true := by decide +kernel

private theorem pass1396 : (mixedCheck b1396 || distinguishes numericPairs b1396) = true := by
  rw [show mixedCheck b1396 = true from (numericMixedCheck_eq b1396).symm.trans (by decide +kernel : numericMixedCheck b1396 = true), Bool.true_or]

def b1397 : Bucket := ([1404, 217, 526], [[6, 6, 5, 3, 3, 3, 3, 1]])

private theorem hs1397 : b1397.2.all (fun w => decide (numericShortKey w = b1397.1)) = true := by decide +kernel

private theorem pass1397 : (mixedCheck b1397 || distinguishes numericPairs b1397) = true := by
  rw [show mixedCheck b1397 = true from (numericMixedCheck_eq b1397).symm.trans (by decide +kernel : numericMixedCheck b1397 = true), Bool.true_or]

def b1398 : Bucket := ([1404, 243, 613], [[7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1398 : b1398.2.all (fun w => decide (numericShortKey w = b1398.1)) = true := by decide +kernel

private theorem pass1398 : (mixedCheck b1398 || distinguishes numericPairs b1398) = true := by
  rw [show mixedCheck b1398 = true from (numericMixedCheck_eq b1398).symm.trans (by decide +kernel : numericMixedCheck b1398 = true), Bool.true_or]

def b1399 : Bucket := ([1404, 249, 660], [[11, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], [11, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1399 : b1399.2.all (fun w => decide (numericShortKey w = b1399.1)) = true := by decide +kernel

private theorem pass1399 : (mixedCheck b1399 || distinguishes numericPairs b1399) = true := by
  rw [show mixedCheck b1399 = true from (numericMixedCheck_eq b1399).symm.trans (by decide +kernel : numericMixedCheck b1399 = true), Bool.true_or]

def b1400 : Bucket := ([1405, 226, 564], [[5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1400 : b1400.2.all (fun w => decide (numericShortKey w = b1400.1)) = true := by decide +kernel

private theorem pass1400 : (mixedCheck b1400 || distinguishes numericPairs b1400) = true := by
  rw [show mixedCheck b1400 = true from (numericMixedCheck_eq b1400).symm.trans (by decide +kernel : numericMixedCheck b1400 = true), Bool.true_or]

def b1401 : Bucket := ([1405, 237, 637], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1401 : b1401.2.all (fun w => decide (numericShortKey w = b1401.1)) = true := by decide +kernel

private theorem pass1401 : (mixedCheck b1401 || distinguishes numericPairs b1401) = true := by
  rw [show mixedCheck b1401 = true from (numericMixedCheck_eq b1401).symm.trans (by decide +kernel : numericMixedCheck b1401 = true), Bool.true_or]

def b1402 : Bucket := ([1405, 240, 642], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1402 : b1402.2.all (fun w => decide (numericShortKey w = b1402.1)) = true := by decide +kernel

private theorem pass1402 : (mixedCheck b1402 || distinguishes numericPairs b1402) = true := by
  rw [show mixedCheck b1402 = true from (numericMixedCheck_eq b1402).symm.trans (by decide +kernel : numericMixedCheck b1402 = true), Bool.true_or]

def b1403 : Bucket := ([1405, 241, 653], [[9, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1403 : b1403.2.all (fun w => decide (numericShortKey w = b1403.1)) = true := by decide +kernel

private theorem pass1403 : (mixedCheck b1403 || distinguishes numericPairs b1403) = true := by
  rw [show mixedCheck b1403 = true from (numericMixedCheck_eq b1403).symm.trans (by decide +kernel : numericMixedCheck b1403 = true), Bool.true_or]

def b1404 : Bucket := ([1406, 226, 569], [[5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1404 : b1404.2.all (fun w => decide (numericShortKey w = b1404.1)) = true := by decide +kernel

private theorem pass1404 : (mixedCheck b1404 || distinguishes numericPairs b1404) = true := by
  rw [show mixedCheck b1404 = true from (numericMixedCheck_eq b1404).symm.trans (by decide +kernel : numericMixedCheck b1404 = true), Bool.true_or]

def b1405 : Bucket := ([1406, 251, 674], [[10, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1405 : b1405.2.all (fun w => decide (numericShortKey w = b1405.1)) = true := by decide +kernel

private theorem pass1405 : (mixedCheck b1405 || distinguishes numericPairs b1405) = true := by
  rw [show mixedCheck b1405 = true from (numericMixedCheck_eq b1405).symm.trans (by decide +kernel : numericMixedCheck b1405 = true), Bool.true_or]

def b1406 : Bucket := ([1411, 231, 592], [[7, 7, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs1406 : b1406.2.all (fun w => decide (numericShortKey w = b1406.1)) = true := by decide +kernel

private theorem pass1406 : (mixedCheck b1406 || distinguishes numericPairs b1406) = true := by
  rw [show mixedCheck b1406 = true from (numericMixedCheck_eq b1406).symm.trans (by decide +kernel : numericMixedCheck b1406 = true), Bool.true_or]

def b1407 : Bucket := ([1411, 242, 634], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1407 : b1407.2.all (fun w => decide (numericShortKey w = b1407.1)) = true := by decide +kernel

private theorem pass1407 : (mixedCheck b1407 || distinguishes numericPairs b1407) = true := by
  rw [show mixedCheck b1407 = true from (numericMixedCheck_eq b1407).symm.trans (by decide +kernel : numericMixedCheck b1407 = true), Bool.true_or]

def chunk21 : List Bucket := [b1344, b1345, b1346, b1347, b1348, b1349, b1350, b1351, b1352, b1353, b1354, b1355, b1356, b1357, b1358, b1359, b1360, b1361, b1362, b1363, b1364, b1365, b1366, b1367, b1368, b1369, b1370, b1371, b1372, b1373, b1374, b1375, b1376, b1377, b1378, b1379, b1380, b1381, b1382, b1383, b1384, b1385, b1386, b1387, b1388, b1389, b1390, b1391, b1392, b1393, b1394, b1395, b1396, b1397, b1398, b1399, b1400, b1401, b1402, b1403, b1404, b1405, b1406, b1407]

theorem chunk21_checks : chunk21.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk21, List.all_cons, List.all_nil, Bool.true_and, pass1344, pass1345, pass1346, pass1347, pass1348, pass1349, pass1350, pass1351, pass1352, pass1353, pass1354, pass1355, pass1356, pass1357, pass1358, pass1359, pass1360, pass1361, pass1362, pass1363, pass1364, pass1365, pass1366, pass1367, pass1368, pass1369, pass1370, pass1371, pass1372, pass1373, pass1374, pass1375, pass1376, pass1377, pass1378, pass1379, pass1380, pass1381, pass1382, pass1383, pass1384, pass1385, pass1386, pass1387, pass1388, pass1389, pass1390, pass1391, pass1392, pass1393, pass1394, pass1395, pass1396, pass1397, pass1398, pass1399, pass1400, pass1401, pass1402, pass1403, pass1404, pass1405, pass1406, pass1407]

theorem chunk21_keys : chunk21.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk21, List.all_cons, List.all_nil, Bool.true_and, hs1344, hs1345, hs1346, hs1347, hs1348, hs1349, hs1350, hs1351, hs1352, hs1353, hs1354, hs1355, hs1356, hs1357, hs1358, hs1359, hs1360, hs1361, hs1362, hs1363, hs1364, hs1365, hs1366, hs1367, hs1368, hs1369, hs1370, hs1371, hs1372, hs1373, hs1374, hs1375, hs1376, hs1377, hs1378, hs1379, hs1380, hs1381, hs1382, hs1383, hs1384, hs1385, hs1386, hs1387, hs1388, hs1389, hs1390, hs1391, hs1392, hs1393, hs1394, hs1395, hs1396, hs1397, hs1398, hs1399, hs1400, hs1401, hs1402, hs1403, hs1404, hs1405, hs1406, hs1407]

end AllDiagrams.NumericCompact30
