import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8320 : Bucket := ([5567, 371, 1448], [[9, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8320 : b8320.2.all (fun w => decide (numericShortKey w = b8320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8320 : (mixedCheck b8320 || distinguishes numericPairs b8320) = true := by
  rw [show mixedCheck b8320 = true from (numericMixedCheck_eq b8320).symm.trans (by decide +kernel : numericMixedCheck b8320 = true), Bool.true_or]

def b8321 : Bucket := ([5568, 351, 1310], [[8, 6, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs8321 : b8321.2.all (fun w => decide (numericShortKey w = b8321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8321 : (mixedCheck b8321 || distinguishes numericPairs b8321) = true := by
  rw [show mixedCheck b8321 = true from (numericMixedCheck_eq b8321).symm.trans (by decide +kernel : numericMixedCheck b8321 = true), Bool.true_or]

def b8322 : Bucket := ([5569, 357, 1355], [[8, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8322 : b8322.2.all (fun w => decide (numericShortKey w = b8322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8322 : (mixedCheck b8322 || distinguishes numericPairs b8322) = true := by
  rw [show mixedCheck b8322 = true from (numericMixedCheck_eq b8322).symm.trans (by decide +kernel : numericMixedCheck b8322 = true), Bool.true_or]

def b8323 : Bucket := ([5570, 378, 1472], [[9, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8323 : b8323.2.all (fun w => decide (numericShortKey w = b8323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8323 : (mixedCheck b8323 || distinguishes numericPairs b8323) = true := by
  rw [show mixedCheck b8323 = true from (numericMixedCheck_eq b8323).symm.trans (by decide +kernel : numericMixedCheck b8323 = true), Bool.true_or]

def b8324 : Bucket := ([5572, 384, 1538], [[11, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8324 : b8324.2.all (fun w => decide (numericShortKey w = b8324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8324 : (mixedCheck b8324 || distinguishes numericPairs b8324) = true := by
  rw [show mixedCheck b8324 = true from (numericMixedCheck_eq b8324).symm.trans (by decide +kernel : numericMixedCheck b8324 = true), Bool.true_or]

def b8325 : Bucket := ([5574, 384, 1534], [[11, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8325 : b8325.2.all (fun w => decide (numericShortKey w = b8325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8325 : (mixedCheck b8325 || distinguishes numericPairs b8325) = true := by
  rw [show mixedCheck b8325 = true from (numericMixedCheck_eq b8325).symm.trans (by decide +kernel : numericMixedCheck b8325 = true), Bool.true_or]

def b8326 : Bucket := ([5575, 363, 1387], [[9, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8326 : b8326.2.all (fun w => decide (numericShortKey w = b8326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8326 : (mixedCheck b8326 || distinguishes numericPairs b8326) = true := by
  rw [show mixedCheck b8326 = true from (numericMixedCheck_eq b8326).symm.trans (by decide +kernel : numericMixedCheck b8326 = true), Bool.true_or]

def b8327 : Bucket := ([5576, 354, 1327], [[9, 6, 6, 5, 3, 2, 2, 2, 1], [9, 8, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs8327 : b8327.2.all (fun w => decide (numericShortKey w = b8327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8327 : (mixedCheck b8327 || distinguishes numericPairs b8327) = true := by
  rw [show mixedCheck b8327 = true from (numericMixedCheck_eq b8327).symm.trans (by decide +kernel : numericMixedCheck b8327 = true), Bool.true_or]

def b8328 : Bucket := ([5576, 365, 1406], [[8, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8328 : b8328.2.all (fun w => decide (numericShortKey w = b8328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8328 : (mixedCheck b8328 || distinguishes numericPairs b8328) = true := by
  rw [show mixedCheck b8328 = true from (numericMixedCheck_eq b8328).symm.trans (by decide +kernel : numericMixedCheck b8328 = true), Bool.true_or]

def b8329 : Bucket := ([5577, 358, 1347], [[9, 7, 6, 3, 3, 3, 2, 2, 1], [9, 8, 6, 3, 3, 3, 2, 1, 1]])

private theorem hs8329 : b8329.2.all (fun w => decide (numericShortKey w = b8329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8329 : (mixedCheck b8329 || distinguishes numericPairs b8329) = true := by
  rw [show mixedCheck b8329 = true from (numericMixedCheck_eq b8329).symm.trans (by decide +kernel : numericMixedCheck b8329 = true), Bool.true_or]

def b8330 : Bucket := ([5577, 360, 1353], [[9, 8, 5, 3, 3, 3, 2, 2, 1], [9, 8, 6, 3, 3, 2, 2, 2, 1]])

private theorem hs8330 : b8330.2.all (fun w => decide (numericShortKey w = b8330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8330 : (mixedCheck b8330 || distinguishes numericPairs b8330) = true := by
  rw [show mixedCheck b8330 = true from (numericMixedCheck_eq b8330).symm.trans (by decide +kernel : numericMixedCheck b8330 = true), Bool.true_or]

def b8331 : Bucket := ([5578, 378, 1482], [[9, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8331 : b8331.2.all (fun w => decide (numericShortKey w = b8331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8331 : (mixedCheck b8331 || distinguishes numericPairs b8331) = true := by
  rw [show mixedCheck b8331 = true from (numericMixedCheck_eq b8331).symm.trans (by decide +kernel : numericMixedCheck b8331 = true), Bool.true_or]

def b8332 : Bucket := ([5580, 364, 1393], [[9, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8332 : b8332.2.all (fun w => decide (numericShortKey w = b8332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8332 : (mixedCheck b8332 || distinguishes numericPairs b8332) = true := by
  rw [show mixedCheck b8332 = true from (numericMixedCheck_eq b8332).symm.trans (by decide +kernel : numericMixedCheck b8332 = true), Bool.true_or]

def b8333 : Bucket := ([5582, 351, 1293], [[8, 7, 6, 4, 3, 3, 2, 2, 1]])

private theorem hs8333 : b8333.2.all (fun w => decide (numericShortKey w = b8333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8333 : (mixedCheck b8333 || distinguishes numericPairs b8333) = true := by
  rw [show mixedCheck b8333 = true from (numericMixedCheck_eq b8333).symm.trans (by decide +kernel : numericMixedCheck b8333 = true), Bool.true_or]

def b8334 : Bucket := ([5582, 374, 1486], [[11, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1], [11, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8334 : b8334.2.all (fun w => decide (numericShortKey w = b8334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8334 : (mixedCheck b8334 || distinguishes numericPairs b8334) = true := by
  rw [show mixedCheck b8334 = true from (numericMixedCheck_eq b8334).symm.trans (by decide +kernel : numericMixedCheck b8334 = true), Bool.true_or]

def b8335 : Bucket := ([5583, 381, 1519], [[11, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8335 : b8335.2.all (fun w => decide (numericShortKey w = b8335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8335 : (mixedCheck b8335 || distinguishes numericPairs b8335) = true := by
  rw [show mixedCheck b8335 = true from (numericMixedCheck_eq b8335).symm.trans (by decide +kernel : numericMixedCheck b8335 = true), Bool.true_or]

def b8336 : Bucket := ([5583, 383, 1515], [[11, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8336 : b8336.2.all (fun w => decide (numericShortKey w = b8336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8336 : (mixedCheck b8336 || distinguishes numericPairs b8336) = true := by
  rw [show mixedCheck b8336 = true from (numericMixedCheck_eq b8336).symm.trans (by decide +kernel : numericMixedCheck b8336 = true), Bool.true_or]

def b8337 : Bucket := ([5584, 359, 1368], [[9, 8, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs8337 : b8337.2.all (fun w => decide (numericShortKey w = b8337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8337 : (mixedCheck b8337 || distinguishes numericPairs b8337) = true := by
  rw [show mixedCheck b8337 = true from (numericMixedCheck_eq b8337).symm.trans (by decide +kernel : numericMixedCheck b8337 = true), Bool.true_or]

def b8338 : Bucket := ([5585, 364, 1407], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8338 : b8338.2.all (fun w => decide (numericShortKey w = b8338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8338 : (mixedCheck b8338 || distinguishes numericPairs b8338) = true := by
  rw [show mixedCheck b8338 = true from (numericMixedCheck_eq b8338).symm.trans (by decide +kernel : numericMixedCheck b8338 = true), Bool.true_or]

def b8339 : Bucket := ([5587, 371, 1454], [[10, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8339 : b8339.2.all (fun w => decide (numericShortKey w = b8339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8339 : (mixedCheck b8339 || distinguishes numericPairs b8339) = true := by
  rw [show mixedCheck b8339 = true from (numericMixedCheck_eq b8339).symm.trans (by decide +kernel : numericMixedCheck b8339 = true), Bool.true_or]

def b8340 : Bucket := ([5588, 383, 1544], [[11, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8340 : b8340.2.all (fun w => decide (numericShortKey w = b8340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8340 : (mixedCheck b8340 || distinguishes numericPairs b8340) = true := by
  rw [show mixedCheck b8340 = true from (numericMixedCheck_eq b8340).symm.trans (by decide +kernel : numericMixedCheck b8340 = true), Bool.true_or]

def b8341 : Bucket := ([5589, 374, 1457], [[10, 8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8341 : b8341.2.all (fun w => decide (numericShortKey w = b8341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8341 : (mixedCheck b8341 || distinguishes numericPairs b8341) = true := by
  rw [show mixedCheck b8341 = true from (numericMixedCheck_eq b8341).symm.trans (by decide +kernel : numericMixedCheck b8341 = true), Bool.true_or]

def b8342 : Bucket := ([5590, 368, 1427], [[9, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8342 : b8342.2.all (fun w => decide (numericShortKey w = b8342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8342 : (mixedCheck b8342 || distinguishes numericPairs b8342) = true := by
  rw [show mixedCheck b8342 = true from (numericMixedCheck_eq b8342).symm.trans (by decide +kernel : numericMixedCheck b8342 = true), Bool.true_or]

def b8343 : Bucket := ([5591, 362, 1375], [[8, 8, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8343 : b8343.2.all (fun w => decide (numericShortKey w = b8343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8343 : (mixedCheck b8343 || distinguishes numericPairs b8343) = true := by
  rw [show mixedCheck b8343 = true from (numericMixedCheck_eq b8343).symm.trans (by decide +kernel : numericMixedCheck b8343 = true), Bool.true_or]

def b8344 : Bucket := ([5591, 370, 1418], [[9, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8344 : b8344.2.all (fun w => decide (numericShortKey w = b8344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8344 : (mixedCheck b8344 || distinguishes numericPairs b8344) = true := by
  rw [show mixedCheck b8344 = true from (numericMixedCheck_eq b8344).symm.trans (by decide +kernel : numericMixedCheck b8344 = true), Bool.true_or]

def b8345 : Bucket := ([5592, 360, 1387], [[9, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs8345 : b8345.2.all (fun w => decide (numericShortKey w = b8345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8345 : (mixedCheck b8345 || distinguishes numericPairs b8345) = true := by
  rw [show mixedCheck b8345 = true from (numericMixedCheck_eq b8345).symm.trans (by decide +kernel : numericMixedCheck b8345 = true), Bool.true_or]

def b8346 : Bucket := ([5592, 369, 1447], [[10, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8346 : b8346.2.all (fun w => decide (numericShortKey w = b8346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8346 : (mixedCheck b8346 || distinguishes numericPairs b8346) = true := by
  rw [show mixedCheck b8346 = true from (numericMixedCheck_eq b8346).symm.trans (by decide +kernel : numericMixedCheck b8346 = true), Bool.true_or]

def b8347 : Bucket := ([5593, 373, 1468], [[9, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8347 : b8347.2.all (fun w => decide (numericShortKey w = b8347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8347 : (mixedCheck b8347 || distinguishes numericPairs b8347) = true := by
  rw [show mixedCheck b8347 = true from (numericMixedCheck_eq b8347).symm.trans (by decide +kernel : numericMixedCheck b8347 = true), Bool.true_or]

def b8348 : Bucket := ([5594, 354, 1316], [[8, 7, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs8348 : b8348.2.all (fun w => decide (numericShortKey w = b8348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8348 : (mixedCheck b8348 || distinguishes numericPairs b8348) = true := by
  rw [show mixedCheck b8348 = true from (numericMixedCheck_eq b8348).symm.trans (by decide +kernel : numericMixedCheck b8348 = true), Bool.true_or]

def b8349 : Bucket := ([5594, 365, 1402], [[8, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8349 : b8349.2.all (fun w => decide (numericShortKey w = b8349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8349 : (mixedCheck b8349 || distinguishes numericPairs b8349) = true := by
  rw [show mixedCheck b8349 = true from (numericMixedCheck_eq b8349).symm.trans (by decide +kernel : numericMixedCheck b8349 = true), Bool.true_or]

def b8350 : Bucket := ([5594, 366, 1415], [[10, 5, 5, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs8350 : b8350.2.all (fun w => decide (numericShortKey w = b8350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8350 : (mixedCheck b8350 || distinguishes numericPairs b8350) = true := by
  rw [show mixedCheck b8350 = true from (numericMixedCheck_eq b8350).symm.trans (by decide +kernel : numericMixedCheck b8350 = true), Bool.true_or]

def b8351 : Bucket := ([5596, 359, 1376], [[8, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8351 : b8351.2.all (fun w => decide (numericShortKey w = b8351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8351 : (mixedCheck b8351 || distinguishes numericPairs b8351) = true := by
  rw [show mixedCheck b8351 = true from (numericMixedCheck_eq b8351).symm.trans (by decide +kernel : numericMixedCheck b8351 = true), Bool.true_or]

def b8352 : Bucket := ([5596, 366, 1427], [[9, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8352 : b8352.2.all (fun w => decide (numericShortKey w = b8352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8352 : (mixedCheck b8352 || distinguishes numericPairs b8352) = true := by
  rw [show mixedCheck b8352 = true from (numericMixedCheck_eq b8352).symm.trans (by decide +kernel : numericMixedCheck b8352 = true), Bool.true_or]

def b8353 : Bucket := ([5598, 374, 1447], [[8, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8353 : b8353.2.all (fun w => decide (numericShortKey w = b8353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8353 : (mixedCheck b8353 || distinguishes numericPairs b8353) = true := by
  rw [show mixedCheck b8353 = true from (numericMixedCheck_eq b8353).symm.trans (by decide +kernel : numericMixedCheck b8353 = true), Bool.true_or]

def b8354 : Bucket := ([5600, 367, 1431], [[9, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8354 : b8354.2.all (fun w => decide (numericShortKey w = b8354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8354 : (mixedCheck b8354 || distinguishes numericPairs b8354) = true := by
  rw [show mixedCheck b8354 = true from (numericMixedCheck_eq b8354).symm.trans (by decide +kernel : numericMixedCheck b8354 = true), Bool.true_or]

def b8355 : Bucket := ([5600, 373, 1456], [[10, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8355 : b8355.2.all (fun w => decide (numericShortKey w = b8355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8355 : (mixedCheck b8355 || distinguishes numericPairs b8355) = true := by
  rw [show mixedCheck b8355 = true from (numericMixedCheck_eq b8355).symm.trans (by decide +kernel : numericMixedCheck b8355 = true), Bool.true_or]

def b8356 : Bucket := ([5603, 367, 1403], [[8, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8356 : b8356.2.all (fun w => decide (numericShortKey w = b8356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8356 : (mixedCheck b8356 || distinguishes numericPairs b8356) = true := by
  rw [show mixedCheck b8356 = true from (numericMixedCheck_eq b8356).symm.trans (by decide +kernel : numericMixedCheck b8356 = true), Bool.true_or]

def b8357 : Bucket := ([5603, 378, 1499], [[10, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8357 : b8357.2.all (fun w => decide (numericShortKey w = b8357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8357 : (mixedCheck b8357 || distinguishes numericPairs b8357) = true := by
  rw [show mixedCheck b8357 = true from (numericMixedCheck_eq b8357).symm.trans (by decide +kernel : numericMixedCheck b8357 = true), Bool.true_or]

def b8358 : Bucket := ([5604, 366, 1414], [[8, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8358 : b8358.2.all (fun w => decide (numericShortKey w = b8358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8358 : (mixedCheck b8358 || distinguishes numericPairs b8358) = true := by
  rw [show mixedCheck b8358 = true from (numericMixedCheck_eq b8358).symm.trans (by decide +kernel : numericMixedCheck b8358 = true), Bool.true_or]

def b8359 : Bucket := ([5605, 376, 1489], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8359 : b8359.2.all (fun w => decide (numericShortKey w = b8359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8359 : (mixedCheck b8359 || distinguishes numericPairs b8359) = true := by
  rw [show mixedCheck b8359 = true from (numericMixedCheck_eq b8359).symm.trans (by decide +kernel : numericMixedCheck b8359 = true), Bool.true_or]

def b8360 : Bucket := ([5605, 378, 1495], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8360 : b8360.2.all (fun w => decide (numericShortKey w = b8360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8360 : (mixedCheck b8360 || distinguishes numericPairs b8360) = true := by
  rw [show mixedCheck b8360 = true from (numericMixedCheck_eq b8360).symm.trans (by decide +kernel : numericMixedCheck b8360 = true), Bool.true_or]

def b8361 : Bucket := ([5606, 382, 1521], [[11, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8361 : b8361.2.all (fun w => decide (numericShortKey w = b8361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8361 : (mixedCheck b8361 || distinguishes numericPairs b8361) = true := by
  rw [show mixedCheck b8361 = true from (numericMixedCheck_eq b8361).symm.trans (by decide +kernel : numericMixedCheck b8361 = true), Bool.true_or]

def b8362 : Bucket := ([5612, 365, 1412], [[8, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8362 : b8362.2.all (fun w => decide (numericShortKey w = b8362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8362 : (mixedCheck b8362 || distinguishes numericPairs b8362) = true := by
  rw [show mixedCheck b8362 = true from (numericMixedCheck_eq b8362).symm.trans (by decide +kernel : numericMixedCheck b8362 = true), Bool.true_or]

def b8363 : Bucket := ([5612, 372, 1469], [[9, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8363 : b8363.2.all (fun w => decide (numericShortKey w = b8363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8363 : (mixedCheck b8363 || distinguishes numericPairs b8363) = true := by
  rw [show mixedCheck b8363 = true from (numericMixedCheck_eq b8363).symm.trans (by decide +kernel : numericMixedCheck b8363 = true), Bool.true_or]

def b8364 : Bucket := ([5613, 366, 1429], [[10, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8364 : b8364.2.all (fun w => decide (numericShortKey w = b8364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8364 : (mixedCheck b8364 || distinguishes numericPairs b8364) = true := by
  rw [show mixedCheck b8364 = true from (numericMixedCheck_eq b8364).symm.trans (by decide +kernel : numericMixedCheck b8364 = true), Bool.true_or]

def b8365 : Bucket := ([5613, 376, 1482], [[9, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8365 : b8365.2.all (fun w => decide (numericShortKey w = b8365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8365 : (mixedCheck b8365 || distinguishes numericPairs b8365) = true := by
  rw [show mixedCheck b8365 = true from (numericMixedCheck_eq b8365).symm.trans (by decide +kernel : numericMixedCheck b8365 = true), Bool.true_or]

def b8366 : Bucket := ([5613, 383, 1547], [[11, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8366 : b8366.2.all (fun w => decide (numericShortKey w = b8366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8366 : (mixedCheck b8366 || distinguishes numericPairs b8366) = true := by
  rw [show mixedCheck b8366 = true from (numericMixedCheck_eq b8366).symm.trans (by decide +kernel : numericMixedCheck b8366 = true), Bool.true_or]

def b8367 : Bucket := ([5615, 365, 1394], [[9, 9, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8367 : b8367.2.all (fun w => decide (numericShortKey w = b8367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8367 : (mixedCheck b8367 || distinguishes numericPairs b8367) = true := by
  rw [show mixedCheck b8367 = true from (numericMixedCheck_eq b8367).symm.trans (by decide +kernel : numericMixedCheck b8367 = true), Bool.true_or]

def b8368 : Bucket := ([5616, 383, 1541], [[11, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8368 : b8368.2.all (fun w => decide (numericShortKey w = b8368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8368 : (mixedCheck b8368 || distinguishes numericPairs b8368) = true := by
  rw [show mixedCheck b8368 = true from (numericMixedCheck_eq b8368).symm.trans (by decide +kernel : numericMixedCheck b8368 = true), Bool.true_or]

def b8369 : Bucket := ([5618, 362, 1391], [[8, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8369 : b8369.2.all (fun w => decide (numericShortKey w = b8369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8369 : (mixedCheck b8369 || distinguishes numericPairs b8369) = true := by
  rw [show mixedCheck b8369 = true from (numericMixedCheck_eq b8369).symm.trans (by decide +kernel : numericMixedCheck b8369 = true), Bool.true_or]

def b8370 : Bucket := ([5619, 366, 1413], [[9, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8370 : b8370.2.all (fun w => decide (numericShortKey w = b8370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8370 : (mixedCheck b8370 || distinguishes numericPairs b8370) = true := by
  rw [show mixedCheck b8370 = true from (numericMixedCheck_eq b8370).symm.trans (by decide +kernel : numericMixedCheck b8370 = true), Bool.true_or]

def b8371 : Bucket := ([5619, 379, 1484], [[10, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8371 : b8371.2.all (fun w => decide (numericShortKey w = b8371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8371 : (mixedCheck b8371 || distinguishes numericPairs b8371) = true := by
  rw [show mixedCheck b8371 = true from (numericMixedCheck_eq b8371).symm.trans (by decide +kernel : numericMixedCheck b8371 = true), Bool.true_or]

def b8372 : Bucket := ([5621, 365, 1389], [[9, 8, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8372 : b8372.2.all (fun w => decide (numericShortKey w = b8372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8372 : (mixedCheck b8372 || distinguishes numericPairs b8372) = true := by
  rw [show mixedCheck b8372 = true from (numericMixedCheck_eq b8372).symm.trans (by decide +kernel : numericMixedCheck b8372 = true), Bool.true_or]

def b8373 : Bucket := ([5621, 368, 1441], [[10, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8373 : b8373.2.all (fun w => decide (numericShortKey w = b8373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8373 : (mixedCheck b8373 || distinguishes numericPairs b8373) = true := by
  rw [show mixedCheck b8373 = true from (numericMixedCheck_eq b8373).symm.trans (by decide +kernel : numericMixedCheck b8373 = true), Bool.true_or]

def b8374 : Bucket := ([5622, 377, 1504], [[11, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8374 : b8374.2.all (fun w => decide (numericShortKey w = b8374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8374 : (mixedCheck b8374 || distinguishes numericPairs b8374) = true := by
  rw [show mixedCheck b8374 = true from (numericMixedCheck_eq b8374).symm.trans (by decide +kernel : numericMixedCheck b8374 = true), Bool.true_or]

def b8375 : Bucket := ([5624, 362, 1381], [[8, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8375 : b8375.2.all (fun w => decide (numericShortKey w = b8375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8375 : (mixedCheck b8375 || distinguishes numericPairs b8375) = true := by
  rw [show mixedCheck b8375 = true from (numericMixedCheck_eq b8375).symm.trans (by decide +kernel : numericMixedCheck b8375 = true), Bool.true_or]

def b8376 : Bucket := ([5624, 370, 1422], [[9, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8376 : b8376.2.all (fun w => decide (numericShortKey w = b8376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8376 : (mixedCheck b8376 || distinguishes numericPairs b8376) = true := by
  rw [show mixedCheck b8376 = true from (numericMixedCheck_eq b8376).symm.trans (by decide +kernel : numericMixedCheck b8376 = true), Bool.true_or]

def b8377 : Bucket := ([5624, 373, 1454], [[9, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8377 : b8377.2.all (fun w => decide (numericShortKey w = b8377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8377 : (mixedCheck b8377 || distinguishes numericPairs b8377) = true := by
  rw [show mixedCheck b8377 = true from (numericMixedCheck_eq b8377).symm.trans (by decide +kernel : numericMixedCheck b8377 = true), Bool.true_or]

def b8378 : Bucket := ([5624, 386, 1546], [[12, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8378 : b8378.2.all (fun w => decide (numericShortKey w = b8378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8378 : (mixedCheck b8378 || distinguishes numericPairs b8378) = true := by
  rw [show mixedCheck b8378 = true from (numericMixedCheck_eq b8378).symm.trans (by decide +kernel : numericMixedCheck b8378 = true), Bool.true_or]

def b8379 : Bucket := ([5628, 368, 1432], [[8, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8379 : b8379.2.all (fun w => decide (numericShortKey w = b8379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8379 : (mixedCheck b8379 || distinguishes numericPairs b8379) = true := by
  rw [show mixedCheck b8379 = true from (numericMixedCheck_eq b8379).symm.trans (by decide +kernel : numericMixedCheck b8379 = true), Bool.true_or]

def b8380 : Bucket := ([5635, 369, 1431], [[9, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8380 : b8380.2.all (fun w => decide (numericShortKey w = b8380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8380 : (mixedCheck b8380 || distinguishes numericPairs b8380) = true := by
  rw [show mixedCheck b8380 = true from (numericMixedCheck_eq b8380).symm.trans (by decide +kernel : numericMixedCheck b8380 = true), Bool.true_or]

def b8381 : Bucket := ([5635, 370, 1435], [[10, 7, 4, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8381 : b8381.2.all (fun w => decide (numericShortKey w = b8381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8381 : (mixedCheck b8381 || distinguishes numericPairs b8381) = true := by
  rw [show mixedCheck b8381 = true from (numericMixedCheck_eq b8381).symm.trans (by decide +kernel : numericMixedCheck b8381 = true), Bool.true_or]

def b8382 : Bucket := ([5635, 378, 1511], [[10, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8382 : b8382.2.all (fun w => decide (numericShortKey w = b8382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8382 : (mixedCheck b8382 || distinguishes numericPairs b8382) = true := by
  rw [show mixedCheck b8382 = true from (numericMixedCheck_eq b8382).symm.trans (by decide +kernel : numericMixedCheck b8382 = true), Bool.true_or]

def b8383 : Bucket := ([5636, 351, 1314], [[8, 6, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs8383 : b8383.2.all (fun w => decide (numericShortKey w = b8383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8383 : (mixedCheck b8383 || distinguishes numericPairs b8383) = true := by
  rw [show mixedCheck b8383 = true from (numericMixedCheck_eq b8383).symm.trans (by decide +kernel : numericMixedCheck b8383 = true), Bool.true_or]

def b8384 : Bucket := ([5636, 369, 1421], [[9, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8384 : b8384.2.all (fun w => decide (numericShortKey w = b8384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8384 : (mixedCheck b8384 || distinguishes numericPairs b8384) = true := by
  rw [show mixedCheck b8384 = true from (numericMixedCheck_eq b8384).symm.trans (by decide +kernel : numericMixedCheck b8384 = true), Bool.true_or]

def b8385 : Bucket := ([5636, 378, 1484], [[9, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8385 : b8385.2.all (fun w => decide (numericShortKey w = b8385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8385 : (mixedCheck b8385 || distinguishes numericPairs b8385) = true := by
  rw [show mixedCheck b8385 = true from (numericMixedCheck_eq b8385).symm.trans (by decide +kernel : numericMixedCheck b8385 = true), Bool.true_or]

def b8386 : Bucket := ([5637, 368, 1441], [[10, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8386 : b8386.2.all (fun w => decide (numericShortKey w = b8386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8386 : (mixedCheck b8386 || distinguishes numericPairs b8386) = true := by
  rw [show mixedCheck b8386 = true from (numericMixedCheck_eq b8386).symm.trans (by decide +kernel : numericMixedCheck b8386 = true), Bool.true_or]

def b8387 : Bucket := ([5637, 372, 1447], [[8, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8387 : b8387.2.all (fun w => decide (numericShortKey w = b8387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8387 : (mixedCheck b8387 || distinguishes numericPairs b8387) = true := by
  rw [show mixedCheck b8387 = true from (numericMixedCheck_eq b8387).symm.trans (by decide +kernel : numericMixedCheck b8387 = true), Bool.true_or]

def b8388 : Bucket := ([5638, 360, 1370], [[9, 7, 7, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8388 : b8388.2.all (fun w => decide (numericShortKey w = b8388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8388 : (mixedCheck b8388 || distinguishes numericPairs b8388) = true := by
  rw [show mixedCheck b8388 = true from (numericMixedCheck_eq b8388).symm.trans (by decide +kernel : numericMixedCheck b8388 = true), Bool.true_or]

def b8389 : Bucket := ([5638, 375, 1475], [[9, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8389 : b8389.2.all (fun w => decide (numericShortKey w = b8389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8389 : (mixedCheck b8389 || distinguishes numericPairs b8389) = true := by
  rw [show mixedCheck b8389 = true from (numericMixedCheck_eq b8389).symm.trans (by decide +kernel : numericMixedCheck b8389 = true), Bool.true_or]

def b8390 : Bucket := ([5641, 362, 1404], [[10, 5, 5, 4, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs8390 : b8390.2.all (fun w => decide (numericShortKey w = b8390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8390 : (mixedCheck b8390 || distinguishes numericPairs b8390) = true := by
  rw [show mixedCheck b8390 = true from (numericMixedCheck_eq b8390).symm.trans (by decide +kernel : numericMixedCheck b8390 = true), Bool.true_or]

def b8391 : Bucket := ([5642, 364, 1394], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8391 : b8391.2.all (fun w => decide (numericShortKey w = b8391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8391 : (mixedCheck b8391 || distinguishes numericPairs b8391) = true := by
  rw [show mixedCheck b8391 = true from (numericMixedCheck_eq b8391).symm.trans (by decide +kernel : numericMixedCheck b8391 = true), Bool.true_or]

def b8392 : Bucket := ([5645, 363, 1393], [[9, 8, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs8392 : b8392.2.all (fun w => decide (numericShortKey w = b8392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8392 : (mixedCheck b8392 || distinguishes numericPairs b8392) = true := by
  rw [show mixedCheck b8392 = true from (numericMixedCheck_eq b8392).symm.trans (by decide +kernel : numericMixedCheck b8392 = true), Bool.true_or]

def b8393 : Bucket := ([5647, 366, 1399], [[8, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8393 : b8393.2.all (fun w => decide (numericShortKey w = b8393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8393 : (mixedCheck b8393 || distinguishes numericPairs b8393) = true := by
  rw [show mixedCheck b8393 = true from (numericMixedCheck_eq b8393).symm.trans (by decide +kernel : numericMixedCheck b8393 = true), Bool.true_or]

def b8394 : Bucket := ([5647, 379, 1519], [[10, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8394 : b8394.2.all (fun w => decide (numericShortKey w = b8394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8394 : (mixedCheck b8394 || distinguishes numericPairs b8394) = true := by
  rw [show mixedCheck b8394 = true from (numericMixedCheck_eq b8394).symm.trans (by decide +kernel : numericMixedCheck b8394 = true), Bool.true_or]

def b8395 : Bucket := ([5648, 370, 1440], [[8, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8395 : b8395.2.all (fun w => decide (numericShortKey w = b8395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8395 : (mixedCheck b8395 || distinguishes numericPairs b8395) = true := by
  rw [show mixedCheck b8395 = true from (numericMixedCheck_eq b8395).symm.trans (by decide +kernel : numericMixedCheck b8395 = true), Bool.true_or]

def b8396 : Bucket := ([5649, 360, 1370], [[8, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8396 : b8396.2.all (fun w => decide (numericShortKey w = b8396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8396 : (mixedCheck b8396 || distinguishes numericPairs b8396) = true := by
  rw [show mixedCheck b8396 = true from (numericMixedCheck_eq b8396).symm.trans (by decide +kernel : numericMixedCheck b8396 = true), Bool.true_or]

def b8397 : Bucket := ([5650, 369, 1424], [[8, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8397 : b8397.2.all (fun w => decide (numericShortKey w = b8397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8397 : (mixedCheck b8397 || distinguishes numericPairs b8397) = true := by
  rw [show mixedCheck b8397 = true from (numericMixedCheck_eq b8397).symm.trans (by decide +kernel : numericMixedCheck b8397 = true), Bool.true_or]

def b8398 : Bucket := ([5651, 384, 1550], [[12, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8398 : b8398.2.all (fun w => decide (numericShortKey w = b8398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8398 : (mixedCheck b8398 || distinguishes numericPairs b8398) = true := by
  rw [show mixedCheck b8398 = true from (numericMixedCheck_eq b8398).symm.trans (by decide +kernel : numericMixedCheck b8398 = true), Bool.true_or]

def b8399 : Bucket := ([5652, 363, 1410], [[9, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs8399 : b8399.2.all (fun w => decide (numericShortKey w = b8399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8399 : (mixedCheck b8399 || distinguishes numericPairs b8399) = true := by
  rw [show mixedCheck b8399 = true from (numericMixedCheck_eq b8399).symm.trans (by decide +kernel : numericMixedCheck b8399 = true), Bool.true_or]

def b8400 : Bucket := ([5653, 368, 1447], [[10, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs8400 : b8400.2.all (fun w => decide (numericShortKey w = b8400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8400 : (mixedCheck b8400 || distinguishes numericPairs b8400) = true := by
  rw [show mixedCheck b8400 = true from (numericMixedCheck_eq b8400).symm.trans (by decide +kernel : numericMixedCheck b8400 = true), Bool.true_or]

def b8401 : Bucket := ([5655, 380, 1511], [[10, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8401 : b8401.2.all (fun w => decide (numericShortKey w = b8401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8401 : (mixedCheck b8401 || distinguishes numericPairs b8401) = true := by
  rw [show mixedCheck b8401 = true from (numericMixedCheck_eq b8401).symm.trans (by decide +kernel : numericMixedCheck b8401 = true), Bool.true_or]

def b8402 : Bucket := ([5656, 370, 1437], [[8, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8402 : b8402.2.all (fun w => decide (numericShortKey w = b8402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8402 : (mixedCheck b8402 || distinguishes numericPairs b8402) = true := by
  rw [show mixedCheck b8402 = true from (numericMixedCheck_eq b8402).symm.trans (by decide +kernel : numericMixedCheck b8402 = true), Bool.true_or]

def b8403 : Bucket := ([5656, 373, 1452], [[8, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8403 : b8403.2.all (fun w => decide (numericShortKey w = b8403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8403 : (mixedCheck b8403 || distinguishes numericPairs b8403) = true := by
  rw [show mixedCheck b8403 = true from (numericMixedCheck_eq b8403).symm.trans (by decide +kernel : numericMixedCheck b8403 = true), Bool.true_or]

def b8404 : Bucket := ([5658, 371, 1443], [[9, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8404 : b8404.2.all (fun w => decide (numericShortKey w = b8404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8404 : (mixedCheck b8404 || distinguishes numericPairs b8404) = true := by
  rw [show mixedCheck b8404 = true from (numericMixedCheck_eq b8404).symm.trans (by decide +kernel : numericMixedCheck b8404 = true), Bool.true_or]

def b8405 : Bucket := ([5661, 379, 1517], [[10, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8405 : b8405.2.all (fun w => decide (numericShortKey w = b8405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8405 : (mixedCheck b8405 || distinguishes numericPairs b8405) = true := by
  rw [show mixedCheck b8405 = true from (numericMixedCheck_eq b8405).symm.trans (by decide +kernel : numericMixedCheck b8405 = true), Bool.true_or]

def b8406 : Bucket := ([5663, 369, 1450], [[10, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8406 : b8406.2.all (fun w => decide (numericShortKey w = b8406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8406 : (mixedCheck b8406 || distinguishes numericPairs b8406) = true := by
  rw [show mixedCheck b8406 = true from (numericMixedCheck_eq b8406).symm.trans (by decide +kernel : numericMixedCheck b8406 = true), Bool.true_or]

def b8407 : Bucket := ([5663, 373, 1474], [[11, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8407 : b8407.2.all (fun w => decide (numericShortKey w = b8407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8407 : (mixedCheck b8407 || distinguishes numericPairs b8407) = true := by
  rw [show mixedCheck b8407 = true from (numericMixedCheck_eq b8407).symm.trans (by decide +kernel : numericMixedCheck b8407 = true), Bool.true_or]

def b8408 : Bucket := ([5665, 381, 1533], [[11, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8408 : b8408.2.all (fun w => decide (numericShortKey w = b8408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8408 : (mixedCheck b8408 || distinguishes numericPairs b8408) = true := by
  rw [show mixedCheck b8408 = true from (numericMixedCheck_eq b8408).symm.trans (by decide +kernel : numericMixedCheck b8408 = true), Bool.true_or]

def b8409 : Bucket := ([5665, 386, 1552], [[12, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8409 : b8409.2.all (fun w => decide (numericShortKey w = b8409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8409 : (mixedCheck b8409 || distinguishes numericPairs b8409) = true := by
  rw [show mixedCheck b8409 = true from (numericMixedCheck_eq b8409).symm.trans (by decide +kernel : numericMixedCheck b8409 = true), Bool.true_or]

def b8410 : Bucket := ([5666, 372, 1445], [[8, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8410 : b8410.2.all (fun w => decide (numericShortKey w = b8410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8410 : (mixedCheck b8410 || distinguishes numericPairs b8410) = true := by
  rw [show mixedCheck b8410 = true from (numericMixedCheck_eq b8410).symm.trans (by decide +kernel : numericMixedCheck b8410 = true), Bool.true_or]

def b8411 : Bucket := ([5666, 376, 1502], [[10, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8411 : b8411.2.all (fun w => decide (numericShortKey w = b8411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8411 : (mixedCheck b8411 || distinguishes numericPairs b8411) = true := by
  rw [show mixedCheck b8411 = true from (numericMixedCheck_eq b8411).symm.trans (by decide +kernel : numericMixedCheck b8411 = true), Bool.true_or]

def b8412 : Bucket := ([5668, 361, 1390], [[8, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8412 : b8412.2.all (fun w => decide (numericShortKey w = b8412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8412 : (mixedCheck b8412 || distinguishes numericPairs b8412) = true := by
  rw [show mixedCheck b8412 = true from (numericMixedCheck_eq b8412).symm.trans (by decide +kernel : numericMixedCheck b8412 = true), Bool.true_or]

def b8413 : Bucket := ([5669, 358, 1355], [[8, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8413 : b8413.2.all (fun w => decide (numericShortKey w = b8413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8413 : (mixedCheck b8413 || distinguishes numericPairs b8413) = true := by
  rw [show mixedCheck b8413 = true from (numericMixedCheck_eq b8413).symm.trans (by decide +kernel : numericMixedCheck b8413 = true), Bool.true_or]

def b8414 : Bucket := ([5669, 377, 1492], [[10, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8414 : b8414.2.all (fun w => decide (numericShortKey w = b8414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8414 : (mixedCheck b8414 || distinguishes numericPairs b8414) = true := by
  rw [show mixedCheck b8414 = true from (numericMixedCheck_eq b8414).symm.trans (by decide +kernel : numericMixedCheck b8414 = true), Bool.true_or]

def b8415 : Bucket := ([5670, 356, 1338], [[9, 6, 5, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 2, 1, 1, 1]])

private theorem hs8415 : b8415.2.all (fun w => decide (numericShortKey w = b8415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8415 : (mixedCheck b8415 || distinguishes numericPairs b8415) = true := by
  rw [show mixedCheck b8415 = true from (numericMixedCheck_eq b8415).symm.trans (by decide +kernel : numericMixedCheck b8415 = true), Bool.true_or]

def b8416 : Bucket := ([5670, 365, 1410], [[9, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8416 : b8416.2.all (fun w => decide (numericShortKey w = b8416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8416 : (mixedCheck b8416 || distinguishes numericPairs b8416) = true := by
  rw [show mixedCheck b8416 = true from (numericMixedCheck_eq b8416).symm.trans (by decide +kernel : numericMixedCheck b8416 = true), Bool.true_or]

def b8417 : Bucket := ([5671, 363, 1385], [[9, 7, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs8417 : b8417.2.all (fun w => decide (numericShortKey w = b8417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8417 : (mixedCheck b8417 || distinguishes numericPairs b8417) = true := by
  rw [show mixedCheck b8417 = true from (numericMixedCheck_eq b8417).symm.trans (by decide +kernel : numericMixedCheck b8417 = true), Bool.true_or]

def b8418 : Bucket := ([5671, 371, 1458], [[10, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8418 : b8418.2.all (fun w => decide (numericShortKey w = b8418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8418 : (mixedCheck b8418 || distinguishes numericPairs b8418) = true := by
  rw [show mixedCheck b8418 = true from (numericMixedCheck_eq b8418).symm.trans (by decide +kernel : numericMixedCheck b8418 = true), Bool.true_or]

def b8419 : Bucket := ([5673, 367, 1418], [[8, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8419 : b8419.2.all (fun w => decide (numericShortKey w = b8419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8419 : (mixedCheck b8419 || distinguishes numericPairs b8419) = true := by
  rw [show mixedCheck b8419 = true from (numericMixedCheck_eq b8419).symm.trans (by decide +kernel : numericMixedCheck b8419 = true), Bool.true_or]

def b8420 : Bucket := ([5673, 383, 1543], [[11, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8420 : b8420.2.all (fun w => decide (numericShortKey w = b8420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8420 : (mixedCheck b8420 || distinguishes numericPairs b8420) = true := by
  rw [show mixedCheck b8420 = true from (numericMixedCheck_eq b8420).symm.trans (by decide +kernel : numericMixedCheck b8420 = true), Bool.true_or]

def b8421 : Bucket := ([5673, 384, 1547], [[12, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8421 : b8421.2.all (fun w => decide (numericShortKey w = b8421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8421 : (mixedCheck b8421 || distinguishes numericPairs b8421) = true := by
  rw [show mixedCheck b8421 = true from (numericMixedCheck_eq b8421).symm.trans (by decide +kernel : numericMixedCheck b8421 = true), Bool.true_or]

def b8422 : Bucket := ([5674, 361, 1400], [[9, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8422 : b8422.2.all (fun w => decide (numericShortKey w = b8422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8422 : (mixedCheck b8422 || distinguishes numericPairs b8422) = true := by
  rw [show mixedCheck b8422 = true from (numericMixedCheck_eq b8422).symm.trans (by decide +kernel : numericMixedCheck b8422 = true), Bool.true_or]

def b8423 : Bucket := ([5674, 367, 1412], [[8, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8423 : b8423.2.all (fun w => decide (numericShortKey w = b8423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8423 : (mixedCheck b8423 || distinguishes numericPairs b8423) = true := by
  rw [show mixedCheck b8423 = true from (numericMixedCheck_eq b8423).symm.trans (by decide +kernel : numericMixedCheck b8423 = true), Bool.true_or]

def b8424 : Bucket := ([5675, 376, 1491], [[9, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8424 : b8424.2.all (fun w => decide (numericShortKey w = b8424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8424 : (mixedCheck b8424 || distinguishes numericPairs b8424) = true := by
  rw [show mixedCheck b8424 = true from (numericMixedCheck_eq b8424).symm.trans (by decide +kernel : numericMixedCheck b8424 = true), Bool.true_or]

def b8425 : Bucket := ([5676, 356, 1356], [[8, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8425 : b8425.2.all (fun w => decide (numericShortKey w = b8425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8425 : (mixedCheck b8425 || distinguishes numericPairs b8425) = true := by
  rw [show mixedCheck b8425 = true from (numericMixedCheck_eq b8425).symm.trans (by decide +kernel : numericMixedCheck b8425 = true), Bool.true_or]

def b8426 : Bucket := ([5679, 353, 1329], [[8, 7, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs8426 : b8426.2.all (fun w => decide (numericShortKey w = b8426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8426 : (mixedCheck b8426 || distinguishes numericPairs b8426) = true := by
  rw [show mixedCheck b8426 = true from (numericMixedCheck_eq b8426).symm.trans (by decide +kernel : numericMixedCheck b8426 = true), Bool.true_or]

def b8427 : Bucket := ([5681, 367, 1438], [[9, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8427 : b8427.2.all (fun w => decide (numericShortKey w = b8427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8427 : (mixedCheck b8427 || distinguishes numericPairs b8427) = true := by
  rw [show mixedCheck b8427 = true from (numericMixedCheck_eq b8427).symm.trans (by decide +kernel : numericMixedCheck b8427 = true), Bool.true_or]

def b8428 : Bucket := ([5681, 369, 1448], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8428 : b8428.2.all (fun w => decide (numericShortKey w = b8428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8428 : (mixedCheck b8428 || distinguishes numericPairs b8428) = true := by
  rw [show mixedCheck b8428 = true from (numericMixedCheck_eq b8428).symm.trans (by decide +kernel : numericMixedCheck b8428 = true), Bool.true_or]

def b8429 : Bucket := ([5681, 372, 1471], [[10, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8429 : b8429.2.all (fun w => decide (numericShortKey w = b8429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8429 : (mixedCheck b8429 || distinguishes numericPairs b8429) = true := by
  rw [show mixedCheck b8429 = true from (numericMixedCheck_eq b8429).symm.trans (by decide +kernel : numericMixedCheck b8429 = true), Bool.true_or]

def b8430 : Bucket := ([5682, 380, 1524], [[11, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8430 : b8430.2.all (fun w => decide (numericShortKey w = b8430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8430 : (mixedCheck b8430 || distinguishes numericPairs b8430) = true := by
  rw [show mixedCheck b8430 = true from (numericMixedCheck_eq b8430).symm.trans (by decide +kernel : numericMixedCheck b8430 = true), Bool.true_or]

def b8431 : Bucket := ([5683, 368, 1436], [[10, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs8431 : b8431.2.all (fun w => decide (numericShortKey w = b8431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8431 : (mixedCheck b8431 || distinguishes numericPairs b8431) = true := by
  rw [show mixedCheck b8431 = true from (numericMixedCheck_eq b8431).symm.trans (by decide +kernel : numericMixedCheck b8431 = true), Bool.true_or]

def b8432 : Bucket := ([5684, 363, 1396], [[9, 8, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs8432 : b8432.2.all (fun w => decide (numericShortKey w = b8432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8432 : (mixedCheck b8432 || distinguishes numericPairs b8432) = true := by
  rw [show mixedCheck b8432 = true from (numericMixedCheck_eq b8432).symm.trans (by decide +kernel : numericMixedCheck b8432 = true), Bool.true_or]

def b8433 : Bucket := ([5686, 365, 1424], [[10, 6, 6, 5, 2, 2, 2, 1, 1, 1], [10, 7, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs8433 : b8433.2.all (fun w => decide (numericShortKey w = b8433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8433 : (mixedCheck b8433 || distinguishes numericPairs b8433) = true := by
  rw [show mixedCheck b8433 = true from (numericMixedCheck_eq b8433).symm.trans (by decide +kernel : numericMixedCheck b8433 = true), Bool.true_or]

def b8434 : Bucket := ([5688, 349, 1306], [[8, 6, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs8434 : b8434.2.all (fun w => decide (numericShortKey w = b8434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8434 : (mixedCheck b8434 || distinguishes numericPairs b8434) = true := by
  rw [show mixedCheck b8434 = true from (numericMixedCheck_eq b8434).symm.trans (by decide +kernel : numericMixedCheck b8434 = true), Bool.true_or]

def b8435 : Bucket := ([5689, 352, 1325], [[9, 6, 6, 5, 3, 3, 2, 1, 1], [9, 7, 6, 4, 4, 3, 1, 1, 1]])

private theorem hs8435 : b8435.2.all (fun w => decide (numericShortKey w = b8435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8435 : (mixedCheck b8435 || distinguishes numericPairs b8435) = true := by
  rw [show mixedCheck b8435 = true from (numericMixedCheck_eq b8435).symm.trans (by decide +kernel : numericMixedCheck b8435 = true), Bool.true_or]

def b8436 : Bucket := ([5690, 368, 1415], [[8, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8436 : b8436.2.all (fun w => decide (numericShortKey w = b8436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8436 : (mixedCheck b8436 || distinguishes numericPairs b8436) = true := by
  rw [show mixedCheck b8436 = true from (numericMixedCheck_eq b8436).symm.trans (by decide +kernel : numericMixedCheck b8436 = true), Bool.true_or]

def b8437 : Bucket := ([5693, 364, 1396], [[8, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8437 : b8437.2.all (fun w => decide (numericShortKey w = b8437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8437 : (mixedCheck b8437 || distinguishes numericPairs b8437) = true := by
  rw [show mixedCheck b8437 = true from (numericMixedCheck_eq b8437).symm.trans (by decide +kernel : numericMixedCheck b8437 = true), Bool.true_or]

def b8438 : Bucket := ([5697, 365, 1394], [[9, 8, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs8438 : b8438.2.all (fun w => decide (numericShortKey w = b8438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8438 : (mixedCheck b8438 || distinguishes numericPairs b8438) = true := by
  rw [show mixedCheck b8438 = true from (numericMixedCheck_eq b8438).symm.trans (by decide +kernel : numericMixedCheck b8438 = true), Bool.true_or]

def b8439 : Bucket := ([5697, 377, 1473], [[10, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8439 : b8439.2.all (fun w => decide (numericShortKey w = b8439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8439 : (mixedCheck b8439 || distinguishes numericPairs b8439) = true := by
  rw [show mixedCheck b8439 = true from (numericMixedCheck_eq b8439).symm.trans (by decide +kernel : numericMixedCheck b8439 = true), Bool.true_or]

def b8440 : Bucket := ([5699, 364, 1394], [[8, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8440 : b8440.2.all (fun w => decide (numericShortKey w = b8440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8440 : (mixedCheck b8440 || distinguishes numericPairs b8440) = true := by
  rw [show mixedCheck b8440 = true from (numericMixedCheck_eq b8440).symm.trans (by decide +kernel : numericMixedCheck b8440 = true), Bool.true_or]

def b8441 : Bucket := ([5702, 382, 1533], [[11, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8441 : b8441.2.all (fun w => decide (numericShortKey w = b8441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8441 : (mixedCheck b8441 || distinguishes numericPairs b8441) = true := by
  rw [show mixedCheck b8441 = true from (numericMixedCheck_eq b8441).symm.trans (by decide +kernel : numericMixedCheck b8441 = true), Bool.true_or]

def b8442 : Bucket := ([5705, 363, 1388], [[8, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8442 : b8442.2.all (fun w => decide (numericShortKey w = b8442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8442 : (mixedCheck b8442 || distinguishes numericPairs b8442) = true := by
  rw [show mixedCheck b8442 = true from (numericMixedCheck_eq b8442).symm.trans (by decide +kernel : numericMixedCheck b8442 = true), Bool.true_or]

def b8443 : Bucket := ([5705, 370, 1449], [[9, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8443 : b8443.2.all (fun w => decide (numericShortKey w = b8443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8443 : (mixedCheck b8443 || distinguishes numericPairs b8443) = true := by
  rw [show mixedCheck b8443 = true from (numericMixedCheck_eq b8443).symm.trans (by decide +kernel : numericMixedCheck b8443 = true), Bool.true_or]

def b8444 : Bucket := ([5709, 367, 1434], [[9, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8444 : b8444.2.all (fun w => decide (numericShortKey w = b8444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8444 : (mixedCheck b8444 || distinguishes numericPairs b8444) = true := by
  rw [show mixedCheck b8444 = true from (numericMixedCheck_eq b8444).symm.trans (by decide +kernel : numericMixedCheck b8444 = true), Bool.true_or]

def b8445 : Bucket := ([5709, 380, 1521], [[10, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8445 : b8445.2.all (fun w => decide (numericShortKey w = b8445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8445 : (mixedCheck b8445 || distinguishes numericPairs b8445) = true := by
  rw [show mixedCheck b8445 = true from (numericMixedCheck_eq b8445).symm.trans (by decide +kernel : numericMixedCheck b8445 = true), Bool.true_or]

def b8446 : Bucket := ([5710, 362, 1400], [[9, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs8446 : b8446.2.all (fun w => decide (numericShortKey w = b8446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8446 : (mixedCheck b8446 || distinguishes numericPairs b8446) = true := by
  rw [show mixedCheck b8446 = true from (numericMixedCheck_eq b8446).symm.trans (by decide +kernel : numericMixedCheck b8446 = true), Bool.true_or]

def b8447 : Bucket := ([5711, 370, 1431], [[8, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8447 : b8447.2.all (fun w => decide (numericShortKey w = b8447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8447 : (mixedCheck b8447 || distinguishes numericPairs b8447) = true := by
  rw [show mixedCheck b8447 = true from (numericMixedCheck_eq b8447).symm.trans (by decide +kernel : numericMixedCheck b8447 = true), Bool.true_or]

def chunk65 : List Bucket := [b8320, b8321, b8322, b8323, b8324, b8325, b8326, b8327, b8328, b8329, b8330, b8331, b8332, b8333, b8334, b8335, b8336, b8337, b8338, b8339, b8340, b8341, b8342, b8343, b8344, b8345, b8346, b8347, b8348, b8349, b8350, b8351, b8352, b8353, b8354, b8355, b8356, b8357, b8358, b8359, b8360, b8361, b8362, b8363, b8364, b8365, b8366, b8367, b8368, b8369, b8370, b8371, b8372, b8373, b8374, b8375, b8376, b8377, b8378, b8379, b8380, b8381, b8382, b8383, b8384, b8385, b8386, b8387, b8388, b8389, b8390, b8391, b8392, b8393, b8394, b8395, b8396, b8397, b8398, b8399, b8400, b8401, b8402, b8403, b8404, b8405, b8406, b8407, b8408, b8409, b8410, b8411, b8412, b8413, b8414, b8415, b8416, b8417, b8418, b8419, b8420, b8421, b8422, b8423, b8424, b8425, b8426, b8427, b8428, b8429, b8430, b8431, b8432, b8433, b8434, b8435, b8436, b8437, b8438, b8439, b8440, b8441, b8442, b8443, b8444, b8445, b8446, b8447]

theorem chunk65_checks : chunk65.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk65, List.all_cons, List.all_nil, Bool.true_and, pass8320, pass8321, pass8322, pass8323, pass8324, pass8325, pass8326, pass8327, pass8328, pass8329, pass8330, pass8331, pass8332, pass8333, pass8334, pass8335, pass8336, pass8337, pass8338, pass8339, pass8340, pass8341, pass8342, pass8343, pass8344, pass8345, pass8346, pass8347, pass8348, pass8349, pass8350, pass8351, pass8352, pass8353, pass8354, pass8355, pass8356, pass8357, pass8358, pass8359, pass8360, pass8361, pass8362, pass8363, pass8364, pass8365, pass8366, pass8367, pass8368, pass8369, pass8370, pass8371, pass8372, pass8373, pass8374, pass8375, pass8376, pass8377, pass8378, pass8379, pass8380, pass8381, pass8382, pass8383, pass8384, pass8385, pass8386, pass8387, pass8388, pass8389, pass8390, pass8391, pass8392, pass8393, pass8394, pass8395, pass8396, pass8397, pass8398, pass8399, pass8400, pass8401, pass8402, pass8403, pass8404, pass8405, pass8406, pass8407, pass8408, pass8409, pass8410, pass8411, pass8412, pass8413, pass8414, pass8415, pass8416, pass8417, pass8418, pass8419, pass8420, pass8421, pass8422, pass8423, pass8424, pass8425, pass8426, pass8427, pass8428, pass8429, pass8430, pass8431, pass8432, pass8433, pass8434, pass8435, pass8436, pass8437, pass8438, pass8439, pass8440, pass8441, pass8442, pass8443, pass8444, pass8445, pass8446, pass8447]

theorem chunk65_keys : chunk65.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk65, List.all_cons, List.all_nil, Bool.true_and, hs8320, hs8321, hs8322, hs8323, hs8324, hs8325, hs8326, hs8327, hs8328, hs8329, hs8330, hs8331, hs8332, hs8333, hs8334, hs8335, hs8336, hs8337, hs8338, hs8339, hs8340, hs8341, hs8342, hs8343, hs8344, hs8345, hs8346, hs8347, hs8348, hs8349, hs8350, hs8351, hs8352, hs8353, hs8354, hs8355, hs8356, hs8357, hs8358, hs8359, hs8360, hs8361, hs8362, hs8363, hs8364, hs8365, hs8366, hs8367, hs8368, hs8369, hs8370, hs8371, hs8372, hs8373, hs8374, hs8375, hs8376, hs8377, hs8378, hs8379, hs8380, hs8381, hs8382, hs8383, hs8384, hs8385, hs8386, hs8387, hs8388, hs8389, hs8390, hs8391, hs8392, hs8393, hs8394, hs8395, hs8396, hs8397, hs8398, hs8399, hs8400, hs8401, hs8402, hs8403, hs8404, hs8405, hs8406, hs8407, hs8408, hs8409, hs8410, hs8411, hs8412, hs8413, hs8414, hs8415, hs8416, hs8417, hs8418, hs8419, hs8420, hs8421, hs8422, hs8423, hs8424, hs8425, hs8426, hs8427, hs8428, hs8429, hs8430, hs8431, hs8432, hs8433, hs8434, hs8435, hs8436, hs8437, hs8438, hs8439, hs8440, hs8441, hs8442, hs8443, hs8444, hs8445, hs8446, hs8447]

end AllDiagrams.NumericCompact36
