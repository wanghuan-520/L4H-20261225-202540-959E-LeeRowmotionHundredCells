import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7296 : Bucket := ([5388, 349, 1333], [[9, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7296 : b7296.2.all (fun w => decide (numericShortKey w = b7296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7296 : (mixedCheck b7296 || distinguishes numericPairs b7296) = true := by
  rw [show mixedCheck b7296 = true from (numericMixedCheck_eq b7296).symm.trans (by decide +kernel : numericMixedCheck b7296 = true), Bool.true_or]

private theorem pass7296 : (mixedCheck b7296 || distinguishes numericPairs b7296 || distinguishes (singletonReturnSignature [10,15]) b7296) = true := by
  rw [baseline7296, Bool.true_or]

def b7297 : Bucket := ([5388, 352, 1344], [[9, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7297 : b7297.2.all (fun w => decide (numericShortKey w = b7297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7297 : (mixedCheck b7297 || distinguishes numericPairs b7297) = true := by
  rw [show mixedCheck b7297 = true from (numericMixedCheck_eq b7297).symm.trans (by decide +kernel : numericMixedCheck b7297 = true), Bool.true_or]

private theorem pass7297 : (mixedCheck b7297 || distinguishes numericPairs b7297 || distinguishes (singletonReturnSignature [10,15]) b7297) = true := by
  rw [baseline7297, Bool.true_or]

def b7298 : Bucket := ([5390, 356, 1378], [[9, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7298 : b7298.2.all (fun w => decide (numericShortKey w = b7298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7298 : (mixedCheck b7298 || distinguishes numericPairs b7298) = true := by
  rw [show mixedCheck b7298 = true from (numericMixedCheck_eq b7298).symm.trans (by decide +kernel : numericMixedCheck b7298 = true), Bool.true_or]

private theorem pass7298 : (mixedCheck b7298 || distinguishes numericPairs b7298 || distinguishes (singletonReturnSignature [10,15]) b7298) = true := by
  rw [baseline7298, Bool.true_or]

def b7299 : Bucket := ([5393, 357, 1395], [[11, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7299 : b7299.2.all (fun w => decide (numericShortKey w = b7299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7299 : (mixedCheck b7299 || distinguishes numericPairs b7299) = true := by
  rw [show mixedCheck b7299 = true from (numericMixedCheck_eq b7299).symm.trans (by decide +kernel : numericMixedCheck b7299 = true), Bool.true_or]

private theorem pass7299 : (mixedCheck b7299 || distinguishes numericPairs b7299 || distinguishes (singletonReturnSignature [10,15]) b7299) = true := by
  rw [baseline7299, Bool.true_or]

def b7300 : Bucket := ([5395, 362, 1429], [[11, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7300 : b7300.2.all (fun w => decide (numericShortKey w = b7300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7300 : (mixedCheck b7300 || distinguishes numericPairs b7300) = true := by
  rw [show mixedCheck b7300 = true from (numericMixedCheck_eq b7300).symm.trans (by decide +kernel : numericMixedCheck b7300 = true), Bool.true_or]

private theorem pass7300 : (mixedCheck b7300 || distinguishes numericPairs b7300 || distinguishes (singletonReturnSignature [10,15]) b7300) = true := by
  rw [baseline7300, Bool.true_or]

def b7301 : Bucket := ([5396, 352, 1344], [[9, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7301 : b7301.2.all (fun w => decide (numericShortKey w = b7301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7301 : (mixedCheck b7301 || distinguishes numericPairs b7301) = true := by
  rw [show mixedCheck b7301 = true from (numericMixedCheck_eq b7301).symm.trans (by decide +kernel : numericMixedCheck b7301 = true), Bool.true_or]

private theorem pass7301 : (mixedCheck b7301 || distinguishes numericPairs b7301 || distinguishes (singletonReturnSignature [10,15]) b7301) = true := by
  rw [baseline7301, Bool.true_or]

def b7302 : Bucket := ([5396, 358, 1387], [[9, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7302 : b7302.2.all (fun w => decide (numericShortKey w = b7302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7302 : (mixedCheck b7302 || distinguishes numericPairs b7302) = true := by
  rw [show mixedCheck b7302 = true from (numericMixedCheck_eq b7302).symm.trans (by decide +kernel : numericMixedCheck b7302 = true), Bool.true_or]

private theorem pass7302 : (mixedCheck b7302 || distinguishes numericPairs b7302 || distinguishes (singletonReturnSignature [10,15]) b7302) = true := by
  rw [baseline7302, Bool.true_or]

def b7303 : Bucket := ([5397, 355, 1369], [[9, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7303 : b7303.2.all (fun w => decide (numericShortKey w = b7303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7303 : (mixedCheck b7303 || distinguishes numericPairs b7303) = true := by
  rw [show mixedCheck b7303 = true from (numericMixedCheck_eq b7303).symm.trans (by decide +kernel : numericMixedCheck b7303 = true), Bool.true_or]

private theorem pass7303 : (mixedCheck b7303 || distinguishes numericPairs b7303 || distinguishes (singletonReturnSignature [10,15]) b7303) = true := by
  rw [baseline7303, Bool.true_or]

def b7304 : Bucket := ([5399, 344, 1303], [[9, 6, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs7304 : b7304.2.all (fun w => decide (numericShortKey w = b7304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7304 : (mixedCheck b7304 || distinguishes numericPairs b7304) = true := by
  rw [show mixedCheck b7304 = true from (numericMixedCheck_eq b7304).symm.trans (by decide +kernel : numericMixedCheck b7304 = true), Bool.true_or]

private theorem pass7304 : (mixedCheck b7304 || distinguishes numericPairs b7304 || distinguishes (singletonReturnSignature [10,15]) b7304) = true := by
  rw [baseline7304, Bool.true_or]

def b7305 : Bucket := ([5400, 349, 1337], [[9, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7305 : b7305.2.all (fun w => decide (numericShortKey w = b7305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7305 : (mixedCheck b7305 || distinguishes numericPairs b7305) = true := by
  rw [show mixedCheck b7305 = true from (numericMixedCheck_eq b7305).symm.trans (by decide +kernel : numericMixedCheck b7305 = true), Bool.true_or]

private theorem pass7305 : (mixedCheck b7305 || distinguishes numericPairs b7305 || distinguishes (singletonReturnSignature [10,15]) b7305) = true := by
  rw [baseline7305, Bool.true_or]

def b7306 : Bucket := ([5402, 355, 1383], [[10, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7306 : b7306.2.all (fun w => decide (numericShortKey w = b7306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7306 : (mixedCheck b7306 || distinguishes numericPairs b7306) = true := by
  rw [show mixedCheck b7306 = true from (numericMixedCheck_eq b7306).symm.trans (by decide +kernel : numericMixedCheck b7306 = true), Bool.true_or]

private theorem pass7306 : (mixedCheck b7306 || distinguishes numericPairs b7306 || distinguishes (singletonReturnSignature [10,15]) b7306) = true := by
  rw [baseline7306, Bool.true_or]

def b7307 : Bucket := ([5404, 351, 1342], [[9, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7307 : b7307.2.all (fun w => decide (numericShortKey w = b7307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7307 : (mixedCheck b7307 || distinguishes numericPairs b7307) = true := by
  rw [show mixedCheck b7307 = true from (numericMixedCheck_eq b7307).symm.trans (by decide +kernel : numericMixedCheck b7307 = true), Bool.true_or]

private theorem pass7307 : (mixedCheck b7307 || distinguishes numericPairs b7307 || distinguishes (singletonReturnSignature [10,15]) b7307) = true := by
  rw [baseline7307, Bool.true_or]

def b7308 : Bucket := ([5405, 356, 1390], [[10, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7308 : b7308.2.all (fun w => decide (numericShortKey w = b7308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7308 : (mixedCheck b7308 || distinguishes numericPairs b7308) = true := by
  rw [show mixedCheck b7308 = true from (numericMixedCheck_eq b7308).symm.trans (by decide +kernel : numericMixedCheck b7308 = true), Bool.true_or]

private theorem pass7308 : (mixedCheck b7308 || distinguishes numericPairs b7308 || distinguishes (singletonReturnSignature [10,15]) b7308) = true := by
  rw [baseline7308, Bool.true_or]

def b7309 : Bucket := ([5408, 356, 1392], [[10, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7309 : b7309.2.all (fun w => decide (numericShortKey w = b7309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7309 : (mixedCheck b7309 || distinguishes numericPairs b7309) = true := by
  rw [show mixedCheck b7309 = true from (numericMixedCheck_eq b7309).symm.trans (by decide +kernel : numericMixedCheck b7309 = true), Bool.true_or]

private theorem pass7309 : (mixedCheck b7309 || distinguishes numericPairs b7309 || distinguishes (singletonReturnSignature [10,15]) b7309) = true := by
  rw [baseline7309, Bool.true_or]

def b7310 : Bucket := ([5409, 347, 1324], [[8, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7310 : b7310.2.all (fun w => decide (numericShortKey w = b7310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7310 : (mixedCheck b7310 || distinguishes numericPairs b7310) = true := by
  rw [show mixedCheck b7310 = true from (numericMixedCheck_eq b7310).symm.trans (by decide +kernel : numericMixedCheck b7310 = true), Bool.true_or]

private theorem pass7310 : (mixedCheck b7310 || distinguishes numericPairs b7310 || distinguishes (singletonReturnSignature [10,15]) b7310) = true := by
  rw [baseline7310, Bool.true_or]

def b7311 : Bucket := ([5416, 345, 1308], [[9, 7, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7311 : b7311.2.all (fun w => decide (numericShortKey w = b7311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7311 : (mixedCheck b7311 || distinguishes numericPairs b7311) = true := by
  rw [show mixedCheck b7311 = true from (numericMixedCheck_eq b7311).symm.trans (by decide +kernel : numericMixedCheck b7311 = true), Bool.true_or]

private theorem pass7311 : (mixedCheck b7311 || distinguishes numericPairs b7311 || distinguishes (singletonReturnSignature [10,15]) b7311) = true := by
  rw [baseline7311, Bool.true_or]

def b7312 : Bucket := ([5416, 361, 1421], [[11, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7312 : b7312.2.all (fun w => decide (numericShortKey w = b7312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7312 : (mixedCheck b7312 || distinguishes numericPairs b7312) = true := by
  rw [show mixedCheck b7312 = true from (numericMixedCheck_eq b7312).symm.trans (by decide +kernel : numericMixedCheck b7312 = true), Bool.true_or]

private theorem pass7312 : (mixedCheck b7312 || distinguishes numericPairs b7312 || distinguishes (singletonReturnSignature [10,15]) b7312) = true := by
  rw [baseline7312, Bool.true_or]

def b7313 : Bucket := ([5417, 347, 1317], [[9, 7, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs7313 : b7313.2.all (fun w => decide (numericShortKey w = b7313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7313 : (mixedCheck b7313 || distinguishes numericPairs b7313) = true := by
  rw [show mixedCheck b7313 = true from (numericMixedCheck_eq b7313).symm.trans (by decide +kernel : numericMixedCheck b7313 = true), Bool.true_or]

private theorem pass7313 : (mixedCheck b7313 || distinguishes numericPairs b7313 || distinguishes (singletonReturnSignature [10,15]) b7313) = true := by
  rw [baseline7313, Bool.true_or]

def b7314 : Bucket := ([5419, 348, 1327], [[8, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7314 : b7314.2.all (fun w => decide (numericShortKey w = b7314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7314 : (mixedCheck b7314 || distinguishes numericPairs b7314) = true := by
  rw [show mixedCheck b7314 = true from (numericMixedCheck_eq b7314).symm.trans (by decide +kernel : numericMixedCheck b7314 = true), Bool.true_or]

private theorem pass7314 : (mixedCheck b7314 || distinguishes numericPairs b7314 || distinguishes (singletonReturnSignature [10,15]) b7314) = true := by
  rw [baseline7314, Bool.true_or]

def b7315 : Bucket := ([5420, 359, 1407], [[10, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7315 : b7315.2.all (fun w => decide (numericShortKey w = b7315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7315 : (mixedCheck b7315 || distinguishes numericPairs b7315) = true := by
  rw [show mixedCheck b7315 = true from (numericMixedCheck_eq b7315).symm.trans (by decide +kernel : numericMixedCheck b7315 = true), Bool.true_or]

private theorem pass7315 : (mixedCheck b7315 || distinguishes numericPairs b7315 || distinguishes (singletonReturnSignature [10,15]) b7315) = true := by
  rw [baseline7315, Bool.true_or]

def b7316 : Bucket := ([5432, 337, 1252], [[8, 6, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs7316 : b7316.2.all (fun w => decide (numericShortKey w = b7316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7316 : (mixedCheck b7316 || distinguishes numericPairs b7316) = true := by
  rw [show mixedCheck b7316 = true from (numericMixedCheck_eq b7316).symm.trans (by decide +kernel : numericMixedCheck b7316 = true), Bool.true_or]

private theorem pass7316 : (mixedCheck b7316 || distinguishes numericPairs b7316 || distinguishes (singletonReturnSignature [10,15]) b7316) = true := by
  rw [baseline7316, Bool.true_or]

def b7317 : Bucket := ([5432, 343, 1300], [[9, 6, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs7317 : b7317.2.all (fun w => decide (numericShortKey w = b7317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7317 : (mixedCheck b7317 || distinguishes numericPairs b7317) = true := by
  rw [show mixedCheck b7317 = true from (numericMixedCheck_eq b7317).symm.trans (by decide +kernel : numericMixedCheck b7317 = true), Bool.true_or]

private theorem pass7317 : (mixedCheck b7317 || distinguishes numericPairs b7317 || distinguishes (singletonReturnSignature [10,15]) b7317) = true := by
  rw [baseline7317, Bool.true_or]

def b7318 : Bucket := ([5435, 354, 1370], [[9, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7318 : b7318.2.all (fun w => decide (numericShortKey w = b7318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7318 : (mixedCheck b7318 || distinguishes numericPairs b7318) = true := by
  rw [show mixedCheck b7318 = true from (numericMixedCheck_eq b7318).symm.trans (by decide +kernel : numericMixedCheck b7318 = true), Bool.true_or]

private theorem pass7318 : (mixedCheck b7318 || distinguishes numericPairs b7318 || distinguishes (singletonReturnSignature [10,15]) b7318) = true := by
  rw [baseline7318, Bool.true_or]

def b7319 : Bucket := ([5443, 349, 1337], [[10, 6, 4, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7319 : b7319.2.all (fun w => decide (numericShortKey w = b7319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7319 : (mixedCheck b7319 || distinguishes numericPairs b7319) = true := by
  rw [show mixedCheck b7319 = true from (numericMixedCheck_eq b7319).symm.trans (by decide +kernel : numericMixedCheck b7319 = true), Bool.true_or]

private theorem pass7319 : (mixedCheck b7319 || distinguishes numericPairs b7319 || distinguishes (singletonReturnSignature [10,15]) b7319) = true := by
  rw [baseline7319, Bool.true_or]

def b7320 : Bucket := ([5452, 347, 1326], [[9, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7320 : b7320.2.all (fun w => decide (numericShortKey w = b7320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7320 : (mixedCheck b7320 || distinguishes numericPairs b7320) = true := by
  rw [show mixedCheck b7320 = true from (numericMixedCheck_eq b7320).symm.trans (by decide +kernel : numericMixedCheck b7320 = true), Bool.true_or]

private theorem pass7320 : (mixedCheck b7320 || distinguishes numericPairs b7320 || distinguishes (singletonReturnSignature [10,15]) b7320) = true := by
  rw [baseline7320, Bool.true_or]

def b7321 : Bucket := ([5455, 350, 1344], [[9, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7321 : b7321.2.all (fun w => decide (numericShortKey w = b7321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7321 : (mixedCheck b7321 || distinguishes numericPairs b7321) = true := by
  rw [show mixedCheck b7321 = true from (numericMixedCheck_eq b7321).symm.trans (by decide +kernel : numericMixedCheck b7321 = true), Bool.true_or]

private theorem pass7321 : (mixedCheck b7321 || distinguishes numericPairs b7321 || distinguishes (singletonReturnSignature [10,15]) b7321) = true := by
  rw [baseline7321, Bool.true_or]

def b7322 : Bucket := ([5456, 338, 1262], [[9, 7, 5, 4, 4, 2, 2, 1, 1], [9, 7, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs7322 : b7322.2.all (fun w => decide (numericShortKey w = b7322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7322 : (mixedCheck b7322 || distinguishes numericPairs b7322) = true := by
  rw [show mixedCheck b7322 = true from (numericMixedCheck_eq b7322).symm.trans (by decide +kernel : numericMixedCheck b7322 = true), Bool.true_or]

private theorem pass7322 : (mixedCheck b7322 || distinguishes numericPairs b7322 || distinguishes (singletonReturnSignature [10,15]) b7322) = true := by
  rw [baseline7322, Bool.true_or]

def b7323 : Bucket := ([5456, 361, 1414], [[10, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7323 : b7323.2.all (fun w => decide (numericShortKey w = b7323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7323 : (mixedCheck b7323 || distinguishes numericPairs b7323) = true := by
  rw [show mixedCheck b7323 = true from (numericMixedCheck_eq b7323).symm.trans (by decide +kernel : numericMixedCheck b7323 = true), Bool.true_or]

private theorem pass7323 : (mixedCheck b7323 || distinguishes numericPairs b7323 || distinguishes (singletonReturnSignature [10,15]) b7323) = true := by
  rw [baseline7323, Bool.true_or]

def b7324 : Bucket := ([5457, 353, 1377], [[10, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7324 : b7324.2.all (fun w => decide (numericShortKey w = b7324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7324 : (mixedCheck b7324 || distinguishes numericPairs b7324) = true := by
  rw [show mixedCheck b7324 = true from (numericMixedCheck_eq b7324).symm.trans (by decide +kernel : numericMixedCheck b7324 = true), Bool.true_or]

private theorem pass7324 : (mixedCheck b7324 || distinguishes numericPairs b7324 || distinguishes (singletonReturnSignature [10,15]) b7324) = true := by
  rw [baseline7324, Bool.true_or]

def b7325 : Bucket := ([5459, 365, 1442], [[11, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7325 : b7325.2.all (fun w => decide (numericShortKey w = b7325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7325 : (mixedCheck b7325 || distinguishes numericPairs b7325) = true := by
  rw [show mixedCheck b7325 = true from (numericMixedCheck_eq b7325).symm.trans (by decide +kernel : numericMixedCheck b7325 = true), Bool.true_or]

private theorem pass7325 : (mixedCheck b7325 || distinguishes numericPairs b7325 || distinguishes (singletonReturnSignature [10,15]) b7325) = true := by
  rw [baseline7325, Bool.true_or]

def b7326 : Bucket := ([5460, 339, 1264], [[8, 7, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs7326 : b7326.2.all (fun w => decide (numericShortKey w = b7326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7326 : (mixedCheck b7326 || distinguishes numericPairs b7326) = true := by
  rw [show mixedCheck b7326 = true from (numericMixedCheck_eq b7326).symm.trans (by decide +kernel : numericMixedCheck b7326 = true), Bool.true_or]

private theorem pass7326 : (mixedCheck b7326 || distinguishes numericPairs b7326 || distinguishes (singletonReturnSignature [10,15]) b7326) = true := by
  rw [baseline7326, Bool.true_or]

def b7327 : Bucket := ([5461, 362, 1417], [[10, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7327 : b7327.2.all (fun w => decide (numericShortKey w = b7327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7327 : (mixedCheck b7327 || distinguishes numericPairs b7327) = true := by
  rw [show mixedCheck b7327 = true from (numericMixedCheck_eq b7327).symm.trans (by decide +kernel : numericMixedCheck b7327 = true), Bool.true_or]

private theorem pass7327 : (mixedCheck b7327 || distinguishes numericPairs b7327 || distinguishes (singletonReturnSignature [10,15]) b7327) = true := by
  rw [baseline7327, Bool.true_or]

def b7328 : Bucket := ([5462, 357, 1388], [[9, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7328 : b7328.2.all (fun w => decide (numericShortKey w = b7328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7328 : (mixedCheck b7328 || distinguishes numericPairs b7328) = true := by
  rw [show mixedCheck b7328 = true from (numericMixedCheck_eq b7328).symm.trans (by decide +kernel : numericMixedCheck b7328 = true), Bool.true_or]

private theorem pass7328 : (mixedCheck b7328 || distinguishes numericPairs b7328 || distinguishes (singletonReturnSignature [10,15]) b7328) = true := by
  rw [baseline7328, Bool.true_or]

def b7329 : Bucket := ([5464, 350, 1347], [[9, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7329 : b7329.2.all (fun w => decide (numericShortKey w = b7329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7329 : (mixedCheck b7329 || distinguishes numericPairs b7329) = true := by
  rw [show mixedCheck b7329 = true from (numericMixedCheck_eq b7329).symm.trans (by decide +kernel : numericMixedCheck b7329 = true), Bool.true_or]

private theorem pass7329 : (mixedCheck b7329 || distinguishes numericPairs b7329 || distinguishes (singletonReturnSignature [10,15]) b7329) = true := by
  rw [baseline7329, Bool.true_or]

def b7330 : Bucket := ([5469, 354, 1371], [[9, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7330 : b7330.2.all (fun w => decide (numericShortKey w = b7330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7330 : (mixedCheck b7330 || distinguishes numericPairs b7330) = true := by
  rw [show mixedCheck b7330 = true from (numericMixedCheck_eq b7330).symm.trans (by decide +kernel : numericMixedCheck b7330 = true), Bool.true_or]

private theorem pass7330 : (mixedCheck b7330 || distinguishes numericPairs b7330 || distinguishes (singletonReturnSignature [10,15]) b7330) = true := by
  rw [baseline7330, Bool.true_or]

def b7331 : Bucket := ([5471, 342, 1294], [[9, 7, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs7331 : b7331.2.all (fun w => decide (numericShortKey w = b7331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7331 : (mixedCheck b7331 || distinguishes numericPairs b7331) = true := by
  rw [show mixedCheck b7331 = true from (numericMixedCheck_eq b7331).symm.trans (by decide +kernel : numericMixedCheck b7331 = true), Bool.true_or]

private theorem pass7331 : (mixedCheck b7331 || distinguishes numericPairs b7331 || distinguishes (singletonReturnSignature [10,15]) b7331) = true := by
  rw [baseline7331, Bool.true_or]

def b7332 : Bucket := ([5472, 341, 1272], [[8, 7, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs7332 : b7332.2.all (fun w => decide (numericShortKey w = b7332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7332 : (mixedCheck b7332 || distinguishes numericPairs b7332) = true := by
  rw [show mixedCheck b7332 = true from (numericMixedCheck_eq b7332).symm.trans (by decide +kernel : numericMixedCheck b7332 = true), Bool.true_or]

private theorem pass7332 : (mixedCheck b7332 || distinguishes numericPairs b7332 || distinguishes (singletonReturnSignature [10,15]) b7332) = true := by
  rw [baseline7332, Bool.true_or]

def b7333 : Bucket := ([5474, 345, 1313], [[9, 7, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs7333 : b7333.2.all (fun w => decide (numericShortKey w = b7333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7333 : (mixedCheck b7333 || distinguishes numericPairs b7333) = true := by
  rw [show mixedCheck b7333 = true from (numericMixedCheck_eq b7333).symm.trans (by decide +kernel : numericMixedCheck b7333 = true), Bool.true_or]

private theorem pass7333 : (mixedCheck b7333 || distinguishes numericPairs b7333 || distinguishes (singletonReturnSignature [10,15]) b7333) = true := by
  rw [baseline7333, Bool.true_or]

def b7334 : Bucket := ([5480, 347, 1332], [[9, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7334 : b7334.2.all (fun w => decide (numericShortKey w = b7334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7334 : (mixedCheck b7334 || distinguishes numericPairs b7334) = true := by
  rw [show mixedCheck b7334 = true from (numericMixedCheck_eq b7334).symm.trans (by decide +kernel : numericMixedCheck b7334 = true), Bool.true_or]

private theorem pass7334 : (mixedCheck b7334 || distinguishes numericPairs b7334 || distinguishes (singletonReturnSignature [10,15]) b7334) = true := by
  rw [baseline7334, Bool.true_or]

def b7335 : Bucket := ([5486, 350, 1351], [[10, 6, 6, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7335 : b7335.2.all (fun w => decide (numericShortKey w = b7335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7335 : (mixedCheck b7335 || distinguishes numericPairs b7335) = true := by
  rw [show mixedCheck b7335 = true from (numericMixedCheck_eq b7335).symm.trans (by decide +kernel : numericMixedCheck b7335 = true), Bool.true_or]

private theorem pass7335 : (mixedCheck b7335 || distinguishes numericPairs b7335 || distinguishes (singletonReturnSignature [10,15]) b7335) = true := by
  rw [baseline7335, Bool.true_or]

def b7336 : Bucket := ([5486, 351, 1354], [[10, 6, 5, 4, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7336 : b7336.2.all (fun w => decide (numericShortKey w = b7336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7336 : (mixedCheck b7336 || distinguishes numericPairs b7336) = true := by
  rw [show mixedCheck b7336 = true from (numericMixedCheck_eq b7336).symm.trans (by decide +kernel : numericMixedCheck b7336 = true), Bool.true_or]

private theorem pass7336 : (mixedCheck b7336 || distinguishes numericPairs b7336 || distinguishes (singletonReturnSignature [10,15]) b7336) = true := by
  rw [baseline7336, Bool.true_or]

def b7337 : Bucket := ([5487, 352, 1365], [[9, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7337 : b7337.2.all (fun w => decide (numericShortKey w = b7337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7337 : (mixedCheck b7337 || distinguishes numericPairs b7337) = true := by
  rw [show mixedCheck b7337 = true from (numericMixedCheck_eq b7337).symm.trans (by decide +kernel : numericMixedCheck b7337 = true), Bool.true_or]

private theorem pass7337 : (mixedCheck b7337 || distinguishes numericPairs b7337 || distinguishes (singletonReturnSignature [10,15]) b7337) = true := by
  rw [baseline7337, Bool.true_or]

def b7338 : Bucket := ([5489, 342, 1295], [[9, 7, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs7338 : b7338.2.all (fun w => decide (numericShortKey w = b7338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7338 : (mixedCheck b7338 || distinguishes numericPairs b7338) = true := by
  rw [show mixedCheck b7338 = true from (numericMixedCheck_eq b7338).symm.trans (by decide +kernel : numericMixedCheck b7338 = true), Bool.true_or]

private theorem pass7338 : (mixedCheck b7338 || distinguishes numericPairs b7338 || distinguishes (singletonReturnSignature [10,15]) b7338) = true := by
  rw [baseline7338, Bool.true_or]

def b7339 : Bucket := ([5489, 361, 1420], [[10, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7339 : b7339.2.all (fun w => decide (numericShortKey w = b7339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7339 : (mixedCheck b7339 || distinguishes numericPairs b7339) = true := by
  rw [show mixedCheck b7339 = true from (numericMixedCheck_eq b7339).symm.trans (by decide +kernel : numericMixedCheck b7339 = true), Bool.true_or]

private theorem pass7339 : (mixedCheck b7339 || distinguishes numericPairs b7339 || distinguishes (singletonReturnSignature [10,15]) b7339) = true := by
  rw [baseline7339, Bool.true_or]

def b7340 : Bucket := ([5492, 348, 1337], [[9, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7340 : b7340.2.all (fun w => decide (numericShortKey w = b7340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7340 : (mixedCheck b7340 || distinguishes numericPairs b7340) = true := by
  rw [show mixedCheck b7340 = true from (numericMixedCheck_eq b7340).symm.trans (by decide +kernel : numericMixedCheck b7340 = true), Bool.true_or]

private theorem pass7340 : (mixedCheck b7340 || distinguishes numericPairs b7340 || distinguishes (singletonReturnSignature [10,15]) b7340) = true := by
  rw [baseline7340, Bool.true_or]

def b7341 : Bucket := ([5503, 356, 1383], [[10, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7341 : b7341.2.all (fun w => decide (numericShortKey w = b7341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7341 : (mixedCheck b7341 || distinguishes numericPairs b7341) = true := by
  rw [show mixedCheck b7341 = true from (numericMixedCheck_eq b7341).symm.trans (by decide +kernel : numericMixedCheck b7341 = true), Bool.true_or]

private theorem pass7341 : (mixedCheck b7341 || distinguishes numericPairs b7341 || distinguishes (singletonReturnSignature [10,15]) b7341) = true := by
  rw [baseline7341, Bool.true_or]

def b7342 : Bucket := ([5504, 354, 1368], [[9, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7342 : b7342.2.all (fun w => decide (numericShortKey w = b7342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7342 : (mixedCheck b7342 || distinguishes numericPairs b7342) = true := by
  rw [show mixedCheck b7342 = true from (numericMixedCheck_eq b7342).symm.trans (by decide +kernel : numericMixedCheck b7342 = true), Bool.true_or]

private theorem pass7342 : (mixedCheck b7342 || distinguishes numericPairs b7342 || distinguishes (singletonReturnSignature [10,15]) b7342) = true := by
  rw [baseline7342, Bool.true_or]

def b7343 : Bucket := ([5511, 346, 1328], [[10, 6, 5, 4, 4, 2, 1, 1, 1, 1], [10, 6, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs7343 : b7343.2.all (fun w => decide (numericShortKey w = b7343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7343 : (mixedCheck b7343 || distinguishes numericPairs b7343) = true := by
  rw [show mixedCheck b7343 = true from (numericMixedCheck_eq b7343).symm.trans (by decide +kernel : numericMixedCheck b7343 = true), Bool.true_or]

private theorem pass7343 : (mixedCheck b7343 || distinguishes numericPairs b7343 || distinguishes (singletonReturnSignature [10,15]) b7343) = true := by
  rw [baseline7343, Bool.true_or]

def b7344 : Bucket := ([5512, 352, 1352], [[9, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7344 : b7344.2.all (fun w => decide (numericShortKey w = b7344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7344 : (mixedCheck b7344 || distinguishes numericPairs b7344) = true := by
  rw [show mixedCheck b7344 = true from (numericMixedCheck_eq b7344).symm.trans (by decide +kernel : numericMixedCheck b7344 = true), Bool.true_or]

private theorem pass7344 : (mixedCheck b7344 || distinguishes numericPairs b7344 || distinguishes (singletonReturnSignature [10,15]) b7344) = true := by
  rw [baseline7344, Bool.true_or]

def b7345 : Bucket := ([5519, 347, 1323], [[9, 7, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs7345 : b7345.2.all (fun w => decide (numericShortKey w = b7345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7345 : (mixedCheck b7345 || distinguishes numericPairs b7345) = true := by
  rw [show mixedCheck b7345 = true from (numericMixedCheck_eq b7345).symm.trans (by decide +kernel : numericMixedCheck b7345 = true), Bool.true_or]

private theorem pass7345 : (mixedCheck b7345 || distinguishes numericPairs b7345 || distinguishes (singletonReturnSignature [10,15]) b7345) = true := by
  rw [baseline7345, Bool.true_or]

def b7346 : Bucket := ([5526, 359, 1417], [[10, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7346 : b7346.2.all (fun w => decide (numericShortKey w = b7346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7346 : (mixedCheck b7346 || distinguishes numericPairs b7346) = true := by
  rw [show mixedCheck b7346 = true from (numericMixedCheck_eq b7346).symm.trans (by decide +kernel : numericMixedCheck b7346 = true), Bool.true_or]

private theorem pass7346 : (mixedCheck b7346 || distinguishes numericPairs b7346 || distinguishes (singletonReturnSignature [10,15]) b7346) = true := by
  rw [baseline7346, Bool.true_or]

def b7347 : Bucket := ([5532, 346, 1317], [[9, 7, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7347 : b7347.2.all (fun w => decide (numericShortKey w = b7347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7347 : (mixedCheck b7347 || distinguishes numericPairs b7347) = true := by
  rw [show mixedCheck b7347 = true from (numericMixedCheck_eq b7347).symm.trans (by decide +kernel : numericMixedCheck b7347 = true), Bool.true_or]

private theorem pass7347 : (mixedCheck b7347 || distinguishes numericPairs b7347 || distinguishes (singletonReturnSignature [10,15]) b7347) = true := by
  rw [baseline7347, Bool.true_or]

def b7348 : Bucket := ([5534, 366, 1454], [[12, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7348 : b7348.2.all (fun w => decide (numericShortKey w = b7348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7348 : (mixedCheck b7348 || distinguishes numericPairs b7348) = true := by
  rw [show mixedCheck b7348 = true from (numericMixedCheck_eq b7348).symm.trans (by decide +kernel : numericMixedCheck b7348 = true), Bool.true_or]

private theorem pass7348 : (mixedCheck b7348 || distinguishes numericPairs b7348 || distinguishes (singletonReturnSignature [10,15]) b7348) = true := by
  rw [baseline7348, Bool.true_or]

def b7349 : Bucket := ([5539, 357, 1387], [[10, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7349 : b7349.2.all (fun w => decide (numericShortKey w = b7349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7349 : (mixedCheck b7349 || distinguishes numericPairs b7349) = true := by
  rw [show mixedCheck b7349 = true from (numericMixedCheck_eq b7349).symm.trans (by decide +kernel : numericMixedCheck b7349 = true), Bool.true_or]

private theorem pass7349 : (mixedCheck b7349 || distinguishes numericPairs b7349 || distinguishes (singletonReturnSignature [10,15]) b7349) = true := by
  rw [baseline7349, Bool.true_or]

def b7350 : Bucket := ([5543, 348, 1325], [[9, 8, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7350 : b7350.2.all (fun w => decide (numericShortKey w = b7350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7350 : (mixedCheck b7350 || distinguishes numericPairs b7350) = true := by
  rw [show mixedCheck b7350 = true from (numericMixedCheck_eq b7350).symm.trans (by decide +kernel : numericMixedCheck b7350 = true), Bool.true_or]

private theorem pass7350 : (mixedCheck b7350 || distinguishes numericPairs b7350 || distinguishes (singletonReturnSignature [10,15]) b7350) = true := by
  rw [baseline7350, Bool.true_or]

def b7351 : Bucket := ([5547, 354, 1375], [[10, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7351 : b7351.2.all (fun w => decide (numericShortKey w = b7351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7351 : (mixedCheck b7351 || distinguishes numericPairs b7351) = true := by
  rw [show mixedCheck b7351 = true from (numericMixedCheck_eq b7351).symm.trans (by decide +kernel : numericMixedCheck b7351 = true), Bool.true_or]

private theorem pass7351 : (mixedCheck b7351 || distinguishes numericPairs b7351 || distinguishes (singletonReturnSignature [10,15]) b7351) = true := by
  rw [baseline7351, Bool.true_or]

def b7352 : Bucket := ([5558, 346, 1320], [[9, 7, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs7352 : b7352.2.all (fun w => decide (numericShortKey w = b7352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7352 : (mixedCheck b7352 || distinguishes numericPairs b7352) = true := by
  rw [show mixedCheck b7352 = true from (numericMixedCheck_eq b7352).symm.trans (by decide +kernel : numericMixedCheck b7352 = true), Bool.true_or]

private theorem pass7352 : (mixedCheck b7352 || distinguishes numericPairs b7352 || distinguishes (singletonReturnSignature [10,15]) b7352) = true := by
  rw [baseline7352, Bool.true_or]

def b7353 : Bucket := ([5564, 342, 1298], [[9, 6, 5, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs7353 : b7353.2.all (fun w => decide (numericShortKey w = b7353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7353 : (mixedCheck b7353 || distinguishes numericPairs b7353) = true := by
  rw [show mixedCheck b7353 = true from (numericMixedCheck_eq b7353).symm.trans (by decide +kernel : numericMixedCheck b7353 = true), Bool.true_or]

private theorem pass7353 : (mixedCheck b7353 || distinguishes numericPairs b7353 || distinguishes (singletonReturnSignature [10,15]) b7353) = true := by
  rw [baseline7353, Bool.true_or]

def b7354 : Bucket := ([5566, 344, 1310], [[9, 7, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs7354 : b7354.2.all (fun w => decide (numericShortKey w = b7354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7354 : (mixedCheck b7354 || distinguishes numericPairs b7354) = true := by
  rw [show mixedCheck b7354 = true from (numericMixedCheck_eq b7354).symm.trans (by decide +kernel : numericMixedCheck b7354 = true), Bool.true_or]

private theorem pass7354 : (mixedCheck b7354 || distinguishes numericPairs b7354 || distinguishes (singletonReturnSignature [10,15]) b7354) = true := by
  rw [baseline7354, Bool.true_or]

def b7355 : Bucket := ([5574, 351, 1355], [[10, 7, 4, 3, 3, 3, 2, 1, 1, 1], [10, 7, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7355 : b7355.2.all (fun w => decide (numericShortKey w = b7355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7355 : (mixedCheck b7355 || distinguishes numericPairs b7355) = true := by
  rw [show mixedCheck b7355 = true from (numericMixedCheck_eq b7355).symm.trans (by decide +kernel : numericMixedCheck b7355 = true), Bool.true_or]

private theorem pass7355 : (mixedCheck b7355 || distinguishes numericPairs b7355 || distinguishes (singletonReturnSignature [10,15]) b7355) = true := by
  rw [baseline7355, Bool.true_or]

def b7356 : Bucket := ([5579, 354, 1379], [[9, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7356 : b7356.2.all (fun w => decide (numericShortKey w = b7356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7356 : (mixedCheck b7356 || distinguishes numericPairs b7356) = true := by
  rw [show mixedCheck b7356 = true from (numericMixedCheck_eq b7356).symm.trans (by decide +kernel : numericMixedCheck b7356 = true), Bool.true_or]

private theorem pass7356 : (mixedCheck b7356 || distinguishes numericPairs b7356 || distinguishes (singletonReturnSignature [10,15]) b7356) = true := by
  rw [baseline7356, Bool.true_or]

def b7357 : Bucket := ([5579, 360, 1426], [[11, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7357 : b7357.2.all (fun w => decide (numericShortKey w = b7357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7357 : (mixedCheck b7357 || distinguishes numericPairs b7357) = true := by
  rw [show mixedCheck b7357 = true from (numericMixedCheck_eq b7357).symm.trans (by decide +kernel : numericMixedCheck b7357 = true), Bool.true_or]

private theorem pass7357 : (mixedCheck b7357 || distinguishes numericPairs b7357 || distinguishes (singletonReturnSignature [10,15]) b7357) = true := by
  rw [baseline7357, Bool.true_or]

def b7358 : Bucket := ([5582, 358, 1407], [[10, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7358 : b7358.2.all (fun w => decide (numericShortKey w = b7358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7358 : (mixedCheck b7358 || distinguishes numericPairs b7358) = true := by
  rw [show mixedCheck b7358 = true from (numericMixedCheck_eq b7358).symm.trans (by decide +kernel : numericMixedCheck b7358 = true), Bool.true_or]

private theorem pass7358 : (mixedCheck b7358 || distinguishes numericPairs b7358 || distinguishes (singletonReturnSignature [10,15]) b7358) = true := by
  rw [baseline7358, Bool.true_or]

def b7359 : Bucket := ([5589, 342, 1295], [[8, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7359 : b7359.2.all (fun w => decide (numericShortKey w = b7359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7359 : (mixedCheck b7359 || distinguishes numericPairs b7359) = true := by
  rw [show mixedCheck b7359 = true from (numericMixedCheck_eq b7359).symm.trans (by decide +kernel : numericMixedCheck b7359 = true), Bool.true_or]

private theorem pass7359 : (mixedCheck b7359 || distinguishes numericPairs b7359 || distinguishes (singletonReturnSignature [10,15]) b7359) = true := by
  rw [baseline7359, Bool.true_or]

def b7360 : Bucket := ([5590, 349, 1349], [[9, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7360 : b7360.2.all (fun w => decide (numericShortKey w = b7360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7360 : (mixedCheck b7360 || distinguishes numericPairs b7360) = true := by
  rw [show mixedCheck b7360 = true from (numericMixedCheck_eq b7360).symm.trans (by decide +kernel : numericMixedCheck b7360 = true), Bool.true_or]

private theorem pass7360 : (mixedCheck b7360 || distinguishes numericPairs b7360 || distinguishes (singletonReturnSignature [10,15]) b7360) = true := by
  rw [baseline7360, Bool.true_or]

def b7361 : Bucket := ([5591, 342, 1301], [[9, 6, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs7361 : b7361.2.all (fun w => decide (numericShortKey w = b7361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7361 : (mixedCheck b7361 || distinguishes numericPairs b7361) = true := by
  rw [show mixedCheck b7361 = true from (numericMixedCheck_eq b7361).symm.trans (by decide +kernel : numericMixedCheck b7361 = true), Bool.true_or]

private theorem pass7361 : (mixedCheck b7361 || distinguishes numericPairs b7361 || distinguishes (singletonReturnSignature [10,15]) b7361) = true := by
  rw [baseline7361, Bool.true_or]

def b7362 : Bucket := ([5601, 359, 1413], [[10, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7362 : b7362.2.all (fun w => decide (numericShortKey w = b7362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7362 : (mixedCheck b7362 || distinguishes numericPairs b7362) = true := by
  rw [show mixedCheck b7362 = true from (numericMixedCheck_eq b7362).symm.trans (by decide +kernel : numericMixedCheck b7362 = true), Bool.true_or]

private theorem pass7362 : (mixedCheck b7362 || distinguishes numericPairs b7362 || distinguishes (singletonReturnSignature [10,15]) b7362) = true := by
  rw [baseline7362, Bool.true_or]

def b7363 : Bucket := ([5601, 360, 1416], [[11, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7363 : b7363.2.all (fun w => decide (numericShortKey w = b7363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7363 : (mixedCheck b7363 || distinguishes numericPairs b7363) = true := by
  rw [show mixedCheck b7363 = true from (numericMixedCheck_eq b7363).symm.trans (by decide +kernel : numericMixedCheck b7363 = true), Bool.true_or]

private theorem pass7363 : (mixedCheck b7363 || distinguishes numericPairs b7363 || distinguishes (singletonReturnSignature [10,15]) b7363) = true := by
  rw [baseline7363, Bool.true_or]

def b7364 : Bucket := ([5602, 362, 1432], [[10, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7364 : b7364.2.all (fun w => decide (numericShortKey w = b7364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7364 : (mixedCheck b7364 || distinguishes numericPairs b7364) = true := by
  rw [show mixedCheck b7364 = true from (numericMixedCheck_eq b7364).symm.trans (by decide +kernel : numericMixedCheck b7364 = true), Bool.true_or]

private theorem pass7364 : (mixedCheck b7364 || distinguishes numericPairs b7364 || distinguishes (singletonReturnSignature [10,15]) b7364) = true := by
  rw [baseline7364, Bool.true_or]

def b7365 : Bucket := ([5605, 348, 1345], [[9, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7365 : b7365.2.all (fun w => decide (numericShortKey w = b7365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7365 : (mixedCheck b7365 || distinguishes numericPairs b7365) = true := by
  rw [show mixedCheck b7365 = true from (numericMixedCheck_eq b7365).symm.trans (by decide +kernel : numericMixedCheck b7365 = true), Bool.true_or]

private theorem pass7365 : (mixedCheck b7365 || distinguishes numericPairs b7365 || distinguishes (singletonReturnSignature [10,15]) b7365) = true := by
  rw [baseline7365, Bool.true_or]

def b7366 : Bucket := ([5609, 355, 1380], [[9, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7366 : b7366.2.all (fun w => decide (numericShortKey w = b7366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7366 : (mixedCheck b7366 || distinguishes numericPairs b7366) = true := by
  rw [show mixedCheck b7366 = true from (numericMixedCheck_eq b7366).symm.trans (by decide +kernel : numericMixedCheck b7366 = true), Bool.true_or]

private theorem pass7366 : (mixedCheck b7366 || distinguishes numericPairs b7366 || distinguishes (singletonReturnSignature [10,15]) b7366) = true := by
  rw [baseline7366, Bool.true_or]

def b7367 : Bucket := ([5610, 357, 1393], [[10, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7367 : b7367.2.all (fun w => decide (numericShortKey w = b7367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7367 : (mixedCheck b7367 || distinguishes numericPairs b7367) = true := by
  rw [show mixedCheck b7367 = true from (numericMixedCheck_eq b7367).symm.trans (by decide +kernel : numericMixedCheck b7367 = true), Bool.true_or]

private theorem pass7367 : (mixedCheck b7367 || distinguishes numericPairs b7367 || distinguishes (singletonReturnSignature [10,15]) b7367) = true := by
  rw [baseline7367, Bool.true_or]

def b7368 : Bucket := ([5610, 357, 1405], [[10, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7368 : b7368.2.all (fun w => decide (numericShortKey w = b7368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7368 : (mixedCheck b7368 || distinguishes numericPairs b7368) = true := by
  rw [show mixedCheck b7368 = true from (numericMixedCheck_eq b7368).symm.trans (by decide +kernel : numericMixedCheck b7368 = true), Bool.true_or]

private theorem pass7368 : (mixedCheck b7368 || distinguishes numericPairs b7368 || distinguishes (singletonReturnSignature [10,15]) b7368) = true := by
  rw [baseline7368, Bool.true_or]

def b7369 : Bucket := ([5610, 358, 1411], [[10, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7369 : b7369.2.all (fun w => decide (numericShortKey w = b7369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7369 : (mixedCheck b7369 || distinguishes numericPairs b7369) = true := by
  rw [show mixedCheck b7369 = true from (numericMixedCheck_eq b7369).symm.trans (by decide +kernel : numericMixedCheck b7369 = true), Bool.true_or]

private theorem pass7369 : (mixedCheck b7369 || distinguishes numericPairs b7369 || distinguishes (singletonReturnSignature [10,15]) b7369) = true := by
  rw [baseline7369, Bool.true_or]

def b7370 : Bucket := ([5612, 342, 1284], [[9, 7, 5, 4, 3, 2, 2, 2, 1], [9, 8, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs7370 : b7370.2.all (fun w => decide (numericShortKey w = b7370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7370 : (mixedCheck b7370 || distinguishes numericPairs b7370) = true := by
  rw [show mixedCheck b7370 = true from (numericMixedCheck_eq b7370).symm.trans (by decide +kernel : numericMixedCheck b7370 = true), Bool.true_or]

private theorem pass7370 : (mixedCheck b7370 || distinguishes numericPairs b7370 || distinguishes (singletonReturnSignature [10,15]) b7370) = true := by
  rw [baseline7370, Bool.true_or]

def b7371 : Bucket := ([5612, 348, 1345], [[10, 6, 5, 4, 3, 3, 1, 1, 1, 1], [10, 6, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7371 : b7371.2.all (fun w => decide (numericShortKey w = b7371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7371 : (mixedCheck b7371 || distinguishes numericPairs b7371) = true := by
  rw [show mixedCheck b7371 = true from (numericMixedCheck_eq b7371).symm.trans (by decide +kernel : numericMixedCheck b7371 = true), Bool.true_or]

private theorem pass7371 : (mixedCheck b7371 || distinguishes numericPairs b7371 || distinguishes (singletonReturnSignature [10,15]) b7371) = true := by
  rw [baseline7371, Bool.true_or]

def b7372 : Bucket := ([5621, 356, 1392], [[10, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7372 : b7372.2.all (fun w => decide (numericShortKey w = b7372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7372 : (mixedCheck b7372 || distinguishes numericPairs b7372) = true := by
  rw [show mixedCheck b7372 = true from (numericMixedCheck_eq b7372).symm.trans (by decide +kernel : numericMixedCheck b7372 = true), Bool.true_or]

private theorem pass7372 : (mixedCheck b7372 || distinguishes numericPairs b7372 || distinguishes (singletonReturnSignature [10,15]) b7372) = true := by
  rw [baseline7372, Bool.true_or]

def b7373 : Bucket := ([5625, 353, 1364], [[10, 7, 5, 3, 2, 2, 2, 2, 1, 1], [10, 8, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7373 : b7373.2.all (fun w => decide (numericShortKey w = b7373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7373 : (mixedCheck b7373 || distinguishes numericPairs b7373) = true := by
  rw [show mixedCheck b7373 = true from (numericMixedCheck_eq b7373).symm.trans (by decide +kernel : numericMixedCheck b7373 = true), Bool.true_or]

private theorem pass7373 : (mixedCheck b7373 || distinguishes numericPairs b7373 || distinguishes (singletonReturnSignature [10,15]) b7373) = true := by
  rw [baseline7373, Bool.true_or]

def b7374 : Bucket := ([5630, 352, 1360], [[9, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7374 : b7374.2.all (fun w => decide (numericShortKey w = b7374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7374 : (mixedCheck b7374 || distinguishes numericPairs b7374) = true := by
  rw [show mixedCheck b7374 = true from (numericMixedCheck_eq b7374).symm.trans (by decide +kernel : numericMixedCheck b7374 = true), Bool.true_or]

private theorem pass7374 : (mixedCheck b7374 || distinguishes numericPairs b7374 || distinguishes (singletonReturnSignature [10,15]) b7374) = true := by
  rw [baseline7374, Bool.true_or]

def b7375 : Bucket := ([5638, 349, 1351], [[10, 6, 4, 4, 3, 3, 2, 1, 1, 1], [10, 7, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7375 : b7375.2.all (fun w => decide (numericShortKey w = b7375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7375 : (mixedCheck b7375 || distinguishes numericPairs b7375) = true := by
  rw [show mixedCheck b7375 = true from (numericMixedCheck_eq b7375).symm.trans (by decide +kernel : numericMixedCheck b7375 = true), Bool.true_or]

private theorem pass7375 : (mixedCheck b7375 || distinguishes numericPairs b7375 || distinguishes (singletonReturnSignature [10,15]) b7375) = true := by
  rw [baseline7375, Bool.true_or]

def b7376 : Bucket := ([5639, 357, 1400], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7376 : b7376.2.all (fun w => decide (numericShortKey w = b7376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7376 : (mixedCheck b7376 || distinguishes numericPairs b7376) = true := by
  rw [show mixedCheck b7376 = true from (numericMixedCheck_eq b7376).symm.trans (by decide +kernel : numericMixedCheck b7376 = true), Bool.true_or]

private theorem pass7376 : (mixedCheck b7376 || distinguishes numericPairs b7376 || distinguishes (singletonReturnSignature [10,15]) b7376) = true := by
  rw [baseline7376, Bool.true_or]

def b7377 : Bucket := ([5642, 356, 1386], [[9, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7377 : b7377.2.all (fun w => decide (numericShortKey w = b7377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7377 : (mixedCheck b7377 || distinguishes numericPairs b7377) = true := by
  rw [show mixedCheck b7377 = true from (numericMixedCheck_eq b7377).symm.trans (by decide +kernel : numericMixedCheck b7377 = true), Bool.true_or]

private theorem pass7377 : (mixedCheck b7377 || distinguishes numericPairs b7377 || distinguishes (singletonReturnSignature [10,15]) b7377) = true := by
  rw [baseline7377, Bool.true_or]

def b7378 : Bucket := ([5645, 363, 1442], [[11, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7378 : b7378.2.all (fun w => decide (numericShortKey w = b7378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7378 : (mixedCheck b7378 || distinguishes numericPairs b7378) = true := by
  rw [show mixedCheck b7378 = true from (numericMixedCheck_eq b7378).symm.trans (by decide +kernel : numericMixedCheck b7378 = true), Bool.true_or]

private theorem pass7378 : (mixedCheck b7378 || distinguishes numericPairs b7378 || distinguishes (singletonReturnSignature [10,15]) b7378) = true := by
  rw [baseline7378, Bool.true_or]

def b7379 : Bucket := ([5646, 350, 1357], [[10, 6, 5, 3, 3, 3, 2, 1, 1, 1], [10, 7, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7379 : b7379.2.all (fun w => decide (numericShortKey w = b7379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7379 : (mixedCheck b7379 || distinguishes numericPairs b7379) = true := by
  rw [show mixedCheck b7379 = true from (numericMixedCheck_eq b7379).symm.trans (by decide +kernel : numericMixedCheck b7379 = true), Bool.true_or]

private theorem pass7379 : (mixedCheck b7379 || distinguishes numericPairs b7379 || distinguishes (singletonReturnSignature [10,15]) b7379) = true := by
  rw [baseline7379, Bool.true_or]

def b7380 : Bucket := ([5646, 354, 1385], [[10, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7380 : b7380.2.all (fun w => decide (numericShortKey w = b7380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7380 : (mixedCheck b7380 || distinguishes numericPairs b7380) = true := by
  rw [show mixedCheck b7380 = true from (numericMixedCheck_eq b7380).symm.trans (by decide +kernel : numericMixedCheck b7380 = true), Bool.true_or]

private theorem pass7380 : (mixedCheck b7380 || distinguishes numericPairs b7380 || distinguishes (singletonReturnSignature [10,15]) b7380) = true := by
  rw [baseline7380, Bool.true_or]

def b7381 : Bucket := ([5647, 344, 1312], [[9, 6, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs7381 : b7381.2.all (fun w => decide (numericShortKey w = b7381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7381 : (mixedCheck b7381 || distinguishes numericPairs b7381) = true := by
  rw [show mixedCheck b7381 = true from (numericMixedCheck_eq b7381).symm.trans (by decide +kernel : numericMixedCheck b7381 = true), Bool.true_or]

private theorem pass7381 : (mixedCheck b7381 || distinguishes numericPairs b7381 || distinguishes (singletonReturnSignature [10,15]) b7381) = true := by
  rw [baseline7381, Bool.true_or]

def b7382 : Bucket := ([5656, 363, 1444], [[11, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7382 : b7382.2.all (fun w => decide (numericShortKey w = b7382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7382 : (mixedCheck b7382 || distinguishes numericPairs b7382) = true := by
  rw [show mixedCheck b7382 = true from (numericMixedCheck_eq b7382).symm.trans (by decide +kernel : numericMixedCheck b7382 = true), Bool.true_or]

private theorem pass7382 : (mixedCheck b7382 || distinguishes numericPairs b7382 || distinguishes (singletonReturnSignature [10,15]) b7382) = true := by
  rw [baseline7382, Bool.true_or]

def b7383 : Bucket := ([5657, 346, 1319], [[9, 8, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7383 : b7383.2.all (fun w => decide (numericShortKey w = b7383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7383 : (mixedCheck b7383 || distinguishes numericPairs b7383) = true := by
  rw [show mixedCheck b7383 = true from (numericMixedCheck_eq b7383).symm.trans (by decide +kernel : numericMixedCheck b7383 = true), Bool.true_or]

private theorem pass7383 : (mixedCheck b7383 || distinguishes numericPairs b7383 || distinguishes (singletonReturnSignature [10,15]) b7383) = true := by
  rw [baseline7383, Bool.true_or]

def b7384 : Bucket := ([5657, 348, 1331], [[9, 7, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7384 : b7384.2.all (fun w => decide (numericShortKey w = b7384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7384 : (mixedCheck b7384 || distinguishes numericPairs b7384) = true := by
  rw [show mixedCheck b7384 = true from (numericMixedCheck_eq b7384).symm.trans (by decide +kernel : numericMixedCheck b7384 = true), Bool.true_or]

private theorem pass7384 : (mixedCheck b7384 || distinguishes numericPairs b7384 || distinguishes (singletonReturnSignature [10,15]) b7384) = true := by
  rw [baseline7384, Bool.true_or]

def b7385 : Bucket := ([5667, 356, 1389], [[10, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7385 : b7385.2.all (fun w => decide (numericShortKey w = b7385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7385 : (mixedCheck b7385 || distinguishes numericPairs b7385) = true := by
  rw [show mixedCheck b7385 = true from (numericMixedCheck_eq b7385).symm.trans (by decide +kernel : numericMixedCheck b7385 = true), Bool.true_or]

private theorem pass7385 : (mixedCheck b7385 || distinguishes numericPairs b7385 || distinguishes (singletonReturnSignature [10,15]) b7385) = true := by
  rw [baseline7385, Bool.true_or]

def b7386 : Bucket := ([5669, 344, 1307], [[8, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7386 : b7386.2.all (fun w => decide (numericShortKey w = b7386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7386 : (mixedCheck b7386 || distinguishes numericPairs b7386) = true := by
  rw [show mixedCheck b7386 = true from (numericMixedCheck_eq b7386).symm.trans (by decide +kernel : numericMixedCheck b7386 = true), Bool.true_or]

private theorem pass7386 : (mixedCheck b7386 || distinguishes numericPairs b7386 || distinguishes (singletonReturnSignature [10,15]) b7386) = true := by
  rw [baseline7386, Bool.true_or]

def b7387 : Bucket := ([5672, 360, 1421], [[10, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7387 : b7387.2.all (fun w => decide (numericShortKey w = b7387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7387 : (mixedCheck b7387 || distinguishes numericPairs b7387) = true := by
  rw [show mixedCheck b7387 = true from (numericMixedCheck_eq b7387).symm.trans (by decide +kernel : numericMixedCheck b7387 = true), Bool.true_or]

private theorem pass7387 : (mixedCheck b7387 || distinguishes numericPairs b7387 || distinguishes (singletonReturnSignature [10,15]) b7387) = true := by
  rw [baseline7387, Bool.true_or]

def b7388 : Bucket := ([5689, 351, 1362], [[10, 6, 4, 4, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7388 : b7388.2.all (fun w => decide (numericShortKey w = b7388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7388 : (mixedCheck b7388 || distinguishes numericPairs b7388) = true := by
  rw [show mixedCheck b7388 = true from (numericMixedCheck_eq b7388).symm.trans (by decide +kernel : numericMixedCheck b7388 = true), Bool.true_or]

private theorem pass7388 : (mixedCheck b7388 || distinguishes numericPairs b7388 || distinguishes (singletonReturnSignature [10,15]) b7388) = true := by
  rw [baseline7388, Bool.true_or]

def b7389 : Bucket := ([5691, 340, 1279], [[9, 7, 5, 4, 3, 3, 2, 1, 1], [9, 7, 6, 4, 3, 2, 2, 1, 1]])

private theorem hs7389 : b7389.2.all (fun w => decide (numericShortKey w = b7389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7389 : (mixedCheck b7389 || distinguishes numericPairs b7389) = true := by
  rw [show mixedCheck b7389 = true from (numericMixedCheck_eq b7389).symm.trans (by decide +kernel : numericMixedCheck b7389 = true), Bool.true_or]

private theorem pass7389 : (mixedCheck b7389 || distinguishes numericPairs b7389 || distinguishes (singletonReturnSignature [10,15]) b7389) = true := by
  rw [baseline7389, Bool.true_or]

def b7390 : Bucket := ([5691, 353, 1368], [[10, 7, 4, 3, 3, 2, 2, 2, 1, 1], [10, 8, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7390 : b7390.2.all (fun w => decide (numericShortKey w = b7390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7390 : (mixedCheck b7390 || distinguishes numericPairs b7390) = true := by
  rw [show mixedCheck b7390 = true from (numericMixedCheck_eq b7390).symm.trans (by decide +kernel : numericMixedCheck b7390 = true), Bool.true_or]

private theorem pass7390 : (mixedCheck b7390 || distinguishes numericPairs b7390 || distinguishes (singletonReturnSignature [10,15]) b7390) = true := by
  rw [baseline7390, Bool.true_or]

def b7391 : Bucket := ([5696, 364, 1448], [[11, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7391 : b7391.2.all (fun w => decide (numericShortKey w = b7391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7391 : (mixedCheck b7391 || distinguishes numericPairs b7391) = true := by
  rw [show mixedCheck b7391 = true from (numericMixedCheck_eq b7391).symm.trans (by decide +kernel : numericMixedCheck b7391 = true), Bool.true_or]

private theorem pass7391 : (mixedCheck b7391 || distinguishes numericPairs b7391 || distinguishes (singletonReturnSignature [10,15]) b7391) = true := by
  rw [baseline7391, Bool.true_or]

def b7392 : Bucket := ([5700, 359, 1423], [[11, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1], [11, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7392 : b7392.2.all (fun w => decide (numericShortKey w = b7392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7392 : (mixedCheck b7392 || distinguishes numericPairs b7392) = true := by
  rw [show mixedCheck b7392 = true from (numericMixedCheck_eq b7392).symm.trans (by decide +kernel : numericMixedCheck b7392 = true), Bool.true_or]

private theorem pass7392 : (mixedCheck b7392 || distinguishes numericPairs b7392 || distinguishes (singletonReturnSignature [10,15]) b7392) = true := by
  rw [baseline7392, Bool.true_or]

def b7393 : Bucket := ([5705, 356, 1392], [[9, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7393 : b7393.2.all (fun w => decide (numericShortKey w = b7393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7393 : (mixedCheck b7393 || distinguishes numericPairs b7393) = true := by
  rw [show mixedCheck b7393 = true from (numericMixedCheck_eq b7393).symm.trans (by decide +kernel : numericMixedCheck b7393 = true), Bool.true_or]

private theorem pass7393 : (mixedCheck b7393 || distinguishes numericPairs b7393 || distinguishes (singletonReturnSignature [10,15]) b7393) = true := by
  rw [baseline7393, Bool.true_or]

def b7394 : Bucket := ([5708, 348, 1335], [[8, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7394 : b7394.2.all (fun w => decide (numericShortKey w = b7394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7394 : (mixedCheck b7394 || distinguishes numericPairs b7394) = true := by
  rw [show mixedCheck b7394 = true from (numericMixedCheck_eq b7394).symm.trans (by decide +kernel : numericMixedCheck b7394 = true), Bool.true_or]

private theorem pass7394 : (mixedCheck b7394 || distinguishes numericPairs b7394 || distinguishes (singletonReturnSignature [10,15]) b7394) = true := by
  rw [baseline7394, Bool.true_or]

def b7395 : Bucket := ([5711, 354, 1385], [[9, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7395 : b7395.2.all (fun w => decide (numericShortKey w = b7395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7395 : (mixedCheck b7395 || distinguishes numericPairs b7395) = true := by
  rw [show mixedCheck b7395 = true from (numericMixedCheck_eq b7395).symm.trans (by decide +kernel : numericMixedCheck b7395 = true), Bool.true_or]

private theorem pass7395 : (mixedCheck b7395 || distinguishes numericPairs b7395 || distinguishes (singletonReturnSignature [10,15]) b7395) = true := by
  rw [baseline7395, Bool.true_or]

def b7396 : Bucket := ([5711, 359, 1420], [[10, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7396 : b7396.2.all (fun w => decide (numericShortKey w = b7396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7396 : (mixedCheck b7396 || distinguishes numericPairs b7396) = true := by
  rw [show mixedCheck b7396 = true from (numericMixedCheck_eq b7396).symm.trans (by decide +kernel : numericMixedCheck b7396 = true), Bool.true_or]

private theorem pass7396 : (mixedCheck b7396 || distinguishes numericPairs b7396 || distinguishes (singletonReturnSignature [10,15]) b7396) = true := by
  rw [baseline7396, Bool.true_or]

def b7397 : Bucket := ([5713, 346, 1319], [[8, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7397 : b7397.2.all (fun w => decide (numericShortKey w = b7397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7397 : (mixedCheck b7397 || distinguishes numericPairs b7397) = true := by
  rw [show mixedCheck b7397 = true from (numericMixedCheck_eq b7397).symm.trans (by decide +kernel : numericMixedCheck b7397 = true), Bool.true_or]

private theorem pass7397 : (mixedCheck b7397 || distinguishes numericPairs b7397 || distinguishes (singletonReturnSignature [10,15]) b7397) = true := by
  rw [baseline7397, Bool.true_or]

def b7398 : Bucket := ([5717, 350, 1359], [[9, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7398 : b7398.2.all (fun w => decide (numericShortKey w = b7398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7398 : (mixedCheck b7398 || distinguishes numericPairs b7398) = true := by
  rw [show mixedCheck b7398 = true from (numericMixedCheck_eq b7398).symm.trans (by decide +kernel : numericMixedCheck b7398 = true), Bool.true_or]

private theorem pass7398 : (mixedCheck b7398 || distinguishes numericPairs b7398 || distinguishes (singletonReturnSignature [10,15]) b7398) = true := by
  rw [baseline7398, Bool.true_or]

def b7399 : Bucket := ([5720, 352, 1368], [[9, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7399 : b7399.2.all (fun w => decide (numericShortKey w = b7399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7399 : (mixedCheck b7399 || distinguishes numericPairs b7399) = true := by
  rw [show mixedCheck b7399 = true from (numericMixedCheck_eq b7399).symm.trans (by decide +kernel : numericMixedCheck b7399 = true), Bool.true_or]

private theorem pass7399 : (mixedCheck b7399 || distinguishes numericPairs b7399 || distinguishes (singletonReturnSignature [10,15]) b7399) = true := by
  rw [baseline7399, Bool.true_or]

def b7400 : Bucket := ([5729, 344, 1313], [[9, 7, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7400 : b7400.2.all (fun w => decide (numericShortKey w = b7400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7400 : (mixedCheck b7400 || distinguishes numericPairs b7400) = true := by
  rw [show mixedCheck b7400 = true from (numericMixedCheck_eq b7400).symm.trans (by decide +kernel : numericMixedCheck b7400 = true), Bool.true_or]

private theorem pass7400 : (mixedCheck b7400 || distinguishes numericPairs b7400 || distinguishes (singletonReturnSignature [10,15]) b7400) = true := by
  rw [baseline7400, Bool.true_or]

def b7401 : Bucket := ([5743, 364, 1453], [[11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7401 : b7401.2.all (fun w => decide (numericShortKey w = b7401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7401 : (mixedCheck b7401 || distinguishes numericPairs b7401) = true := by
  rw [show mixedCheck b7401 = true from (numericMixedCheck_eq b7401).symm.trans (by decide +kernel : numericMixedCheck b7401 = true), Bool.true_or]

private theorem pass7401 : (mixedCheck b7401 || distinguishes numericPairs b7401 || distinguishes (singletonReturnSignature [10,15]) b7401) = true := by
  rw [baseline7401, Bool.true_or]

def b7402 : Bucket := ([5747, 356, 1403], [[10, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7402 : b7402.2.all (fun w => decide (numericShortKey w = b7402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7402 : (mixedCheck b7402 || distinguishes numericPairs b7402) = true := by
  rw [show mixedCheck b7402 = true from (numericMixedCheck_eq b7402).symm.trans (by decide +kernel : numericMixedCheck b7402 = true), Bool.true_or]

private theorem pass7402 : (mixedCheck b7402 || distinguishes numericPairs b7402 || distinguishes (singletonReturnSignature [10,15]) b7402) = true := by
  rw [baseline7402, Bool.true_or]

def b7403 : Bucket := ([5750, 361, 1429], [[10, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7403 : b7403.2.all (fun w => decide (numericShortKey w = b7403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7403 : (mixedCheck b7403 || distinguishes numericPairs b7403) = true := by
  rw [show mixedCheck b7403 = true from (numericMixedCheck_eq b7403).symm.trans (by decide +kernel : numericMixedCheck b7403 = true), Bool.true_or]

private theorem pass7403 : (mixedCheck b7403 || distinguishes numericPairs b7403 || distinguishes (singletonReturnSignature [10,15]) b7403) = true := by
  rw [baseline7403, Bool.true_or]

def b7404 : Bucket := ([5751, 352, 1369], [[10, 6, 5, 3, 3, 2, 2, 2, 1, 1], [10, 8, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7404 : b7404.2.all (fun w => decide (numericShortKey w = b7404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7404 : (mixedCheck b7404 || distinguishes numericPairs b7404) = true := by
  rw [show mixedCheck b7404 = true from (numericMixedCheck_eq b7404).symm.trans (by decide +kernel : numericMixedCheck b7404 = true), Bool.true_or]

private theorem pass7404 : (mixedCheck b7404 || distinguishes numericPairs b7404 || distinguishes (singletonReturnSignature [10,15]) b7404) = true := by
  rw [baseline7404, Bool.true_or]

def b7405 : Bucket := ([5753, 353, 1375], [[9, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7405 : b7405.2.all (fun w => decide (numericShortKey w = b7405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7405 : (mixedCheck b7405 || distinguishes numericPairs b7405) = true := by
  rw [show mixedCheck b7405 = true from (numericMixedCheck_eq b7405).symm.trans (by decide +kernel : numericMixedCheck b7405 = true), Bool.true_or]

private theorem pass7405 : (mixedCheck b7405 || distinguishes numericPairs b7405 || distinguishes (singletonReturnSignature [10,15]) b7405) = true := by
  rw [baseline7405, Bool.true_or]

def b7406 : Bucket := ([5756, 351, 1364], [[9, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7406 : b7406.2.all (fun w => decide (numericShortKey w = b7406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7406 : (mixedCheck b7406 || distinguishes numericPairs b7406) = true := by
  rw [show mixedCheck b7406 = true from (numericMixedCheck_eq b7406).symm.trans (by decide +kernel : numericMixedCheck b7406 = true), Bool.true_or]

private theorem pass7406 : (mixedCheck b7406 || distinguishes numericPairs b7406 || distinguishes (singletonReturnSignature [10,15]) b7406) = true := by
  rw [baseline7406, Bool.true_or]

def b7407 : Bucket := ([5756, 360, 1427], [[10, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7407 : b7407.2.all (fun w => decide (numericShortKey w = b7407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7407 : (mixedCheck b7407 || distinguishes numericPairs b7407) = true := by
  rw [show mixedCheck b7407 = true from (numericMixedCheck_eq b7407).symm.trans (by decide +kernel : numericMixedCheck b7407 = true), Bool.true_or]

private theorem pass7407 : (mixedCheck b7407 || distinguishes numericPairs b7407 || distinguishes (singletonReturnSignature [10,15]) b7407) = true := by
  rw [baseline7407, Bool.true_or]

def b7408 : Bucket := ([5762, 360, 1421], [[10, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7408 : b7408.2.all (fun w => decide (numericShortKey w = b7408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7408 : (mixedCheck b7408 || distinguishes numericPairs b7408) = true := by
  rw [show mixedCheck b7408 = true from (numericMixedCheck_eq b7408).symm.trans (by decide +kernel : numericMixedCheck b7408 = true), Bool.true_or]

private theorem pass7408 : (mixedCheck b7408 || distinguishes numericPairs b7408 || distinguishes (singletonReturnSignature [10,15]) b7408) = true := by
  rw [baseline7408, Bool.true_or]

def b7409 : Bucket := ([5771, 354, 1389], [[9, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7409 : b7409.2.all (fun w => decide (numericShortKey w = b7409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7409 : (mixedCheck b7409 || distinguishes numericPairs b7409) = true := by
  rw [show mixedCheck b7409 = true from (numericMixedCheck_eq b7409).symm.trans (by decide +kernel : numericMixedCheck b7409 = true), Bool.true_or]

private theorem pass7409 : (mixedCheck b7409 || distinguishes numericPairs b7409 || distinguishes (singletonReturnSignature [10,15]) b7409) = true := by
  rw [baseline7409, Bool.true_or]

def b7410 : Bucket := ([5774, 352, 1372], [[9, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7410 : b7410.2.all (fun w => decide (numericShortKey w = b7410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7410 : (mixedCheck b7410 || distinguishes numericPairs b7410) = true := by
  rw [show mixedCheck b7410 = true from (numericMixedCheck_eq b7410).symm.trans (by decide +kernel : numericMixedCheck b7410 = true), Bool.true_or]

private theorem pass7410 : (mixedCheck b7410 || distinguishes numericPairs b7410 || distinguishes (singletonReturnSignature [10,15]) b7410) = true := by
  rw [baseline7410, Bool.true_or]

def b7411 : Bucket := ([5795, 356, 1406], [[10, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7411 : b7411.2.all (fun w => decide (numericShortKey w = b7411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7411 : (mixedCheck b7411 || distinguishes numericPairs b7411) = true := by
  rw [show mixedCheck b7411 = true from (numericMixedCheck_eq b7411).symm.trans (by decide +kernel : numericMixedCheck b7411 = true), Bool.true_or]

private theorem pass7411 : (mixedCheck b7411 || distinguishes numericPairs b7411 || distinguishes (singletonReturnSignature [10,15]) b7411) = true := by
  rw [baseline7411, Bool.true_or]

def b7412 : Bucket := ([5818, 360, 1434], [[11, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7412 : b7412.2.all (fun w => decide (numericShortKey w = b7412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7412 : (mixedCheck b7412 || distinguishes numericPairs b7412) = true := by
  rw [show mixedCheck b7412 = true from (numericMixedCheck_eq b7412).symm.trans (by decide +kernel : numericMixedCheck b7412 = true), Bool.true_or]

private theorem pass7412 : (mixedCheck b7412 || distinguishes numericPairs b7412 || distinguishes (singletonReturnSignature [10,15]) b7412) = true := by
  rw [baseline7412, Bool.true_or]

def b7413 : Bucket := ([5825, 355, 1395], [[9, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7413 : b7413.2.all (fun w => decide (numericShortKey w = b7413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7413 : (mixedCheck b7413 || distinguishes numericPairs b7413) = true := by
  rw [show mixedCheck b7413 = true from (numericMixedCheck_eq b7413).symm.trans (by decide +kernel : numericMixedCheck b7413 = true), Bool.true_or]

private theorem pass7413 : (mixedCheck b7413 || distinguishes numericPairs b7413 || distinguishes (singletonReturnSignature [10,15]) b7413) = true := by
  rw [baseline7413, Bool.true_or]

def b7414 : Bucket := ([5826, 361, 1438], [[11, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7414 : b7414.2.all (fun w => decide (numericShortKey w = b7414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7414 : (mixedCheck b7414 || distinguishes numericPairs b7414) = true := by
  rw [show mixedCheck b7414 = true from (numericMixedCheck_eq b7414).symm.trans (by decide +kernel : numericMixedCheck b7414 = true), Bool.true_or]

private theorem pass7414 : (mixedCheck b7414 || distinguishes numericPairs b7414 || distinguishes (singletonReturnSignature [10,15]) b7414) = true := by
  rw [baseline7414, Bool.true_or]

def b7415 : Bucket := ([5830, 356, 1402], [[10, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7415 : b7415.2.all (fun w => decide (numericShortKey w = b7415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7415 : (mixedCheck b7415 || distinguishes numericPairs b7415) = true := by
  rw [show mixedCheck b7415 = true from (numericMixedCheck_eq b7415).symm.trans (by decide +kernel : numericMixedCheck b7415 = true), Bool.true_or]

private theorem pass7415 : (mixedCheck b7415 || distinguishes numericPairs b7415 || distinguishes (singletonReturnSignature [10,15]) b7415) = true := by
  rw [baseline7415, Bool.true_or]

def b7416 : Bucket := ([5861, 344, 1321], [[9, 6, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs7416 : b7416.2.all (fun w => decide (numericShortKey w = b7416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7416 : (mixedCheck b7416 || distinguishes numericPairs b7416) = true := by
  rw [show mixedCheck b7416 = true from (numericMixedCheck_eq b7416).symm.trans (by decide +kernel : numericMixedCheck b7416 = true), Bool.true_or]

private theorem pass7416 : (mixedCheck b7416 || distinguishes numericPairs b7416 || distinguishes (singletonReturnSignature [10,15]) b7416) = true := by
  rw [baseline7416, Bool.true_or]

def b7417 : Bucket := ([5865, 356, 1405], [[10, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7417 : b7417.2.all (fun w => decide (numericShortKey w = b7417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7417 : (mixedCheck b7417 || distinguishes numericPairs b7417) = true := by
  rw [show mixedCheck b7417 = true from (numericMixedCheck_eq b7417).symm.trans (by decide +kernel : numericMixedCheck b7417 = true), Bool.true_or]

private theorem pass7417 : (mixedCheck b7417 || distinguishes numericPairs b7417 || distinguishes (singletonReturnSignature [10,15]) b7417) = true := by
  rw [baseline7417, Bool.true_or]

def b7418 : Bucket := ([5868, 362, 1443], [[11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7418 : b7418.2.all (fun w => decide (numericShortKey w = b7418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7418 : (mixedCheck b7418 || distinguishes numericPairs b7418) = true := by
  rw [show mixedCheck b7418 = true from (numericMixedCheck_eq b7418).symm.trans (by decide +kernel : numericMixedCheck b7418 = true), Bool.true_or]

private theorem pass7418 : (mixedCheck b7418 || distinguishes numericPairs b7418 || distinguishes (singletonReturnSignature [10,15]) b7418) = true := by
  rw [baseline7418, Bool.true_or]

def b7419 : Bucket := ([5879, 346, 1330], [[9, 6, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs7419 : b7419.2.all (fun w => decide (numericShortKey w = b7419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7419 : (mixedCheck b7419 || distinguishes numericPairs b7419) = true := by
  rw [show mixedCheck b7419 = true from (numericMixedCheck_eq b7419).symm.trans (by decide +kernel : numericMixedCheck b7419 = true), Bool.true_or]

private theorem pass7419 : (mixedCheck b7419 || distinguishes numericPairs b7419 || distinguishes (singletonReturnSignature [10,15]) b7419) = true := by
  rw [baseline7419, Bool.true_or]

def b7420 : Bucket := ([5910, 360, 1435], [[10, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7420 : b7420.2.all (fun w => decide (numericShortKey w = b7420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7420 : (mixedCheck b7420 || distinguishes numericPairs b7420) = true := by
  rw [show mixedCheck b7420 = true from (numericMixedCheck_eq b7420).symm.trans (by decide +kernel : numericMixedCheck b7420 = true), Bool.true_or]

private theorem pass7420 : (mixedCheck b7420 || distinguishes numericPairs b7420 || distinguishes (singletonReturnSignature [10,15]) b7420) = true := by
  rw [baseline7420, Bool.true_or]

def b7421 : Bucket := ([5920, 353, 1386], [[10, 7, 4, 4, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7421 : b7421.2.all (fun w => decide (numericShortKey w = b7421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7421 : (mixedCheck b7421 || distinguishes numericPairs b7421) = true := by
  rw [show mixedCheck b7421 = true from (numericMixedCheck_eq b7421).symm.trans (by decide +kernel : numericMixedCheck b7421 = true), Bool.true_or]

private theorem pass7421 : (mixedCheck b7421 || distinguishes numericPairs b7421 || distinguishes (singletonReturnSignature [10,15]) b7421) = true := by
  rw [baseline7421, Bool.true_or]

def b7422 : Bucket := ([5930, 353, 1381], [[9, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7422 : b7422.2.all (fun w => decide (numericShortKey w = b7422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7422 : (mixedCheck b7422 || distinguishes numericPairs b7422) = true := by
  rw [show mixedCheck b7422 = true from (numericMixedCheck_eq b7422).symm.trans (by decide +kernel : numericMixedCheck b7422 = true), Bool.true_or]

private theorem pass7422 : (mixedCheck b7422 || distinguishes numericPairs b7422 || distinguishes (singletonReturnSignature [10,15]) b7422) = true := by
  rw [baseline7422, Bool.true_or]

def b7423 : Bucket := ([5951, 361, 1442], [[11, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7423 : b7423.2.all (fun w => decide (numericShortKey w = b7423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7423 : (mixedCheck b7423 || distinguishes numericPairs b7423) = true := by
  rw [show mixedCheck b7423 = true from (numericMixedCheck_eq b7423).symm.trans (by decide +kernel : numericMixedCheck b7423 = true), Bool.true_or]

private theorem pass7423 : (mixedCheck b7423 || distinguishes numericPairs b7423 || distinguishes (singletonReturnSignature [10,15]) b7423) = true := by
  rw [baseline7423, Bool.true_or]

def chunk57 : List Bucket := [b7296, b7297, b7298, b7299, b7300, b7301, b7302, b7303, b7304, b7305, b7306, b7307, b7308, b7309, b7310, b7311, b7312, b7313, b7314, b7315, b7316, b7317, b7318, b7319, b7320, b7321, b7322, b7323, b7324, b7325, b7326, b7327, b7328, b7329, b7330, b7331, b7332, b7333, b7334, b7335, b7336, b7337, b7338, b7339, b7340, b7341, b7342, b7343, b7344, b7345, b7346, b7347, b7348, b7349, b7350, b7351, b7352, b7353, b7354, b7355, b7356, b7357, b7358, b7359, b7360, b7361, b7362, b7363, b7364, b7365, b7366, b7367, b7368, b7369, b7370, b7371, b7372, b7373, b7374, b7375, b7376, b7377, b7378, b7379, b7380, b7381, b7382, b7383, b7384, b7385, b7386, b7387, b7388, b7389, b7390, b7391, b7392, b7393, b7394, b7395, b7396, b7397, b7398, b7399, b7400, b7401, b7402, b7403, b7404, b7405, b7406, b7407, b7408, b7409, b7410, b7411, b7412, b7413, b7414, b7415, b7416, b7417, b7418, b7419, b7420, b7421, b7422, b7423]

theorem chunk57_checks : chunk57.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk57, List.all_cons, List.all_nil, Bool.true_and, pass7296, pass7297, pass7298, pass7299, pass7300, pass7301, pass7302, pass7303, pass7304, pass7305, pass7306, pass7307, pass7308, pass7309, pass7310, pass7311, pass7312, pass7313, pass7314, pass7315, pass7316, pass7317, pass7318, pass7319, pass7320, pass7321, pass7322, pass7323, pass7324, pass7325, pass7326, pass7327, pass7328, pass7329, pass7330, pass7331, pass7332, pass7333, pass7334, pass7335, pass7336, pass7337, pass7338, pass7339, pass7340, pass7341, pass7342, pass7343, pass7344, pass7345, pass7346, pass7347, pass7348, pass7349, pass7350, pass7351, pass7352, pass7353, pass7354, pass7355, pass7356, pass7357, pass7358, pass7359, pass7360, pass7361, pass7362, pass7363, pass7364, pass7365, pass7366, pass7367, pass7368, pass7369, pass7370, pass7371, pass7372, pass7373, pass7374, pass7375, pass7376, pass7377, pass7378, pass7379, pass7380, pass7381, pass7382, pass7383, pass7384, pass7385, pass7386, pass7387, pass7388, pass7389, pass7390, pass7391, pass7392, pass7393, pass7394, pass7395, pass7396, pass7397, pass7398, pass7399, pass7400, pass7401, pass7402, pass7403, pass7404, pass7405, pass7406, pass7407, pass7408, pass7409, pass7410, pass7411, pass7412, pass7413, pass7414, pass7415, pass7416, pass7417, pass7418, pass7419, pass7420, pass7421, pass7422, pass7423]

theorem chunk57_keys : chunk57.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk57, List.all_cons, List.all_nil, Bool.true_and, hs7296, hs7297, hs7298, hs7299, hs7300, hs7301, hs7302, hs7303, hs7304, hs7305, hs7306, hs7307, hs7308, hs7309, hs7310, hs7311, hs7312, hs7313, hs7314, hs7315, hs7316, hs7317, hs7318, hs7319, hs7320, hs7321, hs7322, hs7323, hs7324, hs7325, hs7326, hs7327, hs7328, hs7329, hs7330, hs7331, hs7332, hs7333, hs7334, hs7335, hs7336, hs7337, hs7338, hs7339, hs7340, hs7341, hs7342, hs7343, hs7344, hs7345, hs7346, hs7347, hs7348, hs7349, hs7350, hs7351, hs7352, hs7353, hs7354, hs7355, hs7356, hs7357, hs7358, hs7359, hs7360, hs7361, hs7362, hs7363, hs7364, hs7365, hs7366, hs7367, hs7368, hs7369, hs7370, hs7371, hs7372, hs7373, hs7374, hs7375, hs7376, hs7377, hs7378, hs7379, hs7380, hs7381, hs7382, hs7383, hs7384, hs7385, hs7386, hs7387, hs7388, hs7389, hs7390, hs7391, hs7392, hs7393, hs7394, hs7395, hs7396, hs7397, hs7398, hs7399, hs7400, hs7401, hs7402, hs7403, hs7404, hs7405, hs7406, hs7407, hs7408, hs7409, hs7410, hs7411, hs7412, hs7413, hs7414, hs7415, hs7416, hs7417, hs7418, hs7419, hs7420, hs7421, hs7422, hs7423]

end AllDiagrams.NumericCompact35
