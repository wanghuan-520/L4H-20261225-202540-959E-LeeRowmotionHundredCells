import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7424 : Bucket := ([5953, 358, 1418], [[10, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7424 : b7424.2.all (fun w => decide (numericShortKey w = b7424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7424 : (mixedCheck b7424 || distinguishes numericPairs b7424) = true := by
  rw [show mixedCheck b7424 = true from (numericMixedCheck_eq b7424).symm.trans (by decide +kernel : numericMixedCheck b7424 = true), Bool.true_or]

private theorem pass7424 : (mixedCheck b7424 || distinguishes numericPairs b7424 || distinguishes (singletonReturnSignature [10,15]) b7424) = true := by
  rw [baseline7424, Bool.true_or]

def b7425 : Bucket := ([5954, 356, 1412], [[10, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7425 : b7425.2.all (fun w => decide (numericShortKey w = b7425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7425 : (mixedCheck b7425 || distinguishes numericPairs b7425) = true := by
  rw [show mixedCheck b7425 = true from (numericMixedCheck_eq b7425).symm.trans (by decide +kernel : numericMixedCheck b7425 = true), Bool.true_or]

private theorem pass7425 : (mixedCheck b7425 || distinguishes numericPairs b7425 || distinguishes (singletonReturnSignature [10,15]) b7425) = true := by
  rw [baseline7425, Bool.true_or]

def b7426 : Bucket := ([5959, 357, 1415], [[10, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7426 : b7426.2.all (fun w => decide (numericShortKey w = b7426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7426 : (mixedCheck b7426 || distinguishes numericPairs b7426) = true := by
  rw [show mixedCheck b7426 = true from (numericMixedCheck_eq b7426).symm.trans (by decide +kernel : numericMixedCheck b7426 = true), Bool.true_or]

private theorem pass7426 : (mixedCheck b7426 || distinguishes numericPairs b7426 || distinguishes (singletonReturnSignature [10,15]) b7426) = true := by
  rw [baseline7426, Bool.true_or]

def b7427 : Bucket := ([5960, 351, 1368], [[9, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7427 : b7427.2.all (fun w => decide (numericShortKey w = b7427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7427 : (mixedCheck b7427 || distinguishes numericPairs b7427) = true := by
  rw [show mixedCheck b7427 = true from (numericMixedCheck_eq b7427).symm.trans (by decide +kernel : numericMixedCheck b7427 = true), Bool.true_or]

private theorem pass7427 : (mixedCheck b7427 || distinguishes numericPairs b7427 || distinguishes (singletonReturnSignature [10,15]) b7427) = true := by
  rw [baseline7427, Bool.true_or]

def b7428 : Bucket := ([5974, 358, 1420], [[10, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7428 : b7428.2.all (fun w => decide (numericShortKey w = b7428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7428 : (mixedCheck b7428 || distinguishes numericPairs b7428) = true := by
  rw [show mixedCheck b7428 = true from (numericMixedCheck_eq b7428).symm.trans (by decide +kernel : numericMixedCheck b7428 = true), Bool.true_or]

private theorem pass7428 : (mixedCheck b7428 || distinguishes numericPairs b7428 || distinguishes (singletonReturnSignature [10,15]) b7428) = true := by
  rw [baseline7428, Bool.true_or]

def b7429 : Bucket := ([6017, 355, 1405], [[10, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7429 : b7429.2.all (fun w => decide (numericShortKey w = b7429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7429 : (mixedCheck b7429 || distinguishes numericPairs b7429) = true := by
  rw [show mixedCheck b7429 = true from (numericMixedCheck_eq b7429).symm.trans (by decide +kernel : numericMixedCheck b7429 = true), Bool.true_or]

private theorem pass7429 : (mixedCheck b7429 || distinguishes numericPairs b7429 || distinguishes (singletonReturnSignature [10,15]) b7429) = true := by
  rw [baseline7429, Bool.true_or]

def b7430 : Bucket := ([6031, 357, 1420], [[10, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7430 : b7430.2.all (fun w => decide (numericShortKey w = b7430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7430 : (mixedCheck b7430 || distinguishes numericPairs b7430) = true := by
  rw [show mixedCheck b7430 = true from (numericMixedCheck_eq b7430).symm.trans (by decide +kernel : numericMixedCheck b7430 = true), Bool.true_or]

private theorem pass7430 : (mixedCheck b7430 || distinguishes numericPairs b7430 || distinguishes (singletonReturnSignature [10,15]) b7430) = true := by
  rw [baseline7430, Bool.true_or]

def b7431 : Bucket := ([6111, 354, 1397], [[10, 7, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7431 : b7431.2.all (fun w => decide (numericShortKey w = b7431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7431 : (mixedCheck b7431 || distinguishes numericPairs b7431) = true := by
  rw [show mixedCheck b7431 = true from (numericMixedCheck_eq b7431).symm.trans (by decide +kernel : numericMixedCheck b7431 = true), Bool.true_or]

private theorem pass7431 : (mixedCheck b7431 || distinguishes numericPairs b7431 || distinguishes (singletonReturnSignature [10,15]) b7431) = true := by
  rw [baseline7431, Bool.true_or]

def b7432 : Bucket := ([6140, 351, 1378], [[9, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7432 : b7432.2.all (fun w => decide (numericShortKey w = b7432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7432 : (mixedCheck b7432 || distinguishes numericPairs b7432) = true := by
  rw [show mixedCheck b7432 = true from (numericMixedCheck_eq b7432).symm.trans (by decide +kernel : numericMixedCheck b7432 = true), Bool.true_or]

private theorem pass7432 : (mixedCheck b7432 || distinguishes numericPairs b7432 || distinguishes (singletonReturnSignature [10,15]) b7432) = true := by
  rw [baseline7432, Bool.true_or]

def b7433 : Bucket := ([6173, 348, 1353], [[9, 7, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs7433 : b7433.2.all (fun w => decide (numericShortKey w = b7433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7433 : (mixedCheck b7433 || distinguishes numericPairs b7433) = true := by
  rw [show mixedCheck b7433 = true from (numericMixedCheck_eq b7433).symm.trans (by decide +kernel : numericMixedCheck b7433 = true), Bool.true_or]

private theorem pass7433 : (mixedCheck b7433 || distinguishes numericPairs b7433 || distinguishes (singletonReturnSignature [10,15]) b7433) = true := by
  rw [baseline7433, Bool.true_or]

def b7434 : Bucket := ([6224, 352, 1389], [[10, 6, 5, 4, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7434 : b7434.2.all (fun w => decide (numericShortKey w = b7434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7434 : (mixedCheck b7434 || distinguishes numericPairs b7434) = true := by
  rw [show mixedCheck b7434 = true from (numericMixedCheck_eq b7434).symm.trans (by decide +kernel : numericMixedCheck b7434 = true), Bool.true_or]

private theorem pass7434 : (mixedCheck b7434 || distinguishes numericPairs b7434 || distinguishes (singletonReturnSignature [10,15]) b7434) = true := by
  rw [baseline7434, Bool.true_or]

def chunk58 : List Bucket := [b7424, b7425, b7426, b7427, b7428, b7429, b7430, b7431, b7432, b7433, b7434]

theorem chunk58_checks : chunk58.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk58, List.all_cons, List.all_nil, Bool.true_and, pass7424, pass7425, pass7426, pass7427, pass7428, pass7429, pass7430, pass7431, pass7432, pass7433, pass7434]

theorem chunk58_keys : chunk58.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk58, List.all_cons, List.all_nil, Bool.true_and, hs7424, hs7425, hs7426, hs7427, hs7428, hs7429, hs7430, hs7431, hs7432, hs7433, hs7434]

end AllDiagrams.NumericCompact35
