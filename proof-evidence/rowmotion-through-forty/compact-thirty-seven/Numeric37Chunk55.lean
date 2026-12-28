import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7040 : Bucket := ([4803, 382, 1409], [[7, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7040 : b7040.2.all (fun w => decide (numericShortKey w = b7040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7040 : (mixedCheck b7040 || distinguishes numericPairs b7040) = true := by
  rw [show mixedCheck b7040 = true from (numericMixedCheck_eq b7040).symm.trans (by decide +kernel : numericMixedCheck b7040 = true), Bool.true_or]

private theorem pass7040 : (mixedCheck b7040 || distinguishes numericPairs b7040 || distinguishes (singletonReturnSignature [32]) b7040) = true := by
  rw [baseline7040, Bool.true_or]

def b7041 : Bucket := ([4805, 365, 1287], [[7, 7, 7, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs7041 : b7041.2.all (fun w => decide (numericShortKey w = b7041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7041 : (mixedCheck b7041 || distinguishes numericPairs b7041) = true := by
  rw [show mixedCheck b7041 = true from (numericMixedCheck_eq b7041).symm.trans (by decide +kernel : numericMixedCheck b7041 = true), Bool.true_or]

private theorem pass7041 : (mixedCheck b7041 || distinguishes numericPairs b7041 || distinguishes (singletonReturnSignature [32]) b7041) = true := by
  rw [baseline7041, Bool.true_or]

def b7042 : Bucket := ([4806, 364, 1309], [[6, 6, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs7042 : b7042.2.all (fun w => decide (numericShortKey w = b7042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7042 : (mixedCheck b7042 || distinguishes numericPairs b7042) = true := by
  rw [show mixedCheck b7042 = true from (numericMixedCheck_eq b7042).symm.trans (by decide +kernel : numericMixedCheck b7042 = true), Bool.true_or]

private theorem pass7042 : (mixedCheck b7042 || distinguishes numericPairs b7042 || distinguishes (singletonReturnSignature [32]) b7042) = true := by
  rw [baseline7042, Bool.true_or]

def b7043 : Bucket := ([4806, 375, 1403], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7043 : b7043.2.all (fun w => decide (numericShortKey w = b7043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7043 : (mixedCheck b7043 || distinguishes numericPairs b7043) = true := by
  rw [show mixedCheck b7043 = true from (numericMixedCheck_eq b7043).symm.trans (by decide +kernel : numericMixedCheck b7043 = true), Bool.true_or]

private theorem pass7043 : (mixedCheck b7043 || distinguishes numericPairs b7043 || distinguishes (singletonReturnSignature [32]) b7043) = true := by
  rw [baseline7043, Bool.true_or]

def b7044 : Bucket := ([4807, 374, 1410], [[9, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7044 : b7044.2.all (fun w => decide (numericShortKey w = b7044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7044 : (mixedCheck b7044 || distinguishes numericPairs b7044) = true := by
  rw [show mixedCheck b7044 = true from (numericMixedCheck_eq b7044).symm.trans (by decide +kernel : numericMixedCheck b7044 = true), Bool.true_or]

private theorem pass7044 : (mixedCheck b7044 || distinguishes numericPairs b7044 || distinguishes (singletonReturnSignature [32]) b7044) = true := by
  rw [baseline7044, Bool.true_or]

def b7045 : Bucket := ([4808, 375, 1395], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7045 : b7045.2.all (fun w => decide (numericShortKey w = b7045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7045 : (mixedCheck b7045 || distinguishes numericPairs b7045) = true := by
  rw [show mixedCheck b7045 = true from (numericMixedCheck_eq b7045).symm.trans (by decide +kernel : numericMixedCheck b7045 = true), Bool.true_or]

private theorem pass7045 : (mixedCheck b7045 || distinguishes numericPairs b7045 || distinguishes (singletonReturnSignature [32]) b7045) = true := by
  rw [baseline7045, Bool.true_or]

def b7046 : Bucket := ([4808, 392, 1526], [[11, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7046 : b7046.2.all (fun w => decide (numericShortKey w = b7046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7046 : (mixedCheck b7046 || distinguishes numericPairs b7046) = true := by
  rw [show mixedCheck b7046 = true from (numericMixedCheck_eq b7046).symm.trans (by decide +kernel : numericMixedCheck b7046 = true), Bool.true_or]

private theorem pass7046 : (mixedCheck b7046 || distinguishes numericPairs b7046 || distinguishes (singletonReturnSignature [32]) b7046) = true := by
  rw [baseline7046, Bool.true_or]

def b7047 : Bucket := ([4808, 403, 1574], [[12, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7047 : b7047.2.all (fun w => decide (numericShortKey w = b7047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7047 : (mixedCheck b7047 || distinguishes numericPairs b7047) = true := by
  rw [show mixedCheck b7047 = true from (numericMixedCheck_eq b7047).symm.trans (by decide +kernel : numericMixedCheck b7047 = true), Bool.true_or]

private theorem pass7047 : (mixedCheck b7047 || distinguishes numericPairs b7047 || distinguishes (singletonReturnSignature [32]) b7047) = true := by
  rw [baseline7047, Bool.true_or]

def b7048 : Bucket := ([4808, 403, 1592], [[12, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7048 : b7048.2.all (fun w => decide (numericShortKey w = b7048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7048 : (mixedCheck b7048 || distinguishes numericPairs b7048) = true := by
  rw [show mixedCheck b7048 = true from (numericMixedCheck_eq b7048).symm.trans (by decide +kernel : numericMixedCheck b7048 = true), Bool.true_or]

private theorem pass7048 : (mixedCheck b7048 || distinguishes numericPairs b7048 || distinguishes (singletonReturnSignature [32]) b7048) = true := by
  rw [baseline7048, Bool.true_or]

def b7049 : Bucket := ([4809, 355, 1254], [[8, 8, 8, 5, 3, 2, 1, 1, 1]])

private theorem hs7049 : b7049.2.all (fun w => decide (numericShortKey w = b7049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7049 : (mixedCheck b7049 || distinguishes numericPairs b7049) = true := by
  rw [show mixedCheck b7049 = true from (numericMixedCheck_eq b7049).symm.trans (by decide +kernel : numericMixedCheck b7049 = true), Bool.true_or]

private theorem pass7049 : (mixedCheck b7049 || distinguishes numericPairs b7049 || distinguishes (singletonReturnSignature [32]) b7049) = true := by
  rw [baseline7049, Bool.true_or]

def b7050 : Bucket := ([4809, 355, 1266], [[7, 5, 4, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs7050 : b7050.2.all (fun w => decide (numericShortKey w = b7050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7050 : (mixedCheck b7050 || distinguishes numericPairs b7050) = true := by
  rw [show mixedCheck b7050 = true from (numericMixedCheck_eq b7050).symm.trans (by decide +kernel : numericMixedCheck b7050 = true), Bool.true_or]

private theorem pass7050 : (mixedCheck b7050 || distinguishes numericPairs b7050 || distinguishes (singletonReturnSignature [32]) b7050) = true := by
  rw [baseline7050, Bool.true_or]

def b7051 : Bucket := ([4809, 387, 1505], [[10, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7051 : b7051.2.all (fun w => decide (numericShortKey w = b7051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7051 : (mixedCheck b7051 || distinguishes numericPairs b7051) = true := by
  rw [show mixedCheck b7051 = true from (numericMixedCheck_eq b7051).symm.trans (by decide +kernel : numericMixedCheck b7051 = true), Bool.true_or]

private theorem pass7051 : (mixedCheck b7051 || distinguishes numericPairs b7051 || distinguishes (singletonReturnSignature [32]) b7051) = true := by
  rw [baseline7051, Bool.true_or]

def b7052 : Bucket := ([4810, 367, 1319], [[8, 8, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs7052 : b7052.2.all (fun w => decide (numericShortKey w = b7052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7052 : (mixedCheck b7052 || distinguishes numericPairs b7052) = true := by
  rw [show mixedCheck b7052 = true from (numericMixedCheck_eq b7052).symm.trans (by decide +kernel : numericMixedCheck b7052 = true), Bool.true_or]

private theorem pass7052 : (mixedCheck b7052 || distinguishes numericPairs b7052 || distinguishes (singletonReturnSignature [32]) b7052) = true := by
  rw [baseline7052, Bool.true_or]

def b7053 : Bucket := ([4810, 383, 1399], [[7, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7053 : b7053.2.all (fun w => decide (numericShortKey w = b7053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7053 : (mixedCheck b7053 || distinguishes numericPairs b7053) = true := by
  rw [show mixedCheck b7053 = true from (numericMixedCheck_eq b7053).symm.trans (by decide +kernel : numericMixedCheck b7053 = true), Bool.true_or]

private theorem pass7053 : (mixedCheck b7053 || distinguishes numericPairs b7053 || distinguishes (singletonReturnSignature [32]) b7053) = true := by
  rw [baseline7053, Bool.true_or]

def b7054 : Bucket := ([4810, 390, 1440], [[8, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7054 : b7054.2.all (fun w => decide (numericShortKey w = b7054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7054 : (mixedCheck b7054 || distinguishes numericPairs b7054) = true := by
  rw [show mixedCheck b7054 = true from (numericMixedCheck_eq b7054).symm.trans (by decide +kernel : numericMixedCheck b7054 = true), Bool.true_or]

private theorem pass7054 : (mixedCheck b7054 || distinguishes numericPairs b7054 || distinguishes (singletonReturnSignature [32]) b7054) = true := by
  rw [baseline7054, Bool.true_or]

def b7055 : Bucket := ([4811, 388, 1481], [[8, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7055 : b7055.2.all (fun w => decide (numericShortKey w = b7055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7055 : (mixedCheck b7055 || distinguishes numericPairs b7055) = true := by
  rw [show mixedCheck b7055 = true from (numericMixedCheck_eq b7055).symm.trans (by decide +kernel : numericMixedCheck b7055 = true), Bool.true_or]

private theorem pass7055 : (mixedCheck b7055 || distinguishes numericPairs b7055 || distinguishes (singletonReturnSignature [32]) b7055) = true := by
  rw [baseline7055, Bool.true_or]

def b7056 : Bucket := ([4811, 397, 1536], [[10, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7056 : b7056.2.all (fun w => decide (numericShortKey w = b7056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7056 : (mixedCheck b7056 || distinguishes numericPairs b7056) = true := by
  rw [show mixedCheck b7056 = true from (numericMixedCheck_eq b7056).symm.trans (by decide +kernel : numericMixedCheck b7056 = true), Bool.true_or]

private theorem pass7056 : (mixedCheck b7056 || distinguishes numericPairs b7056 || distinguishes (singletonReturnSignature [32]) b7056) = true := by
  rw [baseline7056, Bool.true_or]

def b7057 : Bucket := ([4811, 399, 1558], [[10, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7057 : b7057.2.all (fun w => decide (numericShortKey w = b7057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7057 : (mixedCheck b7057 || distinguishes numericPairs b7057) = true := by
  rw [show mixedCheck b7057 = true from (numericMixedCheck_eq b7057).symm.trans (by decide +kernel : numericMixedCheck b7057 = true), Bool.true_or]

private theorem pass7057 : (mixedCheck b7057 || distinguishes numericPairs b7057 || distinguishes (singletonReturnSignature [32]) b7057) = true := by
  rw [baseline7057, Bool.true_or]

def b7058 : Bucket := ([4811, 406, 1598], [[12, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7058 : b7058.2.all (fun w => decide (numericShortKey w = b7058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7058 : (mixedCheck b7058 || distinguishes numericPairs b7058) = true := by
  rw [show mixedCheck b7058 = true from (numericMixedCheck_eq b7058).symm.trans (by decide +kernel : numericMixedCheck b7058 = true), Bool.true_or]

private theorem pass7058 : (mixedCheck b7058 || distinguishes numericPairs b7058 || distinguishes (singletonReturnSignature [32]) b7058) = true := by
  rw [baseline7058, Bool.true_or]

def b7059 : Bucket := ([4812, 371, 1346], [[7, 6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7059 : b7059.2.all (fun w => decide (numericShortKey w = b7059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7059 : (mixedCheck b7059 || distinguishes numericPairs b7059) = true := by
  rw [show mixedCheck b7059 = true from (numericMixedCheck_eq b7059).symm.trans (by decide +kernel : numericMixedCheck b7059 = true), Bool.true_or]

private theorem pass7059 : (mixedCheck b7059 || distinguishes numericPairs b7059 || distinguishes (singletonReturnSignature [32]) b7059) = true := by
  rw [baseline7059, Bool.true_or]

def b7060 : Bucket := ([4812, 388, 1444], [[10, 10, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7060 : b7060.2.all (fun w => decide (numericShortKey w = b7060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7060 : (mixedCheck b7060 || distinguishes numericPairs b7060) = true := by
  rw [show mixedCheck b7060 = true from (numericMixedCheck_eq b7060).symm.trans (by decide +kernel : numericMixedCheck b7060 = true), Bool.true_or]

private theorem pass7060 : (mixedCheck b7060 || distinguishes numericPairs b7060 || distinguishes (singletonReturnSignature [32]) b7060) = true := by
  rw [baseline7060, Bool.true_or]

def b7061 : Bucket := ([4812, 397, 1534], [[11, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7061 : b7061.2.all (fun w => decide (numericShortKey w = b7061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7061 : (mixedCheck b7061 || distinguishes numericPairs b7061) = true := by
  rw [show mixedCheck b7061 = true from (numericMixedCheck_eq b7061).symm.trans (by decide +kernel : numericMixedCheck b7061 = true), Bool.true_or]

private theorem pass7061 : (mixedCheck b7061 || distinguishes numericPairs b7061 || distinguishes (singletonReturnSignature [32]) b7061) = true := by
  rw [baseline7061, Bool.true_or]

def b7062 : Bucket := ([4812, 398, 1558], [[11, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7062 : b7062.2.all (fun w => decide (numericShortKey w = b7062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7062 : (mixedCheck b7062 || distinguishes numericPairs b7062) = true := by
  rw [show mixedCheck b7062 = true from (numericMixedCheck_eq b7062).symm.trans (by decide +kernel : numericMixedCheck b7062 = true), Bool.true_or]

private theorem pass7062 : (mixedCheck b7062 || distinguishes numericPairs b7062 || distinguishes (singletonReturnSignature [32]) b7062) = true := by
  rw [baseline7062, Bool.true_or]

def b7063 : Bucket := ([4813, 347, 1222], [[8, 7, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs7063 : b7063.2.all (fun w => decide (numericShortKey w = b7063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7063 : (mixedCheck b7063 || distinguishes numericPairs b7063) = true := by
  rw [show mixedCheck b7063 = true from (numericMixedCheck_eq b7063).symm.trans (by decide +kernel : numericMixedCheck b7063 = true), Bool.true_or]

private theorem pass7063 : (mixedCheck b7063 || distinguishes numericPairs b7063 || distinguishes (singletonReturnSignature [32]) b7063) = true := by
  rw [baseline7063, Bool.true_or]

def b7064 : Bucket := ([4813, 364, 1316], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7064 : b7064.2.all (fun w => decide (numericShortKey w = b7064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7064 : (mixedCheck b7064 || distinguishes numericPairs b7064) = true := by
  rw [show mixedCheck b7064 = true from (numericMixedCheck_eq b7064).symm.trans (by decide +kernel : numericMixedCheck b7064 = true), Bool.true_or]

private theorem pass7064 : (mixedCheck b7064 || distinguishes numericPairs b7064 || distinguishes (singletonReturnSignature [32]) b7064) = true := by
  rw [baseline7064, Bool.true_or]

def b7065 : Bucket := ([4813, 389, 1507], [[10, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7065 : b7065.2.all (fun w => decide (numericShortKey w = b7065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7065 : (mixedCheck b7065 || distinguishes numericPairs b7065) = true := by
  rw [show mixedCheck b7065 = true from (numericMixedCheck_eq b7065).symm.trans (by decide +kernel : numericMixedCheck b7065 = true), Bool.true_or]

private theorem pass7065 : (mixedCheck b7065 || distinguishes numericPairs b7065 || distinguishes (singletonReturnSignature [32]) b7065) = true := by
  rw [baseline7065, Bool.true_or]

def b7066 : Bucket := ([4813, 392, 1516], [[11, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7066 : b7066.2.all (fun w => decide (numericShortKey w = b7066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7066 : (mixedCheck b7066 || distinguishes numericPairs b7066) = true := by
  rw [show mixedCheck b7066 = true from (numericMixedCheck_eq b7066).symm.trans (by decide +kernel : numericMixedCheck b7066 = true), Bool.true_or]

private theorem pass7066 : (mixedCheck b7066 || distinguishes numericPairs b7066 || distinguishes (singletonReturnSignature [32]) b7066) = true := by
  rw [baseline7066, Bool.true_or]

def b7067 : Bucket := ([4813, 393, 1474], [[10, 10, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7067 : b7067.2.all (fun w => decide (numericShortKey w = b7067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7067 : (mixedCheck b7067 || distinguishes numericPairs b7067) = true := by
  rw [show mixedCheck b7067 = true from (numericMixedCheck_eq b7067).symm.trans (by decide +kernel : numericMixedCheck b7067 = true), Bool.true_or]

private theorem pass7067 : (mixedCheck b7067 || distinguishes numericPairs b7067 || distinguishes (singletonReturnSignature [32]) b7067) = true := by
  rw [baseline7067, Bool.true_or]

def b7068 : Bucket := ([4814, 369, 1341], [[6, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7068 : b7068.2.all (fun w => decide (numericShortKey w = b7068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7068 : (mixedCheck b7068 || distinguishes numericPairs b7068) = true := by
  rw [show mixedCheck b7068 = true from (numericMixedCheck_eq b7068).symm.trans (by decide +kernel : numericMixedCheck b7068 = true), Bool.true_or]

private theorem pass7068 : (mixedCheck b7068 || distinguishes numericPairs b7068 || distinguishes (singletonReturnSignature [32]) b7068) = true := by
  rw [baseline7068, Bool.true_or]

def b7069 : Bucket := ([4815, 382, 1412], [[8, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7069 : b7069.2.all (fun w => decide (numericShortKey w = b7069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7069 : (mixedCheck b7069 || distinguishes numericPairs b7069) = true := by
  rw [show mixedCheck b7069 = true from (numericMixedCheck_eq b7069).symm.trans (by decide +kernel : numericMixedCheck b7069 = true), Bool.true_or]

private theorem pass7069 : (mixedCheck b7069 || distinguishes numericPairs b7069 || distinguishes (singletonReturnSignature [32]) b7069) = true := by
  rw [baseline7069, Bool.true_or]

def b7070 : Bucket := ([4815, 400, 1531], [[11, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7070 : b7070.2.all (fun w => decide (numericShortKey w = b7070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7070 : (mixedCheck b7070 || distinguishes numericPairs b7070) = true := by
  rw [show mixedCheck b7070 = true from (numericMixedCheck_eq b7070).symm.trans (by decide +kernel : numericMixedCheck b7070 = true), Bool.true_or]

private theorem pass7070 : (mixedCheck b7070 || distinguishes numericPairs b7070 || distinguishes (singletonReturnSignature [32]) b7070) = true := by
  rw [baseline7070, Bool.true_or]

def b7071 : Bucket := ([4816, 371, 1333], [[7, 7, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs7071 : b7071.2.all (fun w => decide (numericShortKey w = b7071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7071 : (mixedCheck b7071 || distinguishes numericPairs b7071) = true := by
  rw [show mixedCheck b7071 = true from (numericMixedCheck_eq b7071).symm.trans (by decide +kernel : numericMixedCheck b7071 = true), Bool.true_or]

private theorem pass7071 : (mixedCheck b7071 || distinguishes numericPairs b7071 || distinguishes (singletonReturnSignature [32]) b7071) = true := by
  rw [baseline7071, Bool.true_or]

def b7072 : Bucket := ([4816, 385, 1430], [[8, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7072 : b7072.2.all (fun w => decide (numericShortKey w = b7072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7072 : (mixedCheck b7072 || distinguishes numericPairs b7072) = true := by
  rw [show mixedCheck b7072 = true from (numericMixedCheck_eq b7072).symm.trans (by decide +kernel : numericMixedCheck b7072 = true), Bool.true_or]

private theorem pass7072 : (mixedCheck b7072 || distinguishes numericPairs b7072 || distinguishes (singletonReturnSignature [32]) b7072) = true := by
  rw [baseline7072, Bool.true_or]

def b7073 : Bucket := ([4816, 397, 1516], [[10, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7073 : b7073.2.all (fun w => decide (numericShortKey w = b7073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7073 : (mixedCheck b7073 || distinguishes numericPairs b7073) = true := by
  rw [show mixedCheck b7073 = true from (numericMixedCheck_eq b7073).symm.trans (by decide +kernel : numericMixedCheck b7073 = true), Bool.true_or]

private theorem pass7073 : (mixedCheck b7073 || distinguishes numericPairs b7073 || distinguishes (singletonReturnSignature [32]) b7073) = true := by
  rw [baseline7073, Bool.true_or]

def b7074 : Bucket := ([4817, 366, 1342], [[7, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7074 : b7074.2.all (fun w => decide (numericShortKey w = b7074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7074 : (mixedCheck b7074 || distinguishes numericPairs b7074) = true := by
  rw [show mixedCheck b7074 = true from (numericMixedCheck_eq b7074).symm.trans (by decide +kernel : numericMixedCheck b7074 = true), Bool.true_or]

private theorem pass7074 : (mixedCheck b7074 || distinguishes numericPairs b7074 || distinguishes (singletonReturnSignature [32]) b7074) = true := by
  rw [baseline7074, Bool.true_or]

def b7075 : Bucket := ([4817, 370, 1335], [[7, 7, 7, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7075 : b7075.2.all (fun w => decide (numericShortKey w = b7075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7075 : (mixedCheck b7075 || distinguishes numericPairs b7075) = true := by
  rw [show mixedCheck b7075 = true from (numericMixedCheck_eq b7075).symm.trans (by decide +kernel : numericMixedCheck b7075 = true), Bool.true_or]

private theorem pass7075 : (mixedCheck b7075 || distinguishes numericPairs b7075 || distinguishes (singletonReturnSignature [32]) b7075) = true := by
  rw [baseline7075, Bool.true_or]

def b7076 : Bucket := ([4817, 377, 1417], [[8, 7, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7076 : b7076.2.all (fun w => decide (numericShortKey w = b7076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7076 : (mixedCheck b7076 || distinguishes numericPairs b7076) = true := by
  rw [show mixedCheck b7076 = true from (numericMixedCheck_eq b7076).symm.trans (by decide +kernel : numericMixedCheck b7076 = true), Bool.true_or]

private theorem pass7076 : (mixedCheck b7076 || distinguishes numericPairs b7076 || distinguishes (singletonReturnSignature [32]) b7076) = true := by
  rw [baseline7076, Bool.true_or]

def b7077 : Bucket := ([4817, 392, 1522], [[11, 8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7077 : b7077.2.all (fun w => decide (numericShortKey w = b7077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7077 : (mixedCheck b7077 || distinguishes numericPairs b7077) = true := by
  rw [show mixedCheck b7077 = true from (numericMixedCheck_eq b7077).symm.trans (by decide +kernel : numericMixedCheck b7077 = true), Bool.true_or]

private theorem pass7077 : (mixedCheck b7077 || distinguishes numericPairs b7077 || distinguishes (singletonReturnSignature [32]) b7077) = true := by
  rw [baseline7077, Bool.true_or]

def b7078 : Bucket := ([4818, 363, 1295], [[7, 6, 5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs7078 : b7078.2.all (fun w => decide (numericShortKey w = b7078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7078 : (mixedCheck b7078 || distinguishes numericPairs b7078) = true := by
  rw [show mixedCheck b7078 = true from (numericMixedCheck_eq b7078).symm.trans (by decide +kernel : numericMixedCheck b7078 = true), Bool.true_or]

private theorem pass7078 : (mixedCheck b7078 || distinguishes numericPairs b7078 || distinguishes (singletonReturnSignature [32]) b7078) = true := by
  rw [baseline7078, Bool.true_or]

def b7079 : Bucket := ([4818, 405, 1570], [[12, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7079 : b7079.2.all (fun w => decide (numericShortKey w = b7079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7079 : (mixedCheck b7079 || distinguishes numericPairs b7079) = true := by
  rw [show mixedCheck b7079 = true from (numericMixedCheck_eq b7079).symm.trans (by decide +kernel : numericMixedCheck b7079 = true), Bool.true_or]

private theorem pass7079 : (mixedCheck b7079 || distinguishes numericPairs b7079 || distinguishes (singletonReturnSignature [32]) b7079) = true := by
  rw [baseline7079, Bool.true_or]

def b7080 : Bucket := ([4819, 378, 1402], [[7, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7080 : b7080.2.all (fun w => decide (numericShortKey w = b7080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7080 : (mixedCheck b7080 || distinguishes numericPairs b7080) = true := by
  rw [show mixedCheck b7080 = true from (numericMixedCheck_eq b7080).symm.trans (by decide +kernel : numericMixedCheck b7080 = true), Bool.true_or]

private theorem pass7080 : (mixedCheck b7080 || distinguishes numericPairs b7080 || distinguishes (singletonReturnSignature [32]) b7080) = true := by
  rw [baseline7080, Bool.true_or]

def b7081 : Bucket := ([4819, 406, 1598], [[13, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7081 : b7081.2.all (fun w => decide (numericShortKey w = b7081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7081 : (mixedCheck b7081 || distinguishes numericPairs b7081) = true := by
  rw [show mixedCheck b7081 = true from (numericMixedCheck_eq b7081).symm.trans (by decide +kernel : numericMixedCheck b7081 = true), Bool.true_or]

private theorem pass7081 : (mixedCheck b7081 || distinguishes numericPairs b7081 || distinguishes (singletonReturnSignature [32]) b7081) = true := by
  rw [baseline7081, Bool.true_or]

def b7082 : Bucket := ([4820, 349, 1231], [[7, 6, 5, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs7082 : b7082.2.all (fun w => decide (numericShortKey w = b7082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7082 : (mixedCheck b7082 || distinguishes numericPairs b7082) = true := by
  rw [show mixedCheck b7082 = true from (numericMixedCheck_eq b7082).symm.trans (by decide +kernel : numericMixedCheck b7082 = true), Bool.true_or]

private theorem pass7082 : (mixedCheck b7082 || distinguishes numericPairs b7082 || distinguishes (singletonReturnSignature [32]) b7082) = true := by
  rw [baseline7082, Bool.true_or]

def b7083 : Bucket := ([4820, 382, 1470], [[9, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7083 : b7083.2.all (fun w => decide (numericShortKey w = b7083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7083 : (mixedCheck b7083 || distinguishes numericPairs b7083) = true := by
  rw [show mixedCheck b7083 = true from (numericMixedCheck_eq b7083).symm.trans (by decide +kernel : numericMixedCheck b7083 = true), Bool.true_or]

private theorem pass7083 : (mixedCheck b7083 || distinguishes numericPairs b7083 || distinguishes (singletonReturnSignature [32]) b7083) = true := by
  rw [baseline7083, Bool.true_or]

def b7084 : Bucket := ([4820, 389, 1514], [[11, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7084 : b7084.2.all (fun w => decide (numericShortKey w = b7084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7084 : (mixedCheck b7084 || distinguishes numericPairs b7084) = true := by
  rw [show mixedCheck b7084 = true from (numericMixedCheck_eq b7084).symm.trans (by decide +kernel : numericMixedCheck b7084 = true), Bool.true_or]

private theorem pass7084 : (mixedCheck b7084 || distinguishes numericPairs b7084 || distinguishes (singletonReturnSignature [32]) b7084) = true := by
  rw [baseline7084, Bool.true_or]

def b7085 : Bucket := ([4821, 375, 1395], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7085 : b7085.2.all (fun w => decide (numericShortKey w = b7085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7085 : (mixedCheck b7085 || distinguishes numericPairs b7085) = true := by
  rw [show mixedCheck b7085 = true from (numericMixedCheck_eq b7085).symm.trans (by decide +kernel : numericMixedCheck b7085 = true), Bool.true_or]

private theorem pass7085 : (mixedCheck b7085 || distinguishes numericPairs b7085 || distinguishes (singletonReturnSignature [32]) b7085) = true := by
  rw [baseline7085, Bool.true_or]

def b7086 : Bucket := ([4821, 398, 1535], [[10, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7086 : b7086.2.all (fun w => decide (numericShortKey w = b7086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7086 : (mixedCheck b7086 || distinguishes numericPairs b7086) = true := by
  rw [show mixedCheck b7086 = true from (numericMixedCheck_eq b7086).symm.trans (by decide +kernel : numericMixedCheck b7086 = true), Bool.true_or]

private theorem pass7086 : (mixedCheck b7086 || distinguishes numericPairs b7086 || distinguishes (singletonReturnSignature [32]) b7086) = true := by
  rw [baseline7086, Bool.true_or]

def b7087 : Bucket := ([4822, 372, 1352], [[6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [7, 6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7087 : b7087.2.all (fun w => decide (numericShortKey w = b7087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7087 : (mixedCheck b7087 || distinguishes numericPairs b7087) = true := by
  have pass : numericMixedCheck b7087 = true :=
    numericMixedCheck_of_doubleton (a := [6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]) (b := [7, 6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_list_corner_return [7, 6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1] [6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1] 121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b7087, pass, Bool.true_or]

private theorem pass7087 : (mixedCheck b7087 || distinguishes numericPairs b7087 || distinguishes (singletonReturnSignature [32]) b7087) = true := by
  rw [baseline7087, Bool.true_or]

def b7088 : Bucket := ([4823, 389, 1489], [[11, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7088 : b7088.2.all (fun w => decide (numericShortKey w = b7088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7088 : (mixedCheck b7088 || distinguishes numericPairs b7088) = true := by
  rw [show mixedCheck b7088 = true from (numericMixedCheck_eq b7088).symm.trans (by decide +kernel : numericMixedCheck b7088 = true), Bool.true_or]

private theorem pass7088 : (mixedCheck b7088 || distinguishes numericPairs b7088 || distinguishes (singletonReturnSignature [32]) b7088) = true := by
  rw [baseline7088, Bool.true_or]

def b7089 : Bucket := ([4824, 384, 1402], [[7, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7089 : b7089.2.all (fun w => decide (numericShortKey w = b7089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7089 : (mixedCheck b7089 || distinguishes numericPairs b7089) = true := by
  rw [show mixedCheck b7089 = true from (numericMixedCheck_eq b7089).symm.trans (by decide +kernel : numericMixedCheck b7089 = true), Bool.true_or]

private theorem pass7089 : (mixedCheck b7089 || distinguishes numericPairs b7089 || distinguishes (singletonReturnSignature [32]) b7089) = true := by
  rw [baseline7089, Bool.true_or]

def b7090 : Bucket := ([4824, 394, 1516], [[11, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7090 : b7090.2.all (fun w => decide (numericShortKey w = b7090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7090 : (mixedCheck b7090 || distinguishes numericPairs b7090) = true := by
  rw [show mixedCheck b7090 = true from (numericMixedCheck_eq b7090).symm.trans (by decide +kernel : numericMixedCheck b7090 = true), Bool.true_or]

private theorem pass7090 : (mixedCheck b7090 || distinguishes numericPairs b7090 || distinguishes (singletonReturnSignature [32]) b7090) = true := by
  rw [baseline7090, Bool.true_or]

def b7091 : Bucket := ([4825, 382, 1460], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7091 : b7091.2.all (fun w => decide (numericShortKey w = b7091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7091 : (mixedCheck b7091 || distinguishes numericPairs b7091) = true := by
  rw [show mixedCheck b7091 = true from (numericMixedCheck_eq b7091).symm.trans (by decide +kernel : numericMixedCheck b7091 = true), Bool.true_or]

private theorem pass7091 : (mixedCheck b7091 || distinguishes numericPairs b7091 || distinguishes (singletonReturnSignature [32]) b7091) = true := by
  rw [baseline7091, Bool.true_or]

def b7092 : Bucket := ([4825, 395, 1541], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7092 : b7092.2.all (fun w => decide (numericShortKey w = b7092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7092 : (mixedCheck b7092 || distinguishes numericPairs b7092) = true := by
  rw [show mixedCheck b7092 = true from (numericMixedCheck_eq b7092).symm.trans (by decide +kernel : numericMixedCheck b7092 = true), Bool.true_or]

private theorem pass7092 : (mixedCheck b7092 || distinguishes numericPairs b7092 || distinguishes (singletonReturnSignature [32]) b7092) = true := by
  rw [baseline7092, Bool.true_or]

def b7093 : Bucket := ([4826, 355, 1266], [[7, 7, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs7093 : b7093.2.all (fun w => decide (numericShortKey w = b7093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7093 : (mixedCheck b7093 || distinguishes numericPairs b7093) = true := by
  rw [show mixedCheck b7093 = true from (numericMixedCheck_eq b7093).symm.trans (by decide +kernel : numericMixedCheck b7093 = true), Bool.true_or]

private theorem pass7093 : (mixedCheck b7093 || distinguishes numericPairs b7093 || distinguishes (singletonReturnSignature [32]) b7093) = true := by
  rw [baseline7093, Bool.true_or]

def b7094 : Bucket := ([4827, 376, 1367], [[9, 8, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7094 : b7094.2.all (fun w => decide (numericShortKey w = b7094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7094 : (mixedCheck b7094 || distinguishes numericPairs b7094) = true := by
  rw [show mixedCheck b7094 = true from (numericMixedCheck_eq b7094).symm.trans (by decide +kernel : numericMixedCheck b7094 = true), Bool.true_or]

private theorem pass7094 : (mixedCheck b7094 || distinguishes numericPairs b7094 || distinguishes (singletonReturnSignature [32]) b7094) = true := by
  rw [baseline7094, Bool.true_or]

def b7095 : Bucket := ([4827, 378, 1407], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7095 : b7095.2.all (fun w => decide (numericShortKey w = b7095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7095 : (mixedCheck b7095 || distinguishes numericPairs b7095) = true := by
  rw [show mixedCheck b7095 = true from (numericMixedCheck_eq b7095).symm.trans (by decide +kernel : numericMixedCheck b7095 = true), Bool.true_or]

private theorem pass7095 : (mixedCheck b7095 || distinguishes numericPairs b7095 || distinguishes (singletonReturnSignature [32]) b7095) = true := by
  rw [baseline7095, Bool.true_or]

def b7096 : Bucket := ([4827, 392, 1530], [[10, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7096 : b7096.2.all (fun w => decide (numericShortKey w = b7096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7096 : (mixedCheck b7096 || distinguishes numericPairs b7096) = true := by
  rw [show mixedCheck b7096 = true from (numericMixedCheck_eq b7096).symm.trans (by decide +kernel : numericMixedCheck b7096 = true), Bool.true_or]

private theorem pass7096 : (mixedCheck b7096 || distinguishes numericPairs b7096 || distinguishes (singletonReturnSignature [32]) b7096) = true := by
  rw [baseline7096, Bool.true_or]

def b7097 : Bucket := ([4827, 394, 1455], [[9, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7097 : b7097.2.all (fun w => decide (numericShortKey w = b7097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7097 : (mixedCheck b7097 || distinguishes numericPairs b7097) = true := by
  rw [show mixedCheck b7097 = true from (numericMixedCheck_eq b7097).symm.trans (by decide +kernel : numericMixedCheck b7097 = true), Bool.true_or]

private theorem pass7097 : (mixedCheck b7097 || distinguishes numericPairs b7097 || distinguishes (singletonReturnSignature [32]) b7097) = true := by
  rw [baseline7097, Bool.true_or]

def b7098 : Bucket := ([4827, 395, 1516], [[12, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7098 : b7098.2.all (fun w => decide (numericShortKey w = b7098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7098 : (mixedCheck b7098 || distinguishes numericPairs b7098) = true := by
  rw [show mixedCheck b7098 = true from (numericMixedCheck_eq b7098).symm.trans (by decide +kernel : numericMixedCheck b7098 = true), Bool.true_or]

private theorem pass7098 : (mixedCheck b7098 || distinguishes numericPairs b7098 || distinguishes (singletonReturnSignature [32]) b7098) = true := by
  rw [baseline7098, Bool.true_or]

def b7099 : Bucket := ([4828, 356, 1270], [[8, 7, 4, 4, 4, 4, 3, 2, 1]])

private theorem hs7099 : b7099.2.all (fun w => decide (numericShortKey w = b7099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7099 : (mixedCheck b7099 || distinguishes numericPairs b7099) = true := by
  rw [show mixedCheck b7099 = true from (numericMixedCheck_eq b7099).symm.trans (by decide +kernel : numericMixedCheck b7099 = true), Bool.true_or]

private theorem pass7099 : (mixedCheck b7099 || distinguishes numericPairs b7099 || distinguishes (singletonReturnSignature [32]) b7099) = true := by
  rw [baseline7099, Bool.true_or]

def b7100 : Bucket := ([4829, 372, 1406], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7100 : b7100.2.all (fun w => decide (numericShortKey w = b7100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7100 : (mixedCheck b7100 || distinguishes numericPairs b7100) = true := by
  rw [show mixedCheck b7100 = true from (numericMixedCheck_eq b7100).symm.trans (by decide +kernel : numericMixedCheck b7100 = true), Bool.true_or]

private theorem pass7100 : (mixedCheck b7100 || distinguishes numericPairs b7100 || distinguishes (singletonReturnSignature [32]) b7100) = true := by
  rw [baseline7100, Bool.true_or]

def b7101 : Bucket := ([4829, 374, 1381], [[8, 5, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7101 : b7101.2.all (fun w => decide (numericShortKey w = b7101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7101 : (mixedCheck b7101 || distinguishes numericPairs b7101) = true := by
  rw [show mixedCheck b7101 = true from (numericMixedCheck_eq b7101).symm.trans (by decide +kernel : numericMixedCheck b7101 = true), Bool.true_or]

private theorem pass7101 : (mixedCheck b7101 || distinguishes numericPairs b7101 || distinguishes (singletonReturnSignature [32]) b7101) = true := by
  rw [baseline7101, Bool.true_or]

def b7102 : Bucket := ([4829, 383, 1404], [[8, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7102 : b7102.2.all (fun w => decide (numericShortKey w = b7102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7102 : (mixedCheck b7102 || distinguishes numericPairs b7102) = true := by
  rw [show mixedCheck b7102 = true from (numericMixedCheck_eq b7102).symm.trans (by decide +kernel : numericMixedCheck b7102 = true), Bool.true_or]

private theorem pass7102 : (mixedCheck b7102 || distinguishes numericPairs b7102 || distinguishes (singletonReturnSignature [32]) b7102) = true := by
  rw [baseline7102, Bool.true_or]

def b7103 : Bucket := ([4830, 361, 1311], [[9, 5, 5, 4, 4, 4, 2, 2, 2], [9, 9, 6, 6, 3, 1, 1, 1, 1]])

private theorem hs7103 : b7103.2.all (fun w => decide (numericShortKey w = b7103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7103 : (mixedCheck b7103 || distinguishes numericPairs b7103) = true := by
  rw [show mixedCheck b7103 = true from (numericMixedCheck_eq b7103).symm.trans (by decide +kernel : numericMixedCheck b7103 = true), Bool.true_or]

private theorem pass7103 : (mixedCheck b7103 || distinguishes numericPairs b7103 || distinguishes (singletonReturnSignature [32]) b7103) = true := by
  rw [baseline7103, Bool.true_or]

def b7104 : Bucket := ([4830, 364, 1326], [[9, 5, 5, 5, 3, 3, 3, 2, 2], [9, 9, 7, 4, 4, 1, 1, 1, 1]])

private theorem hs7104 : b7104.2.all (fun w => decide (numericShortKey w = b7104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7104 : (mixedCheck b7104 || distinguishes numericPairs b7104) = true := by
  rw [show mixedCheck b7104 = true from (numericMixedCheck_eq b7104).symm.trans (by decide +kernel : numericMixedCheck b7104 = true), Bool.true_or]

private theorem pass7104 : (mixedCheck b7104 || distinguishes numericPairs b7104 || distinguishes (singletonReturnSignature [32]) b7104) = true := by
  rw [baseline7104, Bool.true_or]

def b7105 : Bucket := ([4830, 372, 1382], [[8, 5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7105 : b7105.2.all (fun w => decide (numericShortKey w = b7105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7105 : (mixedCheck b7105 || distinguishes numericPairs b7105) = true := by
  rw [show mixedCheck b7105 = true from (numericMixedCheck_eq b7105).symm.trans (by decide +kernel : numericMixedCheck b7105 = true), Bool.true_or]

private theorem pass7105 : (mixedCheck b7105 || distinguishes numericPairs b7105 || distinguishes (singletonReturnSignature [32]) b7105) = true := by
  rw [baseline7105, Bool.true_or]

def b7106 : Bucket := ([4830, 393, 1544], [[10, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7106 : b7106.2.all (fun w => decide (numericShortKey w = b7106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7106 : (mixedCheck b7106 || distinguishes numericPairs b7106) = true := by
  rw [show mixedCheck b7106 = true from (numericMixedCheck_eq b7106).symm.trans (by decide +kernel : numericMixedCheck b7106 = true), Bool.true_or]

private theorem pass7106 : (mixedCheck b7106 || distinguishes numericPairs b7106 || distinguishes (singletonReturnSignature [32]) b7106) = true := by
  rw [baseline7106, Bool.true_or]

def b7107 : Bucket := ([4830, 397, 1543], [[11, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7107 : b7107.2.all (fun w => decide (numericShortKey w = b7107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7107 : (mixedCheck b7107 || distinguishes numericPairs b7107) = true := by
  rw [show mixedCheck b7107 = true from (numericMixedCheck_eq b7107).symm.trans (by decide +kernel : numericMixedCheck b7107 = true), Bool.true_or]

private theorem pass7107 : (mixedCheck b7107 || distinguishes numericPairs b7107 || distinguishes (singletonReturnSignature [32]) b7107) = true := by
  rw [baseline7107, Bool.true_or]

def b7108 : Bucket := ([4831, 356, 1246], [[8, 7, 7, 4, 4, 3, 2, 2], [8, 8, 6, 5, 3, 3, 3, 1]])

private theorem hs7108 : b7108.2.all (fun w => decide (numericShortKey w = b7108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7108 : (mixedCheck b7108 || distinguishes numericPairs b7108) = true := by
  rw [show mixedCheck b7108 = true from (numericMixedCheck_eq b7108).symm.trans (by decide +kernel : numericMixedCheck b7108 = true), Bool.true_or]

private theorem pass7108 : (mixedCheck b7108 || distinguishes numericPairs b7108 || distinguishes (singletonReturnSignature [32]) b7108) = true := by
  rw [baseline7108, Bool.true_or]

def b7109 : Bucket := ([4831, 369, 1345], [[6, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7109 : b7109.2.all (fun w => decide (numericShortKey w = b7109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7109 : (mixedCheck b7109 || distinguishes numericPairs b7109) = true := by
  rw [show mixedCheck b7109 = true from (numericMixedCheck_eq b7109).symm.trans (by decide +kernel : numericMixedCheck b7109 = true), Bool.true_or]

private theorem pass7109 : (mixedCheck b7109 || distinguishes numericPairs b7109 || distinguishes (singletonReturnSignature [32]) b7109) = true := by
  rw [baseline7109, Bool.true_or]

def b7110 : Bucket := ([4831, 389, 1445], [[8, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7110 : b7110.2.all (fun w => decide (numericShortKey w = b7110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7110 : (mixedCheck b7110 || distinguishes numericPairs b7110) = true := by
  rw [show mixedCheck b7110 = true from (numericMixedCheck_eq b7110).symm.trans (by decide +kernel : numericMixedCheck b7110 = true), Bool.true_or]

private theorem pass7110 : (mixedCheck b7110 || distinguishes numericPairs b7110 || distinguishes (singletonReturnSignature [32]) b7110) = true := by
  rw [baseline7110, Bool.true_or]

def b7111 : Bucket := ([4832, 365, 1320], [[8, 7, 7, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7111 : b7111.2.all (fun w => decide (numericShortKey w = b7111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7111 : (mixedCheck b7111 || distinguishes numericPairs b7111) = true := by
  rw [show mixedCheck b7111 = true from (numericMixedCheck_eq b7111).symm.trans (by decide +kernel : numericMixedCheck b7111 = true), Bool.true_or]

private theorem pass7111 : (mixedCheck b7111 || distinguishes numericPairs b7111 || distinguishes (singletonReturnSignature [32]) b7111) = true := by
  rw [baseline7111, Bool.true_or]

def b7112 : Bucket := ([4832, 373, 1351], [[8, 7, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7112 : b7112.2.all (fun w => decide (numericShortKey w = b7112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7112 : (mixedCheck b7112 || distinguishes numericPairs b7112) = true := by
  rw [show mixedCheck b7112 = true from (numericMixedCheck_eq b7112).symm.trans (by decide +kernel : numericMixedCheck b7112 = true), Bool.true_or]

private theorem pass7112 : (mixedCheck b7112 || distinguishes numericPairs b7112 || distinguishes (singletonReturnSignature [32]) b7112) = true := by
  rw [baseline7112, Bool.true_or]

def b7113 : Bucket := ([4832, 373, 1371], [[9, 8, 8, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7113 : b7113.2.all (fun w => decide (numericShortKey w = b7113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7113 : (mixedCheck b7113 || distinguishes numericPairs b7113) = true := by
  rw [show mixedCheck b7113 = true from (numericMixedCheck_eq b7113).symm.trans (by decide +kernel : numericMixedCheck b7113 = true), Bool.true_or]

private theorem pass7113 : (mixedCheck b7113 || distinguishes numericPairs b7113 || distinguishes (singletonReturnSignature [32]) b7113) = true := by
  rw [baseline7113, Bool.true_or]

def b7114 : Bucket := ([4832, 385, 1442], [[9, 9, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7114 : b7114.2.all (fun w => decide (numericShortKey w = b7114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7114 : (mixedCheck b7114 || distinguishes numericPairs b7114) = true := by
  rw [show mixedCheck b7114 = true from (numericMixedCheck_eq b7114).symm.trans (by decide +kernel : numericMixedCheck b7114 = true), Bool.true_or]

private theorem pass7114 : (mixedCheck b7114 || distinguishes numericPairs b7114 || distinguishes (singletonReturnSignature [32]) b7114) = true := by
  rw [baseline7114, Bool.true_or]

def b7115 : Bucket := ([4833, 363, 1295], [[7, 7, 7, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs7115 : b7115.2.all (fun w => decide (numericShortKey w = b7115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7115 : (mixedCheck b7115 || distinguishes numericPairs b7115) = true := by
  rw [show mixedCheck b7115 = true from (numericMixedCheck_eq b7115).symm.trans (by decide +kernel : numericMixedCheck b7115 = true), Bool.true_or]

private theorem pass7115 : (mixedCheck b7115 || distinguishes numericPairs b7115 || distinguishes (singletonReturnSignature [32]) b7115) = true := by
  rw [baseline7115, Bool.true_or]

def b7116 : Bucket := ([4833, 402, 1544], [[11, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7116 : b7116.2.all (fun w => decide (numericShortKey w = b7116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7116 : (mixedCheck b7116 || distinguishes numericPairs b7116) = true := by
  rw [show mixedCheck b7116 = true from (numericMixedCheck_eq b7116).symm.trans (by decide +kernel : numericMixedCheck b7116 = true), Bool.true_or]

private theorem pass7116 : (mixedCheck b7116 || distinguishes numericPairs b7116 || distinguishes (singletonReturnSignature [32]) b7116) = true := by
  rw [baseline7116, Bool.true_or]

def b7117 : Bucket := ([4833, 405, 1581], [[13, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7117 : b7117.2.all (fun w => decide (numericShortKey w = b7117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7117 : (mixedCheck b7117 || distinguishes numericPairs b7117) = true := by
  rw [show mixedCheck b7117 = true from (numericMixedCheck_eq b7117).symm.trans (by decide +kernel : numericMixedCheck b7117 = true), Bool.true_or]

private theorem pass7117 : (mixedCheck b7117 || distinguishes numericPairs b7117 || distinguishes (singletonReturnSignature [32]) b7117) = true := by
  rw [baseline7117, Bool.true_or]

def b7118 : Bucket := ([4835, 372, 1367], [[7, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7118 : b7118.2.all (fun w => decide (numericShortKey w = b7118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7118 : (mixedCheck b7118 || distinguishes numericPairs b7118) = true := by
  rw [show mixedCheck b7118 = true from (numericMixedCheck_eq b7118).symm.trans (by decide +kernel : numericMixedCheck b7118 = true), Bool.true_or]

private theorem pass7118 : (mixedCheck b7118 || distinguishes numericPairs b7118 || distinguishes (singletonReturnSignature [32]) b7118) = true := by
  rw [baseline7118, Bool.true_or]

def b7119 : Bucket := ([4835, 375, 1423], [[8, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7119 : b7119.2.all (fun w => decide (numericShortKey w = b7119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7119 : (mixedCheck b7119 || distinguishes numericPairs b7119) = true := by
  rw [show mixedCheck b7119 = true from (numericMixedCheck_eq b7119).symm.trans (by decide +kernel : numericMixedCheck b7119 = true), Bool.true_or]

private theorem pass7119 : (mixedCheck b7119 || distinguishes numericPairs b7119 || distinguishes (singletonReturnSignature [32]) b7119) = true := by
  rw [baseline7119, Bool.true_or]

def b7120 : Bucket := ([4835, 378, 1440], [[10, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs7120 : b7120.2.all (fun w => decide (numericShortKey w = b7120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7120 : (mixedCheck b7120 || distinguishes numericPairs b7120) = true := by
  rw [show mixedCheck b7120 = true from (numericMixedCheck_eq b7120).symm.trans (by decide +kernel : numericMixedCheck b7120 = true), Bool.true_or]

private theorem pass7120 : (mixedCheck b7120 || distinguishes numericPairs b7120 || distinguishes (singletonReturnSignature [32]) b7120) = true := by
  rw [baseline7120, Bool.true_or]

def b7121 : Bucket := ([4835, 384, 1420], [[7, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7121 : b7121.2.all (fun w => decide (numericShortKey w = b7121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7121 : (mixedCheck b7121 || distinguishes numericPairs b7121) = true := by
  rw [show mixedCheck b7121 = true from (numericMixedCheck_eq b7121).symm.trans (by decide +kernel : numericMixedCheck b7121 = true), Bool.true_or]

private theorem pass7121 : (mixedCheck b7121 || distinguishes numericPairs b7121 || distinguishes (singletonReturnSignature [32]) b7121) = true := by
  rw [baseline7121, Bool.true_or]

def b7122 : Bucket := ([4835, 391, 1511], [[9, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7122 : b7122.2.all (fun w => decide (numericShortKey w = b7122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7122 : (mixedCheck b7122 || distinguishes numericPairs b7122) = true := by
  rw [show mixedCheck b7122 = true from (numericMixedCheck_eq b7122).symm.trans (by decide +kernel : numericMixedCheck b7122 = true), Bool.true_or]

private theorem pass7122 : (mixedCheck b7122 || distinguishes numericPairs b7122 || distinguishes (singletonReturnSignature [32]) b7122) = true := by
  rw [baseline7122, Bool.true_or]

def b7123 : Bucket := ([4835, 395, 1511], [[10, 8, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7123 : b7123.2.all (fun w => decide (numericShortKey w = b7123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7123 : (mixedCheck b7123 || distinguishes numericPairs b7123) = true := by
  rw [show mixedCheck b7123 = true from (numericMixedCheck_eq b7123).symm.trans (by decide +kernel : numericMixedCheck b7123 = true), Bool.true_or]

private theorem pass7123 : (mixedCheck b7123 || distinguishes numericPairs b7123 || distinguishes (singletonReturnSignature [32]) b7123) = true := by
  rw [baseline7123, Bool.true_or]

def b7124 : Bucket := ([4835, 396, 1560], [[10, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7124 : b7124.2.all (fun w => decide (numericShortKey w = b7124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7124 : (mixedCheck b7124 || distinguishes numericPairs b7124) = true := by
  rw [show mixedCheck b7124 = true from (numericMixedCheck_eq b7124).symm.trans (by decide +kernel : numericMixedCheck b7124 = true), Bool.true_or]

private theorem pass7124 : (mixedCheck b7124 || distinguishes numericPairs b7124 || distinguishes (singletonReturnSignature [32]) b7124) = true := by
  rw [baseline7124, Bool.true_or]

def b7125 : Bucket := ([4835, 399, 1540], [[11, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7125 : b7125.2.all (fun w => decide (numericShortKey w = b7125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7125 : (mixedCheck b7125 || distinguishes numericPairs b7125) = true := by
  rw [show mixedCheck b7125 = true from (numericMixedCheck_eq b7125).symm.trans (by decide +kernel : numericMixedCheck b7125 = true), Bool.true_or]

private theorem pass7125 : (mixedCheck b7125 || distinguishes numericPairs b7125 || distinguishes (singletonReturnSignature [32]) b7125) = true := by
  rw [baseline7125, Bool.true_or]

def b7126 : Bucket := ([4835, 402, 1584], [[12, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7126 : b7126.2.all (fun w => decide (numericShortKey w = b7126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7126 : (mixedCheck b7126 || distinguishes numericPairs b7126) = true := by
  rw [show mixedCheck b7126 = true from (numericMixedCheck_eq b7126).symm.trans (by decide +kernel : numericMixedCheck b7126 = true), Bool.true_or]

private theorem pass7126 : (mixedCheck b7126 || distinguishes numericPairs b7126 || distinguishes (singletonReturnSignature [32]) b7126) = true := by
  rw [baseline7126, Bool.true_or]

def b7127 : Bucket := ([4837, 366, 1295], [[7, 7, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs7127 : b7127.2.all (fun w => decide (numericShortKey w = b7127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7127 : (mixedCheck b7127 || distinguishes numericPairs b7127) = true := by
  rw [show mixedCheck b7127 = true from (numericMixedCheck_eq b7127).symm.trans (by decide +kernel : numericMixedCheck b7127 = true), Bool.true_or]

private theorem pass7127 : (mixedCheck b7127 || distinguishes numericPairs b7127 || distinguishes (singletonReturnSignature [32]) b7127) = true := by
  rw [baseline7127, Bool.true_or]

def b7128 : Bucket := ([4837, 368, 1348], [[9, 7, 7, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7128 : b7128.2.all (fun w => decide (numericShortKey w = b7128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7128 : (mixedCheck b7128 || distinguishes numericPairs b7128) = true := by
  rw [show mixedCheck b7128 = true from (numericMixedCheck_eq b7128).symm.trans (by decide +kernel : numericMixedCheck b7128 = true), Bool.true_or]

private theorem pass7128 : (mixedCheck b7128 || distinguishes numericPairs b7128 || distinguishes (singletonReturnSignature [32]) b7128) = true := by
  rw [baseline7128, Bool.true_or]

def b7129 : Bucket := ([4837, 372, 1346], [[7, 6, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7129 : b7129.2.all (fun w => decide (numericShortKey w = b7129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7129 : (mixedCheck b7129 || distinguishes numericPairs b7129) = true := by
  rw [show mixedCheck b7129 = true from (numericMixedCheck_eq b7129).symm.trans (by decide +kernel : numericMixedCheck b7129 = true), Bool.true_or]

private theorem pass7129 : (mixedCheck b7129 || distinguishes numericPairs b7129 || distinguishes (singletonReturnSignature [32]) b7129) = true := by
  rw [baseline7129, Bool.true_or]

def b7130 : Bucket := ([4837, 397, 1505], [[10, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7130 : b7130.2.all (fun w => decide (numericShortKey w = b7130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7130 : (mixedCheck b7130 || distinguishes numericPairs b7130) = true := by
  rw [show mixedCheck b7130 = true from (numericMixedCheck_eq b7130).symm.trans (by decide +kernel : numericMixedCheck b7130 = true), Bool.true_or]

private theorem pass7130 : (mixedCheck b7130 || distinguishes numericPairs b7130 || distinguishes (singletonReturnSignature [32]) b7130) = true := by
  rw [baseline7130, Bool.true_or]

def b7131 : Bucket := ([4838, 357, 1291], [[7, 5, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7131 : b7131.2.all (fun w => decide (numericShortKey w = b7131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7131 : (mixedCheck b7131 || distinguishes numericPairs b7131) = true := by
  rw [show mixedCheck b7131 = true from (numericMixedCheck_eq b7131).symm.trans (by decide +kernel : numericMixedCheck b7131 = true), Bool.true_or]

private theorem pass7131 : (mixedCheck b7131 || distinguishes numericPairs b7131 || distinguishes (singletonReturnSignature [32]) b7131) = true := by
  rw [baseline7131, Bool.true_or]

def b7132 : Bucket := ([4838, 378, 1418], [[8, 7, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs7132 : b7132.2.all (fun w => decide (numericShortKey w = b7132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7132 : (mixedCheck b7132 || distinguishes numericPairs b7132) = true := by
  rw [show mixedCheck b7132 = true from (numericMixedCheck_eq b7132).symm.trans (by decide +kernel : numericMixedCheck b7132 = true), Bool.true_or]

private theorem pass7132 : (mixedCheck b7132 || distinguishes numericPairs b7132 || distinguishes (singletonReturnSignature [32]) b7132) = true := by
  rw [baseline7132, Bool.true_or]

def b7133 : Bucket := ([4839, 355, 1271], [[7, 5, 5, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs7133 : b7133.2.all (fun w => decide (numericShortKey w = b7133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7133 : (mixedCheck b7133 || distinguishes numericPairs b7133) = true := by
  rw [show mixedCheck b7133 = true from (numericMixedCheck_eq b7133).symm.trans (by decide +kernel : numericMixedCheck b7133 = true), Bool.true_or]

private theorem pass7133 : (mixedCheck b7133 || distinguishes numericPairs b7133 || distinguishes (singletonReturnSignature [32]) b7133) = true := by
  rw [baseline7133, Bool.true_or]

def b7134 : Bucket := ([4839, 365, 1310], [[9, 7, 4, 3, 3, 3, 3, 3, 2], [9, 9, 8, 3, 2, 2, 2, 1, 1]])

private theorem hs7134 : b7134.2.all (fun w => decide (numericShortKey w = b7134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7134 : (mixedCheck b7134 || distinguishes numericPairs b7134) = true := by
  rw [show mixedCheck b7134 = true from (numericMixedCheck_eq b7134).symm.trans (by decide +kernel : numericMixedCheck b7134 = true), Bool.true_or]

private theorem pass7134 : (mixedCheck b7134 || distinguishes numericPairs b7134 || distinguishes (singletonReturnSignature [32]) b7134) = true := by
  rw [baseline7134, Bool.true_or]

def b7135 : Bucket := ([4839, 373, 1409], [[8, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7135 : b7135.2.all (fun w => decide (numericShortKey w = b7135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7135 : (mixedCheck b7135 || distinguishes numericPairs b7135) = true := by
  rw [show mixedCheck b7135 = true from (numericMixedCheck_eq b7135).symm.trans (by decide +kernel : numericMixedCheck b7135 = true), Bool.true_or]

private theorem pass7135 : (mixedCheck b7135 || distinguishes numericPairs b7135 || distinguishes (singletonReturnSignature [32]) b7135) = true := by
  rw [baseline7135, Bool.true_or]

def b7136 : Bucket := ([4840, 405, 1606], [[13, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7136 : b7136.2.all (fun w => decide (numericShortKey w = b7136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7136 : (mixedCheck b7136 || distinguishes numericPairs b7136) = true := by
  rw [show mixedCheck b7136 = true from (numericMixedCheck_eq b7136).symm.trans (by decide +kernel : numericMixedCheck b7136 = true), Bool.true_or]

private theorem pass7136 : (mixedCheck b7136 || distinguishes numericPairs b7136 || distinguishes (singletonReturnSignature [32]) b7136) = true := by
  rw [baseline7136, Bool.true_or]

def b7137 : Bucket := ([4842, 388, 1477], [[8, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7137 : b7137.2.all (fun w => decide (numericShortKey w = b7137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7137 : (mixedCheck b7137 || distinguishes numericPairs b7137) = true := by
  rw [show mixedCheck b7137 = true from (numericMixedCheck_eq b7137).symm.trans (by decide +kernel : numericMixedCheck b7137 = true), Bool.true_or]

private theorem pass7137 : (mixedCheck b7137 || distinguishes numericPairs b7137 || distinguishes (singletonReturnSignature [32]) b7137) = true := by
  rw [baseline7137, Bool.true_or]

def b7138 : Bucket := ([4843, 372, 1368], [[8, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7138 : b7138.2.all (fun w => decide (numericShortKey w = b7138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7138 : (mixedCheck b7138 || distinguishes numericPairs b7138) = true := by
  rw [show mixedCheck b7138 = true from (numericMixedCheck_eq b7138).symm.trans (by decide +kernel : numericMixedCheck b7138 = true), Bool.true_or]

private theorem pass7138 : (mixedCheck b7138 || distinguishes numericPairs b7138 || distinguishes (singletonReturnSignature [32]) b7138) = true := by
  rw [baseline7138, Bool.true_or]

def b7139 : Bucket := ([4843, 385, 1427], [[8, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7139 : b7139.2.all (fun w => decide (numericShortKey w = b7139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7139 : (mixedCheck b7139 || distinguishes numericPairs b7139) = true := by
  rw [show mixedCheck b7139 = true from (numericMixedCheck_eq b7139).symm.trans (by decide +kernel : numericMixedCheck b7139 = true), Bool.true_or]

private theorem pass7139 : (mixedCheck b7139 || distinguishes numericPairs b7139 || distinguishes (singletonReturnSignature [32]) b7139) = true := by
  rw [baseline7139, Bool.true_or]

def b7140 : Bucket := ([4844, 402, 1552], [[11, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7140 : b7140.2.all (fun w => decide (numericShortKey w = b7140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7140 : (mixedCheck b7140 || distinguishes numericPairs b7140) = true := by
  rw [show mixedCheck b7140 = true from (numericMixedCheck_eq b7140).symm.trans (by decide +kernel : numericMixedCheck b7140 = true), Bool.true_or]

private theorem pass7140 : (mixedCheck b7140 || distinguishes numericPairs b7140 || distinguishes (singletonReturnSignature [32]) b7140) = true := by
  rw [baseline7140, Bool.true_or]

def b7141 : Bucket := ([4845, 350, 1235], [[8, 7, 7, 5, 5, 2, 1, 1, 1]])

private theorem hs7141 : b7141.2.all (fun w => decide (numericShortKey w = b7141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7141 : (mixedCheck b7141 || distinguishes numericPairs b7141) = true := by
  rw [show mixedCheck b7141 = true from (numericMixedCheck_eq b7141).symm.trans (by decide +kernel : numericMixedCheck b7141 = true), Bool.true_or]

private theorem pass7141 : (mixedCheck b7141 || distinguishes numericPairs b7141 || distinguishes (singletonReturnSignature [32]) b7141) = true := by
  rw [baseline7141, Bool.true_or]

def b7142 : Bucket := ([4845, 375, 1391], [[7, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7142 : b7142.2.all (fun w => decide (numericShortKey w = b7142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7142 : (mixedCheck b7142 || distinguishes numericPairs b7142) = true := by
  rw [show mixedCheck b7142 = true from (numericMixedCheck_eq b7142).symm.trans (by decide +kernel : numericMixedCheck b7142 = true), Bool.true_or]

private theorem pass7142 : (mixedCheck b7142 || distinguishes numericPairs b7142 || distinguishes (singletonReturnSignature [32]) b7142) = true := by
  rw [baseline7142, Bool.true_or]

def b7143 : Bucket := ([4845, 385, 1425], [[8, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7143 : b7143.2.all (fun w => decide (numericShortKey w = b7143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7143 : (mixedCheck b7143 || distinguishes numericPairs b7143) = true := by
  rw [show mixedCheck b7143 = true from (numericMixedCheck_eq b7143).symm.trans (by decide +kernel : numericMixedCheck b7143 = true), Bool.true_or]

private theorem pass7143 : (mixedCheck b7143 || distinguishes numericPairs b7143 || distinguishes (singletonReturnSignature [32]) b7143) = true := by
  rw [baseline7143, Bool.true_or]

def b7144 : Bucket := ([4845, 395, 1494], [[9, 9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7144 : b7144.2.all (fun w => decide (numericShortKey w = b7144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7144 : (mixedCheck b7144 || distinguishes numericPairs b7144) = true := by
  rw [show mixedCheck b7144 = true from (numericMixedCheck_eq b7144).symm.trans (by decide +kernel : numericMixedCheck b7144 = true), Bool.true_or]

private theorem pass7144 : (mixedCheck b7144 || distinguishes numericPairs b7144 || distinguishes (singletonReturnSignature [32]) b7144) = true := by
  rw [baseline7144, Bool.true_or]

def b7145 : Bucket := ([4846, 397, 1528], [[10, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7145 : b7145.2.all (fun w => decide (numericShortKey w = b7145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7145 : (mixedCheck b7145 || distinguishes numericPairs b7145) = true := by
  rw [show mixedCheck b7145 = true from (numericMixedCheck_eq b7145).symm.trans (by decide +kernel : numericMixedCheck b7145 = true), Bool.true_or]

private theorem pass7145 : (mixedCheck b7145 || distinguishes numericPairs b7145 || distinguishes (singletonReturnSignature [32]) b7145) = true := by
  rw [baseline7145, Bool.true_or]

def b7146 : Bucket := ([4846, 400, 1568], [[11, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7146 : b7146.2.all (fun w => decide (numericShortKey w = b7146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7146 : (mixedCheck b7146 || distinguishes numericPairs b7146) = true := by
  rw [show mixedCheck b7146 = true from (numericMixedCheck_eq b7146).symm.trans (by decide +kernel : numericMixedCheck b7146 = true), Bool.true_or]

private theorem pass7146 : (mixedCheck b7146 || distinguishes numericPairs b7146 || distinguishes (singletonReturnSignature [32]) b7146) = true := by
  rw [baseline7146, Bool.true_or]

def b7147 : Bucket := ([4847, 356, 1247], [[8, 7, 7, 5, 3, 3, 2, 2], [8, 8, 6, 4, 4, 3, 3, 1]])

private theorem hs7147 : b7147.2.all (fun w => decide (numericShortKey w = b7147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7147 : (mixedCheck b7147 || distinguishes numericPairs b7147) = true := by
  rw [show mixedCheck b7147 = true from (numericMixedCheck_eq b7147).symm.trans (by decide +kernel : numericMixedCheck b7147 = true), Bool.true_or]

private theorem pass7147 : (mixedCheck b7147 || distinguishes numericPairs b7147 || distinguishes (singletonReturnSignature [32]) b7147) = true := by
  rw [baseline7147, Bool.true_or]

def b7148 : Bucket := ([4847, 379, 1355], [[9, 9, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs7148 : b7148.2.all (fun w => decide (numericShortKey w = b7148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7148 : (mixedCheck b7148 || distinguishes numericPairs b7148) = true := by
  rw [show mixedCheck b7148 = true from (numericMixedCheck_eq b7148).symm.trans (by decide +kernel : numericMixedCheck b7148 = true), Bool.true_or]

private theorem pass7148 : (mixedCheck b7148 || distinguishes numericPairs b7148 || distinguishes (singletonReturnSignature [32]) b7148) = true := by
  rw [baseline7148, Bool.true_or]

def b7149 : Bucket := ([4847, 403, 1554], [[11, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7149 : b7149.2.all (fun w => decide (numericShortKey w = b7149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7149 : (mixedCheck b7149 || distinguishes numericPairs b7149) = true := by
  rw [show mixedCheck b7149 = true from (numericMixedCheck_eq b7149).symm.trans (by decide +kernel : numericMixedCheck b7149 = true), Bool.true_or]

private theorem pass7149 : (mixedCheck b7149 || distinguishes numericPairs b7149 || distinguishes (singletonReturnSignature [32]) b7149) = true := by
  rw [baseline7149, Bool.true_or]

def b7150 : Bucket := ([4849, 380, 1417], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7150 : b7150.2.all (fun w => decide (numericShortKey w = b7150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7150 : (mixedCheck b7150 || distinguishes numericPairs b7150) = true := by
  rw [show mixedCheck b7150 = true from (numericMixedCheck_eq b7150).symm.trans (by decide +kernel : numericMixedCheck b7150 = true), Bool.true_or]

private theorem pass7150 : (mixedCheck b7150 || distinguishes numericPairs b7150 || distinguishes (singletonReturnSignature [32]) b7150) = true := by
  rw [baseline7150, Bool.true_or]

def b7151 : Bucket := ([4850, 385, 1490], [[10, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7151 : b7151.2.all (fun w => decide (numericShortKey w = b7151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7151 : (mixedCheck b7151 || distinguishes numericPairs b7151) = true := by
  rw [show mixedCheck b7151 = true from (numericMixedCheck_eq b7151).symm.trans (by decide +kernel : numericMixedCheck b7151 = true), Bool.true_or]

private theorem pass7151 : (mixedCheck b7151 || distinguishes numericPairs b7151 || distinguishes (singletonReturnSignature [32]) b7151) = true := by
  rw [baseline7151, Bool.true_or]

def b7152 : Bucket := ([4850, 394, 1508], [[9, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7152 : b7152.2.all (fun w => decide (numericShortKey w = b7152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7152 : (mixedCheck b7152 || distinguishes numericPairs b7152) = true := by
  rw [show mixedCheck b7152 = true from (numericMixedCheck_eq b7152).symm.trans (by decide +kernel : numericMixedCheck b7152 = true), Bool.true_or]

private theorem pass7152 : (mixedCheck b7152 || distinguishes numericPairs b7152 || distinguishes (singletonReturnSignature [32]) b7152) = true := by
  rw [baseline7152, Bool.true_or]

def b7153 : Bucket := ([4851, 387, 1471], [[8, 8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7153 : b7153.2.all (fun w => decide (numericShortKey w = b7153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7153 : (mixedCheck b7153 || distinguishes numericPairs b7153) = true := by
  rw [show mixedCheck b7153 = true from (numericMixedCheck_eq b7153).symm.trans (by decide +kernel : numericMixedCheck b7153 = true), Bool.true_or]

private theorem pass7153 : (mixedCheck b7153 || distinguishes numericPairs b7153 || distinguishes (singletonReturnSignature [32]) b7153) = true := by
  rw [baseline7153, Bool.true_or]

def b7154 : Bucket := ([4851, 400, 1525], [[11, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7154 : b7154.2.all (fun w => decide (numericShortKey w = b7154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7154 : (mixedCheck b7154 || distinguishes numericPairs b7154) = true := by
  rw [show mixedCheck b7154 = true from (numericMixedCheck_eq b7154).symm.trans (by decide +kernel : numericMixedCheck b7154 = true), Bool.true_or]

private theorem pass7154 : (mixedCheck b7154 || distinguishes numericPairs b7154 || distinguishes (singletonReturnSignature [32]) b7154) = true := by
  rw [baseline7154, Bool.true_or]

def b7155 : Bucket := ([4852, 383, 1426], [[9, 8, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs7155 : b7155.2.all (fun w => decide (numericShortKey w = b7155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7155 : (mixedCheck b7155 || distinguishes numericPairs b7155) = true := by
  rw [show mixedCheck b7155 = true from (numericMixedCheck_eq b7155).symm.trans (by decide +kernel : numericMixedCheck b7155 = true), Bool.true_or]

private theorem pass7155 : (mixedCheck b7155 || distinguishes numericPairs b7155 || distinguishes (singletonReturnSignature [32]) b7155) = true := by
  rw [baseline7155, Bool.true_or]

def b7156 : Bucket := ([4852, 386, 1442], [[9, 8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7156 : b7156.2.all (fun w => decide (numericShortKey w = b7156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7156 : (mixedCheck b7156 || distinguishes numericPairs b7156) = true := by
  rw [show mixedCheck b7156 = true from (numericMixedCheck_eq b7156).symm.trans (by decide +kernel : numericMixedCheck b7156 = true), Bool.true_or]

private theorem pass7156 : (mixedCheck b7156 || distinguishes numericPairs b7156 || distinguishes (singletonReturnSignature [32]) b7156) = true := by
  rw [baseline7156, Bool.true_or]

def b7157 : Bucket := ([4852, 393, 1471], [[9, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7157 : b7157.2.all (fun w => decide (numericShortKey w = b7157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7157 : (mixedCheck b7157 || distinguishes numericPairs b7157) = true := by
  rw [show mixedCheck b7157 = true from (numericMixedCheck_eq b7157).symm.trans (by decide +kernel : numericMixedCheck b7157 = true), Bool.true_or]

private theorem pass7157 : (mixedCheck b7157 || distinguishes numericPairs b7157 || distinguishes (singletonReturnSignature [32]) b7157) = true := by
  rw [baseline7157, Bool.true_or]

def b7158 : Bucket := ([4852, 401, 1573], [[11, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7158 : b7158.2.all (fun w => decide (numericShortKey w = b7158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7158 : (mixedCheck b7158 || distinguishes numericPairs b7158) = true := by
  rw [show mixedCheck b7158 = true from (numericMixedCheck_eq b7158).symm.trans (by decide +kernel : numericMixedCheck b7158 = true), Bool.true_or]

private theorem pass7158 : (mixedCheck b7158 || distinguishes numericPairs b7158 || distinguishes (singletonReturnSignature [32]) b7158) = true := by
  rw [baseline7158, Bool.true_or]

def b7159 : Bucket := ([4852, 403, 1557], [[11, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7159 : b7159.2.all (fun w => decide (numericShortKey w = b7159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7159 : (mixedCheck b7159 || distinguishes numericPairs b7159) = true := by
  rw [show mixedCheck b7159 = true from (numericMixedCheck_eq b7159).symm.trans (by decide +kernel : numericMixedCheck b7159 = true), Bool.true_or]

private theorem pass7159 : (mixedCheck b7159 || distinguishes numericPairs b7159 || distinguishes (singletonReturnSignature [32]) b7159) = true := by
  rw [baseline7159, Bool.true_or]

def b7160 : Bucket := ([4853, 359, 1303], [[8, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs7160 : b7160.2.all (fun w => decide (numericShortKey w = b7160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7160 : (mixedCheck b7160 || distinguishes numericPairs b7160) = true := by
  rw [show mixedCheck b7160 = true from (numericMixedCheck_eq b7160).symm.trans (by decide +kernel : numericMixedCheck b7160 = true), Bool.true_or]

private theorem pass7160 : (mixedCheck b7160 || distinguishes numericPairs b7160 || distinguishes (singletonReturnSignature [32]) b7160) = true := by
  rw [baseline7160, Bool.true_or]

def b7161 : Bucket := ([4853, 362, 1315], [[7, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7161 : b7161.2.all (fun w => decide (numericShortKey w = b7161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7161 : (mixedCheck b7161 || distinguishes numericPairs b7161) = true := by
  rw [show mixedCheck b7161 = true from (numericMixedCheck_eq b7161).symm.trans (by decide +kernel : numericMixedCheck b7161 = true), Bool.true_or]

private theorem pass7161 : (mixedCheck b7161 || distinguishes numericPairs b7161 || distinguishes (singletonReturnSignature [32]) b7161) = true := by
  rw [baseline7161, Bool.true_or]

def b7162 : Bucket := ([4853, 386, 1426], [[7, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7162 : b7162.2.all (fun w => decide (numericShortKey w = b7162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7162 : (mixedCheck b7162 || distinguishes numericPairs b7162) = true := by
  rw [show mixedCheck b7162 = true from (numericMixedCheck_eq b7162).symm.trans (by decide +kernel : numericMixedCheck b7162 = true), Bool.true_or]

private theorem pass7162 : (mixedCheck b7162 || distinguishes numericPairs b7162 || distinguishes (singletonReturnSignature [32]) b7162) = true := by
  rw [baseline7162, Bool.true_or]

def b7163 : Bucket := ([4853, 401, 1573], [[12, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7163 : b7163.2.all (fun w => decide (numericShortKey w = b7163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7163 : (mixedCheck b7163 || distinguishes numericPairs b7163) = true := by
  rw [show mixedCheck b7163 = true from (numericMixedCheck_eq b7163).symm.trans (by decide +kernel : numericMixedCheck b7163 = true), Bool.true_or]

private theorem pass7163 : (mixedCheck b7163 || distinguishes numericPairs b7163 || distinguishes (singletonReturnSignature [32]) b7163) = true := by
  rw [baseline7163, Bool.true_or]

def b7164 : Bucket := ([4853, 406, 1601], [[12, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7164 : b7164.2.all (fun w => decide (numericShortKey w = b7164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7164 : (mixedCheck b7164 || distinguishes numericPairs b7164) = true := by
  rw [show mixedCheck b7164 = true from (numericMixedCheck_eq b7164).symm.trans (by decide +kernel : numericMixedCheck b7164 = true), Bool.true_or]

private theorem pass7164 : (mixedCheck b7164 || distinguishes numericPairs b7164 || distinguishes (singletonReturnSignature [32]) b7164) = true := by
  rw [baseline7164, Bool.true_or]

def b7165 : Bucket := ([4854, 357, 1284], [[8, 5, 5, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs7165 : b7165.2.all (fun w => decide (numericShortKey w = b7165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7165 : (mixedCheck b7165 || distinguishes numericPairs b7165) = true := by
  rw [show mixedCheck b7165 = true from (numericMixedCheck_eq b7165).symm.trans (by decide +kernel : numericMixedCheck b7165 = true), Bool.true_or]

private theorem pass7165 : (mixedCheck b7165 || distinguishes numericPairs b7165 || distinguishes (singletonReturnSignature [32]) b7165) = true := by
  rw [baseline7165, Bool.true_or]

def b7166 : Bucket := ([4854, 367, 1369], [[9, 5, 5, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs7166 : b7166.2.all (fun w => decide (numericShortKey w = b7166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7166 : (mixedCheck b7166 || distinguishes numericPairs b7166) = true := by
  rw [show mixedCheck b7166 = true from (numericMixedCheck_eq b7166).symm.trans (by decide +kernel : numericMixedCheck b7166 = true), Bool.true_or]

private theorem pass7166 : (mixedCheck b7166 || distinguishes numericPairs b7166 || distinguishes (singletonReturnSignature [32]) b7166) = true := by
  rw [baseline7166, Bool.true_or]

def b7167 : Bucket := ([4854, 385, 1468], [[8, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7167 : b7167.2.all (fun w => decide (numericShortKey w = b7167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7167 : (mixedCheck b7167 || distinguishes numericPairs b7167) = true := by
  rw [show mixedCheck b7167 = true from (numericMixedCheck_eq b7167).symm.trans (by decide +kernel : numericMixedCheck b7167 = true), Bool.true_or]

private theorem pass7167 : (mixedCheck b7167 || distinguishes numericPairs b7167 || distinguishes (singletonReturnSignature [32]) b7167) = true := by
  rw [baseline7167, Bool.true_or]

def chunk55 : List Bucket := [b7040, b7041, b7042, b7043, b7044, b7045, b7046, b7047, b7048, b7049, b7050, b7051, b7052, b7053, b7054, b7055, b7056, b7057, b7058, b7059, b7060, b7061, b7062, b7063, b7064, b7065, b7066, b7067, b7068, b7069, b7070, b7071, b7072, b7073, b7074, b7075, b7076, b7077, b7078, b7079, b7080, b7081, b7082, b7083, b7084, b7085, b7086, b7087, b7088, b7089, b7090, b7091, b7092, b7093, b7094, b7095, b7096, b7097, b7098, b7099, b7100, b7101, b7102, b7103, b7104, b7105, b7106, b7107, b7108, b7109, b7110, b7111, b7112, b7113, b7114, b7115, b7116, b7117, b7118, b7119, b7120, b7121, b7122, b7123, b7124, b7125, b7126, b7127, b7128, b7129, b7130, b7131, b7132, b7133, b7134, b7135, b7136, b7137, b7138, b7139, b7140, b7141, b7142, b7143, b7144, b7145, b7146, b7147, b7148, b7149, b7150, b7151, b7152, b7153, b7154, b7155, b7156, b7157, b7158, b7159, b7160, b7161, b7162, b7163, b7164, b7165, b7166, b7167]

theorem chunk55_checks : chunk55.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk55, List.all_cons, List.all_nil, Bool.true_and, pass7040, pass7041, pass7042, pass7043, pass7044, pass7045, pass7046, pass7047, pass7048, pass7049, pass7050, pass7051, pass7052, pass7053, pass7054, pass7055, pass7056, pass7057, pass7058, pass7059, pass7060, pass7061, pass7062, pass7063, pass7064, pass7065, pass7066, pass7067, pass7068, pass7069, pass7070, pass7071, pass7072, pass7073, pass7074, pass7075, pass7076, pass7077, pass7078, pass7079, pass7080, pass7081, pass7082, pass7083, pass7084, pass7085, pass7086, pass7087, pass7088, pass7089, pass7090, pass7091, pass7092, pass7093, pass7094, pass7095, pass7096, pass7097, pass7098, pass7099, pass7100, pass7101, pass7102, pass7103, pass7104, pass7105, pass7106, pass7107, pass7108, pass7109, pass7110, pass7111, pass7112, pass7113, pass7114, pass7115, pass7116, pass7117, pass7118, pass7119, pass7120, pass7121, pass7122, pass7123, pass7124, pass7125, pass7126, pass7127, pass7128, pass7129, pass7130, pass7131, pass7132, pass7133, pass7134, pass7135, pass7136, pass7137, pass7138, pass7139, pass7140, pass7141, pass7142, pass7143, pass7144, pass7145, pass7146, pass7147, pass7148, pass7149, pass7150, pass7151, pass7152, pass7153, pass7154, pass7155, pass7156, pass7157, pass7158, pass7159, pass7160, pass7161, pass7162, pass7163, pass7164, pass7165, pass7166, pass7167]

theorem chunk55_keys : chunk55.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk55, List.all_cons, List.all_nil, Bool.true_and, hs7040, hs7041, hs7042, hs7043, hs7044, hs7045, hs7046, hs7047, hs7048, hs7049, hs7050, hs7051, hs7052, hs7053, hs7054, hs7055, hs7056, hs7057, hs7058, hs7059, hs7060, hs7061, hs7062, hs7063, hs7064, hs7065, hs7066, hs7067, hs7068, hs7069, hs7070, hs7071, hs7072, hs7073, hs7074, hs7075, hs7076, hs7077, hs7078, hs7079, hs7080, hs7081, hs7082, hs7083, hs7084, hs7085, hs7086, hs7087, hs7088, hs7089, hs7090, hs7091, hs7092, hs7093, hs7094, hs7095, hs7096, hs7097, hs7098, hs7099, hs7100, hs7101, hs7102, hs7103, hs7104, hs7105, hs7106, hs7107, hs7108, hs7109, hs7110, hs7111, hs7112, hs7113, hs7114, hs7115, hs7116, hs7117, hs7118, hs7119, hs7120, hs7121, hs7122, hs7123, hs7124, hs7125, hs7126, hs7127, hs7128, hs7129, hs7130, hs7131, hs7132, hs7133, hs7134, hs7135, hs7136, hs7137, hs7138, hs7139, hs7140, hs7141, hs7142, hs7143, hs7144, hs7145, hs7146, hs7147, hs7148, hs7149, hs7150, hs7151, hs7152, hs7153, hs7154, hs7155, hs7156, hs7157, hs7158, hs7159, hs7160, hs7161, hs7162, hs7163, hs7164, hs7165, hs7166, hs7167]

end AllDiagrams.NumericCompact37
