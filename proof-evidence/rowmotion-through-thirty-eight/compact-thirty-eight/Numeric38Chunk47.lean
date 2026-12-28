import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6016 : Bucket := ([4575, 365, 1285], [[7, 7, 6, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs6016 : b6016.2.all (fun w => decide (numericShortKey w = b6016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6016 : (mixedCheck b6016 || distinguishes numericPairs b6016) = true := by
  rw [show mixedCheck b6016 = true from (numericMixedCheck_eq b6016).symm.trans (by decide +kernel : numericMixedCheck b6016 = true), Bool.true_or]

private theorem pass6016 : (mixedCheck b6016 || distinguishes numericPairs b6016 || distinguishes area38Feature b6016) = true := by
  rw [baseline6016, Bool.true_or]

def b6017 : Bucket := ([4575, 370, 1298], [[8, 8, 8, 6, 2, 2, 2, 1, 1]])

private theorem hs6017 : b6017.2.all (fun w => decide (numericShortKey w = b6017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6017 : (mixedCheck b6017 || distinguishes numericPairs b6017) = true := by
  rw [show mixedCheck b6017 = true from (numericMixedCheck_eq b6017).symm.trans (by decide +kernel : numericMixedCheck b6017 = true), Bool.true_or]

private theorem pass6017 : (mixedCheck b6017 || distinguishes numericPairs b6017 || distinguishes area38Feature b6017) = true := by
  rw [baseline6017, Bool.true_or]

def b6018 : Bucket := ([4575, 397, 1495], [[8, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6018 : b6018.2.all (fun w => decide (numericShortKey w = b6018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6018 : (mixedCheck b6018 || distinguishes numericPairs b6018) = true := by
  rw [show mixedCheck b6018 = true from (numericMixedCheck_eq b6018).symm.trans (by decide +kernel : numericMixedCheck b6018 = true), Bool.true_or]

private theorem pass6018 : (mixedCheck b6018 || distinguishes numericPairs b6018 || distinguishes area38Feature b6018) = true := by
  rw [baseline6018, Bool.true_or]

def b6019 : Bucket := ([4575, 408, 1498], [[9, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6019 : b6019.2.all (fun w => decide (numericShortKey w = b6019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6019 : (mixedCheck b6019 || distinguishes numericPairs b6019) = true := by
  rw [show mixedCheck b6019 = true from (numericMixedCheck_eq b6019).symm.trans (by decide +kernel : numericMixedCheck b6019 = true), Bool.true_or]

private theorem pass6019 : (mixedCheck b6019 || distinguishes numericPairs b6019 || distinguishes area38Feature b6019) = true := by
  rw [baseline6019, Bool.true_or]

def b6020 : Bucket := ([4575, 411, 1525], [[8, 8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6020 : b6020.2.all (fun w => decide (numericShortKey w = b6020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6020 : (mixedCheck b6020 || distinguishes numericPairs b6020) = true := by
  rw [show mixedCheck b6020 = true from (numericMixedCheck_eq b6020).symm.trans (by decide +kernel : numericMixedCheck b6020 = true), Bool.true_or]

private theorem pass6020 : (mixedCheck b6020 || distinguishes numericPairs b6020 || distinguishes area38Feature b6020) = true := by
  rw [baseline6020, Bool.true_or]

def b6021 : Bucket := ([4576, 366, 1268], [[7, 5, 5, 5, 4, 4, 2, 2, 2, 2]])

private theorem hs6021 : b6021.2.all (fun w => decide (numericShortKey w = b6021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6021 : (mixedCheck b6021 || distinguishes numericPairs b6021) = true := by
  rw [show mixedCheck b6021 = true from (numericMixedCheck_eq b6021).symm.trans (by decide +kernel : numericMixedCheck b6021 = true), Bool.true_or]

private theorem pass6021 : (mixedCheck b6021 || distinguishes numericPairs b6021 || distinguishes area38Feature b6021) = true := by
  rw [baseline6021, Bool.true_or]

def b6022 : Bucket := ([4577, 370, 1278], [[7, 7, 6, 6, 4, 2, 2, 2, 2]])

private theorem hs6022 : b6022.2.all (fun w => decide (numericShortKey w = b6022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6022 : (mixedCheck b6022 || distinguishes numericPairs b6022) = true := by
  rw [show mixedCheck b6022 = true from (numericMixedCheck_eq b6022).symm.trans (by decide +kernel : numericMixedCheck b6022 = true), Bool.true_or]

private theorem pass6022 : (mixedCheck b6022 || distinguishes numericPairs b6022 || distinguishes area38Feature b6022) = true := by
  rw [baseline6022, Bool.true_or]

def b6023 : Bucket := ([4577, 372, 1308], [[6, 6, 6, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs6023 : b6023.2.all (fun w => decide (numericShortKey w = b6023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6023 : (mixedCheck b6023 || distinguishes numericPairs b6023) = true := by
  rw [show mixedCheck b6023 = true from (numericMixedCheck_eq b6023).symm.trans (by decide +kernel : numericMixedCheck b6023 = true), Bool.true_or]

private theorem pass6023 : (mixedCheck b6023 || distinguishes numericPairs b6023 || distinguishes area38Feature b6023) = true := by
  rw [baseline6023, Bool.true_or]

def b6024 : Bucket := ([4578, 350, 1190], [[8, 7, 5, 5, 5, 5, 2, 1], [8, 7, 6, 6, 6, 2, 2, 1]])

private theorem hs6024 : b6024.2.all (fun w => decide (numericShortKey w = b6024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6024 : (mixedCheck b6024 || distinguishes numericPairs b6024) = true := by
  rw [show mixedCheck b6024 = true from (numericMixedCheck_eq b6024).symm.trans (by decide +kernel : numericMixedCheck b6024 = true), Bool.true_or]

private theorem pass6024 : (mixedCheck b6024 || distinguishes numericPairs b6024 || distinguishes area38Feature b6024) = true := by
  rw [baseline6024, Bool.true_or]

def b6025 : Bucket := ([4578, 357, 1253], [[8, 5, 5, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs6025 : b6025.2.all (fun w => decide (numericShortKey w = b6025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6025 : (mixedCheck b6025 || distinguishes numericPairs b6025) = true := by
  rw [show mixedCheck b6025 = true from (numericMixedCheck_eq b6025).symm.trans (by decide +kernel : numericMixedCheck b6025 = true), Bool.true_or]

private theorem pass6025 : (mixedCheck b6025 || distinguishes numericPairs b6025 || distinguishes area38Feature b6025) = true := by
  rw [baseline6025, Bool.true_or]

def b6026 : Bucket := ([4578, 364, 1275], [[7, 7, 4, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs6026 : b6026.2.all (fun w => decide (numericShortKey w = b6026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6026 : (mixedCheck b6026 || distinguishes numericPairs b6026) = true := by
  rw [show mixedCheck b6026 = true from (numericMixedCheck_eq b6026).symm.trans (by decide +kernel : numericMixedCheck b6026 = true), Bool.true_or]

private theorem pass6026 : (mixedCheck b6026 || distinguishes numericPairs b6026 || distinguishes area38Feature b6026) = true := by
  rw [baseline6026, Bool.true_or]

def b6027 : Bucket := ([4578, 370, 1314], [[7, 5, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6027 : b6027.2.all (fun w => decide (numericShortKey w = b6027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6027 : (mixedCheck b6027 || distinguishes numericPairs b6027) = true := by
  rw [show mixedCheck b6027 = true from (numericMixedCheck_eq b6027).symm.trans (by decide +kernel : numericMixedCheck b6027 = true), Bool.true_or]

private theorem pass6027 : (mixedCheck b6027 || distinguishes numericPairs b6027 || distinguishes area38Feature b6027) = true := by
  rw [baseline6027, Bool.true_or]

def b6028 : Bucket := ([4578, 377, 1345], [[6, 6, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6028 : b6028.2.all (fun w => decide (numericShortKey w = b6028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6028 : (mixedCheck b6028 || distinguishes numericPairs b6028) = true := by
  rw [show mixedCheck b6028 = true from (numericMixedCheck_eq b6028).symm.trans (by decide +kernel : numericMixedCheck b6028 = true), Bool.true_or]

private theorem pass6028 : (mixedCheck b6028 || distinguishes numericPairs b6028 || distinguishes area38Feature b6028) = true := by
  rw [baseline6028, Bool.true_or]

def b6029 : Bucket := ([4578, 378, 1332], [[6, 6, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6029 : b6029.2.all (fun w => decide (numericShortKey w = b6029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6029 : (mixedCheck b6029 || distinguishes numericPairs b6029) = true := by
  rw [show mixedCheck b6029 = true from (numericMixedCheck_eq b6029).symm.trans (by decide +kernel : numericMixedCheck b6029 = true), Bool.true_or]

private theorem pass6029 : (mixedCheck b6029 || distinguishes numericPairs b6029 || distinguishes area38Feature b6029) = true := by
  rw [baseline6029, Bool.true_or]

def b6030 : Bucket := ([4578, 380, 1394], [[8, 4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs6030 : b6030.2.all (fun w => decide (numericShortKey w = b6030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6030 : (mixedCheck b6030 || distinguishes numericPairs b6030) = true := by
  rw [show mixedCheck b6030 = true from (numericMixedCheck_eq b6030).symm.trans (by decide +kernel : numericMixedCheck b6030 = true), Bool.true_or]

private theorem pass6030 : (mixedCheck b6030 || distinguishes numericPairs b6030 || distinguishes area38Feature b6030) = true := by
  rw [baseline6030, Bool.true_or]

def b6031 : Bucket := ([4578, 391, 1478], [[9, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6031 : b6031.2.all (fun w => decide (numericShortKey w = b6031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6031 : (mixedCheck b6031 || distinguishes numericPairs b6031) = true := by
  rw [show mixedCheck b6031 = true from (numericMixedCheck_eq b6031).symm.trans (by decide +kernel : numericMixedCheck b6031 = true), Bool.true_or]

private theorem pass6031 : (mixedCheck b6031 || distinguishes numericPairs b6031 || distinguishes area38Feature b6031) = true := by
  rw [baseline6031, Bool.true_or]

def b6032 : Bucket := ([4578, 392, 1446], [[7, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6032 : b6032.2.all (fun w => decide (numericShortKey w = b6032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6032 : (mixedCheck b6032 || distinguishes numericPairs b6032) = true := by
  rw [show mixedCheck b6032 = true from (numericMixedCheck_eq b6032).symm.trans (by decide +kernel : numericMixedCheck b6032 = true), Bool.true_or]

private theorem pass6032 : (mixedCheck b6032 || distinguishes numericPairs b6032 || distinguishes area38Feature b6032) = true := by
  rw [baseline6032, Bool.true_or]

def b6033 : Bucket := ([4580, 396, 1425], [[6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6033 : b6033.2.all (fun w => decide (numericShortKey w = b6033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6033 : (mixedCheck b6033 || distinguishes numericPairs b6033) = true := by
  rw [show mixedCheck b6033 = true from (numericMixedCheck_eq b6033).symm.trans (by decide +kernel : numericMixedCheck b6033 = true), Bool.true_or]

private theorem pass6033 : (mixedCheck b6033 || distinguishes numericPairs b6033 || distinguishes area38Feature b6033) = true := by
  rw [baseline6033, Bool.true_or]

def b6034 : Bucket := ([4581, 388, 1454], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6034 : b6034.2.all (fun w => decide (numericShortKey w = b6034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6034 : (mixedCheck b6034 || distinguishes numericPairs b6034) = true := by
  rw [show mixedCheck b6034 = true from (numericMixedCheck_eq b6034).symm.trans (by decide +kernel : numericMixedCheck b6034 = true), Bool.true_or]

private theorem pass6034 : (mixedCheck b6034 || distinguishes numericPairs b6034 || distinguishes area38Feature b6034) = true := by
  rw [baseline6034, Bool.true_or]

def b6035 : Bucket := ([4581, 411, 1510], [[8, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6035 : b6035.2.all (fun w => decide (numericShortKey w = b6035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6035 : (mixedCheck b6035 || distinguishes numericPairs b6035) = true := by
  rw [show mixedCheck b6035 = true from (numericMixedCheck_eq b6035).symm.trans (by decide +kernel : numericMixedCheck b6035 = true), Bool.true_or]

private theorem pass6035 : (mixedCheck b6035 || distinguishes numericPairs b6035 || distinguishes area38Feature b6035) = true := by
  rw [baseline6035, Bool.true_or]

def b6036 : Bucket := ([4582, 402, 1526], [[11, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6036 : b6036.2.all (fun w => decide (numericShortKey w = b6036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6036 : (mixedCheck b6036 || distinguishes numericPairs b6036) = true := by
  rw [show mixedCheck b6036 = true from (numericMixedCheck_eq b6036).symm.trans (by decide +kernel : numericMixedCheck b6036 = true), Bool.true_or]

private theorem pass6036 : (mixedCheck b6036 || distinguishes numericPairs b6036 || distinguishes area38Feature b6036) = true := by
  rw [baseline6036, Bool.true_or]

def b6037 : Bucket := ([4583, 367, 1283], [[6, 5, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs6037 : b6037.2.all (fun w => decide (numericShortKey w = b6037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6037 : (mixedCheck b6037 || distinguishes numericPairs b6037) = true := by
  rw [show mixedCheck b6037 = true from (numericMixedCheck_eq b6037).symm.trans (by decide +kernel : numericMixedCheck b6037 = true), Bool.true_or]

private theorem pass6037 : (mixedCheck b6037 || distinguishes numericPairs b6037 || distinguishes area38Feature b6037) = true := by
  rw [baseline6037, Bool.true_or]

def b6038 : Bucket := ([4585, 363, 1260], [[8, 6, 4, 4, 4, 3, 3, 3, 3]])

private theorem hs6038 : b6038.2.all (fun w => decide (numericShortKey w = b6038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6038 : (mixedCheck b6038 || distinguishes numericPairs b6038) = true := by
  rw [show mixedCheck b6038 = true from (numericMixedCheck_eq b6038).symm.trans (by decide +kernel : numericMixedCheck b6038 = true), Bool.true_or]

private theorem pass6038 : (mixedCheck b6038 || distinguishes numericPairs b6038 || distinguishes area38Feature b6038) = true := by
  rw [baseline6038, Bool.true_or]

def b6039 : Bucket := ([4585, 408, 1492], [[10, 10, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6039 : b6039.2.all (fun w => decide (numericShortKey w = b6039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6039 : (mixedCheck b6039 || distinguishes numericPairs b6039) = true := by
  rw [show mixedCheck b6039 = true from (numericMixedCheck_eq b6039).symm.trans (by decide +kernel : numericMixedCheck b6039 = true), Bool.true_or]

private theorem pass6039 : (mixedCheck b6039 || distinguishes numericPairs b6039 || distinguishes area38Feature b6039) = true := by
  rw [baseline6039, Bool.true_or]

def b6040 : Bucket := ([4585, 413, 1509], [[9, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6040 : b6040.2.all (fun w => decide (numericShortKey w = b6040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6040 : (mixedCheck b6040 || distinguishes numericPairs b6040) = true := by
  rw [show mixedCheck b6040 = true from (numericMixedCheck_eq b6040).symm.trans (by decide +kernel : numericMixedCheck b6040 = true), Bool.true_or]

private theorem pass6040 : (mixedCheck b6040 || distinguishes numericPairs b6040 || distinguishes area38Feature b6040) = true := by
  rw [baseline6040, Bool.true_or]

def b6041 : Bucket := ([4586, 388, 1433], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6041 : b6041.2.all (fun w => decide (numericShortKey w = b6041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6041 : (mixedCheck b6041 || distinguishes numericPairs b6041) = true := by
  rw [show mixedCheck b6041 = true from (numericMixedCheck_eq b6041).symm.trans (by decide +kernel : numericMixedCheck b6041 = true), Bool.true_or]

private theorem pass6041 : (mixedCheck b6041 || distinguishes numericPairs b6041 || distinguishes area38Feature b6041) = true := by
  rw [baseline6041, Bool.true_or]

def b6042 : Bucket := ([4586, 393, 1392], [[6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6042 : b6042.2.all (fun w => decide (numericShortKey w = b6042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6042 : (mixedCheck b6042 || distinguishes numericPairs b6042) = true := by
  rw [show mixedCheck b6042 = true from (numericMixedCheck_eq b6042).symm.trans (by decide +kernel : numericMixedCheck b6042 = true), Bool.true_or]

private theorem pass6042 : (mixedCheck b6042 || distinguishes numericPairs b6042 || distinguishes area38Feature b6042) = true := by
  rw [baseline6042, Bool.true_or]

def b6043 : Bucket := ([4586, 408, 1486], [[9, 8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6043 : b6043.2.all (fun w => decide (numericShortKey w = b6043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6043 : (mixedCheck b6043 || distinguishes numericPairs b6043) = true := by
  rw [show mixedCheck b6043 = true from (numericMixedCheck_eq b6043).symm.trans (by decide +kernel : numericMixedCheck b6043 = true), Bool.true_or]

private theorem pass6043 : (mixedCheck b6043 || distinguishes numericPairs b6043 || distinguishes area38Feature b6043) = true := by
  rw [baseline6043, Bool.true_or]

def b6044 : Bucket := ([4586, 417, 1636], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6044 : b6044.2.all (fun w => decide (numericShortKey w = b6044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6044 : (mixedCheck b6044 || distinguishes numericPairs b6044) = true := by
  rw [show mixedCheck b6044 = true from (numericMixedCheck_eq b6044).symm.trans (by decide +kernel : numericMixedCheck b6044 = true), Bool.true_or]

private theorem pass6044 : (mixedCheck b6044 || distinguishes numericPairs b6044 || distinguishes area38Feature b6044) = true := by
  rw [baseline6044, Bool.true_or]

def b6045 : Bucket := ([4587, 374, 1360], [[7, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs6045 : b6045.2.all (fun w => decide (numericShortKey w = b6045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6045 : (mixedCheck b6045 || distinguishes numericPairs b6045) = true := by
  rw [show mixedCheck b6045 = true from (numericMixedCheck_eq b6045).symm.trans (by decide +kernel : numericMixedCheck b6045 = true), Bool.true_or]

private theorem pass6045 : (mixedCheck b6045 || distinguishes numericPairs b6045 || distinguishes area38Feature b6045) = true := by
  rw [baseline6045, Bool.true_or]

def b6046 : Bucket := ([4588, 365, 1283], [[7, 7, 6, 6, 5, 3, 1, 1, 1, 1]])

private theorem hs6046 : b6046.2.all (fun w => decide (numericShortKey w = b6046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6046 : (mixedCheck b6046 || distinguishes numericPairs b6046) = true := by
  rw [show mixedCheck b6046 = true from (numericMixedCheck_eq b6046).symm.trans (by decide +kernel : numericMixedCheck b6046 = true), Bool.true_or]

private theorem pass6046 : (mixedCheck b6046 || distinguishes numericPairs b6046 || distinguishes area38Feature b6046) = true := by
  rw [baseline6046, Bool.true_or]

def b6047 : Bucket := ([4588, 370, 1302], [[6, 6, 6, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs6047 : b6047.2.all (fun w => decide (numericShortKey w = b6047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6047 : (mixedCheck b6047 || distinguishes numericPairs b6047) = true := by
  rw [show mixedCheck b6047 = true from (numericMixedCheck_eq b6047).symm.trans (by decide +kernel : numericMixedCheck b6047 = true), Bool.true_or]

private theorem pass6047 : (mixedCheck b6047 || distinguishes numericPairs b6047 || distinguishes area38Feature b6047) = true := by
  rw [baseline6047, Bool.true_or]

def b6048 : Bucket := ([4589, 366, 1277], [[6, 6, 5, 5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs6048 : b6048.2.all (fun w => decide (numericShortKey w = b6048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6048 : (mixedCheck b6048 || distinguishes numericPairs b6048) = true := by
  rw [show mixedCheck b6048 = true from (numericMixedCheck_eq b6048).symm.trans (by decide +kernel : numericMixedCheck b6048 = true), Bool.true_or]

private theorem pass6048 : (mixedCheck b6048 || distinguishes numericPairs b6048 || distinguishes area38Feature b6048) = true := by
  rw [baseline6048, Bool.true_or]

def b6049 : Bucket := ([4589, 383, 1406], [[8, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6049 : b6049.2.all (fun w => decide (numericShortKey w = b6049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6049 : (mixedCheck b6049 || distinguishes numericPairs b6049) = true := by
  rw [show mixedCheck b6049 = true from (numericMixedCheck_eq b6049).symm.trans (by decide +kernel : numericMixedCheck b6049 = true), Bool.true_or]

private theorem pass6049 : (mixedCheck b6049 || distinguishes numericPairs b6049 || distinguishes area38Feature b6049) = true := by
  rw [baseline6049, Bool.true_or]

def b6050 : Bucket := ([4589, 403, 1535], [[9, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6050 : b6050.2.all (fun w => decide (numericShortKey w = b6050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6050 : (mixedCheck b6050 || distinguishes numericPairs b6050) = true := by
  rw [show mixedCheck b6050 = true from (numericMixedCheck_eq b6050).symm.trans (by decide +kernel : numericMixedCheck b6050 = true), Bool.true_or]

private theorem pass6050 : (mixedCheck b6050 || distinguishes numericPairs b6050 || distinguishes area38Feature b6050) = true := by
  rw [baseline6050, Bool.true_or]

def b6051 : Bucket := ([4590, 356, 1205], [[7, 6, 5, 5, 5, 3, 3, 3, 1]])

private theorem hs6051 : b6051.2.all (fun w => decide (numericShortKey w = b6051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6051 : (mixedCheck b6051 || distinguishes numericPairs b6051) = true := by
  rw [show mixedCheck b6051 = true from (numericMixedCheck_eq b6051).symm.trans (by decide +kernel : numericMixedCheck b6051 = true), Bool.true_or]

private theorem pass6051 : (mixedCheck b6051 || distinguishes numericPairs b6051 || distinguishes area38Feature b6051) = true := by
  rw [baseline6051, Bool.true_or]

def b6052 : Bucket := ([4590, 358, 1255], [[8, 5, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs6052 : b6052.2.all (fun w => decide (numericShortKey w = b6052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6052 : (mixedCheck b6052 || distinguishes numericPairs b6052) = true := by
  rw [show mixedCheck b6052 = true from (numericMixedCheck_eq b6052).symm.trans (by decide +kernel : numericMixedCheck b6052 = true), Bool.true_or]

private theorem pass6052 : (mixedCheck b6052 || distinguishes numericPairs b6052 || distinguishes area38Feature b6052) = true := by
  rw [baseline6052, Bool.true_or]

def b6053 : Bucket := ([4590, 369, 1291], [[6, 6, 5, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs6053 : b6053.2.all (fun w => decide (numericShortKey w = b6053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6053 : (mixedCheck b6053 || distinguishes numericPairs b6053) = true := by
  rw [show mixedCheck b6053 = true from (numericMixedCheck_eq b6053).symm.trans (by decide +kernel : numericMixedCheck b6053 = true), Bool.true_or]

private theorem pass6053 : (mixedCheck b6053 || distinguishes numericPairs b6053 || distinguishes area38Feature b6053) = true := by
  rw [baseline6053, Bool.true_or]

def b6054 : Bucket := ([4590, 373, 1292], [[7, 7, 7, 5, 4, 2, 2, 2, 2]])

private theorem hs6054 : b6054.2.all (fun w => decide (numericShortKey w = b6054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6054 : (mixedCheck b6054 || distinguishes numericPairs b6054) = true := by
  rw [show mixedCheck b6054 = true from (numericMixedCheck_eq b6054).symm.trans (by decide +kernel : numericMixedCheck b6054 = true), Bool.true_or]

private theorem pass6054 : (mixedCheck b6054 || distinguishes numericPairs b6054 || distinguishes area38Feature b6054) = true := by
  rw [baseline6054, Bool.true_or]

def b6055 : Bucket := ([4590, 393, 1465], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6055 : b6055.2.all (fun w => decide (numericShortKey w = b6055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6055 : (mixedCheck b6055 || distinguishes numericPairs b6055) = true := by
  rw [show mixedCheck b6055 = true from (numericMixedCheck_eq b6055).symm.trans (by decide +kernel : numericMixedCheck b6055 = true), Bool.true_or]

private theorem pass6055 : (mixedCheck b6055 || distinguishes numericPairs b6055 || distinguishes area38Feature b6055) = true := by
  rw [baseline6055, Bool.true_or]

def b6056 : Bucket := ([4590, 393, 1478], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6056 : b6056.2.all (fun w => decide (numericShortKey w = b6056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6056 : (mixedCheck b6056 || distinguishes numericPairs b6056) = true := by
  rw [show mixedCheck b6056 = true from (numericMixedCheck_eq b6056).symm.trans (by decide +kernel : numericMixedCheck b6056 = true), Bool.true_or]

private theorem pass6056 : (mixedCheck b6056 || distinguishes numericPairs b6056 || distinguishes area38Feature b6056) = true := by
  rw [baseline6056, Bool.true_or]

def b6057 : Bucket := ([4590, 408, 1528], [[11, 9, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6057 : b6057.2.all (fun w => decide (numericShortKey w = b6057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6057 : (mixedCheck b6057 || distinguishes numericPairs b6057) = true := by
  rw [show mixedCheck b6057 = true from (numericMixedCheck_eq b6057).symm.trans (by decide +kernel : numericMixedCheck b6057 = true), Bool.true_or]

private theorem pass6057 : (mixedCheck b6057 || distinguishes numericPairs b6057 || distinguishes area38Feature b6057) = true := by
  rw [baseline6057, Bool.true_or]

def b6058 : Bucket := ([4592, 395, 1498], [[11, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1], [11, 7, 7, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6058 : b6058.2.all (fun w => decide (numericShortKey w = b6058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6058 : (mixedCheck b6058 || distinguishes numericPairs b6058) = true := by
  rw [show mixedCheck b6058 = true from (numericMixedCheck_eq b6058).symm.trans (by decide +kernel : numericMixedCheck b6058 = true), Bool.true_or]

private theorem pass6058 : (mixedCheck b6058 || distinguishes numericPairs b6058 || distinguishes area38Feature b6058) = true := by
  rw [baseline6058, Bool.true_or]

def b6059 : Bucket := ([4592, 408, 1533], [[12, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6059 : b6059.2.all (fun w => decide (numericShortKey w = b6059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6059 : (mixedCheck b6059 || distinguishes numericPairs b6059) = true := by
  rw [show mixedCheck b6059 = true from (numericMixedCheck_eq b6059).symm.trans (by decide +kernel : numericMixedCheck b6059 = true), Bool.true_or]

private theorem pass6059 : (mixedCheck b6059 || distinguishes numericPairs b6059 || distinguishes area38Feature b6059) = true := by
  rw [baseline6059, Bool.true_or]

def b6060 : Bucket := ([4593, 363, 1272], [[8, 5, 5, 4, 4, 4, 3, 3, 2]])

private theorem hs6060 : b6060.2.all (fun w => decide (numericShortKey w = b6060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6060 : (mixedCheck b6060 || distinguishes numericPairs b6060) = true := by
  rw [show mixedCheck b6060 = true from (numericMixedCheck_eq b6060).symm.trans (by decide +kernel : numericMixedCheck b6060 = true), Bool.true_or]

private theorem pass6060 : (mixedCheck b6060 || distinguishes numericPairs b6060 || distinguishes area38Feature b6060) = true := by
  rw [baseline6060, Bool.true_or]

def b6061 : Bucket := ([4593, 364, 1271], [[6, 5, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs6061 : b6061.2.all (fun w => decide (numericShortKey w = b6061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6061 : (mixedCheck b6061 || distinguishes numericPairs b6061) = true := by
  rw [show mixedCheck b6061 = true from (numericMixedCheck_eq b6061).symm.trans (by decide +kernel : numericMixedCheck b6061 = true), Bool.true_or]

private theorem pass6061 : (mixedCheck b6061 || distinguishes numericPairs b6061 || distinguishes area38Feature b6061) = true := by
  rw [baseline6061, Bool.true_or]

def b6062 : Bucket := ([4593, 377, 1330], [[6, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6062 : b6062.2.all (fun w => decide (numericShortKey w = b6062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6062 : (mixedCheck b6062 || distinguishes numericPairs b6062) = true := by
  rw [show mixedCheck b6062 = true from (numericMixedCheck_eq b6062).symm.trans (by decide +kernel : numericMixedCheck b6062 = true), Bool.true_or]

private theorem pass6062 : (mixedCheck b6062 || distinguishes numericPairs b6062 || distinguishes area38Feature b6062) = true := by
  rw [baseline6062, Bool.true_or]

def b6063 : Bucket := ([4593, 384, 1395], [[6, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6063 : b6063.2.all (fun w => decide (numericShortKey w = b6063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6063 : (mixedCheck b6063 || distinguishes numericPairs b6063) = true := by
  rw [show mixedCheck b6063 = true from (numericMixedCheck_eq b6063).symm.trans (by decide +kernel : numericMixedCheck b6063 = true), Bool.true_or]

private theorem pass6063 : (mixedCheck b6063 || distinguishes numericPairs b6063 || distinguishes area38Feature b6063) = true := by
  rw [baseline6063, Bool.true_or]

def b6064 : Bucket := ([4593, 423, 1618], [[12, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6064 : b6064.2.all (fun w => decide (numericShortKey w = b6064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6064 : (mixedCheck b6064 || distinguishes numericPairs b6064) = true := by
  rw [show mixedCheck b6064 = true from (numericMixedCheck_eq b6064).symm.trans (by decide +kernel : numericMixedCheck b6064 = true), Bool.true_or]

private theorem pass6064 : (mixedCheck b6064 || distinguishes numericPairs b6064 || distinguishes area38Feature b6064) = true := by
  rw [baseline6064, Bool.true_or]

def b6065 : Bucket := ([4594, 370, 1296], [[6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6065 : b6065.2.all (fun w => decide (numericShortKey w = b6065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6065 : (mixedCheck b6065 || distinguishes numericPairs b6065) = true := by
  rw [show mixedCheck b6065 = true from (numericMixedCheck_eq b6065).symm.trans (by decide +kernel : numericMixedCheck b6065 = true), Bool.true_or]

private theorem pass6065 : (mixedCheck b6065 || distinguishes numericPairs b6065 || distinguishes area38Feature b6065) = true := by
  rw [baseline6065, Bool.true_or]

def b6066 : Bucket := ([4595, 356, 1211], [[8, 6, 6, 6, 4, 4, 3, 1], [8, 7, 7, 6, 4, 4, 1, 1]])

private theorem hs6066 : b6066.2.all (fun w => decide (numericShortKey w = b6066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6066 : (mixedCheck b6066 || distinguishes numericPairs b6066) = true := by
  rw [show mixedCheck b6066 = true from (numericMixedCheck_eq b6066).symm.trans (by decide +kernel : numericMixedCheck b6066 = true), Bool.true_or]

private theorem pass6066 : (mixedCheck b6066 || distinguishes numericPairs b6066 || distinguishes area38Feature b6066) = true := by
  rw [baseline6066, Bool.true_or]

def b6067 : Bucket := ([4597, 358, 1233], [[7, 5, 5, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs6067 : b6067.2.all (fun w => decide (numericShortKey w = b6067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6067 : (mixedCheck b6067 || distinguishes numericPairs b6067) = true := by
  rw [show mixedCheck b6067 = true from (numericMixedCheck_eq b6067).symm.trans (by decide +kernel : numericMixedCheck b6067 = true), Bool.true_or]

private theorem pass6067 : (mixedCheck b6067 || distinguishes numericPairs b6067 || distinguishes area38Feature b6067) = true := by
  rw [baseline6067, Bool.true_or]

def b6068 : Bucket := ([4597, 391, 1462], [[9, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6068 : b6068.2.all (fun w => decide (numericShortKey w = b6068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6068 : (mixedCheck b6068 || distinguishes numericPairs b6068) = true := by
  rw [show mixedCheck b6068 = true from (numericMixedCheck_eq b6068).symm.trans (by decide +kernel : numericMixedCheck b6068 = true), Bool.true_or]

private theorem pass6068 : (mixedCheck b6068 || distinguishes numericPairs b6068 || distinguishes area38Feature b6068) = true := by
  rw [baseline6068, Bool.true_or]

def b6069 : Bucket := ([4597, 395, 1474], [[10, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6069 : b6069.2.all (fun w => decide (numericShortKey w = b6069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6069 : (mixedCheck b6069 || distinguishes numericPairs b6069) = true := by
  rw [show mixedCheck b6069 = true from (numericMixedCheck_eq b6069).symm.trans (by decide +kernel : numericMixedCheck b6069 = true), Bool.true_or]

private theorem pass6069 : (mixedCheck b6069 || distinguishes numericPairs b6069 || distinguishes area38Feature b6069) = true := by
  rw [baseline6069, Bool.true_or]

def b6070 : Bucket := ([4598, 379, 1340], [[6, 5, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6070 : b6070.2.all (fun w => decide (numericShortKey w = b6070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6070 : (mixedCheck b6070 || distinguishes numericPairs b6070) = true := by
  rw [show mixedCheck b6070 = true from (numericMixedCheck_eq b6070).symm.trans (by decide +kernel : numericMixedCheck b6070 = true), Bool.true_or]

private theorem pass6070 : (mixedCheck b6070 || distinguishes numericPairs b6070 || distinguishes area38Feature b6070) = true := by
  rw [baseline6070, Bool.true_or]

def b6071 : Bucket := ([4599, 375, 1347], [[6, 6, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs6071 : b6071.2.all (fun w => decide (numericShortKey w = b6071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6071 : (mixedCheck b6071 || distinguishes numericPairs b6071) = true := by
  rw [show mixedCheck b6071 = true from (numericMixedCheck_eq b6071).symm.trans (by decide +kernel : numericMixedCheck b6071 = true), Bool.true_or]

private theorem pass6071 : (mixedCheck b6071 || distinguishes numericPairs b6071 || distinguishes area38Feature b6071) = true := by
  rw [baseline6071, Bool.true_or]

def b6072 : Bucket := ([4599, 378, 1345], [[6, 5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6072 : b6072.2.all (fun w => decide (numericShortKey w = b6072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6072 : (mixedCheck b6072 || distinguishes numericPairs b6072) = true := by
  rw [show mixedCheck b6072 = true from (numericMixedCheck_eq b6072).symm.trans (by decide +kernel : numericMixedCheck b6072 = true), Bool.true_or]

private theorem pass6072 : (mixedCheck b6072 || distinguishes numericPairs b6072 || distinguishes area38Feature b6072) = true := by
  rw [baseline6072, Bool.true_or]

def b6073 : Bucket := ([4599, 388, 1402], [[8, 7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6073 : b6073.2.all (fun w => decide (numericShortKey w = b6073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6073 : (mixedCheck b6073 || distinguishes numericPairs b6073) = true := by
  rw [show mixedCheck b6073 = true from (numericMixedCheck_eq b6073).symm.trans (by decide +kernel : numericMixedCheck b6073 = true), Bool.true_or]

private theorem pass6073 : (mixedCheck b6073 || distinguishes numericPairs b6073 || distinguishes area38Feature b6073) = true := by
  rw [baseline6073, Bool.true_or]

def b6074 : Bucket := ([4599, 393, 1453], [[7, 7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6074 : b6074.2.all (fun w => decide (numericShortKey w = b6074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6074 : (mixedCheck b6074 || distinguishes numericPairs b6074) = true := by
  rw [show mixedCheck b6074 = true from (numericMixedCheck_eq b6074).symm.trans (by decide +kernel : numericMixedCheck b6074 = true), Bool.true_or]

private theorem pass6074 : (mixedCheck b6074 || distinguishes numericPairs b6074 || distinguishes area38Feature b6074) = true := by
  rw [baseline6074, Bool.true_or]

def b6075 : Bucket := ([4599, 395, 1487], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6075 : b6075.2.all (fun w => decide (numericShortKey w = b6075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6075 : (mixedCheck b6075 || distinguishes numericPairs b6075) = true := by
  rw [show mixedCheck b6075 = true from (numericMixedCheck_eq b6075).symm.trans (by decide +kernel : numericMixedCheck b6075 = true), Bool.true_or]

private theorem pass6075 : (mixedCheck b6075 || distinguishes numericPairs b6075 || distinguishes area38Feature b6075) = true := by
  rw [baseline6075, Bool.true_or]

def b6076 : Bucket := ([4599, 416, 1556], [[12, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6076 : b6076.2.all (fun w => decide (numericShortKey w = b6076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6076 : (mixedCheck b6076 || distinguishes numericPairs b6076) = true := by
  rw [show mixedCheck b6076 = true from (numericMixedCheck_eq b6076).symm.trans (by decide +kernel : numericMixedCheck b6076 = true), Bool.true_or]

private theorem pass6076 : (mixedCheck b6076 || distinguishes numericPairs b6076 || distinguishes area38Feature b6076) = true := by
  rw [baseline6076, Bool.true_or]

def b6077 : Bucket := ([4600, 381, 1350], [[9, 9, 9, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6077 : b6077.2.all (fun w => decide (numericShortKey w = b6077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6077 : (mixedCheck b6077 || distinguishes numericPairs b6077) = true := by
  rw [show mixedCheck b6077 = true from (numericMixedCheck_eq b6077).symm.trans (by decide +kernel : numericMixedCheck b6077 = true), Bool.true_or]

private theorem pass6077 : (mixedCheck b6077 || distinguishes numericPairs b6077 || distinguishes area38Feature b6077) = true := by
  rw [baseline6077, Bool.true_or]

def b6078 : Bucket := ([4600, 399, 1427], [[7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6078 : b6078.2.all (fun w => decide (numericShortKey w = b6078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6078 : (mixedCheck b6078 || distinguishes numericPairs b6078) = true := by
  rw [show mixedCheck b6078 = true from (numericMixedCheck_eq b6078).symm.trans (by decide +kernel : numericMixedCheck b6078 = true), Bool.true_or]

private theorem pass6078 : (mixedCheck b6078 || distinguishes numericPairs b6078 || distinguishes area38Feature b6078) = true := by
  rw [baseline6078, Bool.true_or]

def b6079 : Bucket := ([4600, 411, 1511], [[9, 9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6079 : b6079.2.all (fun w => decide (numericShortKey w = b6079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6079 : (mixedCheck b6079 || distinguishes numericPairs b6079) = true := by
  rw [show mixedCheck b6079 = true from (numericMixedCheck_eq b6079).symm.trans (by decide +kernel : numericMixedCheck b6079 = true), Bool.true_or]

private theorem pass6079 : (mixedCheck b6079 || distinguishes numericPairs b6079 || distinguishes area38Feature b6079) = true := by
  rw [baseline6079, Bool.true_or]

def b6080 : Bucket := ([4601, 378, 1334], [[6, 6, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6080 : b6080.2.all (fun w => decide (numericShortKey w = b6080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6080 : (mixedCheck b6080 || distinguishes numericPairs b6080) = true := by
  rw [show mixedCheck b6080 = true from (numericMixedCheck_eq b6080).symm.trans (by decide +kernel : numericMixedCheck b6080 = true), Bool.true_or]

private theorem pass6080 : (mixedCheck b6080 || distinguishes numericPairs b6080 || distinguishes area38Feature b6080) = true := by
  rw [baseline6080, Bool.true_or]

def b6081 : Bucket := ([4601, 389, 1409], [[9, 8, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs6081 : b6081.2.all (fun w => decide (numericShortKey w = b6081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6081 : (mixedCheck b6081 || distinguishes numericPairs b6081) = true := by
  rw [show mixedCheck b6081 = true from (numericMixedCheck_eq b6081).symm.trans (by decide +kernel : numericMixedCheck b6081 = true), Bool.true_or]

private theorem pass6081 : (mixedCheck b6081 || distinguishes numericPairs b6081 || distinguishes area38Feature b6081) = true := by
  rw [baseline6081, Bool.true_or]

def b6082 : Bucket := ([4601, 389, 1461], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6082 : b6082.2.all (fun w => decide (numericShortKey w = b6082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6082 : (mixedCheck b6082 || distinguishes numericPairs b6082) = true := by
  rw [show mixedCheck b6082 = true from (numericMixedCheck_eq b6082).symm.trans (by decide +kernel : numericMixedCheck b6082 = true), Bool.true_or]

private theorem pass6082 : (mixedCheck b6082 || distinguishes numericPairs b6082 || distinguishes area38Feature b6082) = true := by
  rw [baseline6082, Bool.true_or]

def b6083 : Bucket := ([4601, 404, 1493], [[8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6083 : b6083.2.all (fun w => decide (numericShortKey w = b6083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6083 : (mixedCheck b6083 || distinguishes numericPairs b6083) = true := by
  rw [show mixedCheck b6083 = true from (numericMixedCheck_eq b6083).symm.trans (by decide +kernel : numericMixedCheck b6083 = true), Bool.true_or]

private theorem pass6083 : (mixedCheck b6083 || distinguishes numericPairs b6083 || distinguishes area38Feature b6083) = true := by
  rw [baseline6083, Bool.true_or]

def b6084 : Bucket := ([4602, 382, 1401], [[7, 6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6084 : b6084.2.all (fun w => decide (numericShortKey w = b6084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6084 : (mixedCheck b6084 || distinguishes numericPairs b6084) = true := by
  rw [show mixedCheck b6084 = true from (numericMixedCheck_eq b6084).symm.trans (by decide +kernel : numericMixedCheck b6084 = true), Bool.true_or]

private theorem pass6084 : (mixedCheck b6084 || distinguishes numericPairs b6084 || distinguishes area38Feature b6084) = true := by
  rw [baseline6084, Bool.true_or]

def b6085 : Bucket := ([4602, 392, 1426], [[6, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6085 : b6085.2.all (fun w => decide (numericShortKey w = b6085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6085 : (mixedCheck b6085 || distinguishes numericPairs b6085) = true := by
  rw [show mixedCheck b6085 = true from (numericMixedCheck_eq b6085).symm.trans (by decide +kernel : numericMixedCheck b6085 = true), Bool.true_or]

private theorem pass6085 : (mixedCheck b6085 || distinguishes numericPairs b6085 || distinguishes area38Feature b6085) = true := by
  rw [baseline6085, Bool.true_or]

def b6086 : Bucket := ([4603, 369, 1278], [[7, 7, 5, 5, 3, 3, 3, 3, 2]])

private theorem hs6086 : b6086.2.all (fun w => decide (numericShortKey w = b6086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6086 : (mixedCheck b6086 || distinguishes numericPairs b6086) = true := by
  rw [show mixedCheck b6086 = true from (numericMixedCheck_eq b6086).symm.trans (by decide +kernel : numericMixedCheck b6086 = true), Bool.true_or]

private theorem pass6086 : (mixedCheck b6086 || distinguishes numericPairs b6086 || distinguishes area38Feature b6086) = true := by
  rw [baseline6086, Bool.true_or]

def b6087 : Bucket := ([4603, 369, 1299], [[7, 6, 6, 6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs6087 : b6087.2.all (fun w => decide (numericShortKey w = b6087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6087 : (mixedCheck b6087 || distinguishes numericPairs b6087) = true := by
  rw [show mixedCheck b6087 = true from (numericMixedCheck_eq b6087).symm.trans (by decide +kernel : numericMixedCheck b6087 = true), Bool.true_or]

private theorem pass6087 : (mixedCheck b6087 || distinguishes numericPairs b6087 || distinguishes area38Feature b6087) = true := by
  rw [baseline6087, Bool.true_or]

def b6088 : Bucket := ([4603, 412, 1541], [[10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6088 : b6088.2.all (fun w => decide (numericShortKey w = b6088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6088 : (mixedCheck b6088 || distinguishes numericPairs b6088) = true := by
  rw [show mixedCheck b6088 = true from (numericMixedCheck_eq b6088).symm.trans (by decide +kernel : numericMixedCheck b6088 = true), Bool.true_or]

private theorem pass6088 : (mixedCheck b6088 || distinguishes numericPairs b6088 || distinguishes area38Feature b6088) = true := by
  rw [baseline6088, Bool.true_or]

def b6089 : Bucket := ([4604, 390, 1445], [[7, 7, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6089 : b6089.2.all (fun w => decide (numericShortKey w = b6089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6089 : (mixedCheck b6089 || distinguishes numericPairs b6089) = true := by
  rw [show mixedCheck b6089 = true from (numericMixedCheck_eq b6089).symm.trans (by decide +kernel : numericMixedCheck b6089 = true), Bool.true_or]

private theorem pass6089 : (mixedCheck b6089 || distinguishes numericPairs b6089 || distinguishes area38Feature b6089) = true := by
  rw [baseline6089, Bool.true_or]

def b6090 : Bucket := ([4604, 410, 1511], [[11, 11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6090 : b6090.2.all (fun w => decide (numericShortKey w = b6090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6090 : (mixedCheck b6090 || distinguishes numericPairs b6090) = true := by
  rw [show mixedCheck b6090 = true from (numericMixedCheck_eq b6090).symm.trans (by decide +kernel : numericMixedCheck b6090 = true), Bool.true_or]

private theorem pass6090 : (mixedCheck b6090 || distinguishes numericPairs b6090 || distinguishes area38Feature b6090) = true := by
  rw [baseline6090, Bool.true_or]

def b6091 : Bucket := ([4605, 393, 1448], [[8, 8, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs6091 : b6091.2.all (fun w => decide (numericShortKey w = b6091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6091 : (mixedCheck b6091 || distinguishes numericPairs b6091) = true := by
  rw [show mixedCheck b6091 = true from (numericMixedCheck_eq b6091).symm.trans (by decide +kernel : numericMixedCheck b6091 = true), Bool.true_or]

private theorem pass6091 : (mixedCheck b6091 || distinguishes numericPairs b6091 || distinguishes area38Feature b6091) = true := by
  rw [baseline6091, Bool.true_or]

def b6092 : Bucket := ([4605, 395, 1456], [[7, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6092 : b6092.2.all (fun w => decide (numericShortKey w = b6092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6092 : (mixedCheck b6092 || distinguishes numericPairs b6092) = true := by
  rw [show mixedCheck b6092 = true from (numericMixedCheck_eq b6092).symm.trans (by decide +kernel : numericMixedCheck b6092 = true), Bool.true_or]

private theorem pass6092 : (mixedCheck b6092 || distinguishes numericPairs b6092 || distinguishes area38Feature b6092) = true := by
  rw [baseline6092, Bool.true_or]

def b6093 : Bucket := ([4606, 369, 1300], [[7, 7, 7, 6, 4, 3, 1, 1, 1, 1]])

private theorem hs6093 : b6093.2.all (fun w => decide (numericShortKey w = b6093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6093 : (mixedCheck b6093 || distinguishes numericPairs b6093) = true := by
  rw [show mixedCheck b6093 = true from (numericMixedCheck_eq b6093).symm.trans (by decide +kernel : numericMixedCheck b6093 = true), Bool.true_or]

private theorem pass6093 : (mixedCheck b6093 || distinguishes numericPairs b6093 || distinguishes area38Feature b6093) = true := by
  rw [baseline6093, Bool.true_or]

def b6094 : Bucket := ([4607, 390, 1385], [[6, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6094 : b6094.2.all (fun w => decide (numericShortKey w = b6094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6094 : (mixedCheck b6094 || distinguishes numericPairs b6094) = true := by
  rw [show mixedCheck b6094 = true from (numericMixedCheck_eq b6094).symm.trans (by decide +kernel : numericMixedCheck b6094 = true), Bool.true_or]

private theorem pass6094 : (mixedCheck b6094 || distinguishes numericPairs b6094 || distinguishes area38Feature b6094) = true := by
  rw [baseline6094, Bool.true_or]

def b6095 : Bucket := ([4607, 411, 1532], [[9, 8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6095 : b6095.2.all (fun w => decide (numericShortKey w = b6095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6095 : (mixedCheck b6095 || distinguishes numericPairs b6095) = true := by
  rw [show mixedCheck b6095 = true from (numericMixedCheck_eq b6095).symm.trans (by decide +kernel : numericMixedCheck b6095 = true), Bool.true_or]

private theorem pass6095 : (mixedCheck b6095 || distinguishes numericPairs b6095 || distinguishes area38Feature b6095) = true := by
  rw [baseline6095, Bool.true_or]

def b6096 : Bucket := ([4608, 357, 1228], [[8, 6, 5, 5, 5, 4, 3, 2], [8, 8, 7, 6, 5, 2, 1, 1]])

private theorem hs6096 : b6096.2.all (fun w => decide (numericShortKey w = b6096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6096 : (mixedCheck b6096 || distinguishes numericPairs b6096) = true := by
  rw [show mixedCheck b6096 = true from (numericMixedCheck_eq b6096).symm.trans (by decide +kernel : numericMixedCheck b6096 = true), Bool.true_or]

private theorem pass6096 : (mixedCheck b6096 || distinguishes numericPairs b6096 || distinguishes area38Feature b6096) = true := by
  rw [baseline6096, Bool.true_or]

def b6097 : Bucket := ([4608, 376, 1308], [[8, 7, 7, 6, 2, 2, 2, 2, 2]])

private theorem hs6097 : b6097.2.all (fun w => decide (numericShortKey w = b6097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6097 : (mixedCheck b6097 || distinguishes numericPairs b6097) = true := by
  rw [show mixedCheck b6097 = true from (numericMixedCheck_eq b6097).symm.trans (by decide +kernel : numericMixedCheck b6097 = true), Bool.true_or]

private theorem pass6097 : (mixedCheck b6097 || distinguishes numericPairs b6097 || distinguishes area38Feature b6097) = true := by
  rw [baseline6097, Bool.true_or]

def b6098 : Bucket := ([4608, 382, 1351], [[6, 6, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6098 : b6098.2.all (fun w => decide (numericShortKey w = b6098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6098 : (mixedCheck b6098 || distinguishes numericPairs b6098) = true := by
  rw [show mixedCheck b6098 = true from (numericMixedCheck_eq b6098).symm.trans (by decide +kernel : numericMixedCheck b6098 = true), Bool.true_or]

private theorem pass6098 : (mixedCheck b6098 || distinguishes numericPairs b6098 || distinguishes area38Feature b6098) = true := by
  rw [baseline6098, Bool.true_or]

def b6099 : Bucket := ([4608, 400, 1502], [[11, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6099 : b6099.2.all (fun w => decide (numericShortKey w = b6099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6099 : (mixedCheck b6099 || distinguishes numericPairs b6099) = true := by
  rw [show mixedCheck b6099 = true from (numericMixedCheck_eq b6099).symm.trans (by decide +kernel : numericMixedCheck b6099 = true), Bool.true_or]

private theorem pass6099 : (mixedCheck b6099 || distinguishes numericPairs b6099 || distinguishes area38Feature b6099) = true := by
  rw [baseline6099, Bool.true_or]

def b6100 : Bucket := ([4609, 405, 1543], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6100 : b6100.2.all (fun w => decide (numericShortKey w = b6100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6100 : (mixedCheck b6100 || distinguishes numericPairs b6100) = true := by
  rw [show mixedCheck b6100 = true from (numericMixedCheck_eq b6100).symm.trans (by decide +kernel : numericMixedCheck b6100 = true), Bool.true_or]

private theorem pass6100 : (mixedCheck b6100 || distinguishes numericPairs b6100 || distinguishes area38Feature b6100) = true := by
  rw [baseline6100, Bool.true_or]

def b6101 : Bucket := ([4610, 359, 1224], [[7, 6, 6, 4, 4, 4, 3, 3, 1]])

private theorem hs6101 : b6101.2.all (fun w => decide (numericShortKey w = b6101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6101 : (mixedCheck b6101 || distinguishes numericPairs b6101) = true := by
  rw [show mixedCheck b6101 = true from (numericMixedCheck_eq b6101).symm.trans (by decide +kernel : numericMixedCheck b6101 = true), Bool.true_or]

private theorem pass6101 : (mixedCheck b6101 || distinguishes numericPairs b6101 || distinguishes area38Feature b6101) = true := by
  rw [baseline6101, Bool.true_or]

def b6102 : Bucket := ([4610, 384, 1418], [[9, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs6102 : b6102.2.all (fun w => decide (numericShortKey w = b6102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6102 : (mixedCheck b6102 || distinguishes numericPairs b6102) = true := by
  rw [show mixedCheck b6102 = true from (numericMixedCheck_eq b6102).symm.trans (by decide +kernel : numericMixedCheck b6102 = true), Bool.true_or]

private theorem pass6102 : (mixedCheck b6102 || distinguishes numericPairs b6102 || distinguishes area38Feature b6102) = true := by
  rw [baseline6102, Bool.true_or]

def b6103 : Bucket := ([4611, 383, 1403], [[10, 5, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs6103 : b6103.2.all (fun w => decide (numericShortKey w = b6103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6103 : (mixedCheck b6103 || distinguishes numericPairs b6103) = true := by
  rw [show mixedCheck b6103 = true from (numericMixedCheck_eq b6103).symm.trans (by decide +kernel : numericMixedCheck b6103 = true), Bool.true_or]

private theorem pass6103 : (mixedCheck b6103 || distinguishes numericPairs b6103 || distinguishes area38Feature b6103) = true := by
  rw [baseline6103, Bool.true_or]

def b6104 : Bucket := ([4611, 385, 1418], [[9, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6104 : b6104.2.all (fun w => decide (numericShortKey w = b6104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6104 : (mixedCheck b6104 || distinguishes numericPairs b6104) = true := by
  rw [show mixedCheck b6104 = true from (numericMixedCheck_eq b6104).symm.trans (by decide +kernel : numericMixedCheck b6104 = true), Bool.true_or]

private theorem pass6104 : (mixedCheck b6104 || distinguishes numericPairs b6104 || distinguishes area38Feature b6104) = true := by
  rw [baseline6104, Bool.true_or]

def b6105 : Bucket := ([4611, 398, 1482], [[7, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6105 : b6105.2.all (fun w => decide (numericShortKey w = b6105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6105 : (mixedCheck b6105 || distinguishes numericPairs b6105) = true := by
  rw [show mixedCheck b6105 = true from (numericMixedCheck_eq b6105).symm.trans (by decide +kernel : numericMixedCheck b6105 = true), Bool.true_or]

private theorem pass6105 : (mixedCheck b6105 || distinguishes numericPairs b6105 || distinguishes area38Feature b6105) = true := by
  rw [baseline6105, Bool.true_or]

def b6106 : Bucket := ([4612, 370, 1295], [[6, 6, 5, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs6106 : b6106.2.all (fun w => decide (numericShortKey w = b6106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6106 : (mixedCheck b6106 || distinguishes numericPairs b6106) = true := by
  rw [show mixedCheck b6106 = true from (numericMixedCheck_eq b6106).symm.trans (by decide +kernel : numericMixedCheck b6106 = true), Bool.true_or]

private theorem pass6106 : (mixedCheck b6106 || distinguishes numericPairs b6106 || distinguishes area38Feature b6106) = true := by
  rw [baseline6106, Bool.true_or]

def b6107 : Bucket := ([4612, 375, 1320], [[7, 7, 5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs6107 : b6107.2.all (fun w => decide (numericShortKey w = b6107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6107 : (mixedCheck b6107 || distinguishes numericPairs b6107) = true := by
  rw [show mixedCheck b6107 = true from (numericMixedCheck_eq b6107).symm.trans (by decide +kernel : numericMixedCheck b6107 = true), Bool.true_or]

private theorem pass6107 : (mixedCheck b6107 || distinguishes numericPairs b6107 || distinguishes area38Feature b6107) = true := by
  rw [baseline6107, Bool.true_or]

def b6108 : Bucket := ([4612, 408, 1531], [[9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6108 : b6108.2.all (fun w => decide (numericShortKey w = b6108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6108 : (mixedCheck b6108 || distinguishes numericPairs b6108) = true := by
  rw [show mixedCheck b6108 = true from (numericMixedCheck_eq b6108).symm.trans (by decide +kernel : numericMixedCheck b6108 = true), Bool.true_or]

private theorem pass6108 : (mixedCheck b6108 || distinguishes numericPairs b6108 || distinguishes area38Feature b6108) = true := by
  rw [baseline6108, Bool.true_or]

def b6109 : Bucket := ([4613, 369, 1312], [[9, 5, 4, 4, 4, 4, 3, 3, 2], [9, 9, 8, 6, 2, 1, 1, 1, 1]])

private theorem hs6109 : b6109.2.all (fun w => decide (numericShortKey w = b6109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6109 : (mixedCheck b6109 || distinguishes numericPairs b6109) = true := by
  rw [show mixedCheck b6109 = true from (numericMixedCheck_eq b6109).symm.trans (by decide +kernel : numericMixedCheck b6109 = true), Bool.true_or]

private theorem pass6109 : (mixedCheck b6109 || distinguishes numericPairs b6109 || distinguishes area38Feature b6109) = true := by
  rw [baseline6109, Bool.true_or]

def b6110 : Bucket := ([4613, 374, 1310], [[6, 5, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6110 : b6110.2.all (fun w => decide (numericShortKey w = b6110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6110 : (mixedCheck b6110 || distinguishes numericPairs b6110) = true := by
  rw [show mixedCheck b6110 = true from (numericMixedCheck_eq b6110).symm.trans (by decide +kernel : numericMixedCheck b6110 = true), Bool.true_or]

private theorem pass6110 : (mixedCheck b6110 || distinguishes numericPairs b6110 || distinguishes area38Feature b6110) = true := by
  rw [baseline6110, Bool.true_or]

def b6111 : Bucket := ([4613, 380, 1353], [[6, 6, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6111 : b6111.2.all (fun w => decide (numericShortKey w = b6111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6111 : (mixedCheck b6111 || distinguishes numericPairs b6111) = true := by
  rw [show mixedCheck b6111 = true from (numericMixedCheck_eq b6111).symm.trans (by decide +kernel : numericMixedCheck b6111 = true), Bool.true_or]

private theorem pass6111 : (mixedCheck b6111 || distinguishes numericPairs b6111 || distinguishes area38Feature b6111) = true := by
  rw [baseline6111, Bool.true_or]

def b6112 : Bucket := ([4613, 393, 1448], [[7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6112 : b6112.2.all (fun w => decide (numericShortKey w = b6112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6112 : (mixedCheck b6112 || distinguishes numericPairs b6112) = true := by
  rw [show mixedCheck b6112 = true from (numericMixedCheck_eq b6112).symm.trans (by decide +kernel : numericMixedCheck b6112 = true), Bool.true_or]

private theorem pass6112 : (mixedCheck b6112 || distinguishes numericPairs b6112 || distinguishes area38Feature b6112) = true := by
  rw [baseline6112, Bool.true_or]

def b6113 : Bucket := ([4613, 412, 1522], [[10, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6113 : b6113.2.all (fun w => decide (numericShortKey w = b6113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6113 : (mixedCheck b6113 || distinguishes numericPairs b6113) = true := by
  rw [show mixedCheck b6113 = true from (numericMixedCheck_eq b6113).symm.trans (by decide +kernel : numericMixedCheck b6113 = true), Bool.true_or]

private theorem pass6113 : (mixedCheck b6113 || distinguishes numericPairs b6113 || distinguishes area38Feature b6113) = true := by
  rw [baseline6113, Bool.true_or]

def b6114 : Bucket := ([4614, 407, 1506], [[9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6114 : b6114.2.all (fun w => decide (numericShortKey w = b6114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6114 : (mixedCheck b6114 || distinguishes numericPairs b6114) = true := by
  rw [show mixedCheck b6114 = true from (numericMixedCheck_eq b6114).symm.trans (by decide +kernel : numericMixedCheck b6114 = true), Bool.true_or]

private theorem pass6114 : (mixedCheck b6114 || distinguishes numericPairs b6114 || distinguishes area38Feature b6114) = true := by
  rw [baseline6114, Bool.true_or]

def b6115 : Bucket := ([4615, 392, 1452], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6115 : b6115.2.all (fun w => decide (numericShortKey w = b6115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6115 : (mixedCheck b6115 || distinguishes numericPairs b6115) = true := by
  rw [show mixedCheck b6115 = true from (numericMixedCheck_eq b6115).symm.trans (by decide +kernel : numericMixedCheck b6115 = true), Bool.true_or]

private theorem pass6115 : (mixedCheck b6115 || distinguishes numericPairs b6115 || distinguishes area38Feature b6115) = true := by
  rw [baseline6115, Bool.true_or]

def b6116 : Bucket := ([4615, 395, 1433], [[9, 9, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs6116 : b6116.2.all (fun w => decide (numericShortKey w = b6116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6116 : (mixedCheck b6116 || distinguishes numericPairs b6116) = true := by
  rw [show mixedCheck b6116 = true from (numericMixedCheck_eq b6116).symm.trans (by decide +kernel : numericMixedCheck b6116 = true), Bool.true_or]

private theorem pass6116 : (mixedCheck b6116 || distinguishes numericPairs b6116 || distinguishes area38Feature b6116) = true := by
  rw [baseline6116, Bool.true_or]

def b6117 : Bucket := ([4616, 375, 1328], [[6, 6, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6117 : b6117.2.all (fun w => decide (numericShortKey w = b6117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6117 : (mixedCheck b6117 || distinguishes numericPairs b6117) = true := by
  rw [show mixedCheck b6117 = true from (numericMixedCheck_eq b6117).symm.trans (by decide +kernel : numericMixedCheck b6117 = true), Bool.true_or]

private theorem pass6117 : (mixedCheck b6117 || distinguishes numericPairs b6117 || distinguishes area38Feature b6117) = true := by
  rw [baseline6117, Bool.true_or]

def b6118 : Bucket := ([4617, 393, 1416], [[6, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6118 : b6118.2.all (fun w => decide (numericShortKey w = b6118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6118 : (mixedCheck b6118 || distinguishes numericPairs b6118) = true := by
  rw [show mixedCheck b6118 = true from (numericMixedCheck_eq b6118).symm.trans (by decide +kernel : numericMixedCheck b6118 = true), Bool.true_or]

private theorem pass6118 : (mixedCheck b6118 || distinguishes numericPairs b6118 || distinguishes area38Feature b6118) = true := by
  rw [baseline6118, Bool.true_or]

def b6119 : Bucket := ([4618, 389, 1400], [[6, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6119 : b6119.2.all (fun w => decide (numericShortKey w = b6119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6119 : (mixedCheck b6119 || distinguishes numericPairs b6119) = true := by
  rw [show mixedCheck b6119 = true from (numericMixedCheck_eq b6119).symm.trans (by decide +kernel : numericMixedCheck b6119 = true), Bool.true_or]

private theorem pass6119 : (mixedCheck b6119 || distinguishes numericPairs b6119 || distinguishes area38Feature b6119) = true := by
  rw [baseline6119, Bool.true_or]

def b6120 : Bucket := ([4618, 403, 1537], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6120 : b6120.2.all (fun w => decide (numericShortKey w = b6120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6120 : (mixedCheck b6120 || distinguishes numericPairs b6120) = true := by
  rw [show mixedCheck b6120 = true from (numericMixedCheck_eq b6120).symm.trans (by decide +kernel : numericMixedCheck b6120 = true), Bool.true_or]

private theorem pass6120 : (mixedCheck b6120 || distinguishes numericPairs b6120 || distinguishes area38Feature b6120) = true := by
  rw [baseline6120, Bool.true_or]

def b6121 : Bucket := ([4619, 357, 1242], [[8, 6, 6, 6, 5, 4, 1, 1, 1]])

private theorem hs6121 : b6121.2.all (fun w => decide (numericShortKey w = b6121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6121 : (mixedCheck b6121 || distinguishes numericPairs b6121) = true := by
  rw [show mixedCheck b6121 = true from (numericMixedCheck_eq b6121).symm.trans (by decide +kernel : numericMixedCheck b6121 = true), Bool.true_or]

private theorem pass6121 : (mixedCheck b6121 || distinguishes numericPairs b6121 || distinguishes area38Feature b6121) = true := by
  rw [baseline6121, Bool.true_or]

def b6122 : Bucket := ([4619, 358, 1240], [[7, 5, 5, 5, 5, 4, 3, 2, 1, 1]])

private theorem hs6122 : b6122.2.all (fun w => decide (numericShortKey w = b6122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6122 : (mixedCheck b6122 || distinguishes numericPairs b6122) = true := by
  rw [show mixedCheck b6122 = true from (numericMixedCheck_eq b6122).symm.trans (by decide +kernel : numericMixedCheck b6122 = true), Bool.true_or]

private theorem pass6122 : (mixedCheck b6122 || distinguishes numericPairs b6122 || distinguishes area38Feature b6122) = true := by
  rw [baseline6122, Bool.true_or]

def b6123 : Bucket := ([4619, 393, 1433], [[9, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6123 : b6123.2.all (fun w => decide (numericShortKey w = b6123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6123 : (mixedCheck b6123 || distinguishes numericPairs b6123) = true := by
  rw [show mixedCheck b6123 = true from (numericMixedCheck_eq b6123).symm.trans (by decide +kernel : numericMixedCheck b6123 = true), Bool.true_or]

private theorem pass6123 : (mixedCheck b6123 || distinguishes numericPairs b6123 || distinguishes area38Feature b6123) = true := by
  rw [baseline6123, Bool.true_or]

def b6124 : Bucket := ([4619, 401, 1531], [[9, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6124 : b6124.2.all (fun w => decide (numericShortKey w = b6124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6124 : (mixedCheck b6124 || distinguishes numericPairs b6124) = true := by
  rw [show mixedCheck b6124 = true from (numericMixedCheck_eq b6124).symm.trans (by decide +kernel : numericMixedCheck b6124 = true), Bool.true_or]

private theorem pass6124 : (mixedCheck b6124 || distinguishes numericPairs b6124 || distinguishes area38Feature b6124) = true := by
  rw [baseline6124, Bool.true_or]

def b6125 : Bucket := ([4619, 409, 1497], [[8, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6125 : b6125.2.all (fun w => decide (numericShortKey w = b6125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6125 : (mixedCheck b6125 || distinguishes numericPairs b6125) = true := by
  rw [show mixedCheck b6125 = true from (numericMixedCheck_eq b6125).symm.trans (by decide +kernel : numericMixedCheck b6125 = true), Bool.true_or]

private theorem pass6125 : (mixedCheck b6125 || distinguishes numericPairs b6125 || distinguishes area38Feature b6125) = true := by
  rw [baseline6125, Bool.true_or]

def b6126 : Bucket := ([4620, 359, 1232], [[7, 6, 5, 4, 4, 4, 3, 3, 2]])

private theorem hs6126 : b6126.2.all (fun w => decide (numericShortKey w = b6126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6126 : (mixedCheck b6126 || distinguishes numericPairs b6126) = true := by
  rw [show mixedCheck b6126 = true from (numericMixedCheck_eq b6126).symm.trans (by decide +kernel : numericMixedCheck b6126 = true), Bool.true_or]

private theorem pass6126 : (mixedCheck b6126 || distinguishes numericPairs b6126 || distinguishes area38Feature b6126) = true := by
  rw [baseline6126, Bool.true_or]

def b6127 : Bucket := ([4620, 372, 1297], [[7, 5, 5, 5, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs6127 : b6127.2.all (fun w => decide (numericShortKey w = b6127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6127 : (mixedCheck b6127 || distinguishes numericPairs b6127) = true := by
  rw [show mixedCheck b6127 = true from (numericMixedCheck_eq b6127).symm.trans (by decide +kernel : numericMixedCheck b6127 = true), Bool.true_or]

private theorem pass6127 : (mixedCheck b6127 || distinguishes numericPairs b6127 || distinguishes area38Feature b6127) = true := by
  rw [baseline6127, Bool.true_or]

def b6128 : Bucket := ([4620, 376, 1368], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6128 : b6128.2.all (fun w => decide (numericShortKey w = b6128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6128 : (mixedCheck b6128 || distinguishes numericPairs b6128) = true := by
  rw [show mixedCheck b6128 = true from (numericMixedCheck_eq b6128).symm.trans (by decide +kernel : numericMixedCheck b6128 = true), Bool.true_or]

private theorem pass6128 : (mixedCheck b6128 || distinguishes numericPairs b6128 || distinguishes area38Feature b6128) = true := by
  rw [baseline6128, Bool.true_or]

def b6129 : Bucket := ([4620, 398, 1453], [[8, 8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6129 : b6129.2.all (fun w => decide (numericShortKey w = b6129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6129 : (mixedCheck b6129 || distinguishes numericPairs b6129) = true := by
  rw [show mixedCheck b6129 = true from (numericMixedCheck_eq b6129).symm.trans (by decide +kernel : numericMixedCheck b6129 = true), Bool.true_or]

private theorem pass6129 : (mixedCheck b6129 || distinguishes numericPairs b6129 || distinguishes area38Feature b6129) = true := by
  rw [baseline6129, Bool.true_or]

def b6130 : Bucket := ([4621, 378, 1383], [[8, 6, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6130 : b6130.2.all (fun w => decide (numericShortKey w = b6130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6130 : (mixedCheck b6130 || distinguishes numericPairs b6130) = true := by
  rw [show mixedCheck b6130 = true from (numericMixedCheck_eq b6130).symm.trans (by decide +kernel : numericMixedCheck b6130 = true), Bool.true_or]

private theorem pass6130 : (mixedCheck b6130 || distinguishes numericPairs b6130 || distinguishes area38Feature b6130) = true := by
  rw [baseline6130, Bool.true_or]

def b6131 : Bucket := ([4621, 390, 1448], [[10, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs6131 : b6131.2.all (fun w => decide (numericShortKey w = b6131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6131 : (mixedCheck b6131 || distinguishes numericPairs b6131) = true := by
  rw [show mixedCheck b6131 = true from (numericMixedCheck_eq b6131).symm.trans (by decide +kernel : numericMixedCheck b6131 = true), Bool.true_or]

private theorem pass6131 : (mixedCheck b6131 || distinguishes numericPairs b6131 || distinguishes area38Feature b6131) = true := by
  rw [baseline6131, Bool.true_or]

def b6132 : Bucket := ([4621, 393, 1414], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6132 : b6132.2.all (fun w => decide (numericShortKey w = b6132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6132 : (mixedCheck b6132 || distinguishes numericPairs b6132) = true := by
  rw [show mixedCheck b6132 = true from (numericMixedCheck_eq b6132).symm.trans (by decide +kernel : numericMixedCheck b6132 = true), Bool.true_or]

private theorem pass6132 : (mixedCheck b6132 || distinguishes numericPairs b6132 || distinguishes area38Feature b6132) = true := by
  rw [baseline6132, Bool.true_or]

def b6133 : Bucket := ([4621, 401, 1498], [[8, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6133 : b6133.2.all (fun w => decide (numericShortKey w = b6133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6133 : (mixedCheck b6133 || distinguishes numericPairs b6133) = true := by
  rw [show mixedCheck b6133 = true from (numericMixedCheck_eq b6133).symm.trans (by decide +kernel : numericMixedCheck b6133 = true), Bool.true_or]

private theorem pass6133 : (mixedCheck b6133 || distinguishes numericPairs b6133 || distinguishes area38Feature b6133) = true := by
  rw [baseline6133, Bool.true_or]

def b6134 : Bucket := ([4621, 405, 1450], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6134 : b6134.2.all (fun w => decide (numericShortKey w = b6134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6134 : (mixedCheck b6134 || distinguishes numericPairs b6134) = true := by
  rw [show mixedCheck b6134 = true from (numericMixedCheck_eq b6134).symm.trans (by decide +kernel : numericMixedCheck b6134 = true), Bool.true_or]

private theorem pass6134 : (mixedCheck b6134 || distinguishes numericPairs b6134 || distinguishes area38Feature b6134) = true := by
  rw [baseline6134, Bool.true_or]

def b6135 : Bucket := ([4622, 404, 1464], [[7, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6135 : b6135.2.all (fun w => decide (numericShortKey w = b6135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6135 : (mixedCheck b6135 || distinguishes numericPairs b6135) = true := by
  rw [show mixedCheck b6135 = true from (numericMixedCheck_eq b6135).symm.trans (by decide +kernel : numericMixedCheck b6135 = true), Bool.true_or]

private theorem pass6135 : (mixedCheck b6135 || distinguishes numericPairs b6135 || distinguishes area38Feature b6135) = true := by
  rw [baseline6135, Bool.true_or]

def b6136 : Bucket := ([4622, 406, 1522], [[12, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1], [12, 11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6136 : b6136.2.all (fun w => decide (numericShortKey w = b6136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6136 : (mixedCheck b6136 || distinguishes numericPairs b6136) = true := by
  rw [show mixedCheck b6136 = true from (numericMixedCheck_eq b6136).symm.trans (by decide +kernel : numericMixedCheck b6136 = true), Bool.true_or]

private theorem pass6136 : (mixedCheck b6136 || distinguishes numericPairs b6136 || distinguishes area38Feature b6136) = true := by
  rw [baseline6136, Bool.true_or]

def b6137 : Bucket := ([4623, 357, 1237], [[7, 5, 5, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs6137 : b6137.2.all (fun w => decide (numericShortKey w = b6137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6137 : (mixedCheck b6137 || distinguishes numericPairs b6137) = true := by
  rw [show mixedCheck b6137 = true from (numericMixedCheck_eq b6137).symm.trans (by decide +kernel : numericMixedCheck b6137 = true), Bool.true_or]

private theorem pass6137 : (mixedCheck b6137 || distinguishes numericPairs b6137 || distinguishes area38Feature b6137) = true := by
  rw [baseline6137, Bool.true_or]

def b6138 : Bucket := ([4623, 367, 1286], [[6, 6, 5, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs6138 : b6138.2.all (fun w => decide (numericShortKey w = b6138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6138 : (mixedCheck b6138 || distinguishes numericPairs b6138) = true := by
  rw [show mixedCheck b6138 = true from (numericMixedCheck_eq b6138).symm.trans (by decide +kernel : numericMixedCheck b6138 = true), Bool.true_or]

private theorem pass6138 : (mixedCheck b6138 || distinguishes numericPairs b6138 || distinguishes area38Feature b6138) = true := by
  rw [baseline6138, Bool.true_or]

def b6139 : Bucket := ([4623, 368, 1283], [[7, 5, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs6139 : b6139.2.all (fun w => decide (numericShortKey w = b6139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6139 : (mixedCheck b6139 || distinguishes numericPairs b6139) = true := by
  rw [show mixedCheck b6139 = true from (numericMixedCheck_eq b6139).symm.trans (by decide +kernel : numericMixedCheck b6139 = true), Bool.true_or]

private theorem pass6139 : (mixedCheck b6139 || distinguishes numericPairs b6139 || distinguishes area38Feature b6139) = true := by
  rw [baseline6139, Bool.true_or]

def b6140 : Bucket := ([4623, 404, 1470], [[8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6140 : b6140.2.all (fun w => decide (numericShortKey w = b6140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6140 : (mixedCheck b6140 || distinguishes numericPairs b6140) = true := by
  rw [show mixedCheck b6140 = true from (numericMixedCheck_eq b6140).symm.trans (by decide +kernel : numericMixedCheck b6140 = true), Bool.true_or]

private theorem pass6140 : (mixedCheck b6140 || distinguishes numericPairs b6140 || distinguishes area38Feature b6140) = true := by
  rw [baseline6140, Bool.true_or]

def b6141 : Bucket := ([4623, 408, 1522], [[9, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6141 : b6141.2.all (fun w => decide (numericShortKey w = b6141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6141 : (mixedCheck b6141 || distinguishes numericPairs b6141) = true := by
  rw [show mixedCheck b6141 = true from (numericMixedCheck_eq b6141).symm.trans (by decide +kernel : numericMixedCheck b6141 = true), Bool.true_or]

private theorem pass6141 : (mixedCheck b6141 || distinguishes numericPairs b6141 || distinguishes area38Feature b6141) = true := by
  rw [baseline6141, Bool.true_or]

def b6142 : Bucket := ([4623, 419, 1557], [[11, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6142 : b6142.2.all (fun w => decide (numericShortKey w = b6142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6142 : (mixedCheck b6142 || distinguishes numericPairs b6142) = true := by
  rw [show mixedCheck b6142 = true from (numericMixedCheck_eq b6142).symm.trans (by decide +kernel : numericMixedCheck b6142 = true), Bool.true_or]

private theorem pass6142 : (mixedCheck b6142 || distinguishes numericPairs b6142 || distinguishes area38Feature b6142) = true := by
  rw [baseline6142, Bool.true_or]

def b6143 : Bucket := ([4623, 423, 1633], [[12, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6143 : b6143.2.all (fun w => decide (numericShortKey w = b6143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6143 : (mixedCheck b6143 || distinguishes numericPairs b6143) = true := by
  rw [show mixedCheck b6143 = true from (numericMixedCheck_eq b6143).symm.trans (by decide +kernel : numericMixedCheck b6143 = true), Bool.true_or]

private theorem pass6143 : (mixedCheck b6143 || distinguishes numericPairs b6143 || distinguishes area38Feature b6143) = true := by
  rw [baseline6143, Bool.true_or]

def chunk47 : List Bucket := [b6016, b6017, b6018, b6019, b6020, b6021, b6022, b6023, b6024, b6025, b6026, b6027, b6028, b6029, b6030, b6031, b6032, b6033, b6034, b6035, b6036, b6037, b6038, b6039, b6040, b6041, b6042, b6043, b6044, b6045, b6046, b6047, b6048, b6049, b6050, b6051, b6052, b6053, b6054, b6055, b6056, b6057, b6058, b6059, b6060, b6061, b6062, b6063, b6064, b6065, b6066, b6067, b6068, b6069, b6070, b6071, b6072, b6073, b6074, b6075, b6076, b6077, b6078, b6079, b6080, b6081, b6082, b6083, b6084, b6085, b6086, b6087, b6088, b6089, b6090, b6091, b6092, b6093, b6094, b6095, b6096, b6097, b6098, b6099, b6100, b6101, b6102, b6103, b6104, b6105, b6106, b6107, b6108, b6109, b6110, b6111, b6112, b6113, b6114, b6115, b6116, b6117, b6118, b6119, b6120, b6121, b6122, b6123, b6124, b6125, b6126, b6127, b6128, b6129, b6130, b6131, b6132, b6133, b6134, b6135, b6136, b6137, b6138, b6139, b6140, b6141, b6142, b6143]

theorem chunk47_checks : chunk47.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk47, List.all_cons, List.all_nil, Bool.true_and, pass6016, pass6017, pass6018, pass6019, pass6020, pass6021, pass6022, pass6023, pass6024, pass6025, pass6026, pass6027, pass6028, pass6029, pass6030, pass6031, pass6032, pass6033, pass6034, pass6035, pass6036, pass6037, pass6038, pass6039, pass6040, pass6041, pass6042, pass6043, pass6044, pass6045, pass6046, pass6047, pass6048, pass6049, pass6050, pass6051, pass6052, pass6053, pass6054, pass6055, pass6056, pass6057, pass6058, pass6059, pass6060, pass6061, pass6062, pass6063, pass6064, pass6065, pass6066, pass6067, pass6068, pass6069, pass6070, pass6071, pass6072, pass6073, pass6074, pass6075, pass6076, pass6077, pass6078, pass6079, pass6080, pass6081, pass6082, pass6083, pass6084, pass6085, pass6086, pass6087, pass6088, pass6089, pass6090, pass6091, pass6092, pass6093, pass6094, pass6095, pass6096, pass6097, pass6098, pass6099, pass6100, pass6101, pass6102, pass6103, pass6104, pass6105, pass6106, pass6107, pass6108, pass6109, pass6110, pass6111, pass6112, pass6113, pass6114, pass6115, pass6116, pass6117, pass6118, pass6119, pass6120, pass6121, pass6122, pass6123, pass6124, pass6125, pass6126, pass6127, pass6128, pass6129, pass6130, pass6131, pass6132, pass6133, pass6134, pass6135, pass6136, pass6137, pass6138, pass6139, pass6140, pass6141, pass6142, pass6143]

theorem chunk47_keys : chunk47.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk47, List.all_cons, List.all_nil, Bool.true_and, hs6016, hs6017, hs6018, hs6019, hs6020, hs6021, hs6022, hs6023, hs6024, hs6025, hs6026, hs6027, hs6028, hs6029, hs6030, hs6031, hs6032, hs6033, hs6034, hs6035, hs6036, hs6037, hs6038, hs6039, hs6040, hs6041, hs6042, hs6043, hs6044, hs6045, hs6046, hs6047, hs6048, hs6049, hs6050, hs6051, hs6052, hs6053, hs6054, hs6055, hs6056, hs6057, hs6058, hs6059, hs6060, hs6061, hs6062, hs6063, hs6064, hs6065, hs6066, hs6067, hs6068, hs6069, hs6070, hs6071, hs6072, hs6073, hs6074, hs6075, hs6076, hs6077, hs6078, hs6079, hs6080, hs6081, hs6082, hs6083, hs6084, hs6085, hs6086, hs6087, hs6088, hs6089, hs6090, hs6091, hs6092, hs6093, hs6094, hs6095, hs6096, hs6097, hs6098, hs6099, hs6100, hs6101, hs6102, hs6103, hs6104, hs6105, hs6106, hs6107, hs6108, hs6109, hs6110, hs6111, hs6112, hs6113, hs6114, hs6115, hs6116, hs6117, hs6118, hs6119, hs6120, hs6121, hs6122, hs6123, hs6124, hs6125, hs6126, hs6127, hs6128, hs6129, hs6130, hs6131, hs6132, hs6133, hs6134, hs6135, hs6136, hs6137, hs6138, hs6139, hs6140, hs6141, hs6142, hs6143]

end AllDiagrams.NumericCompact38
