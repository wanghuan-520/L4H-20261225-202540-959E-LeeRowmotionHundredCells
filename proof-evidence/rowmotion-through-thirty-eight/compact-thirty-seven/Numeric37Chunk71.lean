import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9088 : Bucket := ([5829, 379, 1464], [[8, 8, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9088 : b9088.2.all (fun w => decide (numericShortKey w = b9088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9088 : (mixedCheck b9088 || distinguishes numericPairs b9088) = true := by
  rw [show mixedCheck b9088 = true from (numericMixedCheck_eq b9088).symm.trans (by decide +kernel : numericMixedCheck b9088 = true), Bool.true_or]

private theorem pass9088 : (mixedCheck b9088 || distinguishes numericPairs b9088 || distinguishes (singletonReturnSignature [32]) b9088) = true := by
  rw [baseline9088, Bool.true_or]

def b9089 : Bucket := ([5829, 389, 1545], [[9, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9089 : b9089.2.all (fun w => decide (numericShortKey w = b9089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9089 : (mixedCheck b9089 || distinguishes numericPairs b9089) = true := by
  rw [show mixedCheck b9089 = true from (numericMixedCheck_eq b9089).symm.trans (by decide +kernel : numericMixedCheck b9089 = true), Bool.true_or]

private theorem pass9089 : (mixedCheck b9089 || distinguishes numericPairs b9089 || distinguishes (singletonReturnSignature [32]) b9089) = true := by
  rw [baseline9089, Bool.true_or]

def b9090 : Bucket := ([5830, 371, 1409], [[9, 7, 4, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 2, 2, 2, 1, 1]])

private theorem hs9090 : b9090.2.all (fun w => decide (numericShortKey w = b9090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9090 : (mixedCheck b9090 || distinguishes numericPairs b9090) = true := by
  rw [show mixedCheck b9090 = true from (numericMixedCheck_eq b9090).symm.trans (by decide +kernel : numericMixedCheck b9090 = true), Bool.true_or]

private theorem pass9090 : (mixedCheck b9090 || distinguishes numericPairs b9090 || distinguishes (singletonReturnSignature [32]) b9090) = true := by
  rw [baseline9090, Bool.true_or]

def b9091 : Bucket := ([5831, 366, 1370], [[8, 8, 6, 5, 4, 2, 2, 1, 1]])

private theorem hs9091 : b9091.2.all (fun w => decide (numericShortKey w = b9091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9091 : (mixedCheck b9091 || distinguishes numericPairs b9091) = true := by
  rw [show mixedCheck b9091 = true from (numericMixedCheck_eq b9091).symm.trans (by decide +kernel : numericMixedCheck b9091 = true), Bool.true_or]

private theorem pass9091 : (mixedCheck b9091 || distinguishes numericPairs b9091 || distinguishes (singletonReturnSignature [32]) b9091) = true := by
  rw [baseline9091, Bool.true_or]

def b9092 : Bucket := ([5831, 370, 1405], [[8, 7, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs9092 : b9092.2.all (fun w => decide (numericShortKey w = b9092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9092 : (mixedCheck b9092 || distinguishes numericPairs b9092) = true := by
  rw [show mixedCheck b9092 = true from (numericMixedCheck_eq b9092).symm.trans (by decide +kernel : numericMixedCheck b9092 = true), Bool.true_or]

private theorem pass9092 : (mixedCheck b9092 || distinguishes numericPairs b9092 || distinguishes (singletonReturnSignature [32]) b9092) = true := by
  rw [baseline9092, Bool.true_or]

def b9093 : Bucket := ([5831, 378, 1444], [[8, 7, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9093 : b9093.2.all (fun w => decide (numericShortKey w = b9093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9093 : (mixedCheck b9093 || distinguishes numericPairs b9093) = true := by
  rw [show mixedCheck b9093 = true from (numericMixedCheck_eq b9093).symm.trans (by decide +kernel : numericMixedCheck b9093 = true), Bool.true_or]

private theorem pass9093 : (mixedCheck b9093 || distinguishes numericPairs b9093 || distinguishes (singletonReturnSignature [32]) b9093) = true := by
  rw [baseline9093, Bool.true_or]

def b9094 : Bucket := ([5831, 381, 1495], [[8, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9094 : b9094.2.all (fun w => decide (numericShortKey w = b9094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9094 : (mixedCheck b9094 || distinguishes numericPairs b9094) = true := by
  rw [show mixedCheck b9094 = true from (numericMixedCheck_eq b9094).symm.trans (by decide +kernel : numericMixedCheck b9094 = true), Bool.true_or]

private theorem pass9094 : (mixedCheck b9094 || distinguishes numericPairs b9094 || distinguishes (singletonReturnSignature [32]) b9094) = true := by
  rw [baseline9094, Bool.true_or]

def b9095 : Bucket := ([5832, 394, 1588], [[11, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs9095 : b9095.2.all (fun w => decide (numericShortKey w = b9095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9095 : (mixedCheck b9095 || distinguishes numericPairs b9095) = true := by
  rw [show mixedCheck b9095 = true from (numericMixedCheck_eq b9095).symm.trans (by decide +kernel : numericMixedCheck b9095 = true), Bool.true_or]

private theorem pass9095 : (mixedCheck b9095 || distinguishes numericPairs b9095 || distinguishes (singletonReturnSignature [32]) b9095) = true := by
  rw [baseline9095, Bool.true_or]

def b9096 : Bucket := ([5833, 378, 1442], [[8, 8, 6, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9096 : b9096.2.all (fun w => decide (numericShortKey w = b9096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9096 : (mixedCheck b9096 || distinguishes numericPairs b9096) = true := by
  rw [show mixedCheck b9096 = true from (numericMixedCheck_eq b9096).symm.trans (by decide +kernel : numericMixedCheck b9096 = true), Bool.true_or]

private theorem pass9096 : (mixedCheck b9096 || distinguishes numericPairs b9096 || distinguishes (singletonReturnSignature [32]) b9096) = true := by
  rw [baseline9096, Bool.true_or]

def b9097 : Bucket := ([5833, 382, 1493], [[8, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9097 : b9097.2.all (fun w => decide (numericShortKey w = b9097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9097 : (mixedCheck b9097 || distinguishes numericPairs b9097) = true := by
  rw [show mixedCheck b9097 = true from (numericMixedCheck_eq b9097).symm.trans (by decide +kernel : numericMixedCheck b9097 = true), Bool.true_or]

private theorem pass9097 : (mixedCheck b9097 || distinguishes numericPairs b9097 || distinguishes (singletonReturnSignature [32]) b9097) = true := by
  rw [baseline9097, Bool.true_or]

def b9098 : Bucket := ([5834, 364, 1368], [[8, 6, 6, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs9098 : b9098.2.all (fun w => decide (numericShortKey w = b9098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9098 : (mixedCheck b9098 || distinguishes numericPairs b9098) = true := by
  rw [show mixedCheck b9098 = true from (numericMixedCheck_eq b9098).symm.trans (by decide +kernel : numericMixedCheck b9098 = true), Bool.true_or]

private theorem pass9098 : (mixedCheck b9098 || distinguishes numericPairs b9098 || distinguishes (singletonReturnSignature [32]) b9098) = true := by
  rw [baseline9098, Bool.true_or]

def b9099 : Bucket := ([5834, 369, 1380], [[7, 6, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9099 : b9099.2.all (fun w => decide (numericShortKey w = b9099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9099 : (mixedCheck b9099 || distinguishes numericPairs b9099) = true := by
  rw [show mixedCheck b9099 = true from (numericMixedCheck_eq b9099).symm.trans (by decide +kernel : numericMixedCheck b9099 = true), Bool.true_or]

private theorem pass9099 : (mixedCheck b9099 || distinguishes numericPairs b9099 || distinguishes (singletonReturnSignature [32]) b9099) = true := by
  rw [baseline9099, Bool.true_or]

def b9100 : Bucket := ([5835, 380, 1494], [[9, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9100 : b9100.2.all (fun w => decide (numericShortKey w = b9100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9100 : (mixedCheck b9100 || distinguishes numericPairs b9100) = true := by
  rw [show mixedCheck b9100 = true from (numericMixedCheck_eq b9100).symm.trans (by decide +kernel : numericMixedCheck b9100 = true), Bool.true_or]

private theorem pass9100 : (mixedCheck b9100 || distinguishes numericPairs b9100 || distinguishes (singletonReturnSignature [32]) b9100) = true := by
  rw [baseline9100, Bool.true_or]

def b9101 : Bucket := ([5835, 392, 1532], [[9, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9101 : b9101.2.all (fun w => decide (numericShortKey w = b9101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9101 : (mixedCheck b9101 || distinguishes numericPairs b9101) = true := by
  rw [show mixedCheck b9101 = true from (numericMixedCheck_eq b9101).symm.trans (by decide +kernel : numericMixedCheck b9101 = true), Bool.true_or]

private theorem pass9101 : (mixedCheck b9101 || distinguishes numericPairs b9101 || distinguishes (singletonReturnSignature [32]) b9101) = true := by
  rw [baseline9101, Bool.true_or]

def b9102 : Bucket := ([5835, 403, 1639], [[10, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9102 : b9102.2.all (fun w => decide (numericShortKey w = b9102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9102 : (mixedCheck b9102 || distinguishes numericPairs b9102) = true := by
  rw [show mixedCheck b9102 = true from (numericMixedCheck_eq b9102).symm.trans (by decide +kernel : numericMixedCheck b9102 = true), Bool.true_or]

private theorem pass9102 : (mixedCheck b9102 || distinguishes numericPairs b9102 || distinguishes (singletonReturnSignature [32]) b9102) = true := by
  rw [baseline9102, Bool.true_or]

def b9103 : Bucket := ([5836, 407, 1666], [[11, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9103 : b9103.2.all (fun w => decide (numericShortKey w = b9103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9103 : (mixedCheck b9103 || distinguishes numericPairs b9103) = true := by
  rw [show mixedCheck b9103 = true from (numericMixedCheck_eq b9103).symm.trans (by decide +kernel : numericMixedCheck b9103 = true), Bool.true_or]

private theorem pass9103 : (mixedCheck b9103 || distinguishes numericPairs b9103 || distinguishes (singletonReturnSignature [32]) b9103) = true := by
  rw [baseline9103, Bool.true_or]

def b9104 : Bucket := ([5837, 365, 1374], [[9, 6, 6, 6, 3, 3, 2, 1, 1], [9, 7, 6, 4, 4, 4, 1, 1, 1]])

private theorem hs9104 : b9104.2.all (fun w => decide (numericShortKey w = b9104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9104 : (mixedCheck b9104 || distinguishes numericPairs b9104) = true := by
  rw [show mixedCheck b9104 = true from (numericMixedCheck_eq b9104).symm.trans (by decide +kernel : numericMixedCheck b9104 = true), Bool.true_or]

private theorem pass9104 : (mixedCheck b9104 || distinguishes numericPairs b9104 || distinguishes (singletonReturnSignature [32]) b9104) = true := by
  rw [baseline9104, Bool.true_or]

def b9105 : Bucket := ([5837, 398, 1609], [[9, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9105 : b9105.2.all (fun w => decide (numericShortKey w = b9105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9105 : (mixedCheck b9105 || distinguishes numericPairs b9105) = true := by
  rw [show mixedCheck b9105 = true from (numericMixedCheck_eq b9105).symm.trans (by decide +kernel : numericMixedCheck b9105 = true), Bool.true_or]

private theorem pass9105 : (mixedCheck b9105 || distinguishes numericPairs b9105 || distinguishes (singletonReturnSignature [32]) b9105) = true := by
  rw [baseline9105, Bool.true_or]

def b9106 : Bucket := ([5837, 398, 1611], [[11, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1], [11, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9106 : b9106.2.all (fun w => decide (numericShortKey w = b9106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9106 : (mixedCheck b9106 || distinguishes numericPairs b9106) = true := by
  rw [show mixedCheck b9106 = true from (numericMixedCheck_eq b9106).symm.trans (by decide +kernel : numericMixedCheck b9106 = true), Bool.true_or]

private theorem pass9106 : (mixedCheck b9106 || distinguishes numericPairs b9106 || distinguishes (singletonReturnSignature [32]) b9106) = true := by
  rw [baseline9106, Bool.true_or]

def b9107 : Bucket := ([5837, 403, 1634], [[12, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9107 : b9107.2.all (fun w => decide (numericShortKey w = b9107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9107 : (mixedCheck b9107 || distinguishes numericPairs b9107) = true := by
  rw [show mixedCheck b9107 = true from (numericMixedCheck_eq b9107).symm.trans (by decide +kernel : numericMixedCheck b9107 = true), Bool.true_or]

private theorem pass9107 : (mixedCheck b9107 || distinguishes numericPairs b9107 || distinguishes (singletonReturnSignature [32]) b9107) = true := by
  rw [baseline9107, Bool.true_or]

def b9108 : Bucket := ([5838, 373, 1410], [[9, 6, 6, 5, 3, 2, 2, 2, 2], [9, 9, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs9108 : b9108.2.all (fun w => decide (numericShortKey w = b9108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9108 : (mixedCheck b9108 || distinguishes numericPairs b9108) = true := by
  rw [show mixedCheck b9108 = true from (numericMixedCheck_eq b9108).symm.trans (by decide +kernel : numericMixedCheck b9108 = true), Bool.true_or]

private theorem pass9108 : (mixedCheck b9108 || distinguishes numericPairs b9108 || distinguishes (singletonReturnSignature [32]) b9108) = true := by
  rw [baseline9108, Bool.true_or]

def b9109 : Bucket := ([5839, 371, 1404], [[8, 7, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9109 : b9109.2.all (fun w => decide (numericShortKey w = b9109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9109 : (mixedCheck b9109 || distinguishes numericPairs b9109) = true := by
  rw [show mixedCheck b9109 = true from (numericMixedCheck_eq b9109).symm.trans (by decide +kernel : numericMixedCheck b9109 = true), Bool.true_or]

private theorem pass9109 : (mixedCheck b9109 || distinguishes numericPairs b9109 || distinguishes (singletonReturnSignature [32]) b9109) = true := by
  rw [baseline9109, Bool.true_or]

def b9110 : Bucket := ([5839, 394, 1541], [[8, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9110 : b9110.2.all (fun w => decide (numericShortKey w = b9110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9110 : (mixedCheck b9110 || distinguishes numericPairs b9110) = true := by
  rw [show mixedCheck b9110 = true from (numericMixedCheck_eq b9110).symm.trans (by decide +kernel : numericMixedCheck b9110 = true), Bool.true_or]

private theorem pass9110 : (mixedCheck b9110 || distinguishes numericPairs b9110 || distinguishes (singletonReturnSignature [32]) b9110) = true := by
  rw [baseline9110, Bool.true_or]

def b9111 : Bucket := ([5840, 384, 1477], [[8, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9111 : b9111.2.all (fun w => decide (numericShortKey w = b9111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9111 : (mixedCheck b9111 || distinguishes numericPairs b9111) = true := by
  rw [show mixedCheck b9111 = true from (numericMixedCheck_eq b9111).symm.trans (by decide +kernel : numericMixedCheck b9111 = true), Bool.true_or]

private theorem pass9111 : (mixedCheck b9111 || distinguishes numericPairs b9111 || distinguishes (singletonReturnSignature [32]) b9111) = true := by
  rw [baseline9111, Bool.true_or]

def b9112 : Bucket := ([5840, 406, 1649], [[11, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9112 : b9112.2.all (fun w => decide (numericShortKey w = b9112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9112 : (mixedCheck b9112 || distinguishes numericPairs b9112) = true := by
  rw [show mixedCheck b9112 = true from (numericMixedCheck_eq b9112).symm.trans (by decide +kernel : numericMixedCheck b9112 = true), Bool.true_or]

private theorem pass9112 : (mixedCheck b9112 || distinguishes numericPairs b9112 || distinguishes (singletonReturnSignature [32]) b9112) = true := by
  rw [baseline9112, Bool.true_or]

def b9113 : Bucket := ([5844, 369, 1407], [[8, 6, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs9113 : b9113.2.all (fun w => decide (numericShortKey w = b9113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9113 : (mixedCheck b9113 || distinguishes numericPairs b9113) = true := by
  rw [show mixedCheck b9113 = true from (numericMixedCheck_eq b9113).symm.trans (by decide +kernel : numericMixedCheck b9113 = true), Bool.true_or]

private theorem pass9113 : (mixedCheck b9113 || distinguishes numericPairs b9113 || distinguishes (singletonReturnSignature [32]) b9113) = true := by
  rw [baseline9113, Bool.true_or]

def b9114 : Bucket := ([5845, 387, 1505], [[8, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9114 : b9114.2.all (fun w => decide (numericShortKey w = b9114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9114 : (mixedCheck b9114 || distinguishes numericPairs b9114) = true := by
  rw [show mixedCheck b9114 = true from (numericMixedCheck_eq b9114).symm.trans (by decide +kernel : numericMixedCheck b9114 = true), Bool.true_or]

private theorem pass9114 : (mixedCheck b9114 || distinguishes numericPairs b9114 || distinguishes (singletonReturnSignature [32]) b9114) = true := by
  rw [baseline9114, Bool.true_or]

def b9115 : Bucket := ([5847, 382, 1480], [[8, 8, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs9115 : b9115.2.all (fun w => decide (numericShortKey w = b9115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9115 : (mixedCheck b9115 || distinguishes numericPairs b9115) = true := by
  rw [show mixedCheck b9115 = true from (numericMixedCheck_eq b9115).symm.trans (by decide +kernel : numericMixedCheck b9115 = true), Bool.true_or]

private theorem pass9115 : (mixedCheck b9115 || distinguishes numericPairs b9115 || distinguishes (singletonReturnSignature [32]) b9115) = true := by
  rw [baseline9115, Bool.true_or]

def b9116 : Bucket := ([5849, 380, 1470], [[8, 8, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs9116 : b9116.2.all (fun w => decide (numericShortKey w = b9116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9116 : (mixedCheck b9116 || distinguishes numericPairs b9116) = true := by
  rw [show mixedCheck b9116 = true from (numericMixedCheck_eq b9116).symm.trans (by decide +kernel : numericMixedCheck b9116 = true), Bool.true_or]

private theorem pass9116 : (mixedCheck b9116 || distinguishes numericPairs b9116 || distinguishes (singletonReturnSignature [32]) b9116) = true := by
  rw [baseline9116, Bool.true_or]

def b9117 : Bucket := ([5849, 384, 1470], [[7, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9117 : b9117.2.all (fun w => decide (numericShortKey w = b9117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9117 : (mixedCheck b9117 || distinguishes numericPairs b9117) = true := by
  rw [show mixedCheck b9117 = true from (numericMixedCheck_eq b9117).symm.trans (by decide +kernel : numericMixedCheck b9117 = true), Bool.true_or]

private theorem pass9117 : (mixedCheck b9117 || distinguishes numericPairs b9117 || distinguishes (singletonReturnSignature [32]) b9117) = true := by
  rw [baseline9117, Bool.true_or]

def b9118 : Bucket := ([5850, 374, 1454], [[9, 5, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9118 : b9118.2.all (fun w => decide (numericShortKey w = b9118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9118 : (mixedCheck b9118 || distinguishes numericPairs b9118) = true := by
  rw [show mixedCheck b9118 = true from (numericMixedCheck_eq b9118).symm.trans (by decide +kernel : numericMixedCheck b9118 = true), Bool.true_or]

private theorem pass9118 : (mixedCheck b9118 || distinguishes numericPairs b9118 || distinguishes (singletonReturnSignature [32]) b9118) = true := by
  rw [baseline9118, Bool.true_or]

def b9119 : Bucket := ([5850, 375, 1447], [[8, 7, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9119 : b9119.2.all (fun w => decide (numericShortKey w = b9119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9119 : (mixedCheck b9119 || distinguishes numericPairs b9119) = true := by
  rw [show mixedCheck b9119 = true from (numericMixedCheck_eq b9119).symm.trans (by decide +kernel : numericMixedCheck b9119 = true), Bool.true_or]

private theorem pass9119 : (mixedCheck b9119 || distinguishes numericPairs b9119 || distinguishes (singletonReturnSignature [32]) b9119) = true := by
  rw [baseline9119, Bool.true_or]

def b9120 : Bucket := ([5850, 388, 1548], [[9, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9120 : b9120.2.all (fun w => decide (numericShortKey w = b9120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9120 : (mixedCheck b9120 || distinguishes numericPairs b9120) = true := by
  rw [show mixedCheck b9120 = true from (numericMixedCheck_eq b9120).symm.trans (by decide +kernel : numericMixedCheck b9120 = true), Bool.true_or]

private theorem pass9120 : (mixedCheck b9120 || distinguishes numericPairs b9120 || distinguishes (singletonReturnSignature [32]) b9120) = true := by
  rw [baseline9120, Bool.true_or]

def b9121 : Bucket := ([5851, 381, 1481], [[7, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9121 : b9121.2.all (fun w => decide (numericShortKey w = b9121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9121 : (mixedCheck b9121 || distinguishes numericPairs b9121) = true := by
  rw [show mixedCheck b9121 = true from (numericMixedCheck_eq b9121).symm.trans (by decide +kernel : numericMixedCheck b9121 = true), Bool.true_or]

private theorem pass9121 : (mixedCheck b9121 || distinguishes numericPairs b9121 || distinguishes (singletonReturnSignature [32]) b9121) = true := by
  rw [baseline9121, Bool.true_or]

def b9122 : Bucket := ([5851, 396, 1600], [[10, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9122 : b9122.2.all (fun w => decide (numericShortKey w = b9122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9122 : (mixedCheck b9122 || distinguishes numericPairs b9122) = true := by
  rw [show mixedCheck b9122 = true from (numericMixedCheck_eq b9122).symm.trans (by decide +kernel : numericMixedCheck b9122 = true), Bool.true_or]

private theorem pass9122 : (mixedCheck b9122 || distinguishes numericPairs b9122 || distinguishes (singletonReturnSignature [32]) b9122) = true := by
  rw [baseline9122, Bool.true_or]

def b9123 : Bucket := ([5852, 377, 1446], [[7, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9123 : b9123.2.all (fun w => decide (numericShortKey w = b9123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9123 : (mixedCheck b9123 || distinguishes numericPairs b9123) = true := by
  rw [show mixedCheck b9123 = true from (numericMixedCheck_eq b9123).symm.trans (by decide +kernel : numericMixedCheck b9123 = true), Bool.true_or]

private theorem pass9123 : (mixedCheck b9123 || distinguishes numericPairs b9123 || distinguishes (singletonReturnSignature [32]) b9123) = true := by
  rw [baseline9123, Bool.true_or]

def b9124 : Bucket := ([5853, 376, 1449], [[7, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9124 : b9124.2.all (fun w => decide (numericShortKey w = b9124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9124 : (mixedCheck b9124 || distinguishes numericPairs b9124) = true := by
  rw [show mixedCheck b9124 = true from (numericMixedCheck_eq b9124).symm.trans (by decide +kernel : numericMixedCheck b9124 = true), Bool.true_or]

private theorem pass9124 : (mixedCheck b9124 || distinguishes numericPairs b9124 || distinguishes (singletonReturnSignature [32]) b9124) = true := by
  rw [baseline9124, Bool.true_or]

def b9125 : Bucket := ([5853, 382, 1499], [[8, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9125 : b9125.2.all (fun w => decide (numericShortKey w = b9125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9125 : (mixedCheck b9125 || distinguishes numericPairs b9125) = true := by
  rw [show mixedCheck b9125 = true from (numericMixedCheck_eq b9125).symm.trans (by decide +kernel : numericMixedCheck b9125 = true), Bool.true_or]

private theorem pass9125 : (mixedCheck b9125 || distinguishes numericPairs b9125 || distinguishes (singletonReturnSignature [32]) b9125) = true := by
  rw [baseline9125, Bool.true_or]

def b9126 : Bucket := ([5853, 399, 1604], [[11, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9126 : b9126.2.all (fun w => decide (numericShortKey w = b9126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9126 : (mixedCheck b9126 || distinguishes numericPairs b9126) = true := by
  rw [show mixedCheck b9126 = true from (numericMixedCheck_eq b9126).symm.trans (by decide +kernel : numericMixedCheck b9126 = true), Bool.true_or]

private theorem pass9126 : (mixedCheck b9126 || distinguishes numericPairs b9126 || distinguishes (singletonReturnSignature [32]) b9126) = true := by
  rw [baseline9126, Bool.true_or]

def b9127 : Bucket := ([5853, 409, 1653], [[12, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9127 : b9127.2.all (fun w => decide (numericShortKey w = b9127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9127 : (mixedCheck b9127 || distinguishes numericPairs b9127) = true := by
  rw [show mixedCheck b9127 = true from (numericMixedCheck_eq b9127).symm.trans (by decide +kernel : numericMixedCheck b9127 = true), Bool.true_or]

private theorem pass9127 : (mixedCheck b9127 || distinguishes numericPairs b9127 || distinguishes (singletonReturnSignature [32]) b9127) = true := by
  rw [baseline9127, Bool.true_or]

def b9128 : Bucket := ([5854, 410, 1684], [[12, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9128 : b9128.2.all (fun w => decide (numericShortKey w = b9128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9128 : (mixedCheck b9128 || distinguishes numericPairs b9128) = true := by
  rw [show mixedCheck b9128 = true from (numericMixedCheck_eq b9128).symm.trans (by decide +kernel : numericMixedCheck b9128 = true), Bool.true_or]

private theorem pass9128 : (mixedCheck b9128 || distinguishes numericPairs b9128 || distinguishes (singletonReturnSignature [32]) b9128) = true := by
  rw [baseline9128, Bool.true_or]

def b9129 : Bucket := ([5856, 361, 1352], [[8, 6, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs9129 : b9129.2.all (fun w => decide (numericShortKey w = b9129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9129 : (mixedCheck b9129 || distinguishes numericPairs b9129) = true := by
  rw [show mixedCheck b9129 = true from (numericMixedCheck_eq b9129).symm.trans (by decide +kernel : numericMixedCheck b9129 = true), Bool.true_or]

private theorem pass9129 : (mixedCheck b9129 || distinguishes numericPairs b9129 || distinguishes (singletonReturnSignature [32]) b9129) = true := by
  rw [baseline9129, Bool.true_or]

def b9130 : Bucket := ([5856, 367, 1383], [[8, 6, 6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs9130 : b9130.2.all (fun w => decide (numericShortKey w = b9130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9130 : (mixedCheck b9130 || distinguishes numericPairs b9130) = true := by
  rw [show mixedCheck b9130 = true from (numericMixedCheck_eq b9130).symm.trans (by decide +kernel : numericMixedCheck b9130 = true), Bool.true_or]

private theorem pass9130 : (mixedCheck b9130 || distinguishes numericPairs b9130 || distinguishes (singletonReturnSignature [32]) b9130) = true := by
  rw [baseline9130, Bool.true_or]

def b9131 : Bucket := ([5856, 379, 1440], [[9, 8, 5, 3, 3, 3, 2, 2, 2], [9, 9, 6, 3, 3, 2, 2, 2, 1]])

private theorem hs9131 : b9131.2.all (fun w => decide (numericShortKey w = b9131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9131 : (mixedCheck b9131 || distinguishes numericPairs b9131) = true := by
  rw [show mixedCheck b9131 = true from (numericMixedCheck_eq b9131).symm.trans (by decide +kernel : numericMixedCheck b9131 = true), Bool.true_or]

private theorem pass9131 : (mixedCheck b9131 || distinguishes numericPairs b9131 || distinguishes (singletonReturnSignature [32]) b9131) = true := by
  rw [baseline9131, Bool.true_or]

def b9132 : Bucket := ([5858, 377, 1434], [[9, 7, 6, 3, 3, 3, 2, 2, 2], [9, 9, 6, 3, 3, 3, 2, 1, 1]])

private theorem hs9132 : b9132.2.all (fun w => decide (numericShortKey w = b9132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9132 : (mixedCheck b9132 || distinguishes numericPairs b9132) = true := by
  rw [show mixedCheck b9132 = true from (numericMixedCheck_eq b9132).symm.trans (by decide +kernel : numericMixedCheck b9132 = true), Bool.true_or]

private theorem pass9132 : (mixedCheck b9132 || distinguishes numericPairs b9132 || distinguishes (singletonReturnSignature [32]) b9132) = true := by
  rw [baseline9132, Bool.true_or]

def b9133 : Bucket := ([5858, 386, 1514], [[8, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9133 : b9133.2.all (fun w => decide (numericShortKey w = b9133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9133 : (mixedCheck b9133 || distinguishes numericPairs b9133) = true := by
  rw [show mixedCheck b9133 = true from (numericMixedCheck_eq b9133).symm.trans (by decide +kernel : numericMixedCheck b9133 = true), Bool.true_or]

private theorem pass9133 : (mixedCheck b9133 || distinguishes numericPairs b9133 || distinguishes (singletonReturnSignature [32]) b9133) = true := by
  rw [baseline9133, Bool.true_or]

def b9134 : Bucket := ([5858, 394, 1538], [[10, 10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9134 : b9134.2.all (fun w => decide (numericShortKey w = b9134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9134 : (mixedCheck b9134 || distinguishes numericPairs b9134) = true := by
  rw [show mixedCheck b9134 = true from (numericMixedCheck_eq b9134).symm.trans (by decide +kernel : numericMixedCheck b9134 = true), Bool.true_or]

private theorem pass9134 : (mixedCheck b9134 || distinguishes numericPairs b9134 || distinguishes (singletonReturnSignature [32]) b9134) = true := by
  rw [baseline9134, Bool.true_or]

def b9135 : Bucket := ([5859, 372, 1419], [[9, 6, 5, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs9135 : b9135.2.all (fun w => decide (numericShortKey w = b9135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9135 : (mixedCheck b9135 || distinguishes numericPairs b9135) = true := by
  rw [show mixedCheck b9135 = true from (numericMixedCheck_eq b9135).symm.trans (by decide +kernel : numericMixedCheck b9135 = true), Bool.true_or]

private theorem pass9135 : (mixedCheck b9135 || distinguishes numericPairs b9135 || distinguishes (singletonReturnSignature [32]) b9135) = true := by
  rw [baseline9135, Bool.true_or]

def b9136 : Bucket := ([5860, 362, 1344], [[8, 6, 6, 5, 4, 3, 2, 2, 1]])

private theorem hs9136 : b9136.2.all (fun w => decide (numericShortKey w = b9136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9136 : (mixedCheck b9136 || distinguishes numericPairs b9136) = true := by
  rw [show mixedCheck b9136 = true from (numericMixedCheck_eq b9136).symm.trans (by decide +kernel : numericMixedCheck b9136 = true), Bool.true_or]

private theorem pass9136 : (mixedCheck b9136 || distinguishes numericPairs b9136 || distinguishes (singletonReturnSignature [32]) b9136) = true := by
  rw [baseline9136, Bool.true_or]

def b9137 : Bucket := ([5860, 368, 1374], [[8, 7, 5, 4, 4, 3, 2, 2, 2]])

private theorem hs9137 : b9137.2.all (fun w => decide (numericShortKey w = b9137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9137 : (mixedCheck b9137 || distinguishes numericPairs b9137) = true := by
  rw [show mixedCheck b9137 = true from (numericMixedCheck_eq b9137).symm.trans (by decide +kernel : numericMixedCheck b9137 = true), Bool.true_or]

private theorem pass9137 : (mixedCheck b9137 || distinguishes numericPairs b9137 || distinguishes (singletonReturnSignature [32]) b9137) = true := by
  rw [baseline9137, Bool.true_or]

def b9138 : Bucket := ([5861, 393, 1586], [[10, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9138 : b9138.2.all (fun w => decide (numericShortKey w = b9138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9138 : (mixedCheck b9138 || distinguishes numericPairs b9138) = true := by
  rw [show mixedCheck b9138 = true from (numericMixedCheck_eq b9138).symm.trans (by decide +kernel : numericMixedCheck b9138 = true), Bool.true_or]

private theorem pass9138 : (mixedCheck b9138 || distinguishes numericPairs b9138 || distinguishes (singletonReturnSignature [32]) b9138) = true := by
  rw [baseline9138, Bool.true_or]

def b9139 : Bucket := ([5862, 391, 1575], [[11, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1], [11, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs9139 : b9139.2.all (fun w => decide (numericShortKey w = b9139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9139 : (mixedCheck b9139 || distinguishes numericPairs b9139) = true := by
  rw [show mixedCheck b9139 = true from (numericMixedCheck_eq b9139).symm.trans (by decide +kernel : numericMixedCheck b9139 = true), Bool.true_or]

private theorem pass9139 : (mixedCheck b9139 || distinguishes numericPairs b9139 || distinguishes (singletonReturnSignature [32]) b9139) = true := by
  rw [baseline9139, Bool.true_or]

def b9140 : Bucket := ([5862, 406, 1668], [[11, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9140 : b9140.2.all (fun w => decide (numericShortKey w = b9140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9140 : (mixedCheck b9140 || distinguishes numericPairs b9140) = true := by
  rw [show mixedCheck b9140 = true from (numericMixedCheck_eq b9140).symm.trans (by decide +kernel : numericMixedCheck b9140 = true), Bool.true_or]

private theorem pass9140 : (mixedCheck b9140 || distinguishes numericPairs b9140 || distinguishes (singletonReturnSignature [32]) b9140) = true := by
  rw [baseline9140, Bool.true_or]

def b9141 : Bucket := ([5863, 373, 1420], [[8, 7, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs9141 : b9141.2.all (fun w => decide (numericShortKey w = b9141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9141 : (mixedCheck b9141 || distinguishes numericPairs b9141) = true := by
  rw [show mixedCheck b9141 = true from (numericMixedCheck_eq b9141).symm.trans (by decide +kernel : numericMixedCheck b9141 = true), Bool.true_or]

private theorem pass9141 : (mixedCheck b9141 || distinguishes numericPairs b9141 || distinguishes (singletonReturnSignature [32]) b9141) = true := by
  rw [baseline9141, Bool.true_or]

def b9142 : Bucket := ([5864, 378, 1454], [[8, 7, 6, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9142 : b9142.2.all (fun w => decide (numericShortKey w = b9142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9142 : (mixedCheck b9142 || distinguishes numericPairs b9142) = true := by
  rw [show mixedCheck b9142 = true from (numericMixedCheck_eq b9142).symm.trans (by decide +kernel : numericMixedCheck b9142 = true), Bool.true_or]

private theorem pass9142 : (mixedCheck b9142 || distinguishes numericPairs b9142 || distinguishes (singletonReturnSignature [32]) b9142) = true := by
  rw [baseline9142, Bool.true_or]

def b9143 : Bucket := ([5864, 395, 1586], [[10, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9143 : b9143.2.all (fun w => decide (numericShortKey w = b9143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9143 : (mixedCheck b9143 || distinguishes numericPairs b9143) = true := by
  rw [show mixedCheck b9143 = true from (numericMixedCheck_eq b9143).symm.trans (by decide +kernel : numericMixedCheck b9143 = true), Bool.true_or]

private theorem pass9143 : (mixedCheck b9143 || distinguishes numericPairs b9143 || distinguishes (singletonReturnSignature [32]) b9143) = true := by
  rw [baseline9143, Bool.true_or]

def b9144 : Bucket := ([5866, 369, 1385], [[7, 6, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9144 : b9144.2.all (fun w => decide (numericShortKey w = b9144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9144 : (mixedCheck b9144 || distinguishes numericPairs b9144) = true := by
  rw [show mixedCheck b9144 = true from (numericMixedCheck_eq b9144).symm.trans (by decide +kernel : numericMixedCheck b9144 = true), Bool.true_or]

private theorem pass9144 : (mixedCheck b9144 || distinguishes numericPairs b9144 || distinguishes (singletonReturnSignature [32]) b9144) = true := by
  rw [baseline9144, Bool.true_or]

def b9145 : Bucket := ([5867, 373, 1418], [[7, 7, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9145 : b9145.2.all (fun w => decide (numericShortKey w = b9145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9145 : (mixedCheck b9145 || distinguishes numericPairs b9145) = true := by
  rw [show mixedCheck b9145 = true from (numericMixedCheck_eq b9145).symm.trans (by decide +kernel : numericMixedCheck b9145 = true), Bool.true_or]

private theorem pass9145 : (mixedCheck b9145 || distinguishes numericPairs b9145 || distinguishes (singletonReturnSignature [32]) b9145) = true := by
  rw [baseline9145, Bool.true_or]

def b9146 : Bucket := ([5867, 382, 1467], [[7, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9146 : b9146.2.all (fun w => decide (numericShortKey w = b9146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9146 : (mixedCheck b9146 || distinguishes numericPairs b9146) = true := by
  rw [show mixedCheck b9146 = true from (numericMixedCheck_eq b9146).symm.trans (by decide +kernel : numericMixedCheck b9146 = true), Bool.true_or]

private theorem pass9146 : (mixedCheck b9146 || distinguishes numericPairs b9146 || distinguishes (singletonReturnSignature [32]) b9146) = true := by
  rw [baseline9146, Bool.true_or]

def b9147 : Bucket := ([5867, 382, 1481], [[8, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9147 : b9147.2.all (fun w => decide (numericShortKey w = b9147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9147 : (mixedCheck b9147 || distinguishes numericPairs b9147) = true := by
  rw [show mixedCheck b9147 = true from (numericMixedCheck_eq b9147).symm.trans (by decide +kernel : numericMixedCheck b9147 = true), Bool.true_or]

private theorem pass9147 : (mixedCheck b9147 || distinguishes numericPairs b9147 || distinguishes (singletonReturnSignature [32]) b9147) = true := by
  rw [baseline9147, Bool.true_or]

def b9148 : Bucket := ([5868, 403, 1647], [[10, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9148 : b9148.2.all (fun w => decide (numericShortKey w = b9148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9148 : (mixedCheck b9148 || distinguishes numericPairs b9148) = true := by
  rw [show mixedCheck b9148 = true from (numericMixedCheck_eq b9148).symm.trans (by decide +kernel : numericMixedCheck b9148 = true), Bool.true_or]

private theorem pass9148 : (mixedCheck b9148 || distinguishes numericPairs b9148 || distinguishes (singletonReturnSignature [32]) b9148) = true := by
  rw [baseline9148, Bool.true_or]

def b9149 : Bucket := ([5869, 376, 1435], [[8, 7, 7, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9149 : b9149.2.all (fun w => decide (numericShortKey w = b9149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9149 : (mixedCheck b9149 || distinguishes numericPairs b9149) = true := by
  rw [show mixedCheck b9149 = true from (numericMixedCheck_eq b9149).symm.trans (by decide +kernel : numericMixedCheck b9149 = true), Bool.true_or]

private theorem pass9149 : (mixedCheck b9149 || distinguishes numericPairs b9149 || distinguishes (singletonReturnSignature [32]) b9149) = true := by
  rw [baseline9149, Bool.true_or]

def b9150 : Bucket := ([5870, 377, 1449], [[8, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9150 : b9150.2.all (fun w => decide (numericShortKey w = b9150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9150 : (mixedCheck b9150 || distinguishes numericPairs b9150) = true := by
  rw [show mixedCheck b9150 = true from (numericMixedCheck_eq b9150).symm.trans (by decide +kernel : numericMixedCheck b9150 = true), Bool.true_or]

private theorem pass9150 : (mixedCheck b9150 || distinguishes numericPairs b9150 || distinguishes (singletonReturnSignature [32]) b9150) = true := by
  rw [baseline9150, Bool.true_or]

def b9151 : Bucket := ([5870, 382, 1475], [[9, 9, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs9151 : b9151.2.all (fun w => decide (numericShortKey w = b9151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9151 : (mixedCheck b9151 || distinguishes numericPairs b9151) = true := by
  rw [show mixedCheck b9151 = true from (numericMixedCheck_eq b9151).symm.trans (by decide +kernel : numericMixedCheck b9151 = true), Bool.true_or]

private theorem pass9151 : (mixedCheck b9151 || distinguishes numericPairs b9151 || distinguishes (singletonReturnSignature [32]) b9151) = true := by
  rw [baseline9151, Bool.true_or]

def b9152 : Bucket := ([5870, 391, 1545], [[9, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9152 : b9152.2.all (fun w => decide (numericShortKey w = b9152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9152 : (mixedCheck b9152 || distinguishes numericPairs b9152) = true := by
  rw [show mixedCheck b9152 = true from (numericMixedCheck_eq b9152).symm.trans (by decide +kernel : numericMixedCheck b9152 = true), Bool.true_or]

private theorem pass9152 : (mixedCheck b9152 || distinguishes numericPairs b9152 || distinguishes (singletonReturnSignature [32]) b9152) = true := by
  rw [baseline9152, Bool.true_or]

def b9153 : Bucket := ([5870, 395, 1561], [[8, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9153 : b9153.2.all (fun w => decide (numericShortKey w = b9153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9153 : (mixedCheck b9153 || distinguishes numericPairs b9153) = true := by
  rw [show mixedCheck b9153 = true from (numericMixedCheck_eq b9153).symm.trans (by decide +kernel : numericMixedCheck b9153 = true), Bool.true_or]

private theorem pass9153 : (mixedCheck b9153 || distinguishes numericPairs b9153 || distinguishes (singletonReturnSignature [32]) b9153) = true := by
  rw [baseline9153, Bool.true_or]

def b9154 : Bucket := ([5871, 373, 1426], [[8, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9154 : b9154.2.all (fun w => decide (numericShortKey w = b9154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9154 : (mixedCheck b9154 || distinguishes numericPairs b9154) = true := by
  rw [show mixedCheck b9154 = true from (numericMixedCheck_eq b9154).symm.trans (by decide +kernel : numericMixedCheck b9154 = true), Bool.true_or]

private theorem pass9154 : (mixedCheck b9154 || distinguishes numericPairs b9154 || distinguishes (singletonReturnSignature [32]) b9154) = true := by
  rw [baseline9154, Bool.true_or]

def b9155 : Bucket := ([5872, 379, 1483], [[9, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9155 : b9155.2.all (fun w => decide (numericShortKey w = b9155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9155 : (mixedCheck b9155 || distinguishes numericPairs b9155) = true := by
  rw [show mixedCheck b9155 = true from (numericMixedCheck_eq b9155).symm.trans (by decide +kernel : numericMixedCheck b9155 = true), Bool.true_or]

private theorem pass9155 : (mixedCheck b9155 || distinguishes numericPairs b9155 || distinguishes (singletonReturnSignature [32]) b9155) = true := by
  rw [baseline9155, Bool.true_or]

def b9156 : Bucket := ([5873, 398, 1618], [[11, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9156 : b9156.2.all (fun w => decide (numericShortKey w = b9156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9156 : (mixedCheck b9156 || distinguishes numericPairs b9156) = true := by
  rw [show mixedCheck b9156 = true from (numericMixedCheck_eq b9156).symm.trans (by decide +kernel : numericMixedCheck b9156 = true), Bool.true_or]

private theorem pass9156 : (mixedCheck b9156 || distinguishes numericPairs b9156 || distinguishes (singletonReturnSignature [32]) b9156) = true := by
  rw [baseline9156, Bool.true_or]

def b9157 : Bucket := ([5873, 400, 1616], [[11, 9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9157 : b9157.2.all (fun w => decide (numericShortKey w = b9157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9157 : (mixedCheck b9157 || distinguishes numericPairs b9157) = true := by
  rw [show mixedCheck b9157 = true from (numericMixedCheck_eq b9157).symm.trans (by decide +kernel : numericMixedCheck b9157 = true), Bool.true_or]

private theorem pass9157 : (mixedCheck b9157 || distinguishes numericPairs b9157 || distinguishes (singletonReturnSignature [32]) b9157) = true := by
  rw [baseline9157, Bool.true_or]

def b9158 : Bucket := ([5874, 366, 1369], [[9, 6, 5, 4, 3, 3, 3, 3, 1], [9, 8, 8, 4, 3, 2, 1, 1, 1]])

private theorem hs9158 : b9158.2.all (fun w => decide (numericShortKey w = b9158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9158 : (mixedCheck b9158 || distinguishes numericPairs b9158) = true := by
  rw [show mixedCheck b9158 = true from (numericMixedCheck_eq b9158).symm.trans (by decide +kernel : numericMixedCheck b9158 = true), Bool.true_or]

private theorem pass9158 : (mixedCheck b9158 || distinguishes numericPairs b9158 || distinguishes (singletonReturnSignature [32]) b9158) = true := by
  rw [baseline9158, Bool.true_or]

def b9159 : Bucket := ([5874, 371, 1393], [[7, 6, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9159 : b9159.2.all (fun w => decide (numericShortKey w = b9159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9159 : (mixedCheck b9159 || distinguishes numericPairs b9159) = true := by
  rw [show mixedCheck b9159 = true from (numericMixedCheck_eq b9159).symm.trans (by decide +kernel : numericMixedCheck b9159 = true), Bool.true_or]

private theorem pass9159 : (mixedCheck b9159 || distinguishes numericPairs b9159 || distinguishes (singletonReturnSignature [32]) b9159) = true := by
  rw [baseline9159, Bool.true_or]

def b9160 : Bucket := ([5874, 373, 1443], [[8, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9160 : b9160.2.all (fun w => decide (numericShortKey w = b9160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9160 : (mixedCheck b9160 || distinguishes numericPairs b9160) = true := by
  rw [show mixedCheck b9160 = true from (numericMixedCheck_eq b9160).symm.trans (by decide +kernel : numericMixedCheck b9160 = true), Bool.true_or]

private theorem pass9160 : (mixedCheck b9160 || distinguishes numericPairs b9160 || distinguishes (singletonReturnSignature [32]) b9160) = true := by
  rw [baseline9160, Bool.true_or]

def b9161 : Bucket := ([5874, 383, 1475], [[8, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9161 : b9161.2.all (fun w => decide (numericShortKey w = b9161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9161 : (mixedCheck b9161 || distinguishes numericPairs b9161) = true := by
  rw [show mixedCheck b9161 = true from (numericMixedCheck_eq b9161).symm.trans (by decide +kernel : numericMixedCheck b9161 = true), Bool.true_or]

private theorem pass9161 : (mixedCheck b9161 || distinguishes numericPairs b9161 || distinguishes (singletonReturnSignature [32]) b9161) = true := by
  rw [baseline9161, Bool.true_or]

def b9162 : Bucket := ([5874, 387, 1506], [[7, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9162 : b9162.2.all (fun w => decide (numericShortKey w = b9162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9162 : (mixedCheck b9162 || distinguishes numericPairs b9162) = true := by
  rw [show mixedCheck b9162 = true from (numericMixedCheck_eq b9162).symm.trans (by decide +kernel : numericMixedCheck b9162 = true), Bool.true_or]

private theorem pass9162 : (mixedCheck b9162 || distinguishes numericPairs b9162 || distinguishes (singletonReturnSignature [32]) b9162) = true := by
  rw [baseline9162, Bool.true_or]

def b9163 : Bucket := ([5875, 368, 1397], [[8, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs9163 : b9163.2.all (fun w => decide (numericShortKey w = b9163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9163 : (mixedCheck b9163 || distinguishes numericPairs b9163) = true := by
  rw [show mixedCheck b9163 = true from (numericMixedCheck_eq b9163).symm.trans (by decide +kernel : numericMixedCheck b9163 = true), Bool.true_or]

private theorem pass9163 : (mixedCheck b9163 || distinguishes numericPairs b9163 || distinguishes (singletonReturnSignature [32]) b9163) = true := by
  rw [baseline9163, Bool.true_or]

def b9164 : Bucket := ([5875, 383, 1491], [[7, 7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9164 : b9164.2.all (fun w => decide (numericShortKey w = b9164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9164 : (mixedCheck b9164 || distinguishes numericPairs b9164) = true := by
  rw [show mixedCheck b9164 = true from (numericMixedCheck_eq b9164).symm.trans (by decide +kernel : numericMixedCheck b9164 = true), Bool.true_or]

private theorem pass9164 : (mixedCheck b9164 || distinguishes numericPairs b9164 || distinguishes (singletonReturnSignature [32]) b9164) = true := by
  rw [baseline9164, Bool.true_or]

def b9165 : Bucket := ([5875, 385, 1502], [[9, 9, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9165 : b9165.2.all (fun w => decide (numericShortKey w = b9165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9165 : (mixedCheck b9165 || distinguishes numericPairs b9165) = true := by
  rw [show mixedCheck b9165 = true from (numericMixedCheck_eq b9165).symm.trans (by decide +kernel : numericMixedCheck b9165 = true), Bool.true_or]

private theorem pass9165 : (mixedCheck b9165 || distinguishes numericPairs b9165 || distinguishes (singletonReturnSignature [32]) b9165) = true := by
  rw [baseline9165, Bool.true_or]

def b9166 : Bucket := ([5875, 390, 1525], [[9, 9, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9166 : b9166.2.all (fun w => decide (numericShortKey w = b9166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9166 : (mixedCheck b9166 || distinguishes numericPairs b9166) = true := by
  rw [show mixedCheck b9166 = true from (numericMixedCheck_eq b9166).symm.trans (by decide +kernel : numericMixedCheck b9166 = true), Bool.true_or]

private theorem pass9166 : (mixedCheck b9166 || distinguishes numericPairs b9166 || distinguishes (singletonReturnSignature [32]) b9166) = true := by
  rw [baseline9166, Bool.true_or]

def b9167 : Bucket := ([5875, 407, 1676], [[11, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9167 : b9167.2.all (fun w => decide (numericShortKey w = b9167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9167 : (mixedCheck b9167 || distinguishes numericPairs b9167) = true := by
  rw [show mixedCheck b9167 = true from (numericMixedCheck_eq b9167).symm.trans (by decide +kernel : numericMixedCheck b9167 = true), Bool.true_or]

private theorem pass9167 : (mixedCheck b9167 || distinguishes numericPairs b9167 || distinguishes (singletonReturnSignature [32]) b9167) = true := by
  rw [baseline9167, Bool.true_or]

def b9168 : Bucket := ([5875, 408, 1663], [[12, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9168 : b9168.2.all (fun w => decide (numericShortKey w = b9168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9168 : (mixedCheck b9168 || distinguishes numericPairs b9168) = true := by
  rw [show mixedCheck b9168 = true from (numericMixedCheck_eq b9168).symm.trans (by decide +kernel : numericMixedCheck b9168 = true), Bool.true_or]

private theorem pass9168 : (mixedCheck b9168 || distinguishes numericPairs b9168 || distinguishes (singletonReturnSignature [32]) b9168) = true := by
  rw [baseline9168, Bool.true_or]

def b9169 : Bucket := ([5876, 380, 1456], [[9, 7, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs9169 : b9169.2.all (fun w => decide (numericShortKey w = b9169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9169 : (mixedCheck b9169 || distinguishes numericPairs b9169) = true := by
  rw [show mixedCheck b9169 = true from (numericMixedCheck_eq b9169).symm.trans (by decide +kernel : numericMixedCheck b9169 = true), Bool.true_or]

private theorem pass9169 : (mixedCheck b9169 || distinguishes numericPairs b9169 || distinguishes (singletonReturnSignature [32]) b9169) = true := by
  rw [baseline9169, Bool.true_or]

def b9170 : Bucket := ([5876, 383, 1499], [[10, 5, 5, 5, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs9170 : b9170.2.all (fun w => decide (numericShortKey w = b9170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9170 : (mixedCheck b9170 || distinguishes numericPairs b9170) = true := by
  rw [show mixedCheck b9170 = true from (numericMixedCheck_eq b9170).symm.trans (by decide +kernel : numericMixedCheck b9170 = true), Bool.true_or]

private theorem pass9170 : (mixedCheck b9170 || distinguishes numericPairs b9170 || distinguishes (singletonReturnSignature [32]) b9170) = true := by
  rw [baseline9170, Bool.true_or]

def b9171 : Bucket := ([5876, 393, 1584], [[10, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9171 : b9171.2.all (fun w => decide (numericShortKey w = b9171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9171 : (mixedCheck b9171 || distinguishes numericPairs b9171) = true := by
  rw [show mixedCheck b9171 = true from (numericMixedCheck_eq b9171).symm.trans (by decide +kernel : numericMixedCheck b9171 = true), Bool.true_or]

private theorem pass9171 : (mixedCheck b9171 || distinguishes numericPairs b9171 || distinguishes (singletonReturnSignature [32]) b9171) = true := by
  rw [baseline9171, Bool.true_or]

def b9172 : Bucket := ([5877, 376, 1427], [[8, 7, 6, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs9172 : b9172.2.all (fun w => decide (numericShortKey w = b9172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9172 : (mixedCheck b9172 || distinguishes numericPairs b9172) = true := by
  rw [show mixedCheck b9172 = true from (numericMixedCheck_eq b9172).symm.trans (by decide +kernel : numericMixedCheck b9172 = true), Bool.true_or]

private theorem pass9172 : (mixedCheck b9172 || distinguishes numericPairs b9172 || distinguishes (singletonReturnSignature [32]) b9172) = true := by
  rw [baseline9172, Bool.true_or]

def b9173 : Bucket := ([5878, 377, 1465], [[10, 5, 4, 4, 4, 3, 3, 2, 1, 1], [10, 8, 7, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs9173 : b9173.2.all (fun w => decide (numericShortKey w = b9173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9173 : (mixedCheck b9173 || distinguishes numericPairs b9173) = true := by
  rw [show mixedCheck b9173 = true from (numericMixedCheck_eq b9173).symm.trans (by decide +kernel : numericMixedCheck b9173 = true), Bool.true_or]

private theorem pass9173 : (mixedCheck b9173 || distinguishes numericPairs b9173 || distinguishes (singletonReturnSignature [32]) b9173) = true := by
  rw [baseline9173, Bool.true_or]

def b9174 : Bucket := ([5879, 371, 1406], [[7, 6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9174 : b9174.2.all (fun w => decide (numericShortKey w = b9174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9174 : (mixedCheck b9174 || distinguishes numericPairs b9174) = true := by
  rw [show mixedCheck b9174 = true from (numericMixedCheck_eq b9174).symm.trans (by decide +kernel : numericMixedCheck b9174 = true), Bool.true_or]

private theorem pass9174 : (mixedCheck b9174 || distinguishes numericPairs b9174 || distinguishes (singletonReturnSignature [32]) b9174) = true := by
  rw [baseline9174, Bool.true_or]

def b9175 : Bucket := ([5881, 386, 1510], [[8, 8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9175 : b9175.2.all (fun w => decide (numericShortKey w = b9175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9175 : (mixedCheck b9175 || distinguishes numericPairs b9175) = true := by
  rw [show mixedCheck b9175 = true from (numericMixedCheck_eq b9175).symm.trans (by decide +kernel : numericMixedCheck b9175 = true), Bool.true_or]

private theorem pass9175 : (mixedCheck b9175 || distinguishes numericPairs b9175 || distinguishes (singletonReturnSignature [32]) b9175) = true := by
  rw [baseline9175, Bool.true_or]

def b9176 : Bucket := ([5881, 389, 1495], [[10, 9, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9176 : b9176.2.all (fun w => decide (numericShortKey w = b9176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9176 : (mixedCheck b9176 || distinguishes numericPairs b9176) = true := by
  rw [show mixedCheck b9176 = true from (numericMixedCheck_eq b9176).symm.trans (by decide +kernel : numericMixedCheck b9176 = true), Bool.true_or]

private theorem pass9176 : (mixedCheck b9176 || distinguishes numericPairs b9176 || distinguishes (singletonReturnSignature [32]) b9176) = true := by
  rw [baseline9176, Bool.true_or]

def b9177 : Bucket := ([5882, 376, 1424], [[9, 8, 5, 3, 3, 3, 3, 2, 1], [9, 8, 7, 3, 3, 2, 2, 2, 1]])

private theorem hs9177 : b9177.2.all (fun w => decide (numericShortKey w = b9177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9177 : (mixedCheck b9177 || distinguishes numericPairs b9177) = true := by
  rw [show mixedCheck b9177 = true from (numericMixedCheck_eq b9177).symm.trans (by decide +kernel : numericMixedCheck b9177 = true), Bool.true_or]

private theorem pass9177 : (mixedCheck b9177 || distinguishes numericPairs b9177 || distinguishes (singletonReturnSignature [32]) b9177) = true := by
  rw [baseline9177, Bool.true_or]

def b9178 : Bucket := ([5882, 408, 1674], [[12, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9178 : b9178.2.all (fun w => decide (numericShortKey w = b9178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9178 : (mixedCheck b9178 || distinguishes numericPairs b9178) = true := by
  rw [show mixedCheck b9178 = true from (numericMixedCheck_eq b9178).symm.trans (by decide +kernel : numericMixedCheck b9178 = true), Bool.true_or]

private theorem pass9178 : (mixedCheck b9178 || distinguishes numericPairs b9178 || distinguishes (singletonReturnSignature [32]) b9178) = true := by
  rw [baseline9178, Bool.true_or]

def b9179 : Bucket := ([5883, 377, 1451], [[10, 6, 4, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9179 : b9179.2.all (fun w => decide (numericShortKey w = b9179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9179 : (mixedCheck b9179 || distinguishes numericPairs b9179) = true := by
  rw [show mixedCheck b9179 = true from (numericMixedCheck_eq b9179).symm.trans (by decide +kernel : numericMixedCheck b9179 = true), Bool.true_or]

private theorem pass9179 : (mixedCheck b9179 || distinguishes numericPairs b9179 || distinguishes (singletonReturnSignature [32]) b9179) = true := by
  rw [baseline9179, Bool.true_or]

def b9180 : Bucket := ([5884, 402, 1638], [[11, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9180 : b9180.2.all (fun w => decide (numericShortKey w = b9180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9180 : (mixedCheck b9180 || distinguishes numericPairs b9180) = true := by
  rw [show mixedCheck b9180 = true from (numericMixedCheck_eq b9180).symm.trans (by decide +kernel : numericMixedCheck b9180 = true), Bool.true_or]

private theorem pass9180 : (mixedCheck b9180 || distinguishes numericPairs b9180 || distinguishes (singletonReturnSignature [32]) b9180) = true := by
  rw [baseline9180, Bool.true_or]

def b9181 : Bucket := ([5885, 370, 1379], [[8, 7, 6, 4, 3, 3, 2, 2, 2]])

private theorem hs9181 : b9181.2.all (fun w => decide (numericShortKey w = b9181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9181 : (mixedCheck b9181 || distinguishes numericPairs b9181) = true := by
  rw [show mixedCheck b9181 = true from (numericMixedCheck_eq b9181).symm.trans (by decide +kernel : numericMixedCheck b9181 = true), Bool.true_or]

private theorem pass9181 : (mixedCheck b9181 || distinguishes numericPairs b9181 || distinguishes (singletonReturnSignature [32]) b9181) = true := by
  rw [baseline9181, Bool.true_or]

def b9182 : Bucket := ([5885, 378, 1447], [[8, 8, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9182 : b9182.2.all (fun w => decide (numericShortKey w = b9182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9182 : (mixedCheck b9182 || distinguishes numericPairs b9182) = true := by
  rw [show mixedCheck b9182 = true from (numericMixedCheck_eq b9182).symm.trans (by decide +kernel : numericMixedCheck b9182 = true), Bool.true_or]

private theorem pass9182 : (mixedCheck b9182 || distinguishes numericPairs b9182 || distinguishes (singletonReturnSignature [32]) b9182) = true := by
  rw [baseline9182, Bool.true_or]

def b9183 : Bucket := ([5885, 378, 1460], [[9, 9, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs9183 : b9183.2.all (fun w => decide (numericShortKey w = b9183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9183 : (mixedCheck b9183 || distinguishes numericPairs b9183) = true := by
  rw [show mixedCheck b9183 = true from (numericMixedCheck_eq b9183).symm.trans (by decide +kernel : numericMixedCheck b9183 = true), Bool.true_or]

private theorem pass9183 : (mixedCheck b9183 || distinguishes numericPairs b9183 || distinguishes (singletonReturnSignature [32]) b9183) = true := by
  rw [baseline9183, Bool.true_or]

def b9184 : Bucket := ([5885, 393, 1573], [[9, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9184 : b9184.2.all (fun w => decide (numericShortKey w = b9184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9184 : (mixedCheck b9184 || distinguishes numericPairs b9184) = true := by
  rw [show mixedCheck b9184 = true from (numericMixedCheck_eq b9184).symm.trans (by decide +kernel : numericMixedCheck b9184 = true), Bool.true_or]

private theorem pass9184 : (mixedCheck b9184 || distinguishes numericPairs b9184 || distinguishes (singletonReturnSignature [32]) b9184) = true := by
  rw [baseline9184, Bool.true_or]

def b9185 : Bucket := ([5886, 397, 1563], [[9, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9185 : b9185.2.all (fun w => decide (numericShortKey w = b9185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9185 : (mixedCheck b9185 || distinguishes numericPairs b9185) = true := by
  rw [show mixedCheck b9185 = true from (numericMixedCheck_eq b9185).symm.trans (by decide +kernel : numericMixedCheck b9185 = true), Bool.true_or]

private theorem pass9185 : (mixedCheck b9185 || distinguishes numericPairs b9185 || distinguishes (singletonReturnSignature [32]) b9185) = true := by
  rw [baseline9185, Bool.true_or]

def b9186 : Bucket := ([5887, 374, 1419], [[9, 7, 6, 3, 3, 3, 3, 2, 1], [9, 8, 7, 3, 3, 3, 2, 1, 1]])

private theorem hs9186 : b9186.2.all (fun w => decide (numericShortKey w = b9186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9186 : (mixedCheck b9186 || distinguishes numericPairs b9186) = true := by
  rw [show mixedCheck b9186 = true from (numericMixedCheck_eq b9186).symm.trans (by decide +kernel : numericMixedCheck b9186 = true), Bool.true_or]

private theorem pass9186 : (mixedCheck b9186 || distinguishes numericPairs b9186 || distinguishes (singletonReturnSignature [32]) b9186) = true := by
  rw [baseline9186, Bool.true_or]

def b9187 : Bucket := ([5888, 372, 1412], [[7, 7, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9187 : b9187.2.all (fun w => decide (numericShortKey w = b9187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9187 : (mixedCheck b9187 || distinguishes numericPairs b9187) = true := by
  rw [show mixedCheck b9187 = true from (numericMixedCheck_eq b9187).symm.trans (by decide +kernel : numericMixedCheck b9187 = true), Bool.true_or]

private theorem pass9187 : (mixedCheck b9187 || distinguishes numericPairs b9187 || distinguishes (singletonReturnSignature [32]) b9187) = true := by
  rw [baseline9187, Bool.true_or]

def b9188 : Bucket := ([5888, 386, 1518], [[8, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9188 : b9188.2.all (fun w => decide (numericShortKey w = b9188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9188 : (mixedCheck b9188 || distinguishes numericPairs b9188) = true := by
  rw [show mixedCheck b9188 = true from (numericMixedCheck_eq b9188).symm.trans (by decide +kernel : numericMixedCheck b9188 = true), Bool.true_or]

private theorem pass9188 : (mixedCheck b9188 || distinguishes numericPairs b9188 || distinguishes (singletonReturnSignature [32]) b9188) = true := by
  rw [baseline9188, Bool.true_or]

def b9189 : Bucket := ([5889, 379, 1456], [[7, 7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9189 : b9189.2.all (fun w => decide (numericShortKey w = b9189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9189 : (mixedCheck b9189 || distinguishes numericPairs b9189) = true := by
  rw [show mixedCheck b9189 = true from (numericMixedCheck_eq b9189).symm.trans (by decide +kernel : numericMixedCheck b9189 = true), Bool.true_or]

private theorem pass9189 : (mixedCheck b9189 || distinguishes numericPairs b9189 || distinguishes (singletonReturnSignature [32]) b9189) = true := by
  rw [baseline9189, Bool.true_or]

def b9190 : Bucket := ([5893, 384, 1481], [[7, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9190 : b9190.2.all (fun w => decide (numericShortKey w = b9190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9190 : (mixedCheck b9190 || distinguishes numericPairs b9190) = true := by
  rw [show mixedCheck b9190 = true from (numericMixedCheck_eq b9190).symm.trans (by decide +kernel : numericMixedCheck b9190 = true), Bool.true_or]

private theorem pass9190 : (mixedCheck b9190 || distinguishes numericPairs b9190 || distinguishes (singletonReturnSignature [32]) b9190) = true := by
  rw [baseline9190, Bool.true_or]

def b9191 : Bucket := ([5893, 399, 1611], [[10, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9191 : b9191.2.all (fun w => decide (numericShortKey w = b9191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9191 : (mixedCheck b9191 || distinguishes numericPairs b9191) = true := by
  rw [show mixedCheck b9191 = true from (numericMixedCheck_eq b9191).symm.trans (by decide +kernel : numericMixedCheck b9191 = true), Bool.true_or]

private theorem pass9191 : (mixedCheck b9191 || distinguishes numericPairs b9191 || distinguishes (singletonReturnSignature [32]) b9191) = true := by
  rw [baseline9191, Bool.true_or]

def b9192 : Bucket := ([5894, 379, 1467], [[8, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9192 : b9192.2.all (fun w => decide (numericShortKey w = b9192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9192 : (mixedCheck b9192 || distinguishes numericPairs b9192) = true := by
  rw [show mixedCheck b9192 = true from (numericMixedCheck_eq b9192).symm.trans (by decide +kernel : numericMixedCheck b9192 = true), Bool.true_or]

private theorem pass9192 : (mixedCheck b9192 || distinguishes numericPairs b9192 || distinguishes (singletonReturnSignature [32]) b9192) = true := by
  rw [baseline9192, Bool.true_or]

def b9193 : Bucket := ([5894, 379, 1469], [[8, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9193 : b9193.2.all (fun w => decide (numericShortKey w = b9193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9193 : (mixedCheck b9193 || distinguishes numericPairs b9193) = true := by
  rw [show mixedCheck b9193 = true from (numericMixedCheck_eq b9193).symm.trans (by decide +kernel : numericMixedCheck b9193 = true), Bool.true_or]

private theorem pass9193 : (mixedCheck b9193 || distinguishes numericPairs b9193 || distinguishes (singletonReturnSignature [32]) b9193) = true := by
  rw [baseline9193, Bool.true_or]

def b9194 : Bucket := ([5894, 386, 1514], [[8, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9194 : b9194.2.all (fun w => decide (numericShortKey w = b9194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9194 : (mixedCheck b9194 || distinguishes numericPairs b9194) = true := by
  rw [show mixedCheck b9194 = true from (numericMixedCheck_eq b9194).symm.trans (by decide +kernel : numericMixedCheck b9194 = true), Bool.true_or]

private theorem pass9194 : (mixedCheck b9194 || distinguishes numericPairs b9194 || distinguishes (singletonReturnSignature [32]) b9194) = true := by
  rw [baseline9194, Bool.true_or]

def b9195 : Bucket := ([5894, 391, 1519], [[8, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9195 : b9195.2.all (fun w => decide (numericShortKey w = b9195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9195 : (mixedCheck b9195 || distinguishes numericPairs b9195) = true := by
  rw [show mixedCheck b9195 = true from (numericMixedCheck_eq b9195).symm.trans (by decide +kernel : numericMixedCheck b9195 = true), Bool.true_or]

private theorem pass9195 : (mixedCheck b9195 || distinguishes numericPairs b9195 || distinguishes (singletonReturnSignature [32]) b9195) = true := by
  rw [baseline9195, Bool.true_or]

def b9196 : Bucket := ([5894, 400, 1634], [[10, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9196 : b9196.2.all (fun w => decide (numericShortKey w = b9196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9196 : (mixedCheck b9196 || distinguishes numericPairs b9196) = true := by
  rw [show mixedCheck b9196 = true from (numericMixedCheck_eq b9196).symm.trans (by decide +kernel : numericMixedCheck b9196 = true), Bool.true_or]

private theorem pass9196 : (mixedCheck b9196 || distinguishes numericPairs b9196 || distinguishes (singletonReturnSignature [32]) b9196) = true := by
  rw [baseline9196, Bool.true_or]

def b9197 : Bucket := ([5894, 402, 1639], [[11, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9197 : b9197.2.all (fun w => decide (numericShortKey w = b9197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9197 : (mixedCheck b9197 || distinguishes numericPairs b9197) = true := by
  rw [show mixedCheck b9197 = true from (numericMixedCheck_eq b9197).symm.trans (by decide +kernel : numericMixedCheck b9197 = true), Bool.true_or]

private theorem pass9197 : (mixedCheck b9197 || distinguishes numericPairs b9197 || distinguishes (singletonReturnSignature [32]) b9197) = true := by
  rw [baseline9197, Bool.true_or]

def b9198 : Bucket := ([5895, 384, 1477], [[9, 9, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9198 : b9198.2.all (fun w => decide (numericShortKey w = b9198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9198 : (mixedCheck b9198 || distinguishes numericPairs b9198) = true := by
  rw [show mixedCheck b9198 = true from (numericMixedCheck_eq b9198).symm.trans (by decide +kernel : numericMixedCheck b9198 = true), Bool.true_or]

private theorem pass9198 : (mixedCheck b9198 || distinguishes numericPairs b9198 || distinguishes (singletonReturnSignature [32]) b9198) = true := by
  rw [baseline9198, Bool.true_or]

def b9199 : Bucket := ([5896, 377, 1455], [[7, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9199 : b9199.2.all (fun w => decide (numericShortKey w = b9199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9199 : (mixedCheck b9199 || distinguishes numericPairs b9199) = true := by
  rw [show mixedCheck b9199 = true from (numericMixedCheck_eq b9199).symm.trans (by decide +kernel : numericMixedCheck b9199 = true), Bool.true_or]

private theorem pass9199 : (mixedCheck b9199 || distinguishes numericPairs b9199 || distinguishes (singletonReturnSignature [32]) b9199) = true := by
  rw [baseline9199, Bool.true_or]

def b9200 : Bucket := ([5897, 390, 1531], [[10, 8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9200 : b9200.2.all (fun w => decide (numericShortKey w = b9200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9200 : (mixedCheck b9200 || distinguishes numericPairs b9200) = true := by
  rw [show mixedCheck b9200 = true from (numericMixedCheck_eq b9200).symm.trans (by decide +kernel : numericMixedCheck b9200 = true), Bool.true_or]

private theorem pass9200 : (mixedCheck b9200 || distinguishes numericPairs b9200 || distinguishes (singletonReturnSignature [32]) b9200) = true := by
  rw [baseline9200, Bool.true_or]

def b9201 : Bucket := ([5897, 394, 1537], [[8, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9201 : b9201.2.all (fun w => decide (numericShortKey w = b9201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9201 : (mixedCheck b9201 || distinguishes numericPairs b9201) = true := by
  rw [show mixedCheck b9201 = true from (numericMixedCheck_eq b9201).symm.trans (by decide +kernel : numericMixedCheck b9201 = true), Bool.true_or]

private theorem pass9201 : (mixedCheck b9201 || distinguishes numericPairs b9201 || distinguishes (singletonReturnSignature [32]) b9201) = true := by
  rw [baseline9201, Bool.true_or]

def b9202 : Bucket := ([5897, 394, 1547], [[8, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9202 : b9202.2.all (fun w => decide (numericShortKey w = b9202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9202 : (mixedCheck b9202 || distinguishes numericPairs b9202) = true := by
  rw [show mixedCheck b9202 = true from (numericMixedCheck_eq b9202).symm.trans (by decide +kernel : numericMixedCheck b9202 = true), Bool.true_or]

private theorem pass9202 : (mixedCheck b9202 || distinguishes numericPairs b9202 || distinguishes (singletonReturnSignature [32]) b9202) = true := by
  rw [baseline9202, Bool.true_or]

def b9203 : Bucket := ([5898, 392, 1545], [[8, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9203 : b9203.2.all (fun w => decide (numericShortKey w = b9203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9203 : (mixedCheck b9203 || distinguishes numericPairs b9203) = true := by
  rw [show mixedCheck b9203 = true from (numericMixedCheck_eq b9203).symm.trans (by decide +kernel : numericMixedCheck b9203 = true), Bool.true_or]

private theorem pass9203 : (mixedCheck b9203 || distinguishes numericPairs b9203 || distinguishes (singletonReturnSignature [32]) b9203) = true := by
  rw [baseline9203, Bool.true_or]

def b9204 : Bucket := ([5899, 381, 1493], [[8, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9204 : b9204.2.all (fun w => decide (numericShortKey w = b9204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9204 : (mixedCheck b9204 || distinguishes numericPairs b9204) = true := by
  rw [show mixedCheck b9204 = true from (numericMixedCheck_eq b9204).symm.trans (by decide +kernel : numericMixedCheck b9204 = true), Bool.true_or]

private theorem pass9204 : (mixedCheck b9204 || distinguishes numericPairs b9204 || distinguishes (singletonReturnSignature [32]) b9204) = true := by
  rw [baseline9204, Bool.true_or]

def b9205 : Bucket := ([5900, 375, 1424], [[7, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9205 : b9205.2.all (fun w => decide (numericShortKey w = b9205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9205 : (mixedCheck b9205 || distinguishes numericPairs b9205) = true := by
  rw [show mixedCheck b9205 = true from (numericMixedCheck_eq b9205).symm.trans (by decide +kernel : numericMixedCheck b9205 = true), Bool.true_or]

private theorem pass9205 : (mixedCheck b9205 || distinguishes numericPairs b9205 || distinguishes (singletonReturnSignature [32]) b9205) = true := by
  rw [baseline9205, Bool.true_or]

def b9206 : Bucket := ([5900, 381, 1492], [[8, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9206 : b9206.2.all (fun w => decide (numericShortKey w = b9206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9206 : (mixedCheck b9206 || distinguishes numericPairs b9206) = true := by
  rw [show mixedCheck b9206 = true from (numericMixedCheck_eq b9206).symm.trans (by decide +kernel : numericMixedCheck b9206 = true), Bool.true_or]

private theorem pass9206 : (mixedCheck b9206 || distinguishes numericPairs b9206 || distinguishes (singletonReturnSignature [32]) b9206) = true := by
  rw [baseline9206, Bool.true_or]

def b9207 : Bucket := ([5900, 397, 1595], [[9, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9207 : b9207.2.all (fun w => decide (numericShortKey w = b9207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9207 : (mixedCheck b9207 || distinguishes numericPairs b9207) = true := by
  rw [show mixedCheck b9207 = true from (numericMixedCheck_eq b9207).symm.trans (by decide +kernel : numericMixedCheck b9207 = true), Bool.true_or]

private theorem pass9207 : (mixedCheck b9207 || distinguishes numericPairs b9207 || distinguishes (singletonReturnSignature [32]) b9207) = true := by
  rw [baseline9207, Bool.true_or]

def b9208 : Bucket := ([5901, 379, 1473], [[10, 5, 4, 4, 3, 3, 3, 2, 2, 1], [10, 9, 7, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs9208 : b9208.2.all (fun w => decide (numericShortKey w = b9208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9208 : (mixedCheck b9208 || distinguishes numericPairs b9208) = true := by
  rw [show mixedCheck b9208 = true from (numericMixedCheck_eq b9208).symm.trans (by decide +kernel : numericMixedCheck b9208 = true), Bool.true_or]

private theorem pass9208 : (mixedCheck b9208 || distinguishes numericPairs b9208 || distinguishes (singletonReturnSignature [32]) b9208) = true := by
  rw [baseline9208, Bool.true_or]

def b9209 : Bucket := ([5902, 369, 1390], [[7, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9209 : b9209.2.all (fun w => decide (numericShortKey w = b9209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9209 : (mixedCheck b9209 || distinguishes numericPairs b9209) = true := by
  rw [show mixedCheck b9209 = true from (numericMixedCheck_eq b9209).symm.trans (by decide +kernel : numericMixedCheck b9209 = true), Bool.true_or]

private theorem pass9209 : (mixedCheck b9209 || distinguishes numericPairs b9209 || distinguishes (singletonReturnSignature [32]) b9209) = true := by
  rw [baseline9209, Bool.true_or]

def b9210 : Bucket := ([5903, 371, 1425], [[8, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9210 : b9210.2.all (fun w => decide (numericShortKey w = b9210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9210 : (mixedCheck b9210 || distinguishes numericPairs b9210) = true := by
  rw [show mixedCheck b9210 = true from (numericMixedCheck_eq b9210).symm.trans (by decide +kernel : numericMixedCheck b9210 = true), Bool.true_or]

private theorem pass9210 : (mixedCheck b9210 || distinguishes numericPairs b9210 || distinguishes (singletonReturnSignature [32]) b9210) = true := by
  rw [baseline9210, Bool.true_or]

def b9211 : Bucket := ([5904, 379, 1466], [[8, 8, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9211 : b9211.2.all (fun w => decide (numericShortKey w = b9211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9211 : (mixedCheck b9211 || distinguishes numericPairs b9211) = true := by
  rw [show mixedCheck b9211 = true from (numericMixedCheck_eq b9211).symm.trans (by decide +kernel : numericMixedCheck b9211 = true), Bool.true_or]

private theorem pass9211 : (mixedCheck b9211 || distinguishes numericPairs b9211 || distinguishes (singletonReturnSignature [32]) b9211) = true := by
  rw [baseline9211, Bool.true_or]

def b9212 : Bucket := ([5904, 382, 1493], [[8, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9212 : b9212.2.all (fun w => decide (numericShortKey w = b9212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9212 : (mixedCheck b9212 || distinguishes numericPairs b9212) = true := by
  rw [show mixedCheck b9212 = true from (numericMixedCheck_eq b9212).symm.trans (by decide +kernel : numericMixedCheck b9212 = true), Bool.true_or]

private theorem pass9212 : (mixedCheck b9212 || distinguishes numericPairs b9212 || distinguishes (singletonReturnSignature [32]) b9212) = true := by
  rw [baseline9212, Bool.true_or]

def b9213 : Bucket := ([5904, 410, 1692], [[12, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9213 : b9213.2.all (fun w => decide (numericShortKey w = b9213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9213 : (mixedCheck b9213 || distinguishes numericPairs b9213) = true := by
  rw [show mixedCheck b9213 = true from (numericMixedCheck_eq b9213).symm.trans (by decide +kernel : numericMixedCheck b9213 = true), Bool.true_or]

private theorem pass9213 : (mixedCheck b9213 || distinguishes numericPairs b9213 || distinguishes (singletonReturnSignature [32]) b9213) = true := by
  rw [baseline9213, Bool.true_or]

def b9214 : Bucket := ([5905, 377, 1457], [[9, 7, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9214 : b9214.2.all (fun w => decide (numericShortKey w = b9214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9214 : (mixedCheck b9214 || distinguishes numericPairs b9214) = true := by
  rw [show mixedCheck b9214 = true from (numericMixedCheck_eq b9214).symm.trans (by decide +kernel : numericMixedCheck b9214 = true), Bool.true_or]

private theorem pass9214 : (mixedCheck b9214 || distinguishes numericPairs b9214 || distinguishes (singletonReturnSignature [32]) b9214) = true := by
  rw [baseline9214, Bool.true_or]

def b9215 : Bucket := ([5908, 379, 1456], [[7, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9215 : b9215.2.all (fun w => decide (numericShortKey w = b9215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9215 : (mixedCheck b9215 || distinguishes numericPairs b9215) = true := by
  rw [show mixedCheck b9215 = true from (numericMixedCheck_eq b9215).symm.trans (by decide +kernel : numericMixedCheck b9215 = true), Bool.true_or]

private theorem pass9215 : (mixedCheck b9215 || distinguishes numericPairs b9215 || distinguishes (singletonReturnSignature [32]) b9215) = true := by
  rw [baseline9215, Bool.true_or]

def chunk71 : List Bucket := [b9088, b9089, b9090, b9091, b9092, b9093, b9094, b9095, b9096, b9097, b9098, b9099, b9100, b9101, b9102, b9103, b9104, b9105, b9106, b9107, b9108, b9109, b9110, b9111, b9112, b9113, b9114, b9115, b9116, b9117, b9118, b9119, b9120, b9121, b9122, b9123, b9124, b9125, b9126, b9127, b9128, b9129, b9130, b9131, b9132, b9133, b9134, b9135, b9136, b9137, b9138, b9139, b9140, b9141, b9142, b9143, b9144, b9145, b9146, b9147, b9148, b9149, b9150, b9151, b9152, b9153, b9154, b9155, b9156, b9157, b9158, b9159, b9160, b9161, b9162, b9163, b9164, b9165, b9166, b9167, b9168, b9169, b9170, b9171, b9172, b9173, b9174, b9175, b9176, b9177, b9178, b9179, b9180, b9181, b9182, b9183, b9184, b9185, b9186, b9187, b9188, b9189, b9190, b9191, b9192, b9193, b9194, b9195, b9196, b9197, b9198, b9199, b9200, b9201, b9202, b9203, b9204, b9205, b9206, b9207, b9208, b9209, b9210, b9211, b9212, b9213, b9214, b9215]

theorem chunk71_checks : chunk71.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk71, List.all_cons, List.all_nil, Bool.true_and, pass9088, pass9089, pass9090, pass9091, pass9092, pass9093, pass9094, pass9095, pass9096, pass9097, pass9098, pass9099, pass9100, pass9101, pass9102, pass9103, pass9104, pass9105, pass9106, pass9107, pass9108, pass9109, pass9110, pass9111, pass9112, pass9113, pass9114, pass9115, pass9116, pass9117, pass9118, pass9119, pass9120, pass9121, pass9122, pass9123, pass9124, pass9125, pass9126, pass9127, pass9128, pass9129, pass9130, pass9131, pass9132, pass9133, pass9134, pass9135, pass9136, pass9137, pass9138, pass9139, pass9140, pass9141, pass9142, pass9143, pass9144, pass9145, pass9146, pass9147, pass9148, pass9149, pass9150, pass9151, pass9152, pass9153, pass9154, pass9155, pass9156, pass9157, pass9158, pass9159, pass9160, pass9161, pass9162, pass9163, pass9164, pass9165, pass9166, pass9167, pass9168, pass9169, pass9170, pass9171, pass9172, pass9173, pass9174, pass9175, pass9176, pass9177, pass9178, pass9179, pass9180, pass9181, pass9182, pass9183, pass9184, pass9185, pass9186, pass9187, pass9188, pass9189, pass9190, pass9191, pass9192, pass9193, pass9194, pass9195, pass9196, pass9197, pass9198, pass9199, pass9200, pass9201, pass9202, pass9203, pass9204, pass9205, pass9206, pass9207, pass9208, pass9209, pass9210, pass9211, pass9212, pass9213, pass9214, pass9215]

theorem chunk71_keys : chunk71.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk71, List.all_cons, List.all_nil, Bool.true_and, hs9088, hs9089, hs9090, hs9091, hs9092, hs9093, hs9094, hs9095, hs9096, hs9097, hs9098, hs9099, hs9100, hs9101, hs9102, hs9103, hs9104, hs9105, hs9106, hs9107, hs9108, hs9109, hs9110, hs9111, hs9112, hs9113, hs9114, hs9115, hs9116, hs9117, hs9118, hs9119, hs9120, hs9121, hs9122, hs9123, hs9124, hs9125, hs9126, hs9127, hs9128, hs9129, hs9130, hs9131, hs9132, hs9133, hs9134, hs9135, hs9136, hs9137, hs9138, hs9139, hs9140, hs9141, hs9142, hs9143, hs9144, hs9145, hs9146, hs9147, hs9148, hs9149, hs9150, hs9151, hs9152, hs9153, hs9154, hs9155, hs9156, hs9157, hs9158, hs9159, hs9160, hs9161, hs9162, hs9163, hs9164, hs9165, hs9166, hs9167, hs9168, hs9169, hs9170, hs9171, hs9172, hs9173, hs9174, hs9175, hs9176, hs9177, hs9178, hs9179, hs9180, hs9181, hs9182, hs9183, hs9184, hs9185, hs9186, hs9187, hs9188, hs9189, hs9190, hs9191, hs9192, hs9193, hs9194, hs9195, hs9196, hs9197, hs9198, hs9199, hs9200, hs9201, hs9202, hs9203, hs9204, hs9205, hs9206, hs9207, hs9208, hs9209, hs9210, hs9211, hs9212, hs9213, hs9214, hs9215]

end AllDiagrams.NumericCompact37
