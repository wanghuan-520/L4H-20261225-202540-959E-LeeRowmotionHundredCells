import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8064 : Bucket := ([5277, 383, 1454], [[7, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8064 : b8064.2.all (fun w => decide (numericShortKey w = b8064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8064 : (mixedCheck b8064 || distinguishes numericPairs b8064) = true := by
  rw [show mixedCheck b8064 = true from (numericMixedCheck_eq b8064).symm.trans (by decide +kernel : numericMixedCheck b8064 = true), Bool.true_or]

private theorem pass8064 : (mixedCheck b8064 || distinguishes numericPairs b8064 || distinguishes (singletonReturnSignature [32]) b8064) = true := by
  rw [baseline8064, Bool.true_or]

def b8065 : Bucket := ([5277, 385, 1492], [[10, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs8065 : b8065.2.all (fun w => decide (numericShortKey w = b8065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8065 : (mixedCheck b8065 || distinguishes numericPairs b8065) = true := by
  rw [show mixedCheck b8065 = true from (numericMixedCheck_eq b8065).symm.trans (by decide +kernel : numericMixedCheck b8065 = true), Bool.true_or]

private theorem pass8065 : (mixedCheck b8065 || distinguishes numericPairs b8065 || distinguishes (singletonReturnSignature [32]) b8065) = true := by
  rw [baseline8065, Bool.true_or]

def b8066 : Bucket := ([5277, 391, 1539], [[11, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8066 : b8066.2.all (fun w => decide (numericShortKey w = b8066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8066 : (mixedCheck b8066 || distinguishes numericPairs b8066) = true := by
  rw [show mixedCheck b8066 = true from (numericMixedCheck_eq b8066).symm.trans (by decide +kernel : numericMixedCheck b8066 = true), Bool.true_or]

private theorem pass8066 : (mixedCheck b8066 || distinguishes numericPairs b8066 || distinguishes (singletonReturnSignature [32]) b8066) = true := by
  rw [baseline8066, Bool.true_or]

def b8067 : Bucket := ([5278, 387, 1526], [[10, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8067 : b8067.2.all (fun w => decide (numericShortKey w = b8067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8067 : (mixedCheck b8067 || distinguishes numericPairs b8067) = true := by
  rw [show mixedCheck b8067 = true from (numericMixedCheck_eq b8067).symm.trans (by decide +kernel : numericMixedCheck b8067 = true), Bool.true_or]

private theorem pass8067 : (mixedCheck b8067 || distinguishes numericPairs b8067 || distinguishes (singletonReturnSignature [32]) b8067) = true := by
  rw [baseline8067, Bool.true_or]

def b8068 : Bucket := ([5278, 402, 1576], [[10, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8068 : b8068.2.all (fun w => decide (numericShortKey w = b8068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8068 : (mixedCheck b8068 || distinguishes numericPairs b8068) = true := by
  rw [show mixedCheck b8068 = true from (numericMixedCheck_eq b8068).symm.trans (by decide +kernel : numericMixedCheck b8068 = true), Bool.true_or]

private theorem pass8068 : (mixedCheck b8068 || distinguishes numericPairs b8068 || distinguishes (singletonReturnSignature [32]) b8068) = true := by
  rw [baseline8068, Bool.true_or]

def b8069 : Bucket := ([5279, 364, 1364], [[9, 5, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs8069 : b8069.2.all (fun w => decide (numericShortKey w = b8069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8069 : (mixedCheck b8069 || distinguishes numericPairs b8069) = true := by
  rw [show mixedCheck b8069 = true from (numericMixedCheck_eq b8069).symm.trans (by decide +kernel : numericMixedCheck b8069 = true), Bool.true_or]

private theorem pass8069 : (mixedCheck b8069 || distinguishes numericPairs b8069 || distinguishes (singletonReturnSignature [32]) b8069) = true := by
  rw [baseline8069, Bool.true_or]

def b8070 : Bucket := ([5279, 379, 1434], [[7, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8070 : b8070.2.all (fun w => decide (numericShortKey w = b8070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8070 : (mixedCheck b8070 || distinguishes numericPairs b8070) = true := by
  rw [show mixedCheck b8070 = true from (numericMixedCheck_eq b8070).symm.trans (by decide +kernel : numericMixedCheck b8070 = true), Bool.true_or]

private theorem pass8070 : (mixedCheck b8070 || distinguishes numericPairs b8070 || distinguishes (singletonReturnSignature [32]) b8070) = true := by
  rw [baseline8070, Bool.true_or]

def b8071 : Bucket := ([5279, 383, 1445], [[7, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8071 : b8071.2.all (fun w => decide (numericShortKey w = b8071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8071 : (mixedCheck b8071 || distinguishes numericPairs b8071) = true := by
  rw [show mixedCheck b8071 = true from (numericMixedCheck_eq b8071).symm.trans (by decide +kernel : numericMixedCheck b8071 = true), Bool.true_or]

private theorem pass8071 : (mixedCheck b8071 || distinguishes numericPairs b8071 || distinguishes (singletonReturnSignature [32]) b8071) = true := by
  rw [baseline8071, Bool.true_or]

def b8072 : Bucket := ([5279, 384, 1441], [[7, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8072 : b8072.2.all (fun w => decide (numericShortKey w = b8072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8072 : (mixedCheck b8072 || distinguishes numericPairs b8072) = true := by
  rw [show mixedCheck b8072 = true from (numericMixedCheck_eq b8072).symm.trans (by decide +kernel : numericMixedCheck b8072 = true), Bool.true_or]

private theorem pass8072 : (mixedCheck b8072 || distinguishes numericPairs b8072 || distinguishes (singletonReturnSignature [32]) b8072) = true := by
  rw [baseline8072, Bool.true_or]

def b8073 : Bucket := ([5279, 405, 1630], [[12, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8073 : b8073.2.all (fun w => decide (numericShortKey w = b8073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8073 : (mixedCheck b8073 || distinguishes numericPairs b8073) = true := by
  rw [show mixedCheck b8073 = true from (numericMixedCheck_eq b8073).symm.trans (by decide +kernel : numericMixedCheck b8073 = true), Bool.true_or]

private theorem pass8073 : (mixedCheck b8073 || distinguishes numericPairs b8073 || distinguishes (singletonReturnSignature [32]) b8073) = true := by
  rw [baseline8073, Bool.true_or]

def b8074 : Bucket := ([5279, 409, 1644], [[13, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8074 : b8074.2.all (fun w => decide (numericShortKey w = b8074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8074 : (mixedCheck b8074 || distinguishes numericPairs b8074) = true := by
  rw [show mixedCheck b8074 = true from (numericMixedCheck_eq b8074).symm.trans (by decide +kernel : numericMixedCheck b8074 = true), Bool.true_or]

private theorem pass8074 : (mixedCheck b8074 || distinguishes numericPairs b8074 || distinguishes (singletonReturnSignature [32]) b8074) = true := by
  rw [baseline8074, Bool.true_or]

def b8075 : Bucket := ([5280, 365, 1356], [[7, 6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8075 : b8075.2.all (fun w => decide (numericShortKey w = b8075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8075 : (mixedCheck b8075 || distinguishes numericPairs b8075) = true := by
  rw [show mixedCheck b8075 = true from (numericMixedCheck_eq b8075).symm.trans (by decide +kernel : numericMixedCheck b8075 = true), Bool.true_or]

private theorem pass8075 : (mixedCheck b8075 || distinguishes numericPairs b8075 || distinguishes (singletonReturnSignature [32]) b8075) = true := by
  rw [baseline8075, Bool.true_or]

def b8076 : Bucket := ([5280, 374, 1378], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8076 : b8076.2.all (fun w => decide (numericShortKey w = b8076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8076 : (mixedCheck b8076 || distinguishes numericPairs b8076) = true := by
  rw [show mixedCheck b8076 = true from (numericMixedCheck_eq b8076).symm.trans (by decide +kernel : numericMixedCheck b8076 = true), Bool.true_or]

private theorem pass8076 : (mixedCheck b8076 || distinguishes numericPairs b8076 || distinguishes (singletonReturnSignature [32]) b8076) = true := by
  rw [baseline8076, Bool.true_or]

def b8077 : Bucket := ([5280, 383, 1434], [[9, 9, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs8077 : b8077.2.all (fun w => decide (numericShortKey w = b8077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8077 : (mixedCheck b8077 || distinguishes numericPairs b8077) = true := by
  rw [show mixedCheck b8077 = true from (numericMixedCheck_eq b8077).symm.trans (by decide +kernel : numericMixedCheck b8077 = true), Bool.true_or]

private theorem pass8077 : (mixedCheck b8077 || distinguishes numericPairs b8077 || distinguishes (singletonReturnSignature [32]) b8077) = true := by
  rw [baseline8077, Bool.true_or]

def b8078 : Bucket := ([5281, 364, 1365], [[9, 5, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs8078 : b8078.2.all (fun w => decide (numericShortKey w = b8078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8078 : (mixedCheck b8078 || distinguishes numericPairs b8078) = true := by
  rw [show mixedCheck b8078 = true from (numericMixedCheck_eq b8078).symm.trans (by decide +kernel : numericMixedCheck b8078 = true), Bool.true_or]

private theorem pass8078 : (mixedCheck b8078 || distinguishes numericPairs b8078 || distinguishes (singletonReturnSignature [32]) b8078) = true := by
  rw [baseline8078, Bool.true_or]

def b8079 : Bucket := ([5281, 374, 1416], [[10, 5, 5, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8079 : b8079.2.all (fun w => decide (numericShortKey w = b8079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8079 : (mixedCheck b8079 || distinguishes numericPairs b8079) = true := by
  rw [show mixedCheck b8079 = true from (numericMixedCheck_eq b8079).symm.trans (by decide +kernel : numericMixedCheck b8079 = true), Bool.true_or]

private theorem pass8079 : (mixedCheck b8079 || distinguishes numericPairs b8079 || distinguishes (singletonReturnSignature [32]) b8079) = true := by
  rw [baseline8079, Bool.true_or]

def b8080 : Bucket := ([5281, 375, 1418], [[9, 9, 6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8080 : b8080.2.all (fun w => decide (numericShortKey w = b8080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8080 : (mixedCheck b8080 || distinguishes numericPairs b8080) = true := by
  rw [show mixedCheck b8080 = true from (numericMixedCheck_eq b8080).symm.trans (by decide +kernel : numericMixedCheck b8080 = true), Bool.true_or]

private theorem pass8080 : (mixedCheck b8080 || distinguishes numericPairs b8080 || distinguishes (singletonReturnSignature [32]) b8080) = true := by
  rw [baseline8080, Bool.true_or]

def b8081 : Bucket := ([5282, 383, 1440], [[7, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8081 : b8081.2.all (fun w => decide (numericShortKey w = b8081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8081 : (mixedCheck b8081 || distinguishes numericPairs b8081) = true := by
  rw [show mixedCheck b8081 = true from (numericMixedCheck_eq b8081).symm.trans (by decide +kernel : numericMixedCheck b8081 = true), Bool.true_or]

private theorem pass8081 : (mixedCheck b8081 || distinguishes numericPairs b8081 || distinguishes (singletonReturnSignature [32]) b8081) = true := by
  rw [baseline8081, Bool.true_or]

def b8082 : Bucket := ([5282, 384, 1456], [[7, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8082 : b8082.2.all (fun w => decide (numericShortKey w = b8082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8082 : (mixedCheck b8082 || distinguishes numericPairs b8082) = true := by
  rw [show mixedCheck b8082 = true from (numericMixedCheck_eq b8082).symm.trans (by decide +kernel : numericMixedCheck b8082 = true), Bool.true_or]

private theorem pass8082 : (mixedCheck b8082 || distinguishes numericPairs b8082 || distinguishes (singletonReturnSignature [32]) b8082) = true := by
  rw [baseline8082, Bool.true_or]

def b8083 : Bucket := ([5282, 392, 1522], [[10, 7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8083 : b8083.2.all (fun w => decide (numericShortKey w = b8083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8083 : (mixedCheck b8083 || distinguishes numericPairs b8083) = true := by
  rw [show mixedCheck b8083 = true from (numericMixedCheck_eq b8083).symm.trans (by decide +kernel : numericMixedCheck b8083 = true), Bool.true_or]

private theorem pass8083 : (mixedCheck b8083 || distinguishes numericPairs b8083 || distinguishes (singletonReturnSignature [32]) b8083) = true := by
  rw [baseline8083, Bool.true_or]

def b8084 : Bucket := ([5283, 364, 1347], [[8, 6, 6, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs8084 : b8084.2.all (fun w => decide (numericShortKey w = b8084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8084 : (mixedCheck b8084 || distinguishes numericPairs b8084) = true := by
  rw [show mixedCheck b8084 = true from (numericMixedCheck_eq b8084).symm.trans (by decide +kernel : numericMixedCheck b8084 = true), Bool.true_or]

private theorem pass8084 : (mixedCheck b8084 || distinguishes numericPairs b8084 || distinguishes (singletonReturnSignature [32]) b8084) = true := by
  rw [baseline8084, Bool.true_or]

def b8085 : Bucket := ([5285, 361, 1311], [[8, 6, 5, 5, 3, 3, 3, 2, 2]])

private theorem hs8085 : b8085.2.all (fun w => decide (numericShortKey w = b8085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8085 : (mixedCheck b8085 || distinguishes numericPairs b8085) = true := by
  rw [show mixedCheck b8085 = true from (numericMixedCheck_eq b8085).symm.trans (by decide +kernel : numericMixedCheck b8085 = true), Bool.true_or]

private theorem pass8085 : (mixedCheck b8085 || distinguishes numericPairs b8085 || distinguishes (singletonReturnSignature [32]) b8085) = true := by
  rw [baseline8085, Bool.true_or]

def b8086 : Bucket := ([5285, 370, 1352], [[8, 8, 5, 5, 3, 2, 2, 2, 2]])

private theorem hs8086 : b8086.2.all (fun w => decide (numericShortKey w = b8086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8086 : (mixedCheck b8086 || distinguishes numericPairs b8086) = true := by
  rw [show mixedCheck b8086 = true from (numericMixedCheck_eq b8086).symm.trans (by decide +kernel : numericMixedCheck b8086 = true), Bool.true_or]

private theorem pass8086 : (mixedCheck b8086 || distinguishes numericPairs b8086 || distinguishes (singletonReturnSignature [32]) b8086) = true := by
  rw [baseline8086, Bool.true_or]

def b8087 : Bucket := ([5285, 376, 1418], [[7, 7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8087 : b8087.2.all (fun w => decide (numericShortKey w = b8087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8087 : (mixedCheck b8087 || distinguishes numericPairs b8087) = true := by
  rw [show mixedCheck b8087 = true from (numericMixedCheck_eq b8087).symm.trans (by decide +kernel : numericMixedCheck b8087 = true), Bool.true_or]

private theorem pass8087 : (mixedCheck b8087 || distinguishes numericPairs b8087 || distinguishes (singletonReturnSignature [32]) b8087) = true := by
  rw [baseline8087, Bool.true_or]

def b8088 : Bucket := ([5285, 389, 1522], [[9, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8088 : b8088.2.all (fun w => decide (numericShortKey w = b8088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8088 : (mixedCheck b8088 || distinguishes numericPairs b8088) = true := by
  rw [show mixedCheck b8088 = true from (numericMixedCheck_eq b8088).symm.trans (by decide +kernel : numericMixedCheck b8088 = true), Bool.true_or]

private theorem pass8088 : (mixedCheck b8088 || distinguishes numericPairs b8088 || distinguishes (singletonReturnSignature [32]) b8088) = true := by
  rw [baseline8088, Bool.true_or]

def b8089 : Bucket := ([5285, 398, 1581], [[10, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8089 : b8089.2.all (fun w => decide (numericShortKey w = b8089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8089 : (mixedCheck b8089 || distinguishes numericPairs b8089) = true := by
  rw [show mixedCheck b8089 = true from (numericMixedCheck_eq b8089).symm.trans (by decide +kernel : numericMixedCheck b8089 = true), Bool.true_or]

private theorem pass8089 : (mixedCheck b8089 || distinguishes numericPairs b8089 || distinguishes (singletonReturnSignature [32]) b8089) = true := by
  rw [baseline8089, Bool.true_or]

def b8090 : Bucket := ([5286, 400, 1598], [[10, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8090 : b8090.2.all (fun w => decide (numericShortKey w = b8090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8090 : (mixedCheck b8090 || distinguishes numericPairs b8090) = true := by
  rw [show mixedCheck b8090 = true from (numericMixedCheck_eq b8090).symm.trans (by decide +kernel : numericMixedCheck b8090 = true), Bool.true_or]

private theorem pass8090 : (mixedCheck b8090 || distinguishes numericPairs b8090 || distinguishes (singletonReturnSignature [32]) b8090) = true := by
  rw [baseline8090, Bool.true_or]

def b8091 : Bucket := ([5287, 378, 1420], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8091 : b8091.2.all (fun w => decide (numericShortKey w = b8091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8091 : (mixedCheck b8091 || distinguishes numericPairs b8091) = true := by
  rw [show mixedCheck b8091 = true from (numericMixedCheck_eq b8091).symm.trans (by decide +kernel : numericMixedCheck b8091 = true), Bool.true_or]

private theorem pass8091 : (mixedCheck b8091 || distinguishes numericPairs b8091 || distinguishes (singletonReturnSignature [32]) b8091) = true := by
  rw [baseline8091, Bool.true_or]

def b8092 : Bucket := ([5287, 397, 1580], [[10, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8092 : b8092.2.all (fun w => decide (numericShortKey w = b8092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8092 : (mixedCheck b8092 || distinguishes numericPairs b8092) = true := by
  rw [show mixedCheck b8092 = true from (numericMixedCheck_eq b8092).symm.trans (by decide +kernel : numericMixedCheck b8092 = true), Bool.true_or]

private theorem pass8092 : (mixedCheck b8092 || distinguishes numericPairs b8092 || distinguishes (singletonReturnSignature [32]) b8092) = true := by
  rw [baseline8092, Bool.true_or]

def b8093 : Bucket := ([5288, 368, 1366], [[7, 7, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8093 : b8093.2.all (fun w => decide (numericShortKey w = b8093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8093 : (mixedCheck b8093 || distinguishes numericPairs b8093) = true := by
  rw [show mixedCheck b8093 = true from (numericMixedCheck_eq b8093).symm.trans (by decide +kernel : numericMixedCheck b8093 = true), Bool.true_or]

private theorem pass8093 : (mixedCheck b8093 || distinguishes numericPairs b8093 || distinguishes (singletonReturnSignature [32]) b8093) = true := by
  rw [baseline8093, Bool.true_or]

def b8094 : Bucket := ([5289, 367, 1363], [[8, 6, 6, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8094 : b8094.2.all (fun w => decide (numericShortKey w = b8094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8094 : (mixedCheck b8094 || distinguishes numericPairs b8094) = true := by
  rw [show mixedCheck b8094 = true from (numericMixedCheck_eq b8094).symm.trans (by decide +kernel : numericMixedCheck b8094 = true), Bool.true_or]

private theorem pass8094 : (mixedCheck b8094 || distinguishes numericPairs b8094 || distinguishes (singletonReturnSignature [32]) b8094) = true := by
  rw [baseline8094, Bool.true_or]

def b8095 : Bucket := ([5290, 378, 1432], [[7, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8095 : b8095.2.all (fun w => decide (numericShortKey w = b8095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8095 : (mixedCheck b8095 || distinguishes numericPairs b8095) = true := by
  rw [show mixedCheck b8095 = true from (numericMixedCheck_eq b8095).symm.trans (by decide +kernel : numericMixedCheck b8095 = true), Bool.true_or]

private theorem pass8095 : (mixedCheck b8095 || distinguishes numericPairs b8095 || distinguishes (singletonReturnSignature [32]) b8095) = true := by
  rw [baseline8095, Bool.true_or]

def b8096 : Bucket := ([5291, 357, 1281], [[8, 7, 6, 5, 4, 3, 2, 2], [8, 8, 6, 5, 4, 3, 2, 1]])

private theorem hs8096 : b8096.2.all (fun w => decide (numericShortKey w = b8096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8096 : (mixedCheck b8096 || distinguishes numericPairs b8096) = true := by
  rw [show mixedCheck b8096 = true from (numericMixedCheck_eq b8096).symm.trans (by decide +kernel : numericMixedCheck b8096 = true), Bool.true_or]

private theorem pass8096 : (mixedCheck b8096 || distinguishes numericPairs b8096 || distinguishes (singletonReturnSignature [32]) b8096) = true := by
  rw [baseline8096, Bool.true_or]

def b8097 : Bucket := ([5291, 385, 1435], [[7, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8097 : b8097.2.all (fun w => decide (numericShortKey w = b8097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8097 : (mixedCheck b8097 || distinguishes numericPairs b8097) = true := by
  rw [show mixedCheck b8097 = true from (numericMixedCheck_eq b8097).symm.trans (by decide +kernel : numericMixedCheck b8097 = true), Bool.true_or]

private theorem pass8097 : (mixedCheck b8097 || distinguishes numericPairs b8097 || distinguishes (singletonReturnSignature [32]) b8097) = true := by
  rw [baseline8097, Bool.true_or]

def b8098 : Bucket := ([5291, 393, 1544], [[10, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8098 : b8098.2.all (fun w => decide (numericShortKey w = b8098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8098 : (mixedCheck b8098 || distinguishes numericPairs b8098) = true := by
  rw [show mixedCheck b8098 = true from (numericMixedCheck_eq b8098).symm.trans (by decide +kernel : numericMixedCheck b8098 = true), Bool.true_or]

private theorem pass8098 : (mixedCheck b8098 || distinguishes numericPairs b8098 || distinguishes (singletonReturnSignature [32]) b8098) = true := by
  rw [baseline8098, Bool.true_or]

def b8099 : Bucket := ([5291, 403, 1607], [[12, 8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8099 : b8099.2.all (fun w => decide (numericShortKey w = b8099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8099 : (mixedCheck b8099 || distinguishes numericPairs b8099) = true := by
  rw [show mixedCheck b8099 = true from (numericMixedCheck_eq b8099).symm.trans (by decide +kernel : numericMixedCheck b8099 = true), Bool.true_or]

private theorem pass8099 : (mixedCheck b8099 || distinguishes numericPairs b8099 || distinguishes (singletonReturnSignature [32]) b8099) = true := by
  rw [baseline8099, Bool.true_or]

def b8100 : Bucket := ([5293, 384, 1455], [[7, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8100 : b8100.2.all (fun w => decide (numericShortKey w = b8100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8100 : (mixedCheck b8100 || distinguishes numericPairs b8100) = true := by
  rw [show mixedCheck b8100 = true from (numericMixedCheck_eq b8100).symm.trans (by decide +kernel : numericMixedCheck b8100 = true), Bool.true_or]

private theorem pass8100 : (mixedCheck b8100 || distinguishes numericPairs b8100 || distinguishes (singletonReturnSignature [32]) b8100) = true := by
  rw [baseline8100, Bool.true_or]

def b8101 : Bucket := ([5294, 365, 1350], [[8, 6, 6, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8101 : b8101.2.all (fun w => decide (numericShortKey w = b8101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8101 : (mixedCheck b8101 || distinguishes numericPairs b8101) = true := by
  rw [show mixedCheck b8101 = true from (numericMixedCheck_eq b8101).symm.trans (by decide +kernel : numericMixedCheck b8101 = true), Bool.true_or]

private theorem pass8101 : (mixedCheck b8101 || distinguishes numericPairs b8101 || distinguishes (singletonReturnSignature [32]) b8101) = true := by
  rw [baseline8101, Bool.true_or]

def b8102 : Bucket := ([5295, 373, 1371], [[9, 7, 7, 4, 2, 2, 2, 2, 2], [9, 9, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs8102 : b8102.2.all (fun w => decide (numericShortKey w = b8102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8102 : (mixedCheck b8102 || distinguishes numericPairs b8102) = true := by
  rw [show mixedCheck b8102 = true from (numericMixedCheck_eq b8102).symm.trans (by decide +kernel : numericMixedCheck b8102 = true), Bool.true_or]

private theorem pass8102 : (mixedCheck b8102 || distinguishes numericPairs b8102 || distinguishes (singletonReturnSignature [32]) b8102) = true := by
  rw [baseline8102, Bool.true_or]

def b8103 : Bucket := ([5295, 388, 1474], [[8, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8103 : b8103.2.all (fun w => decide (numericShortKey w = b8103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8103 : (mixedCheck b8103 || distinguishes numericPairs b8103) = true := by
  rw [show mixedCheck b8103 = true from (numericMixedCheck_eq b8103).symm.trans (by decide +kernel : numericMixedCheck b8103 = true), Bool.true_or]

private theorem pass8103 : (mixedCheck b8103 || distinguishes numericPairs b8103 || distinguishes (singletonReturnSignature [32]) b8103) = true := by
  rw [baseline8103, Bool.true_or]

def b8104 : Bucket := ([5295, 394, 1543], [[11, 9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8104 : b8104.2.all (fun w => decide (numericShortKey w = b8104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8104 : (mixedCheck b8104 || distinguishes numericPairs b8104) = true := by
  rw [show mixedCheck b8104 = true from (numericMixedCheck_eq b8104).symm.trans (by decide +kernel : numericMixedCheck b8104 = true), Bool.true_or]

private theorem pass8104 : (mixedCheck b8104 || distinguishes numericPairs b8104 || distinguishes (singletonReturnSignature [32]) b8104) = true := by
  rw [baseline8104, Bool.true_or]

def b8105 : Bucket := ([5295, 403, 1608], [[11, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8105 : b8105.2.all (fun w => decide (numericShortKey w = b8105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8105 : (mixedCheck b8105 || distinguishes numericPairs b8105) = true := by
  rw [show mixedCheck b8105 = true from (numericMixedCheck_eq b8105).symm.trans (by decide +kernel : numericMixedCheck b8105 = true), Bool.true_or]

private theorem pass8105 : (mixedCheck b8105 || distinguishes numericPairs b8105 || distinguishes (singletonReturnSignature [32]) b8105) = true := by
  rw [baseline8105, Bool.true_or]

def b8106 : Bucket := ([5296, 385, 1447], [[7, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8106 : b8106.2.all (fun w => decide (numericShortKey w = b8106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8106 : (mixedCheck b8106 || distinguishes numericPairs b8106) = true := by
  rw [show mixedCheck b8106 = true from (numericMixedCheck_eq b8106).symm.trans (by decide +kernel : numericMixedCheck b8106 = true), Bool.true_or]

private theorem pass8106 : (mixedCheck b8106 || distinguishes numericPairs b8106 || distinguishes (singletonReturnSignature [32]) b8106) = true := by
  rw [baseline8106, Bool.true_or]

def b8107 : Bucket := ([5296, 402, 1576], [[10, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8107 : b8107.2.all (fun w => decide (numericShortKey w = b8107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8107 : (mixedCheck b8107 || distinguishes numericPairs b8107) = true := by
  rw [show mixedCheck b8107 = true from (numericMixedCheck_eq b8107).symm.trans (by decide +kernel : numericMixedCheck b8107 = true), Bool.true_or]

private theorem pass8107 : (mixedCheck b8107 || distinguishes numericPairs b8107 || distinguishes (singletonReturnSignature [32]) b8107) = true := by
  rw [baseline8107, Bool.true_or]

def b8108 : Bucket := ([5297, 374, 1388], [[8, 8, 7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs8108 : b8108.2.all (fun w => decide (numericShortKey w = b8108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8108 : (mixedCheck b8108 || distinguishes numericPairs b8108) = true := by
  rw [show mixedCheck b8108 = true from (numericMixedCheck_eq b8108).symm.trans (by decide +kernel : numericMixedCheck b8108 = true), Bool.true_or]

private theorem pass8108 : (mixedCheck b8108 || distinguishes numericPairs b8108 || distinguishes (singletonReturnSignature [32]) b8108) = true := by
  rw [baseline8108, Bool.true_or]

def b8109 : Bucket := ([5297, 398, 1584], [[12, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1], [12, 8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8109 : b8109.2.all (fun w => decide (numericShortKey w = b8109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8109 : (mixedCheck b8109 || distinguishes numericPairs b8109) = true := by
  rw [show mixedCheck b8109 = true from (numericMixedCheck_eq b8109).symm.trans (by decide +kernel : numericMixedCheck b8109 = true), Bool.true_or]

private theorem pass8109 : (mixedCheck b8109 || distinguishes numericPairs b8109 || distinguishes (singletonReturnSignature [32]) b8109) = true := by
  rw [baseline8109, Bool.true_or]

def b8110 : Bucket := ([5298, 364, 1355], [[8, 5, 4, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs8110 : b8110.2.all (fun w => decide (numericShortKey w = b8110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8110 : (mixedCheck b8110 || distinguishes numericPairs b8110) = true := by
  rw [show mixedCheck b8110 = true from (numericMixedCheck_eq b8110).symm.trans (by decide +kernel : numericMixedCheck b8110 = true), Bool.true_or]

private theorem pass8110 : (mixedCheck b8110 || distinguishes numericPairs b8110 || distinguishes (singletonReturnSignature [32]) b8110) = true := by
  rw [baseline8110, Bool.true_or]

def b8111 : Bucket := ([5298, 407, 1643], [[13, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8111 : b8111.2.all (fun w => decide (numericShortKey w = b8111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8111 : (mixedCheck b8111 || distinguishes numericPairs b8111) = true := by
  rw [show mixedCheck b8111 = true from (numericMixedCheck_eq b8111).symm.trans (by decide +kernel : numericMixedCheck b8111 = true), Bool.true_or]

private theorem pass8111 : (mixedCheck b8111 || distinguishes numericPairs b8111 || distinguishes (singletonReturnSignature [32]) b8111) = true := by
  rw [baseline8111, Bool.true_or]

def b8112 : Bucket := ([5299, 371, 1379], [[8, 5, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8112 : b8112.2.all (fun w => decide (numericShortKey w = b8112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8112 : (mixedCheck b8112 || distinguishes numericPairs b8112) = true := by
  rw [show mixedCheck b8112 = true from (numericMixedCheck_eq b8112).symm.trans (by decide +kernel : numericMixedCheck b8112 = true), Bool.true_or]

private theorem pass8112 : (mixedCheck b8112 || distinguishes numericPairs b8112 || distinguishes (singletonReturnSignature [32]) b8112) = true := by
  rw [baseline8112, Bool.true_or]

def b8113 : Bucket := ([5299, 394, 1547], [[9, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8113 : b8113.2.all (fun w => decide (numericShortKey w = b8113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8113 : (mixedCheck b8113 || distinguishes numericPairs b8113) = true := by
  rw [show mixedCheck b8113 = true from (numericMixedCheck_eq b8113).symm.trans (by decide +kernel : numericMixedCheck b8113 = true), Bool.true_or]

private theorem pass8113 : (mixedCheck b8113 || distinguishes numericPairs b8113 || distinguishes (singletonReturnSignature [32]) b8113) = true := by
  rw [baseline8113, Bool.true_or]

def b8114 : Bucket := ([5300, 369, 1371], [[7, 7, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs8114 : b8114.2.all (fun w => decide (numericShortKey w = b8114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8114 : (mixedCheck b8114 || distinguishes numericPairs b8114) = true := by
  rw [show mixedCheck b8114 = true from (numericMixedCheck_eq b8114).symm.trans (by decide +kernel : numericMixedCheck b8114 = true), Bool.true_or]

private theorem pass8114 : (mixedCheck b8114 || distinguishes numericPairs b8114 || distinguishes (singletonReturnSignature [32]) b8114) = true := by
  rw [baseline8114, Bool.true_or]

def b8115 : Bucket := ([5300, 370, 1355], [[8, 8, 5, 4, 4, 2, 2, 2, 2]])

private theorem hs8115 : b8115.2.all (fun w => decide (numericShortKey w = b8115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8115 : (mixedCheck b8115 || distinguishes numericPairs b8115) = true := by
  rw [show mixedCheck b8115 = true from (numericMixedCheck_eq b8115).symm.trans (by decide +kernel : numericMixedCheck b8115 = true), Bool.true_or]

private theorem pass8115 : (mixedCheck b8115 || distinguishes numericPairs b8115 || distinguishes (singletonReturnSignature [32]) b8115) = true := by
  rw [baseline8115, Bool.true_or]

def b8116 : Bucket := ([5300, 373, 1401], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs8116 : b8116.2.all (fun w => decide (numericShortKey w = b8116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8116 : (mixedCheck b8116 || distinguishes numericPairs b8116) = true := by
  rw [show mixedCheck b8116 = true from (numericMixedCheck_eq b8116).symm.trans (by decide +kernel : numericMixedCheck b8116 = true), Bool.true_or]

private theorem pass8116 : (mixedCheck b8116 || distinguishes numericPairs b8116 || distinguishes (singletonReturnSignature [32]) b8116) = true := by
  rw [baseline8116, Bool.true_or]

def b8117 : Bucket := ([5300, 404, 1616], [[11, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8117 : b8117.2.all (fun w => decide (numericShortKey w = b8117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8117 : (mixedCheck b8117 || distinguishes numericPairs b8117) = true := by
  rw [show mixedCheck b8117 = true from (numericMixedCheck_eq b8117).symm.trans (by decide +kernel : numericMixedCheck b8117 = true), Bool.true_or]

private theorem pass8117 : (mixedCheck b8117 || distinguishes numericPairs b8117 || distinguishes (singletonReturnSignature [32]) b8117) = true := by
  rw [baseline8117, Bool.true_or]

def b8118 : Bucket := ([5301, 382, 1449], [[7, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8118 : b8118.2.all (fun w => decide (numericShortKey w = b8118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8118 : (mixedCheck b8118 || distinguishes numericPairs b8118) = true := by
  rw [show mixedCheck b8118 = true from (numericMixedCheck_eq b8118).symm.trans (by decide +kernel : numericMixedCheck b8118 = true), Bool.true_or]

private theorem pass8118 : (mixedCheck b8118 || distinguishes numericPairs b8118 || distinguishes (singletonReturnSignature [32]) b8118) = true := by
  rw [baseline8118, Bool.true_or]

def b8119 : Bucket := ([5303, 359, 1306], [[8, 7, 5, 5, 5, 2, 2, 2, 1]])

private theorem hs8119 : b8119.2.all (fun w => decide (numericShortKey w = b8119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8119 : (mixedCheck b8119 || distinguishes numericPairs b8119) = true := by
  rw [show mixedCheck b8119 = true from (numericMixedCheck_eq b8119).symm.trans (by decide +kernel : numericMixedCheck b8119 = true), Bool.true_or]

private theorem pass8119 : (mixedCheck b8119 || distinguishes numericPairs b8119 || distinguishes (singletonReturnSignature [32]) b8119) = true := by
  rw [baseline8119, Bool.true_or]

def b8120 : Bucket := ([5303, 359, 1312], [[7, 6, 5, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs8120 : b8120.2.all (fun w => decide (numericShortKey w = b8120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8120 : (mixedCheck b8120 || distinguishes numericPairs b8120) = true := by
  rw [show mixedCheck b8120 = true from (numericMixedCheck_eq b8120).symm.trans (by decide +kernel : numericMixedCheck b8120 = true), Bool.true_or]

private theorem pass8120 : (mixedCheck b8120 || distinguishes numericPairs b8120 || distinguishes (singletonReturnSignature [32]) b8120) = true := by
  rw [baseline8120, Bool.true_or]

def b8121 : Bucket := ([5304, 357, 1288], [[8, 7, 7, 6, 3, 2, 2, 1, 1]])

private theorem hs8121 : b8121.2.all (fun w => decide (numericShortKey w = b8121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8121 : (mixedCheck b8121 || distinguishes numericPairs b8121) = true := by
  rw [show mixedCheck b8121 = true from (numericMixedCheck_eq b8121).symm.trans (by decide +kernel : numericMixedCheck b8121 = true), Bool.true_or]

private theorem pass8121 : (mixedCheck b8121 || distinguishes numericPairs b8121 || distinguishes (singletonReturnSignature [32]) b8121) = true := by
  rw [baseline8121, Bool.true_or]

def b8122 : Bucket := ([5304, 360, 1320], [[7, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs8122 : b8122.2.all (fun w => decide (numericShortKey w = b8122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8122 : (mixedCheck b8122 || distinguishes numericPairs b8122) = true := by
  rw [show mixedCheck b8122 = true from (numericMixedCheck_eq b8122).symm.trans (by decide +kernel : numericMixedCheck b8122 = true), Bool.true_or]

private theorem pass8122 : (mixedCheck b8122 || distinguishes numericPairs b8122 || distinguishes (singletonReturnSignature [32]) b8122) = true := by
  rw [baseline8122, Bool.true_or]

def b8123 : Bucket := ([5304, 367, 1335], [[7, 6, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8123 : b8123.2.all (fun w => decide (numericShortKey w = b8123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8123 : (mixedCheck b8123 || distinguishes numericPairs b8123) = true := by
  rw [show mixedCheck b8123 = true from (numericMixedCheck_eq b8123).symm.trans (by decide +kernel : numericMixedCheck b8123 = true), Bool.true_or]

private theorem pass8123 : (mixedCheck b8123 || distinguishes numericPairs b8123 || distinguishes (singletonReturnSignature [32]) b8123) = true := by
  rw [baseline8123, Bool.true_or]

def b8124 : Bucket := ([5304, 372, 1400], [[7, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8124 : b8124.2.all (fun w => decide (numericShortKey w = b8124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8124 : (mixedCheck b8124 || distinguishes numericPairs b8124) = true := by
  rw [show mixedCheck b8124 = true from (numericMixedCheck_eq b8124).symm.trans (by decide +kernel : numericMixedCheck b8124 = true), Bool.true_or]

private theorem pass8124 : (mixedCheck b8124 || distinguishes numericPairs b8124 || distinguishes (singletonReturnSignature [32]) b8124) = true := by
  rw [baseline8124, Bool.true_or]

def b8125 : Bucket := ([5304, 379, 1430], [[7, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8125 : b8125.2.all (fun w => decide (numericShortKey w = b8125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8125 : (mixedCheck b8125 || distinguishes numericPairs b8125) = true := by
  rw [show mixedCheck b8125 = true from (numericMixedCheck_eq b8125).symm.trans (by decide +kernel : numericMixedCheck b8125 = true), Bool.true_or]

private theorem pass8125 : (mixedCheck b8125 || distinguishes numericPairs b8125 || distinguishes (singletonReturnSignature [32]) b8125) = true := by
  rw [baseline8125, Bool.true_or]

def b8126 : Bucket := ([5305, 394, 1556], [[9, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8126 : b8126.2.all (fun w => decide (numericShortKey w = b8126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8126 : (mixedCheck b8126 || distinguishes numericPairs b8126) = true := by
  rw [show mixedCheck b8126 = true from (numericMixedCheck_eq b8126).symm.trans (by decide +kernel : numericMixedCheck b8126 = true), Bool.true_or]

private theorem pass8126 : (mixedCheck b8126 || distinguishes numericPairs b8126 || distinguishes (singletonReturnSignature [32]) b8126) = true := by
  rw [baseline8126, Bool.true_or]

def b8127 : Bucket := ([5305, 395, 1549], [[11, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8127 : b8127.2.all (fun w => decide (numericShortKey w = b8127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8127 : (mixedCheck b8127 || distinguishes numericPairs b8127) = true := by
  rw [show mixedCheck b8127 = true from (numericMixedCheck_eq b8127).symm.trans (by decide +kernel : numericMixedCheck b8127 = true), Bool.true_or]

private theorem pass8127 : (mixedCheck b8127 || distinguishes numericPairs b8127 || distinguishes (singletonReturnSignature [32]) b8127) = true := by
  rw [baseline8127, Bool.true_or]

def b8128 : Bucket := ([5305, 396, 1561], [[10, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8128 : b8128.2.all (fun w => decide (numericShortKey w = b8128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8128 : (mixedCheck b8128 || distinguishes numericPairs b8128) = true := by
  rw [show mixedCheck b8128 = true from (numericMixedCheck_eq b8128).symm.trans (by decide +kernel : numericMixedCheck b8128 = true), Bool.true_or]

private theorem pass8128 : (mixedCheck b8128 || distinguishes numericPairs b8128 || distinguishes (singletonReturnSignature [32]) b8128) = true := by
  rw [baseline8128, Bool.true_or]

def b8129 : Bucket := ([5306, 396, 1550], [[9, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8129 : b8129.2.all (fun w => decide (numericShortKey w = b8129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8129 : (mixedCheck b8129 || distinguishes numericPairs b8129) = true := by
  rw [show mixedCheck b8129 = true from (numericMixedCheck_eq b8129).symm.trans (by decide +kernel : numericMixedCheck b8129 = true), Bool.true_or]

private theorem pass8129 : (mixedCheck b8129 || distinguishes numericPairs b8129 || distinguishes (singletonReturnSignature [32]) b8129) = true := by
  rw [baseline8129, Bool.true_or]

def b8130 : Bucket := ([5306, 403, 1604], [[12, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8130 : b8130.2.all (fun w => decide (numericShortKey w = b8130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8130 : (mixedCheck b8130 || distinguishes numericPairs b8130) = true := by
  rw [show mixedCheck b8130 = true from (numericMixedCheck_eq b8130).symm.trans (by decide +kernel : numericMixedCheck b8130 = true), Bool.true_or]

private theorem pass8130 : (mixedCheck b8130 || distinguishes numericPairs b8130 || distinguishes (singletonReturnSignature [32]) b8130) = true := by
  rw [baseline8130, Bool.true_or]

def b8131 : Bucket := ([5308, 406, 1630], [[13, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8131 : b8131.2.all (fun w => decide (numericShortKey w = b8131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8131 : (mixedCheck b8131 || distinguishes numericPairs b8131) = true := by
  rw [show mixedCheck b8131 = true from (numericMixedCheck_eq b8131).symm.trans (by decide +kernel : numericMixedCheck b8131 = true), Bool.true_or]

private theorem pass8131 : (mixedCheck b8131 || distinguishes numericPairs b8131 || distinguishes (singletonReturnSignature [32]) b8131) = true := by
  rw [baseline8131, Bool.true_or]

def b8132 : Bucket := ([5309, 376, 1403], [[9, 6, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs8132 : b8132.2.all (fun w => decide (numericShortKey w = b8132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8132 : (mixedCheck b8132 || distinguishes numericPairs b8132) = true := by
  rw [show mixedCheck b8132 = true from (numericMixedCheck_eq b8132).symm.trans (by decide +kernel : numericMixedCheck b8132 = true), Bool.true_or]

private theorem pass8132 : (mixedCheck b8132 || distinguishes numericPairs b8132 || distinguishes (singletonReturnSignature [32]) b8132) = true := by
  rw [baseline8132, Bool.true_or]

def b8133 : Bucket := ([5309, 395, 1511], [[9, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8133 : b8133.2.all (fun w => decide (numericShortKey w = b8133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8133 : (mixedCheck b8133 || distinguishes numericPairs b8133) = true := by
  rw [show mixedCheck b8133 = true from (numericMixedCheck_eq b8133).symm.trans (by decide +kernel : numericMixedCheck b8133 = true), Bool.true_or]

private theorem pass8133 : (mixedCheck b8133 || distinguishes numericPairs b8133 || distinguishes (singletonReturnSignature [32]) b8133) = true := by
  rw [baseline8133, Bool.true_or]

def b8134 : Bucket := ([5310, 370, 1379], [[7, 7, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs8134 : b8134.2.all (fun w => decide (numericShortKey w = b8134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8134 : (mixedCheck b8134 || distinguishes numericPairs b8134) = true := by
  rw [show mixedCheck b8134 = true from (numericMixedCheck_eq b8134).symm.trans (by decide +kernel : numericMixedCheck b8134 = true), Bool.true_or]

private theorem pass8134 : (mixedCheck b8134 || distinguishes numericPairs b8134 || distinguishes (singletonReturnSignature [32]) b8134) = true := by
  rw [baseline8134, Bool.true_or]

def b8135 : Bucket := ([5310, 375, 1415], [[7, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8135 : b8135.2.all (fun w => decide (numericShortKey w = b8135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8135 : (mixedCheck b8135 || distinguishes numericPairs b8135) = true := by
  rw [show mixedCheck b8135 = true from (numericMixedCheck_eq b8135).symm.trans (by decide +kernel : numericMixedCheck b8135 = true), Bool.true_or]

private theorem pass8135 : (mixedCheck b8135 || distinguishes numericPairs b8135 || distinguishes (singletonReturnSignature [32]) b8135) = true := by
  rw [baseline8135, Bool.true_or]

def b8136 : Bucket := ([5310, 392, 1535], [[10, 7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8136 : b8136.2.all (fun w => decide (numericShortKey w = b8136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8136 : (mixedCheck b8136 || distinguishes numericPairs b8136) = true := by
  rw [show mixedCheck b8136 = true from (numericMixedCheck_eq b8136).symm.trans (by decide +kernel : numericMixedCheck b8136 = true), Bool.true_or]

private theorem pass8136 : (mixedCheck b8136 || distinguishes numericPairs b8136 || distinguishes (singletonReturnSignature [32]) b8136) = true := by
  rw [baseline8136, Bool.true_or]

def b8137 : Bucket := ([5311, 383, 1440], [[7, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8137 : b8137.2.all (fun w => decide (numericShortKey w = b8137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8137 : (mixedCheck b8137 || distinguishes numericPairs b8137) = true := by
  rw [show mixedCheck b8137 = true from (numericMixedCheck_eq b8137).symm.trans (by decide +kernel : numericMixedCheck b8137 = true), Bool.true_or]

private theorem pass8137 : (mixedCheck b8137 || distinguishes numericPairs b8137 || distinguishes (singletonReturnSignature [32]) b8137) = true := by
  rw [baseline8137, Bool.true_or]

def b8138 : Bucket := ([5311, 384, 1494], [[10, 6, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs8138 : b8138.2.all (fun w => decide (numericShortKey w = b8138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8138 : (mixedCheck b8138 || distinguishes numericPairs b8138) = true := by
  rw [show mixedCheck b8138 = true from (numericMixedCheck_eq b8138).symm.trans (by decide +kernel : numericMixedCheck b8138 = true), Bool.true_or]

private theorem pass8138 : (mixedCheck b8138 || distinguishes numericPairs b8138 || distinguishes (singletonReturnSignature [32]) b8138) = true := by
  rw [baseline8138, Bool.true_or]

def b8139 : Bucket := ([5312, 380, 1434], [[8, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8139 : b8139.2.all (fun w => decide (numericShortKey w = b8139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8139 : (mixedCheck b8139 || distinguishes numericPairs b8139) = true := by
  rw [show mixedCheck b8139 = true from (numericMixedCheck_eq b8139).symm.trans (by decide +kernel : numericMixedCheck b8139 = true), Bool.true_or]

private theorem pass8139 : (mixedCheck b8139 || distinguishes numericPairs b8139 || distinguishes (singletonReturnSignature [32]) b8139) = true := by
  rw [baseline8139, Bool.true_or]

def b8140 : Bucket := ([5312, 382, 1460], [[9, 9, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8140 : b8140.2.all (fun w => decide (numericShortKey w = b8140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8140 : (mixedCheck b8140 || distinguishes numericPairs b8140) = true := by
  rw [show mixedCheck b8140 = true from (numericMixedCheck_eq b8140).symm.trans (by decide +kernel : numericMixedCheck b8140 = true), Bool.true_or]

private theorem pass8140 : (mixedCheck b8140 || distinguishes numericPairs b8140 || distinguishes (singletonReturnSignature [32]) b8140) = true := by
  rw [baseline8140, Bool.true_or]

def b8141 : Bucket := ([5312, 393, 1501], [[8, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8141 : b8141.2.all (fun w => decide (numericShortKey w = b8141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8141 : (mixedCheck b8141 || distinguishes numericPairs b8141) = true := by
  rw [show mixedCheck b8141 = true from (numericMixedCheck_eq b8141).symm.trans (by decide +kernel : numericMixedCheck b8141 = true), Bool.true_or]

private theorem pass8141 : (mixedCheck b8141 || distinguishes numericPairs b8141 || distinguishes (singletonReturnSignature [32]) b8141) = true := by
  rw [baseline8141, Bool.true_or]

def b8142 : Bucket := ([5313, 361, 1320], [[8, 7, 7, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs8142 : b8142.2.all (fun w => decide (numericShortKey w = b8142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8142 : (mixedCheck b8142 || distinguishes numericPairs b8142) = true := by
  rw [show mixedCheck b8142 = true from (numericMixedCheck_eq b8142).symm.trans (by decide +kernel : numericMixedCheck b8142 = true), Bool.true_or]

private theorem pass8142 : (mixedCheck b8142 || distinguishes numericPairs b8142 || distinguishes (singletonReturnSignature [32]) b8142) = true := by
  rw [baseline8142, Bool.true_or]

def b8143 : Bucket := ([5313, 366, 1339], [[7, 7, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs8143 : b8143.2.all (fun w => decide (numericShortKey w = b8143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8143 : (mixedCheck b8143 || distinguishes numericPairs b8143) = true := by
  rw [show mixedCheck b8143 = true from (numericMixedCheck_eq b8143).symm.trans (by decide +kernel : numericMixedCheck b8143 = true), Bool.true_or]

private theorem pass8143 : (mixedCheck b8143 || distinguishes numericPairs b8143 || distinguishes (singletonReturnSignature [32]) b8143) = true := by
  rw [baseline8143, Bool.true_or]

def b8144 : Bucket := ([5314, 387, 1499], [[9, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8144 : b8144.2.all (fun w => decide (numericShortKey w = b8144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8144 : (mixedCheck b8144 || distinguishes numericPairs b8144) = true := by
  rw [show mixedCheck b8144 = true from (numericMixedCheck_eq b8144).symm.trans (by decide +kernel : numericMixedCheck b8144 = true), Bool.true_or]

private theorem pass8144 : (mixedCheck b8144 || distinguishes numericPairs b8144 || distinguishes (singletonReturnSignature [32]) b8144) = true := by
  rw [baseline8144, Bool.true_or]

def b8145 : Bucket := ([5315, 392, 1562], [[10, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8145 : b8145.2.all (fun w => decide (numericShortKey w = b8145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8145 : (mixedCheck b8145 || distinguishes numericPairs b8145) = true := by
  rw [show mixedCheck b8145 = true from (numericMixedCheck_eq b8145).symm.trans (by decide +kernel : numericMixedCheck b8145 = true), Bool.true_or]

private theorem pass8145 : (mixedCheck b8145 || distinguishes numericPairs b8145 || distinguishes (singletonReturnSignature [32]) b8145) = true := by
  rw [baseline8145, Bool.true_or]

def b8146 : Bucket := ([5315, 393, 1531], [[9, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8146 : b8146.2.all (fun w => decide (numericShortKey w = b8146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8146 : (mixedCheck b8146 || distinguishes numericPairs b8146) = true := by
  rw [show mixedCheck b8146 = true from (numericMixedCheck_eq b8146).symm.trans (by decide +kernel : numericMixedCheck b8146 = true), Bool.true_or]

private theorem pass8146 : (mixedCheck b8146 || distinguishes numericPairs b8146 || distinguishes (singletonReturnSignature [32]) b8146) = true := by
  rw [baseline8146, Bool.true_or]

def b8147 : Bucket := ([5315, 407, 1635], [[13, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8147 : b8147.2.all (fun w => decide (numericShortKey w = b8147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8147 : (mixedCheck b8147 || distinguishes numericPairs b8147) = true := by
  rw [show mixedCheck b8147 = true from (numericMixedCheck_eq b8147).symm.trans (by decide +kernel : numericMixedCheck b8147 = true), Bool.true_or]

private theorem pass8147 : (mixedCheck b8147 || distinguishes numericPairs b8147 || distinguishes (singletonReturnSignature [32]) b8147) = true := by
  rw [baseline8147, Bool.true_or]

def b8148 : Bucket := ([5316, 377, 1412], [[8, 7, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8148 : b8148.2.all (fun w => decide (numericShortKey w = b8148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8148 : (mixedCheck b8148 || distinguishes numericPairs b8148) = true := by
  rw [show mixedCheck b8148 = true from (numericMixedCheck_eq b8148).symm.trans (by decide +kernel : numericMixedCheck b8148 = true), Bool.true_or]

private theorem pass8148 : (mixedCheck b8148 || distinguishes numericPairs b8148 || distinguishes (singletonReturnSignature [32]) b8148) = true := by
  rw [baseline8148, Bool.true_or]

def b8149 : Bucket := ([5317, 355, 1278], [[8, 6, 5, 4, 4, 3, 3, 3, 1]])

private theorem hs8149 : b8149.2.all (fun w => decide (numericShortKey w = b8149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8149 : (mixedCheck b8149 || distinguishes numericPairs b8149) = true := by
  rw [show mixedCheck b8149 = true from (numericMixedCheck_eq b8149).symm.trans (by decide +kernel : numericMixedCheck b8149 = true), Bool.true_or]

private theorem pass8149 : (mixedCheck b8149 || distinguishes numericPairs b8149 || distinguishes (singletonReturnSignature [32]) b8149) = true := by
  rw [baseline8149, Bool.true_or]

def b8150 : Bucket := ([5317, 363, 1319], [[8, 6, 6, 4, 3, 3, 3, 2, 2]])

private theorem hs8150 : b8150.2.all (fun w => decide (numericShortKey w = b8150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8150 : (mixedCheck b8150 || distinguishes numericPairs b8150) = true := by
  rw [show mixedCheck b8150 = true from (numericMixedCheck_eq b8150).symm.trans (by decide +kernel : numericMixedCheck b8150 = true), Bool.true_or]

private theorem pass8150 : (mixedCheck b8150 || distinguishes numericPairs b8150 || distinguishes (singletonReturnSignature [32]) b8150) = true := by
  rw [baseline8150, Bool.true_or]

def b8151 : Bucket := ([5317, 388, 1520], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8151 : b8151.2.all (fun w => decide (numericShortKey w = b8151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8151 : (mixedCheck b8151 || distinguishes numericPairs b8151) = true := by
  rw [show mixedCheck b8151 = true from (numericMixedCheck_eq b8151).symm.trans (by decide +kernel : numericMixedCheck b8151 = true), Bool.true_or]

private theorem pass8151 : (mixedCheck b8151 || distinguishes numericPairs b8151 || distinguishes (singletonReturnSignature [32]) b8151) = true := by
  rw [baseline8151, Bool.true_or]

def b8152 : Bucket := ([5317, 393, 1524], [[11, 7, 3, 3, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8152 : b8152.2.all (fun w => decide (numericShortKey w = b8152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8152 : (mixedCheck b8152 || distinguishes numericPairs b8152) = true := by
  rw [show mixedCheck b8152 = true from (numericMixedCheck_eq b8152).symm.trans (by decide +kernel : numericMixedCheck b8152 = true), Bool.true_or]

private theorem pass8152 : (mixedCheck b8152 || distinguishes numericPairs b8152 || distinguishes (singletonReturnSignature [32]) b8152) = true := by
  rw [baseline8152, Bool.true_or]

def b8153 : Bucket := ([5317, 393, 1554], [[9, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8153 : b8153.2.all (fun w => decide (numericShortKey w = b8153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8153 : (mixedCheck b8153 || distinguishes numericPairs b8153) = true := by
  rw [show mixedCheck b8153 = true from (numericMixedCheck_eq b8153).symm.trans (by decide +kernel : numericMixedCheck b8153 = true), Bool.true_or]

private theorem pass8153 : (mixedCheck b8153 || distinguishes numericPairs b8153 || distinguishes (singletonReturnSignature [32]) b8153) = true := by
  rw [baseline8153, Bool.true_or]

def b8154 : Bucket := ([5317, 400, 1559], [[10, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8154 : b8154.2.all (fun w => decide (numericShortKey w = b8154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8154 : (mixedCheck b8154 || distinguishes numericPairs b8154) = true := by
  rw [show mixedCheck b8154 = true from (numericMixedCheck_eq b8154).symm.trans (by decide +kernel : numericMixedCheck b8154 = true), Bool.true_or]

private theorem pass8154 : (mixedCheck b8154 || distinguishes numericPairs b8154 || distinguishes (singletonReturnSignature [32]) b8154) = true := by
  rw [baseline8154, Bool.true_or]

def b8155 : Bucket := ([5317, 402, 1585], [[12, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8155 : b8155.2.all (fun w => decide (numericShortKey w = b8155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8155 : (mixedCheck b8155 || distinguishes numericPairs b8155) = true := by
  rw [show mixedCheck b8155 = true from (numericMixedCheck_eq b8155).symm.trans (by decide +kernel : numericMixedCheck b8155 = true), Bool.true_or]

private theorem pass8155 : (mixedCheck b8155 || distinguishes numericPairs b8155 || distinguishes (singletonReturnSignature [32]) b8155) = true := by
  rw [baseline8155, Bool.true_or]

def b8156 : Bucket := ([5319, 367, 1372], [[8, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8156 : b8156.2.all (fun w => decide (numericShortKey w = b8156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8156 : (mixedCheck b8156 || distinguishes numericPairs b8156) = true := by
  rw [show mixedCheck b8156 = true from (numericMixedCheck_eq b8156).symm.trans (by decide +kernel : numericMixedCheck b8156 = true), Bool.true_or]

private theorem pass8156 : (mixedCheck b8156 || distinguishes numericPairs b8156 || distinguishes (singletonReturnSignature [32]) b8156) = true := by
  rw [baseline8156, Bool.true_or]

def b8157 : Bucket := ([5319, 382, 1442], [[7, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8157 : b8157.2.all (fun w => decide (numericShortKey w = b8157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8157 : (mixedCheck b8157 || distinguishes numericPairs b8157) = true := by
  rw [show mixedCheck b8157 = true from (numericMixedCheck_eq b8157).symm.trans (by decide +kernel : numericMixedCheck b8157 = true), Bool.true_or]

private theorem pass8157 : (mixedCheck b8157 || distinguishes numericPairs b8157 || distinguishes (singletonReturnSignature [32]) b8157) = true := by
  rw [baseline8157, Bool.true_or]

def b8158 : Bucket := ([5319, 382, 1488], [[9, 6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8158 : b8158.2.all (fun w => decide (numericShortKey w = b8158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8158 : (mixedCheck b8158 || distinguishes numericPairs b8158) = true := by
  rw [show mixedCheck b8158 = true from (numericMixedCheck_eq b8158).symm.trans (by decide +kernel : numericMixedCheck b8158 = true), Bool.true_or]

private theorem pass8158 : (mixedCheck b8158 || distinguishes numericPairs b8158 || distinguishes (singletonReturnSignature [32]) b8158) = true := by
  rw [baseline8158, Bool.true_or]

def b8159 : Bucket := ([5321, 363, 1346], [[7, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8159 : b8159.2.all (fun w => decide (numericShortKey w = b8159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8159 : (mixedCheck b8159 || distinguishes numericPairs b8159) = true := by
  rw [show mixedCheck b8159 = true from (numericMixedCheck_eq b8159).symm.trans (by decide +kernel : numericMixedCheck b8159 = true), Bool.true_or]

private theorem pass8159 : (mixedCheck b8159 || distinguishes numericPairs b8159 || distinguishes (singletonReturnSignature [32]) b8159) = true := by
  rw [baseline8159, Bool.true_or]

def b8160 : Bucket := ([5321, 397, 1589], [[10, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8160 : b8160.2.all (fun w => decide (numericShortKey w = b8160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8160 : (mixedCheck b8160 || distinguishes numericPairs b8160) = true := by
  rw [show mixedCheck b8160 = true from (numericMixedCheck_eq b8160).symm.trans (by decide +kernel : numericMixedCheck b8160 = true), Bool.true_or]

private theorem pass8160 : (mixedCheck b8160 || distinguishes numericPairs b8160 || distinguishes (singletonReturnSignature [32]) b8160) = true := by
  rw [baseline8160, Bool.true_or]

def b8161 : Bucket := ([5323, 392, 1537], [[11, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8161 : b8161.2.all (fun w => decide (numericShortKey w = b8161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8161 : (mixedCheck b8161 || distinguishes numericPairs b8161) = true := by
  rw [show mixedCheck b8161 = true from (numericMixedCheck_eq b8161).symm.trans (by decide +kernel : numericMixedCheck b8161 = true), Bool.true_or]

private theorem pass8161 : (mixedCheck b8161 || distinguishes numericPairs b8161 || distinguishes (singletonReturnSignature [32]) b8161) = true := by
  rw [baseline8161, Bool.true_or]

def b8162 : Bucket := ([5325, 367, 1323], [[8, 7, 7, 4, 3, 2, 2, 2, 2]])

private theorem hs8162 : b8162.2.all (fun w => decide (numericShortKey w = b8162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8162 : (mixedCheck b8162 || distinguishes numericPairs b8162) = true := by
  rw [show mixedCheck b8162 = true from (numericMixedCheck_eq b8162).symm.trans (by decide +kernel : numericMixedCheck b8162 = true), Bool.true_or]

private theorem pass8162 : (mixedCheck b8162 || distinguishes numericPairs b8162 || distinguishes (singletonReturnSignature [32]) b8162) = true := by
  rw [baseline8162, Bool.true_or]

def b8163 : Bucket := ([5325, 382, 1443], [[7, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8163 : b8163.2.all (fun w => decide (numericShortKey w = b8163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8163 : (mixedCheck b8163 || distinguishes numericPairs b8163) = true := by
  rw [show mixedCheck b8163 = true from (numericMixedCheck_eq b8163).symm.trans (by decide +kernel : numericMixedCheck b8163 = true), Bool.true_or]

private theorem pass8163 : (mixedCheck b8163 || distinguishes numericPairs b8163 || distinguishes (singletonReturnSignature [32]) b8163) = true := by
  rw [baseline8163, Bool.true_or]

def b8164 : Bucket := ([5325, 385, 1506], [[8, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8164 : b8164.2.all (fun w => decide (numericShortKey w = b8164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8164 : (mixedCheck b8164 || distinguishes numericPairs b8164) = true := by
  rw [show mixedCheck b8164 = true from (numericMixedCheck_eq b8164).symm.trans (by decide +kernel : numericMixedCheck b8164 = true), Bool.true_or]

private theorem pass8164 : (mixedCheck b8164 || distinguishes numericPairs b8164 || distinguishes (singletonReturnSignature [32]) b8164) = true := by
  rw [baseline8164, Bool.true_or]

def b8165 : Bucket := ([5325, 388, 1494], [[9, 9, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8165 : b8165.2.all (fun w => decide (numericShortKey w = b8165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8165 : (mixedCheck b8165 || distinguishes numericPairs b8165) = true := by
  rw [show mixedCheck b8165 = true from (numericMixedCheck_eq b8165).symm.trans (by decide +kernel : numericMixedCheck b8165 = true), Bool.true_or]

private theorem pass8165 : (mixedCheck b8165 || distinguishes numericPairs b8165 || distinguishes (singletonReturnSignature [32]) b8165) = true := by
  rw [baseline8165, Bool.true_or]

def b8166 : Bucket := ([5326, 366, 1363], [[7, 6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs8166 : b8166.2.all (fun w => decide (numericShortKey w = b8166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8166 : (mixedCheck b8166 || distinguishes numericPairs b8166) = true := by
  rw [show mixedCheck b8166 = true from (numericMixedCheck_eq b8166).symm.trans (by decide +kernel : numericMixedCheck b8166 = true), Bool.true_or]

private theorem pass8166 : (mixedCheck b8166 || distinguishes numericPairs b8166 || distinguishes (singletonReturnSignature [32]) b8166) = true := by
  rw [baseline8166, Bool.true_or]

def b8167 : Bucket := ([5326, 388, 1510], [[10, 8, 7, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8167 : b8167.2.all (fun w => decide (numericShortKey w = b8167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8167 : (mixedCheck b8167 || distinguishes numericPairs b8167) = true := by
  rw [show mixedCheck b8167 = true from (numericMixedCheck_eq b8167).symm.trans (by decide +kernel : numericMixedCheck b8167 = true), Bool.true_or]

private theorem pass8167 : (mixedCheck b8167 || distinguishes numericPairs b8167 || distinguishes (singletonReturnSignature [32]) b8167) = true := by
  rw [baseline8167, Bool.true_or]

def b8168 : Bucket := ([5327, 359, 1326], [[9, 6, 6, 5, 4, 4, 1, 1, 1], [9, 6, 6, 6, 4, 3, 1, 1, 1]])

private theorem hs8168 : b8168.2.all (fun w => decide (numericShortKey w = b8168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8168 : (mixedCheck b8168 || distinguishes numericPairs b8168) = true := by
  rw [show mixedCheck b8168 = true from (numericMixedCheck_eq b8168).symm.trans (by decide +kernel : numericMixedCheck b8168 = true), Bool.true_or]

private theorem pass8168 : (mixedCheck b8168 || distinguishes numericPairs b8168 || distinguishes (singletonReturnSignature [32]) b8168) = true := by
  rw [baseline8168, Bool.true_or]

def b8169 : Bucket := ([5327, 390, 1547], [[10, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8169 : b8169.2.all (fun w => decide (numericShortKey w = b8169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8169 : (mixedCheck b8169 || distinguishes numericPairs b8169) = true := by
  rw [show mixedCheck b8169 = true from (numericMixedCheck_eq b8169).symm.trans (by decide +kernel : numericMixedCheck b8169 = true), Bool.true_or]

private theorem pass8169 : (mixedCheck b8169 || distinguishes numericPairs b8169 || distinguishes (singletonReturnSignature [32]) b8169) = true := by
  rw [baseline8169, Bool.true_or]

def b8170 : Bucket := ([5327, 405, 1607], [[11, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8170 : b8170.2.all (fun w => decide (numericShortKey w = b8170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8170 : (mixedCheck b8170 || distinguishes numericPairs b8170) = true := by
  rw [show mixedCheck b8170 = true from (numericMixedCheck_eq b8170).symm.trans (by decide +kernel : numericMixedCheck b8170 = true), Bool.true_or]

private theorem pass8170 : (mixedCheck b8170 || distinguishes numericPairs b8170 || distinguishes (singletonReturnSignature [32]) b8170) = true := by
  rw [baseline8170, Bool.true_or]

def b8171 : Bucket := ([5328, 385, 1455], [[8, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8171 : b8171.2.all (fun w => decide (numericShortKey w = b8171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8171 : (mixedCheck b8171 || distinguishes numericPairs b8171) = true := by
  rw [show mixedCheck b8171 = true from (numericMixedCheck_eq b8171).symm.trans (by decide +kernel : numericMixedCheck b8171 = true), Bool.true_or]

private theorem pass8171 : (mixedCheck b8171 || distinguishes numericPairs b8171 || distinguishes (singletonReturnSignature [32]) b8171) = true := by
  rw [baseline8171, Bool.true_or]

def b8172 : Bucket := ([5328, 391, 1478], [[8, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8172 : b8172.2.all (fun w => decide (numericShortKey w = b8172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8172 : (mixedCheck b8172 || distinguishes numericPairs b8172) = true := by
  rw [show mixedCheck b8172 = true from (numericMixedCheck_eq b8172).symm.trans (by decide +kernel : numericMixedCheck b8172 = true), Bool.true_or]

private theorem pass8172 : (mixedCheck b8172 || distinguishes numericPairs b8172 || distinguishes (singletonReturnSignature [32]) b8172) = true := by
  rw [baseline8172, Bool.true_or]

def b8173 : Bucket := ([5328, 399, 1565], [[11, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8173 : b8173.2.all (fun w => decide (numericShortKey w = b8173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8173 : (mixedCheck b8173 || distinguishes numericPairs b8173) = true := by
  rw [show mixedCheck b8173 = true from (numericMixedCheck_eq b8173).symm.trans (by decide +kernel : numericMixedCheck b8173 = true), Bool.true_or]

private theorem pass8173 : (mixedCheck b8173 || distinguishes numericPairs b8173 || distinguishes (singletonReturnSignature [32]) b8173) = true := by
  rw [baseline8173, Bool.true_or]

def b8174 : Bucket := ([5330, 369, 1344], [[7, 6, 6, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8174 : b8174.2.all (fun w => decide (numericShortKey w = b8174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8174 : (mixedCheck b8174 || distinguishes numericPairs b8174) = true := by
  rw [show mixedCheck b8174 = true from (numericMixedCheck_eq b8174).symm.trans (by decide +kernel : numericMixedCheck b8174 = true), Bool.true_or]

private theorem pass8174 : (mixedCheck b8174 || distinguishes numericPairs b8174 || distinguishes (singletonReturnSignature [32]) b8174) = true := by
  rw [baseline8174, Bool.true_or]

def b8175 : Bucket := ([5330, 387, 1460], [[7, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8175 : b8175.2.all (fun w => decide (numericShortKey w = b8175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8175 : (mixedCheck b8175 || distinguishes numericPairs b8175) = true := by
  rw [show mixedCheck b8175 = true from (numericMixedCheck_eq b8175).symm.trans (by decide +kernel : numericMixedCheck b8175 = true), Bool.true_or]

private theorem pass8175 : (mixedCheck b8175 || distinguishes numericPairs b8175 || distinguishes (singletonReturnSignature [32]) b8175) = true := by
  rw [baseline8175, Bool.true_or]

def b8176 : Bucket := ([5330, 399, 1588], [[10, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8176 : b8176.2.all (fun w => decide (numericShortKey w = b8176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8176 : (mixedCheck b8176 || distinguishes numericPairs b8176) = true := by
  rw [show mixedCheck b8176 = true from (numericMixedCheck_eq b8176).symm.trans (by decide +kernel : numericMixedCheck b8176 = true), Bool.true_or]

private theorem pass8176 : (mixedCheck b8176 || distinguishes numericPairs b8176 || distinguishes (singletonReturnSignature [32]) b8176) = true := by
  rw [baseline8176, Bool.true_or]

def b8177 : Bucket := ([5331, 360, 1326], [[8, 6, 4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs8177 : b8177.2.all (fun w => decide (numericShortKey w = b8177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8177 : (mixedCheck b8177 || distinguishes numericPairs b8177) = true := by
  rw [show mixedCheck b8177 = true from (numericMixedCheck_eq b8177).symm.trans (by decide +kernel : numericMixedCheck b8177 = true), Bool.true_or]

private theorem pass8177 : (mixedCheck b8177 || distinguishes numericPairs b8177 || distinguishes (singletonReturnSignature [32]) b8177) = true := by
  rw [baseline8177, Bool.true_or]

def b8178 : Bucket := ([5331, 391, 1523], [[10, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8178 : b8178.2.all (fun w => decide (numericShortKey w = b8178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8178 : (mixedCheck b8178 || distinguishes numericPairs b8178) = true := by
  rw [show mixedCheck b8178 = true from (numericMixedCheck_eq b8178).symm.trans (by decide +kernel : numericMixedCheck b8178 = true), Bool.true_or]

private theorem pass8178 : (mixedCheck b8178 || distinguishes numericPairs b8178 || distinguishes (singletonReturnSignature [32]) b8178) = true := by
  rw [baseline8178, Bool.true_or]

def b8179 : Bucket := ([5331, 397, 1555], [[9, 8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8179 : b8179.2.all (fun w => decide (numericShortKey w = b8179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8179 : (mixedCheck b8179 || distinguishes numericPairs b8179) = true := by
  rw [show mixedCheck b8179 = true from (numericMixedCheck_eq b8179).symm.trans (by decide +kernel : numericMixedCheck b8179 = true), Bool.true_or]

private theorem pass8179 : (mixedCheck b8179 || distinguishes numericPairs b8179 || distinguishes (singletonReturnSignature [32]) b8179) = true := by
  rw [baseline8179, Bool.true_or]

def b8180 : Bucket := ([5332, 358, 1323], [[9, 6, 6, 5, 5, 3, 1, 1, 1]])

private theorem hs8180 : b8180.2.all (fun w => decide (numericShortKey w = b8180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8180 : (mixedCheck b8180 || distinguishes numericPairs b8180) = true := by
  rw [show mixedCheck b8180 = true from (numericMixedCheck_eq b8180).symm.trans (by decide +kernel : numericMixedCheck b8180 = true), Bool.true_or]

private theorem pass8180 : (mixedCheck b8180 || distinguishes numericPairs b8180 || distinguishes (singletonReturnSignature [32]) b8180) = true := by
  rw [baseline8180, Bool.true_or]

def b8181 : Bucket := ([5332, 364, 1340], [[7, 6, 6, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs8181 : b8181.2.all (fun w => decide (numericShortKey w = b8181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8181 : (mixedCheck b8181 || distinguishes numericPairs b8181) = true := by
  rw [show mixedCheck b8181 = true from (numericMixedCheck_eq b8181).symm.trans (by decide +kernel : numericMixedCheck b8181 = true), Bool.true_or]

private theorem pass8181 : (mixedCheck b8181 || distinguishes numericPairs b8181 || distinguishes (singletonReturnSignature [32]) b8181) = true := by
  rw [baseline8181, Bool.true_or]

def b8182 : Bucket := ([5332, 372, 1370], [[7, 7, 7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8182 : b8182.2.all (fun w => decide (numericShortKey w = b8182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8182 : (mixedCheck b8182 || distinguishes numericPairs b8182) = true := by
  rw [show mixedCheck b8182 = true from (numericMixedCheck_eq b8182).symm.trans (by decide +kernel : numericMixedCheck b8182 = true), Bool.true_or]

private theorem pass8182 : (mixedCheck b8182 || distinguishes numericPairs b8182 || distinguishes (singletonReturnSignature [32]) b8182) = true := by
  rw [baseline8182, Bool.true_or]

def b8183 : Bucket := ([5332, 386, 1465], [[7, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8183 : b8183.2.all (fun w => decide (numericShortKey w = b8183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8183 : (mixedCheck b8183 || distinguishes numericPairs b8183) = true := by
  rw [show mixedCheck b8183 = true from (numericMixedCheck_eq b8183).symm.trans (by decide +kernel : numericMixedCheck b8183 = true), Bool.true_or]

private theorem pass8183 : (mixedCheck b8183 || distinguishes numericPairs b8183 || distinguishes (singletonReturnSignature [32]) b8183) = true := by
  rw [baseline8183, Bool.true_or]

def b8184 : Bucket := ([5332, 386, 1508], [[9, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8184 : b8184.2.all (fun w => decide (numericShortKey w = b8184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8184 : (mixedCheck b8184 || distinguishes numericPairs b8184) = true := by
  rw [show mixedCheck b8184 = true from (numericMixedCheck_eq b8184).symm.trans (by decide +kernel : numericMixedCheck b8184 = true), Bool.true_or]

private theorem pass8184 : (mixedCheck b8184 || distinguishes numericPairs b8184 || distinguishes (singletonReturnSignature [32]) b8184) = true := by
  rw [baseline8184, Bool.true_or]

def b8185 : Bucket := ([5333, 365, 1351], [[7, 7, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs8185 : b8185.2.all (fun w => decide (numericShortKey w = b8185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8185 : (mixedCheck b8185 || distinguishes numericPairs b8185) = true := by
  rw [show mixedCheck b8185 = true from (numericMixedCheck_eq b8185).symm.trans (by decide +kernel : numericMixedCheck b8185 = true), Bool.true_or]

private theorem pass8185 : (mixedCheck b8185 || distinguishes numericPairs b8185 || distinguishes (singletonReturnSignature [32]) b8185) = true := by
  rw [baseline8185, Bool.true_or]

def b8186 : Bucket := ([5333, 373, 1389], [[8, 8, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8186 : b8186.2.all (fun w => decide (numericShortKey w = b8186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8186 : (mixedCheck b8186 || distinguishes numericPairs b8186) = true := by
  rw [show mixedCheck b8186 = true from (numericMixedCheck_eq b8186).symm.trans (by decide +kernel : numericMixedCheck b8186 = true), Bool.true_or]

private theorem pass8186 : (mixedCheck b8186 || distinguishes numericPairs b8186 || distinguishes (singletonReturnSignature [32]) b8186) = true := by
  rw [baseline8186, Bool.true_or]

def b8187 : Bucket := ([5333, 376, 1410], [[7, 7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8187 : b8187.2.all (fun w => decide (numericShortKey w = b8187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8187 : (mixedCheck b8187 || distinguishes numericPairs b8187) = true := by
  rw [show mixedCheck b8187 = true from (numericMixedCheck_eq b8187).symm.trans (by decide +kernel : numericMixedCheck b8187 = true), Bool.true_or]

private theorem pass8187 : (mixedCheck b8187 || distinguishes numericPairs b8187 || distinguishes (singletonReturnSignature [32]) b8187) = true := by
  rw [baseline8187, Bool.true_or]

def b8188 : Bucket := ([5334, 373, 1412], [[8, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8188 : b8188.2.all (fun w => decide (numericShortKey w = b8188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8188 : (mixedCheck b8188 || distinguishes numericPairs b8188) = true := by
  rw [show mixedCheck b8188 = true from (numericMixedCheck_eq b8188).symm.trans (by decide +kernel : numericMixedCheck b8188 = true), Bool.true_or]

private theorem pass8188 : (mixedCheck b8188 || distinguishes numericPairs b8188 || distinguishes (singletonReturnSignature [32]) b8188) = true := by
  rw [baseline8188, Bool.true_or]

def b8189 : Bucket := ([5335, 395, 1535], [[9, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8189 : b8189.2.all (fun w => decide (numericShortKey w = b8189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8189 : (mixedCheck b8189 || distinguishes numericPairs b8189) = true := by
  rw [show mixedCheck b8189 = true from (numericMixedCheck_eq b8189).symm.trans (by decide +kernel : numericMixedCheck b8189 = true), Bool.true_or]

private theorem pass8189 : (mixedCheck b8189 || distinguishes numericPairs b8189 || distinguishes (singletonReturnSignature [32]) b8189) = true := by
  rw [baseline8189, Bool.true_or]

def b8190 : Bucket := ([5336, 376, 1429], [[7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8190 : b8190.2.all (fun w => decide (numericShortKey w = b8190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8190 : (mixedCheck b8190 || distinguishes numericPairs b8190) = true := by
  rw [show mixedCheck b8190 = true from (numericMixedCheck_eq b8190).symm.trans (by decide +kernel : numericMixedCheck b8190 = true), Bool.true_or]

private theorem pass8190 : (mixedCheck b8190 || distinguishes numericPairs b8190 || distinguishes (singletonReturnSignature [32]) b8190) = true := by
  rw [baseline8190, Bool.true_or]

def b8191 : Bucket := ([5337, 366, 1375], [[8, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs8191 : b8191.2.all (fun w => decide (numericShortKey w = b8191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8191 : (mixedCheck b8191 || distinguishes numericPairs b8191) = true := by
  rw [show mixedCheck b8191 = true from (numericMixedCheck_eq b8191).symm.trans (by decide +kernel : numericMixedCheck b8191 = true), Bool.true_or]

private theorem pass8191 : (mixedCheck b8191 || distinguishes numericPairs b8191 || distinguishes (singletonReturnSignature [32]) b8191) = true := by
  rw [baseline8191, Bool.true_or]

def chunk63 : List Bucket := [b8064, b8065, b8066, b8067, b8068, b8069, b8070, b8071, b8072, b8073, b8074, b8075, b8076, b8077, b8078, b8079, b8080, b8081, b8082, b8083, b8084, b8085, b8086, b8087, b8088, b8089, b8090, b8091, b8092, b8093, b8094, b8095, b8096, b8097, b8098, b8099, b8100, b8101, b8102, b8103, b8104, b8105, b8106, b8107, b8108, b8109, b8110, b8111, b8112, b8113, b8114, b8115, b8116, b8117, b8118, b8119, b8120, b8121, b8122, b8123, b8124, b8125, b8126, b8127, b8128, b8129, b8130, b8131, b8132, b8133, b8134, b8135, b8136, b8137, b8138, b8139, b8140, b8141, b8142, b8143, b8144, b8145, b8146, b8147, b8148, b8149, b8150, b8151, b8152, b8153, b8154, b8155, b8156, b8157, b8158, b8159, b8160, b8161, b8162, b8163, b8164, b8165, b8166, b8167, b8168, b8169, b8170, b8171, b8172, b8173, b8174, b8175, b8176, b8177, b8178, b8179, b8180, b8181, b8182, b8183, b8184, b8185, b8186, b8187, b8188, b8189, b8190, b8191]

theorem chunk63_checks : chunk63.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk63, List.all_cons, List.all_nil, Bool.true_and, pass8064, pass8065, pass8066, pass8067, pass8068, pass8069, pass8070, pass8071, pass8072, pass8073, pass8074, pass8075, pass8076, pass8077, pass8078, pass8079, pass8080, pass8081, pass8082, pass8083, pass8084, pass8085, pass8086, pass8087, pass8088, pass8089, pass8090, pass8091, pass8092, pass8093, pass8094, pass8095, pass8096, pass8097, pass8098, pass8099, pass8100, pass8101, pass8102, pass8103, pass8104, pass8105, pass8106, pass8107, pass8108, pass8109, pass8110, pass8111, pass8112, pass8113, pass8114, pass8115, pass8116, pass8117, pass8118, pass8119, pass8120, pass8121, pass8122, pass8123, pass8124, pass8125, pass8126, pass8127, pass8128, pass8129, pass8130, pass8131, pass8132, pass8133, pass8134, pass8135, pass8136, pass8137, pass8138, pass8139, pass8140, pass8141, pass8142, pass8143, pass8144, pass8145, pass8146, pass8147, pass8148, pass8149, pass8150, pass8151, pass8152, pass8153, pass8154, pass8155, pass8156, pass8157, pass8158, pass8159, pass8160, pass8161, pass8162, pass8163, pass8164, pass8165, pass8166, pass8167, pass8168, pass8169, pass8170, pass8171, pass8172, pass8173, pass8174, pass8175, pass8176, pass8177, pass8178, pass8179, pass8180, pass8181, pass8182, pass8183, pass8184, pass8185, pass8186, pass8187, pass8188, pass8189, pass8190, pass8191]

theorem chunk63_keys : chunk63.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk63, List.all_cons, List.all_nil, Bool.true_and, hs8064, hs8065, hs8066, hs8067, hs8068, hs8069, hs8070, hs8071, hs8072, hs8073, hs8074, hs8075, hs8076, hs8077, hs8078, hs8079, hs8080, hs8081, hs8082, hs8083, hs8084, hs8085, hs8086, hs8087, hs8088, hs8089, hs8090, hs8091, hs8092, hs8093, hs8094, hs8095, hs8096, hs8097, hs8098, hs8099, hs8100, hs8101, hs8102, hs8103, hs8104, hs8105, hs8106, hs8107, hs8108, hs8109, hs8110, hs8111, hs8112, hs8113, hs8114, hs8115, hs8116, hs8117, hs8118, hs8119, hs8120, hs8121, hs8122, hs8123, hs8124, hs8125, hs8126, hs8127, hs8128, hs8129, hs8130, hs8131, hs8132, hs8133, hs8134, hs8135, hs8136, hs8137, hs8138, hs8139, hs8140, hs8141, hs8142, hs8143, hs8144, hs8145, hs8146, hs8147, hs8148, hs8149, hs8150, hs8151, hs8152, hs8153, hs8154, hs8155, hs8156, hs8157, hs8158, hs8159, hs8160, hs8161, hs8162, hs8163, hs8164, hs8165, hs8166, hs8167, hs8168, hs8169, hs8170, hs8171, hs8172, hs8173, hs8174, hs8175, hs8176, hs8177, hs8178, hs8179, hs8180, hs8181, hs8182, hs8183, hs8184, hs8185, hs8186, hs8187, hs8188, hs8189, hs8190, hs8191]

end AllDiagrams.NumericCompact37
