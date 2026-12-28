import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8192 : Bucket := ([5450, 390, 1460], [[7, 7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8192 : b8192.2.all (fun w => decide (numericShortKey w = b8192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8192 : (mixedCheck b8192 || distinguishes numericPairs b8192) = true := by
  rw [show mixedCheck b8192 = true from (numericMixedCheck_eq b8192).symm.trans (by decide +kernel : numericMixedCheck b8192 = true), Bool.true_or]

private theorem pass8192 : (mixedCheck b8192 || distinguishes numericPairs b8192 || distinguishes area38Feature b8192) = true := by
  rw [baseline8192, Bool.true_or]

def b8193 : Bucket := ([5450, 402, 1599], [[10, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8193 : b8193.2.all (fun w => decide (numericShortKey w = b8193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8193 : (mixedCheck b8193 || distinguishes numericPairs b8193) = true := by
  rw [show mixedCheck b8193 = true from (numericMixedCheck_eq b8193).symm.trans (by decide +kernel : numericMixedCheck b8193 = true), Bool.true_or]

private theorem pass8193 : (mixedCheck b8193 || distinguishes numericPairs b8193 || distinguishes area38Feature b8193) = true := by
  rw [baseline8193, Bool.true_or]

def b8194 : Bucket := ([5451, 375, 1355], [[7, 6, 6, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs8194 : b8194.2.all (fun w => decide (numericShortKey w = b8194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8194 : (mixedCheck b8194 || distinguishes numericPairs b8194) = true := by
  rw [show mixedCheck b8194 = true from (numericMixedCheck_eq b8194).symm.trans (by decide +kernel : numericMixedCheck b8194 = true), Bool.true_or]

private theorem pass8194 : (mixedCheck b8194 || distinguishes numericPairs b8194 || distinguishes area38Feature b8194) = true := by
  rw [baseline8194, Bool.true_or]

def b8195 : Bucket := ([5451, 393, 1468], [[8, 8, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs8195 : b8195.2.all (fun w => decide (numericShortKey w = b8195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8195 : (mixedCheck b8195 || distinguishes numericPairs b8195) = true := by
  rw [show mixedCheck b8195 = true from (numericMixedCheck_eq b8195).symm.trans (by decide +kernel : numericMixedCheck b8195 = true), Bool.true_or]

private theorem pass8195 : (mixedCheck b8195 || distinguishes numericPairs b8195 || distinguishes area38Feature b8195) = true := by
  rw [baseline8195, Bool.true_or]

def b8196 : Bucket := ([5451, 419, 1687], [[10, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8196 : b8196.2.all (fun w => decide (numericShortKey w = b8196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8196 : (mixedCheck b8196 || distinguishes numericPairs b8196) = true := by
  rw [show mixedCheck b8196 = true from (numericMixedCheck_eq b8196).symm.trans (by decide +kernel : numericMixedCheck b8196 = true), Bool.true_or]

private theorem pass8196 : (mixedCheck b8196 || distinguishes numericPairs b8196 || distinguishes area38Feature b8196) = true := by
  rw [baseline8196, Bool.true_or]

def b8197 : Bucket := ([5453, 371, 1347], [[8, 7, 7, 5, 4, 4, 1, 1, 1]])

private theorem hs8197 : b8197.2.all (fun w => decide (numericShortKey w = b8197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8197 : (mixedCheck b8197 || distinguishes numericPairs b8197) = true := by
  rw [show mixedCheck b8197 = true from (numericMixedCheck_eq b8197).symm.trans (by decide +kernel : numericMixedCheck b8197 = true), Bool.true_or]

private theorem pass8197 : (mixedCheck b8197 || distinguishes numericPairs b8197 || distinguishes area38Feature b8197) = true := by
  rw [baseline8197, Bool.true_or]

def b8198 : Bucket := ([5453, 428, 1734], [[13, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8198 : b8198.2.all (fun w => decide (numericShortKey w = b8198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8198 : (mixedCheck b8198 || distinguishes numericPairs b8198) = true := by
  rw [show mixedCheck b8198 = true from (numericMixedCheck_eq b8198).symm.trans (by decide +kernel : numericMixedCheck b8198 = true), Bool.true_or]

private theorem pass8198 : (mixedCheck b8198 || distinguishes numericPairs b8198 || distinguishes area38Feature b8198) = true := by
  rw [baseline8198, Bool.true_or]

def b8199 : Bucket := ([5454, 410, 1612], [[11, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8199 : b8199.2.all (fun w => decide (numericShortKey w = b8199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8199 : (mixedCheck b8199 || distinguishes numericPairs b8199) = true := by
  rw [show mixedCheck b8199 = true from (numericMixedCheck_eq b8199).symm.trans (by decide +kernel : numericMixedCheck b8199 = true), Bool.true_or]

private theorem pass8199 : (mixedCheck b8199 || distinguishes numericPairs b8199 || distinguishes area38Feature b8199) = true := by
  rw [baseline8199, Bool.true_or]

def b8200 : Bucket := ([5455, 379, 1375], [[7, 6, 6, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs8200 : b8200.2.all (fun w => decide (numericShortKey w = b8200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8200 : (mixedCheck b8200 || distinguishes numericPairs b8200) = true := by
  rw [show mixedCheck b8200 = true from (numericMixedCheck_eq b8200).symm.trans (by decide +kernel : numericMixedCheck b8200 = true), Bool.true_or]

private theorem pass8200 : (mixedCheck b8200 || distinguishes numericPairs b8200 || distinguishes area38Feature b8200) = true := by
  rw [baseline8200, Bool.true_or]

def b8201 : Bucket := ([5455, 404, 1527], [[7, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8201 : b8201.2.all (fun w => decide (numericShortKey w = b8201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8201 : (mixedCheck b8201 || distinguishes numericPairs b8201) = true := by
  rw [show mixedCheck b8201 = true from (numericMixedCheck_eq b8201).symm.trans (by decide +kernel : numericMixedCheck b8201 = true), Bool.true_or]

private theorem pass8201 : (mixedCheck b8201 || distinguishes numericPairs b8201 || distinguishes area38Feature b8201) = true := by
  rw [baseline8201, Bool.true_or]

def b8202 : Bucket := ([5455, 411, 1610], [[9, 9, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8202 : b8202.2.all (fun w => decide (numericShortKey w = b8202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8202 : (mixedCheck b8202 || distinguishes numericPairs b8202) = true := by
  rw [show mixedCheck b8202 = true from (numericMixedCheck_eq b8202).symm.trans (by decide +kernel : numericMixedCheck b8202 = true), Bool.true_or]

private theorem pass8202 : (mixedCheck b8202 || distinguishes numericPairs b8202 || distinguishes area38Feature b8202) = true := by
  rw [baseline8202, Bool.true_or]

def b8203 : Bucket := ([5455, 432, 1744], [[14, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8203 : b8203.2.all (fun w => decide (numericShortKey w = b8203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8203 : (mixedCheck b8203 || distinguishes numericPairs b8203) = true := by
  rw [show mixedCheck b8203 = true from (numericMixedCheck_eq b8203).symm.trans (by decide +kernel : numericMixedCheck b8203 = true), Bool.true_or]

private theorem pass8203 : (mixedCheck b8203 || distinguishes numericPairs b8203 || distinguishes area38Feature b8203) = true := by
  rw [baseline8203, Bool.true_or]

def b8204 : Bucket := ([5456, 373, 1350], [[7, 6, 5, 5, 3, 3, 3, 3, 2, 1]])

private theorem hs8204 : b8204.2.all (fun w => decide (numericShortKey w = b8204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8204 : (mixedCheck b8204 || distinguishes numericPairs b8204) = true := by
  rw [show mixedCheck b8204 = true from (numericMixedCheck_eq b8204).symm.trans (by decide +kernel : numericMixedCheck b8204 = true), Bool.true_or]

private theorem pass8204 : (mixedCheck b8204 || distinguishes numericPairs b8204 || distinguishes area38Feature b8204) = true := by
  rw [baseline8204, Bool.true_or]

def b8205 : Bucket := ([5456, 377, 1400], [[9, 7, 7, 7, 2, 2, 1, 1, 1, 1]])

private theorem hs8205 : b8205.2.all (fun w => decide (numericShortKey w = b8205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8205 : (mixedCheck b8205 || distinguishes numericPairs b8205) = true := by
  rw [show mixedCheck b8205 = true from (numericMixedCheck_eq b8205).symm.trans (by decide +kernel : numericMixedCheck b8205 = true), Bool.true_or]

private theorem pass8205 : (mixedCheck b8205 || distinguishes numericPairs b8205 || distinguishes area38Feature b8205) = true := by
  rw [baseline8205, Bool.true_or]

def b8206 : Bucket := ([5456, 413, 1614], [[9, 7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8206 : b8206.2.all (fun w => decide (numericShortKey w = b8206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8206 : (mixedCheck b8206 || distinguishes numericPairs b8206) = true := by
  rw [show mixedCheck b8206 = true from (numericMixedCheck_eq b8206).symm.trans (by decide +kernel : numericMixedCheck b8206 = true), Bool.true_or]

private theorem pass8206 : (mixedCheck b8206 || distinguishes numericPairs b8206 || distinguishes area38Feature b8206) = true := by
  rw [baseline8206, Bool.true_or]

def b8207 : Bucket := ([5456, 417, 1628], [[9, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8207 : b8207.2.all (fun w => decide (numericShortKey w = b8207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8207 : (mixedCheck b8207 || distinguishes numericPairs b8207) = true := by
  rw [show mixedCheck b8207 = true from (numericMixedCheck_eq b8207).symm.trans (by decide +kernel : numericMixedCheck b8207 = true), Bool.true_or]

private theorem pass8207 : (mixedCheck b8207 || distinguishes numericPairs b8207 || distinguishes area38Feature b8207) = true := by
  rw [baseline8207, Bool.true_or]

def b8208 : Bucket := ([5457, 367, 1334], [[8, 7, 6, 6, 5, 3, 1, 1, 1]])

private theorem hs8208 : b8208.2.all (fun w => decide (numericShortKey w = b8208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8208 : (mixedCheck b8208 || distinguishes numericPairs b8208) = true := by
  rw [show mixedCheck b8208 = true from (numericMixedCheck_eq b8208).symm.trans (by decide +kernel : numericMixedCheck b8208 = true), Bool.true_or]

private theorem pass8208 : (mixedCheck b8208 || distinguishes numericPairs b8208 || distinguishes area38Feature b8208) = true := by
  rw [baseline8208, Bool.true_or]

def b8209 : Bucket := ([5457, 377, 1369], [[7, 6, 5, 5, 3, 3, 3, 2, 2, 2]])

private theorem hs8209 : b8209.2.all (fun w => decide (numericShortKey w = b8209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8209 : (mixedCheck b8209 || distinguishes numericPairs b8209) = true := by
  rw [show mixedCheck b8209 = true from (numericMixedCheck_eq b8209).symm.trans (by decide +kernel : numericMixedCheck b8209 = true), Bool.true_or]

private theorem pass8209 : (mixedCheck b8209 || distinguishes numericPairs b8209 || distinguishes area38Feature b8209) = true := by
  rw [baseline8209, Bool.true_or]

def b8210 : Bucket := ([5457, 400, 1562], [[9, 7, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8210 : b8210.2.all (fun w => decide (numericShortKey w = b8210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8210 : (mixedCheck b8210 || distinguishes numericPairs b8210) = true := by
  rw [show mixedCheck b8210 = true from (numericMixedCheck_eq b8210).symm.trans (by decide +kernel : numericMixedCheck b8210 = true), Bool.true_or]

private theorem pass8210 : (mixedCheck b8210 || distinguishes numericPairs b8210 || distinguishes area38Feature b8210) = true := by
  rw [baseline8210, Bool.true_or]

def b8211 : Bucket := ([5457, 405, 1597], [[8, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8211 : b8211.2.all (fun w => decide (numericShortKey w = b8211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8211 : (mixedCheck b8211 || distinguishes numericPairs b8211) = true := by
  rw [show mixedCheck b8211 = true from (numericMixedCheck_eq b8211).symm.trans (by decide +kernel : numericMixedCheck b8211 = true), Bool.true_or]

private theorem pass8211 : (mixedCheck b8211 || distinguishes numericPairs b8211 || distinguishes area38Feature b8211) = true := by
  rw [baseline8211, Bool.true_or]

def b8212 : Bucket := ([5457, 431, 1752], [[14, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [14, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8212 : b8212.2.all (fun w => decide (numericShortKey w = b8212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8212 : (mixedCheck b8212 || distinguishes numericPairs b8212) = true := by
  rw [show mixedCheck b8212 = true from (numericMixedCheck_eq b8212).symm.trans (by decide +kernel : numericMixedCheck b8212 = true), Bool.true_or]

private theorem pass8212 : (mixedCheck b8212 || distinguishes numericPairs b8212 || distinguishes area38Feature b8212) = true := by
  rw [baseline8212, Bool.true_or]

def b8213 : Bucket := ([5458, 406, 1616], [[9, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8213 : b8213.2.all (fun w => decide (numericShortKey w = b8213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8213 : (mixedCheck b8213 || distinguishes numericPairs b8213) = true := by
  rw [show mixedCheck b8213 = true from (numericMixedCheck_eq b8213).symm.trans (by decide +kernel : numericMixedCheck b8213 = true), Bool.true_or]

private theorem pass8213 : (mixedCheck b8213 || distinguishes numericPairs b8213 || distinguishes area38Feature b8213) = true := by
  rw [baseline8213, Bool.true_or]

def b8214 : Bucket := ([5458, 411, 1601], [[9, 8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8214 : b8214.2.all (fun w => decide (numericShortKey w = b8214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8214 : (mixedCheck b8214 || distinguishes numericPairs b8214) = true := by
  rw [show mixedCheck b8214 = true from (numericMixedCheck_eq b8214).symm.trans (by decide +kernel : numericMixedCheck b8214 = true), Bool.true_or]

private theorem pass8214 : (mixedCheck b8214 || distinguishes numericPairs b8214 || distinguishes area38Feature b8214) = true := by
  rw [baseline8214, Bool.true_or]

def b8215 : Bucket := ([5460, 402, 1552], [[7, 7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8215 : b8215.2.all (fun w => decide (numericShortKey w = b8215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8215 : (mixedCheck b8215 || distinguishes numericPairs b8215) = true := by
  rw [show mixedCheck b8215 = true from (numericMixedCheck_eq b8215).symm.trans (by decide +kernel : numericMixedCheck b8215 = true), Bool.true_or]

private theorem pass8215 : (mixedCheck b8215 || distinguishes numericPairs b8215 || distinguishes area38Feature b8215) = true := by
  rw [baseline8215, Bool.true_or]

def b8216 : Bucket := ([5462, 394, 1450], [[8, 7, 6, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8216 : b8216.2.all (fun w => decide (numericShortKey w = b8216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8216 : (mixedCheck b8216 || distinguishes numericPairs b8216) = true := by
  rw [show mixedCheck b8216 = true from (numericMixedCheck_eq b8216).symm.trans (by decide +kernel : numericMixedCheck b8216 = true), Bool.true_or]

private theorem pass8216 : (mixedCheck b8216 || distinguishes numericPairs b8216 || distinguishes area38Feature b8216) = true := by
  rw [baseline8216, Bool.true_or]

def b8217 : Bucket := ([5463, 378, 1403], [[8, 6, 6, 6, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs8217 : b8217.2.all (fun w => decide (numericShortKey w = b8217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8217 : (mixedCheck b8217 || distinguishes numericPairs b8217) = true := by
  rw [show mixedCheck b8217 = true from (numericMixedCheck_eq b8217).symm.trans (by decide +kernel : numericMixedCheck b8217 = true), Bool.true_or]

private theorem pass8217 : (mixedCheck b8217 || distinguishes numericPairs b8217 || distinguishes area38Feature b8217) = true := by
  rw [baseline8217, Bool.true_or]

def b8218 : Bucket := ([5463, 395, 1507], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8218 : b8218.2.all (fun w => decide (numericShortKey w = b8218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8218 : (mixedCheck b8218 || distinguishes numericPairs b8218) = true := by
  rw [show mixedCheck b8218 = true from (numericMixedCheck_eq b8218).symm.trans (by decide +kernel : numericMixedCheck b8218 = true), Bool.true_or]

private theorem pass8218 : (mixedCheck b8218 || distinguishes numericPairs b8218 || distinguishes area38Feature b8218) = true := by
  rw [baseline8218, Bool.true_or]

def b8219 : Bucket := ([5463, 397, 1509], [[7, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8219 : b8219.2.all (fun w => decide (numericShortKey w = b8219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8219 : (mixedCheck b8219 || distinguishes numericPairs b8219) = true := by
  rw [show mixedCheck b8219 = true from (numericMixedCheck_eq b8219).symm.trans (by decide +kernel : numericMixedCheck b8219 = true), Bool.true_or]

private theorem pass8219 : (mixedCheck b8219 || distinguishes numericPairs b8219 || distinguishes area38Feature b8219) = true := by
  rw [baseline8219, Bool.true_or]

def b8220 : Bucket := ([5463, 407, 1607], [[10, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8220 : b8220.2.all (fun w => decide (numericShortKey w = b8220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8220 : (mixedCheck b8220 || distinguishes numericPairs b8220) = true := by
  rw [show mixedCheck b8220 = true from (numericMixedCheck_eq b8220).symm.trans (by decide +kernel : numericMixedCheck b8220 = true), Bool.true_or]

private theorem pass8220 : (mixedCheck b8220 || distinguishes numericPairs b8220 || distinguishes area38Feature b8220) = true := by
  rw [baseline8220, Bool.true_or]

def b8221 : Bucket := ([5464, 407, 1554], [[8, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8221 : b8221.2.all (fun w => decide (numericShortKey w = b8221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8221 : (mixedCheck b8221 || distinguishes numericPairs b8221) = true := by
  rw [show mixedCheck b8221 = true from (numericMixedCheck_eq b8221).symm.trans (by decide +kernel : numericMixedCheck b8221 = true), Bool.true_or]

private theorem pass8221 : (mixedCheck b8221 || distinguishes numericPairs b8221 || distinguishes area38Feature b8221) = true := by
  rw [baseline8221, Bool.true_or]

def b8222 : Bucket := ([5464, 408, 1582], [[10, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8222 : b8222.2.all (fun w => decide (numericShortKey w = b8222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8222 : (mixedCheck b8222 || distinguishes numericPairs b8222) = true := by
  rw [show mixedCheck b8222 = true from (numericMixedCheck_eq b8222).symm.trans (by decide +kernel : numericMixedCheck b8222 = true), Bool.true_or]

private theorem pass8222 : (mixedCheck b8222 || distinguishes numericPairs b8222 || distinguishes area38Feature b8222) = true := by
  rw [baseline8222, Bool.true_or]

def b8223 : Bucket := ([5464, 422, 1684], [[10, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8223 : b8223.2.all (fun w => decide (numericShortKey w = b8223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8223 : (mixedCheck b8223 || distinguishes numericPairs b8223) = true := by
  rw [show mixedCheck b8223 = true from (numericMixedCheck_eq b8223).symm.trans (by decide +kernel : numericMixedCheck b8223 = true), Bool.true_or]

private theorem pass8223 : (mixedCheck b8223 || distinguishes numericPairs b8223 || distinguishes area38Feature b8223) = true := by
  rw [baseline8223, Bool.true_or]

def b8224 : Bucket := ([5465, 373, 1366], [[8, 6, 4, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs8224 : b8224.2.all (fun w => decide (numericShortKey w = b8224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8224 : (mixedCheck b8224 || distinguishes numericPairs b8224) = true := by
  rw [show mixedCheck b8224 = true from (numericMixedCheck_eq b8224).symm.trans (by decide +kernel : numericMixedCheck b8224 = true), Bool.true_or]

private theorem pass8224 : (mixedCheck b8224 || distinguishes numericPairs b8224 || distinguishes area38Feature b8224) = true := by
  rw [baseline8224, Bool.true_or]

def b8225 : Bucket := ([5465, 420, 1717], [[11, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8225 : b8225.2.all (fun w => decide (numericShortKey w = b8225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8225 : (mixedCheck b8225 || distinguishes numericPairs b8225) = true := by
  rw [show mixedCheck b8225 = true from (numericMixedCheck_eq b8225).symm.trans (by decide +kernel : numericMixedCheck b8225 = true), Bool.true_or]

private theorem pass8225 : (mixedCheck b8225 || distinguishes numericPairs b8225 || distinguishes area38Feature b8225) = true := by
  rw [baseline8225, Bool.true_or]

def b8226 : Bucket := ([5466, 423, 1658], [[11, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8226 : b8226.2.all (fun w => decide (numericShortKey w = b8226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8226 : (mixedCheck b8226 || distinguishes numericPairs b8226) = true := by
  rw [show mixedCheck b8226 = true from (numericMixedCheck_eq b8226).symm.trans (by decide +kernel : numericMixedCheck b8226 = true), Bool.true_or]

private theorem pass8226 : (mixedCheck b8226 || distinguishes numericPairs b8226 || distinguishes area38Feature b8226) = true := by
  rw [baseline8226, Bool.true_or]

def b8227 : Bucket := ([5467, 419, 1705], [[11, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8227 : b8227.2.all (fun w => decide (numericShortKey w = b8227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8227 : (mixedCheck b8227 || distinguishes numericPairs b8227) = true := by
  rw [show mixedCheck b8227 = true from (numericMixedCheck_eq b8227).symm.trans (by decide +kernel : numericMixedCheck b8227 = true), Bool.true_or]

private theorem pass8227 : (mixedCheck b8227 || distinguishes numericPairs b8227 || distinguishes area38Feature b8227) = true := by
  rw [baseline8227, Bool.true_or]

def b8228 : Bucket := ([5468, 397, 1496], [[7, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8228 : b8228.2.all (fun w => decide (numericShortKey w = b8228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8228 : (mixedCheck b8228 || distinguishes numericPairs b8228) = true := by
  rw [show mixedCheck b8228 = true from (numericMixedCheck_eq b8228).symm.trans (by decide +kernel : numericMixedCheck b8228 = true), Bool.true_or]

private theorem pass8228 : (mixedCheck b8228 || distinguishes numericPairs b8228 || distinguishes area38Feature b8228) = true := by
  rw [baseline8228, Bool.true_or]

def b8229 : Bucket := ([5468, 405, 1572], [[9, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8229 : b8229.2.all (fun w => decide (numericShortKey w = b8229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8229 : (mixedCheck b8229 || distinguishes numericPairs b8229) = true := by
  rw [show mixedCheck b8229 = true from (numericMixedCheck_eq b8229).symm.trans (by decide +kernel : numericMixedCheck b8229 = true), Bool.true_or]

private theorem pass8229 : (mixedCheck b8229 || distinguishes numericPairs b8229 || distinguishes area38Feature b8229) = true := by
  rw [baseline8229, Bool.true_or]

def b8230 : Bucket := ([5469, 416, 1684], [[12, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8230 : b8230.2.all (fun w => decide (numericShortKey w = b8230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8230 : (mixedCheck b8230 || distinguishes numericPairs b8230) = true := by
  rw [show mixedCheck b8230 = true from (numericMixedCheck_eq b8230).symm.trans (by decide +kernel : numericMixedCheck b8230 = true), Bool.true_or]

private theorem pass8230 : (mixedCheck b8230 || distinguishes numericPairs b8230 || distinguishes area38Feature b8230) = true := by
  rw [baseline8230, Bool.true_or]

def b8231 : Bucket := ([5470, 386, 1438], [[7, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8231 : b8231.2.all (fun w => decide (numericShortKey w = b8231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8231 : (mixedCheck b8231 || distinguishes numericPairs b8231) = true := by
  rw [show mixedCheck b8231 = true from (numericMixedCheck_eq b8231).symm.trans (by decide +kernel : numericMixedCheck b8231 = true), Bool.true_or]

private theorem pass8231 : (mixedCheck b8231 || distinguishes numericPairs b8231 || distinguishes area38Feature b8231) = true := by
  rw [baseline8231, Bool.true_or]

def b8232 : Bucket := ([5470, 419, 1636], [[9, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8232 : b8232.2.all (fun w => decide (numericShortKey w = b8232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8232 : (mixedCheck b8232 || distinguishes numericPairs b8232) = true := by
  rw [show mixedCheck b8232 = true from (numericMixedCheck_eq b8232).symm.trans (by decide +kernel : numericMixedCheck b8232 = true), Bool.true_or]

private theorem pass8232 : (mixedCheck b8232 || distinguishes numericPairs b8232 || distinguishes area38Feature b8232) = true := by
  rw [baseline8232, Bool.true_or]

def b8233 : Bucket := ([5470, 423, 1735], [[11, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8233 : b8233.2.all (fun w => decide (numericShortKey w = b8233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8233 : (mixedCheck b8233 || distinguishes numericPairs b8233) = true := by
  rw [show mixedCheck b8233 = true from (numericMixedCheck_eq b8233).symm.trans (by decide +kernel : numericMixedCheck b8233 = true), Bool.true_or]

private theorem pass8233 : (mixedCheck b8233 || distinguishes numericPairs b8233 || distinguishes area38Feature b8233) = true := by
  rw [baseline8233, Bool.true_or]

def b8234 : Bucket := ([5470, 427, 1751], [[13, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8234 : b8234.2.all (fun w => decide (numericShortKey w = b8234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8234 : (mixedCheck b8234 || distinguishes numericPairs b8234) = true := by
  rw [show mixedCheck b8234 = true from (numericMixedCheck_eq b8234).symm.trans (by decide +kernel : numericMixedCheck b8234 = true), Bool.true_or]

private theorem pass8234 : (mixedCheck b8234 || distinguishes numericPairs b8234 || distinguishes area38Feature b8234) = true := by
  rw [baseline8234, Bool.true_or]

def b8235 : Bucket := ([5470, 428, 1713], [[12, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8235 : b8235.2.all (fun w => decide (numericShortKey w = b8235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8235 : (mixedCheck b8235 || distinguishes numericPairs b8235) = true := by
  rw [show mixedCheck b8235 = true from (numericMixedCheck_eq b8235).symm.trans (by decide +kernel : numericMixedCheck b8235 = true), Bool.true_or]

private theorem pass8235 : (mixedCheck b8235 || distinguishes numericPairs b8235 || distinguishes area38Feature b8235) = true := by
  rw [baseline8235, Bool.true_or]

def b8236 : Bucket := ([5471, 380, 1406], [[7, 5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8236 : b8236.2.all (fun w => decide (numericShortKey w = b8236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8236 : (mixedCheck b8236 || distinguishes numericPairs b8236) = true := by
  rw [show mixedCheck b8236 = true from (numericMixedCheck_eq b8236).symm.trans (by decide +kernel : numericMixedCheck b8236 = true), Bool.true_or]

private theorem pass8236 : (mixedCheck b8236 || distinguishes numericPairs b8236 || distinguishes area38Feature b8236) = true := by
  rw [baseline8236, Bool.true_or]

def b8237 : Bucket := ([5471, 386, 1454], [[9, 8, 8, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8237 : b8237.2.all (fun w => decide (numericShortKey w = b8237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8237 : (mixedCheck b8237 || distinguishes numericPairs b8237) = true := by
  rw [show mixedCheck b8237 = true from (numericMixedCheck_eq b8237).symm.trans (by decide +kernel : numericMixedCheck b8237 = true), Bool.true_or]

private theorem pass8237 : (mixedCheck b8237 || distinguishes numericPairs b8237 || distinguishes area38Feature b8237) = true := by
  rw [baseline8237, Bool.true_or]

def b8238 : Bucket := ([5471, 396, 1553], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8238 : b8238.2.all (fun w => decide (numericShortKey w = b8238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8238 : (mixedCheck b8238 || distinguishes numericPairs b8238) = true := by
  rw [show mixedCheck b8238 = true from (numericMixedCheck_eq b8238).symm.trans (by decide +kernel : numericMixedCheck b8238 = true), Bool.true_or]

private theorem pass8238 : (mixedCheck b8238 || distinguishes numericPairs b8238 || distinguishes area38Feature b8238) = true := by
  rw [baseline8238, Bool.true_or]

def b8239 : Bucket := ([5471, 403, 1552], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8239 : b8239.2.all (fun w => decide (numericShortKey w = b8239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8239 : (mixedCheck b8239 || distinguishes numericPairs b8239) = true := by
  rw [show mixedCheck b8239 = true from (numericMixedCheck_eq b8239).symm.trans (by decide +kernel : numericMixedCheck b8239 = true), Bool.true_or]

private theorem pass8239 : (mixedCheck b8239 || distinguishes numericPairs b8239 || distinguishes area38Feature b8239) = true := by
  rw [baseline8239, Bool.true_or]

def b8240 : Bucket := ([5471, 419, 1704], [[10, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8240 : b8240.2.all (fun w => decide (numericShortKey w = b8240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8240 : (mixedCheck b8240 || distinguishes numericPairs b8240) = true := by
  rw [show mixedCheck b8240 = true from (numericMixedCheck_eq b8240).symm.trans (by decide +kernel : numericMixedCheck b8240 = true), Bool.true_or]

private theorem pass8240 : (mixedCheck b8240 || distinguishes numericPairs b8240 || distinguishes area38Feature b8240) = true := by
  rw [baseline8240, Bool.true_or]

def b8241 : Bucket := ([5472, 385, 1398], [[7, 6, 6, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8241 : b8241.2.all (fun w => decide (numericShortKey w = b8241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8241 : (mixedCheck b8241 || distinguishes numericPairs b8241) = true := by
  rw [show mixedCheck b8241 = true from (numericMixedCheck_eq b8241).symm.trans (by decide +kernel : numericMixedCheck b8241 = true), Bool.true_or]

private theorem pass8241 : (mixedCheck b8241 || distinguishes numericPairs b8241 || distinguishes area38Feature b8241) = true := by
  rw [baseline8241, Bool.true_or]

def b8242 : Bucket := ([5472, 402, 1585], [[8, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8242 : b8242.2.all (fun w => decide (numericShortKey w = b8242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8242 : (mixedCheck b8242 || distinguishes numericPairs b8242) = true := by
  rw [show mixedCheck b8242 = true from (numericMixedCheck_eq b8242).symm.trans (by decide +kernel : numericMixedCheck b8242 = true), Bool.true_or]

private theorem pass8242 : (mixedCheck b8242 || distinguishes numericPairs b8242 || distinguishes area38Feature b8242) = true := by
  rw [baseline8242, Bool.true_or]

def b8243 : Bucket := ([5473, 379, 1424], [[8, 5, 5, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs8243 : b8243.2.all (fun w => decide (numericShortKey w = b8243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8243 : (mixedCheck b8243 || distinguishes numericPairs b8243) = true := by
  rw [show mixedCheck b8243 = true from (numericMixedCheck_eq b8243).symm.trans (by decide +kernel : numericMixedCheck b8243 = true), Bool.true_or]

private theorem pass8243 : (mixedCheck b8243 || distinguishes numericPairs b8243 || distinguishes area38Feature b8243) = true := by
  rw [baseline8243, Bool.true_or]

def b8244 : Bucket := ([5473, 380, 1428], [[7, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8244 : b8244.2.all (fun w => decide (numericShortKey w = b8244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8244 : (mixedCheck b8244 || distinguishes numericPairs b8244) = true := by
  rw [show mixedCheck b8244 = true from (numericMixedCheck_eq b8244).symm.trans (by decide +kernel : numericMixedCheck b8244 = true), Bool.true_or]

private theorem pass8244 : (mixedCheck b8244 || distinguishes numericPairs b8244 || distinguishes area38Feature b8244) = true := by
  rw [baseline8244, Bool.true_or]

def b8245 : Bucket := ([5474, 375, 1365], [[8, 6, 5, 5, 3, 3, 3, 3, 2]])

private theorem hs8245 : b8245.2.all (fun w => decide (numericShortKey w = b8245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8245 : (mixedCheck b8245 || distinguishes numericPairs b8245) = true := by
  rw [show mixedCheck b8245 = true from (numericMixedCheck_eq b8245).symm.trans (by decide +kernel : numericMixedCheck b8245 = true), Bool.true_or]

private theorem pass8245 : (mixedCheck b8245 || distinguishes numericPairs b8245 || distinguishes area38Feature b8245) = true := by
  rw [baseline8245, Bool.true_or]

def b8246 : Bucket := ([5474, 414, 1631], [[9, 9, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8246 : b8246.2.all (fun w => decide (numericShortKey w = b8246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8246 : (mixedCheck b8246 || distinguishes numericPairs b8246) = true := by
  rw [show mixedCheck b8246 = true from (numericMixedCheck_eq b8246).symm.trans (by decide +kernel : numericMixedCheck b8246 = true), Bool.true_or]

private theorem pass8246 : (mixedCheck b8246 || distinguishes numericPairs b8246 || distinguishes area38Feature b8246) = true := by
  rw [baseline8246, Bool.true_or]

def b8247 : Bucket := ([5475, 374, 1389], [[8, 5, 4, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs8247 : b8247.2.all (fun w => decide (numericShortKey w = b8247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8247 : (mixedCheck b8247 || distinguishes numericPairs b8247) = true := by
  rw [show mixedCheck b8247 = true from (numericMixedCheck_eq b8247).symm.trans (by decide +kernel : numericMixedCheck b8247 = true), Bool.true_or]

private theorem pass8247 : (mixedCheck b8247 || distinguishes numericPairs b8247 || distinguishes area38Feature b8247) = true := by
  rw [baseline8247, Bool.true_or]

def b8248 : Bucket := ([5475, 381, 1416], [[6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8248 : b8248.2.all (fun w => decide (numericShortKey w = b8248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8248 : (mixedCheck b8248 || distinguishes numericPairs b8248) = true := by
  rw [show mixedCheck b8248 = true from (numericMixedCheck_eq b8248).symm.trans (by decide +kernel : numericMixedCheck b8248 = true), Bool.true_or]

private theorem pass8248 : (mixedCheck b8248 || distinguishes numericPairs b8248 || distinguishes area38Feature b8248) = true := by
  rw [baseline8248, Bool.true_or]

def b8249 : Bucket := ([5475, 396, 1482], [[7, 7, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8249 : b8249.2.all (fun w => decide (numericShortKey w = b8249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8249 : (mixedCheck b8249 || distinguishes numericPairs b8249) = true := by
  rw [show mixedCheck b8249 = true from (numericMixedCheck_eq b8249).symm.trans (by decide +kernel : numericMixedCheck b8249 = true), Bool.true_or]

private theorem pass8249 : (mixedCheck b8249 || distinguishes numericPairs b8249 || distinguishes area38Feature b8249) = true := by
  rw [baseline8249, Bool.true_or]

def b8250 : Bucket := ([5475, 411, 1615], [[8, 8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8250 : b8250.2.all (fun w => decide (numericShortKey w = b8250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8250 : (mixedCheck b8250 || distinguishes numericPairs b8250) = true := by
  rw [show mixedCheck b8250 = true from (numericMixedCheck_eq b8250).symm.trans (by decide +kernel : numericMixedCheck b8250 = true), Bool.true_or]

private theorem pass8250 : (mixedCheck b8250 || distinguishes numericPairs b8250 || distinguishes area38Feature b8250) = true := by
  rw [baseline8250, Bool.true_or]

def b8251 : Bucket := ([5475, 413, 1604], [[9, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8251 : b8251.2.all (fun w => decide (numericShortKey w = b8251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8251 : (mixedCheck b8251 || distinguishes numericPairs b8251) = true := by
  rw [show mixedCheck b8251 = true from (numericMixedCheck_eq b8251).symm.trans (by decide +kernel : numericMixedCheck b8251 = true), Bool.true_or]

private theorem pass8251 : (mixedCheck b8251 || distinguishes numericPairs b8251 || distinguishes area38Feature b8251) = true := by
  rw [baseline8251, Bool.true_or]

def b8252 : Bucket := ([5476, 414, 1663], [[10, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8252 : b8252.2.all (fun w => decide (numericShortKey w = b8252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8252 : (mixedCheck b8252 || distinguishes numericPairs b8252) = true := by
  rw [show mixedCheck b8252 = true from (numericMixedCheck_eq b8252).symm.trans (by decide +kernel : numericMixedCheck b8252 = true), Bool.true_or]

private theorem pass8252 : (mixedCheck b8252 || distinguishes numericPairs b8252 || distinguishes area38Feature b8252) = true := by
  rw [baseline8252, Bool.true_or]

def b8253 : Bucket := ([5477, 370, 1347], [[8, 7, 7, 5, 5, 3, 1, 1, 1]])

private theorem hs8253 : b8253.2.all (fun w => decide (numericShortKey w = b8253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8253 : (mixedCheck b8253 || distinguishes numericPairs b8253) = true := by
  rw [show mixedCheck b8253 = true from (numericMixedCheck_eq b8253).symm.trans (by decide +kernel : numericMixedCheck b8253 = true), Bool.true_or]

private theorem pass8253 : (mixedCheck b8253 || distinguishes numericPairs b8253 || distinguishes area38Feature b8253) = true := by
  rw [baseline8253, Bool.true_or]

def b8254 : Bucket := ([5477, 373, 1348], [[7, 7, 6, 5, 4, 3, 3, 2, 1]])

private theorem hs8254 : b8254.2.all (fun w => decide (numericShortKey w = b8254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8254 : (mixedCheck b8254 || distinguishes numericPairs b8254) = true := by
  rw [show mixedCheck b8254 = true from (numericMixedCheck_eq b8254).symm.trans (by decide +kernel : numericMixedCheck b8254 = true), Bool.true_or]

private theorem pass8254 : (mixedCheck b8254 || distinguishes numericPairs b8254 || distinguishes area38Feature b8254) = true := by
  rw [baseline8254, Bool.true_or]

def b8255 : Bucket := ([5477, 424, 1710], [[11, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8255 : b8255.2.all (fun w => decide (numericShortKey w = b8255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8255 : (mixedCheck b8255 || distinguishes numericPairs b8255) = true := by
  rw [show mixedCheck b8255 = true from (numericMixedCheck_eq b8255).symm.trans (by decide +kernel : numericMixedCheck b8255 = true), Bool.true_or]

private theorem pass8255 : (mixedCheck b8255 || distinguishes numericPairs b8255 || distinguishes area38Feature b8255) = true := by
  rw [baseline8255, Bool.true_or]

def b8256 : Bucket := ([5478, 403, 1540], [[7, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8256 : b8256.2.all (fun w => decide (numericShortKey w = b8256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8256 : (mixedCheck b8256 || distinguishes numericPairs b8256) = true := by
  rw [show mixedCheck b8256 = true from (numericMixedCheck_eq b8256).symm.trans (by decide +kernel : numericMixedCheck b8256 = true), Bool.true_or]

private theorem pass8256 : (mixedCheck b8256 || distinguishes numericPairs b8256 || distinguishes area38Feature b8256) = true := by
  rw [baseline8256, Bool.true_or]

def b8257 : Bucket := ([5479, 402, 1551], [[7, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8257 : b8257.2.all (fun w => decide (numericShortKey w = b8257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8257 : (mixedCheck b8257 || distinguishes numericPairs b8257) = true := by
  rw [show mixedCheck b8257 = true from (numericMixedCheck_eq b8257).symm.trans (by decide +kernel : numericMixedCheck b8257 = true), Bool.true_or]

private theorem pass8257 : (mixedCheck b8257 || distinguishes numericPairs b8257 || distinguishes area38Feature b8257) = true := by
  rw [baseline8257, Bool.true_or]

def b8258 : Bucket := ([5479, 424, 1718], [[13, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8258 : b8258.2.all (fun w => decide (numericShortKey w = b8258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8258 : (mixedCheck b8258 || distinguishes numericPairs b8258) = true := by
  rw [show mixedCheck b8258 = true from (numericMixedCheck_eq b8258).symm.trans (by decide +kernel : numericMixedCheck b8258 = true), Bool.true_or]

private theorem pass8258 : (mixedCheck b8258 || distinguishes numericPairs b8258 || distinguishes area38Feature b8258) = true := by
  rw [baseline8258, Bool.true_or]

def b8259 : Bucket := ([5480, 405, 1604], [[11, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1], [11, 9, 7, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8259 : b8259.2.all (fun w => decide (numericShortKey w = b8259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8259 : (mixedCheck b8259 || distinguishes numericPairs b8259) = true := by
  rw [show mixedCheck b8259 = true from (numericMixedCheck_eq b8259).symm.trans (by decide +kernel : numericMixedCheck b8259 = true), Bool.true_or]

private theorem pass8259 : (mixedCheck b8259 || distinguishes numericPairs b8259 || distinguishes area38Feature b8259) = true := by
  rw [baseline8259, Bool.true_or]

def b8260 : Bucket := ([5480, 430, 1753], [[13, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8260 : b8260.2.all (fun w => decide (numericShortKey w = b8260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8260 : (mixedCheck b8260 || distinguishes numericPairs b8260) = true := by
  rw [show mixedCheck b8260 = true from (numericMixedCheck_eq b8260).symm.trans (by decide +kernel : numericMixedCheck b8260 = true), Bool.true_or]

private theorem pass8260 : (mixedCheck b8260 || distinguishes numericPairs b8260 || distinguishes area38Feature b8260) = true := by
  rw [baseline8260, Bool.true_or]

def b8261 : Bucket := ([5481, 370, 1364], [[8, 6, 4, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs8261 : b8261.2.all (fun w => decide (numericShortKey w = b8261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8261 : (mixedCheck b8261 || distinguishes numericPairs b8261) = true := by
  rw [show mixedCheck b8261 = true from (numericMixedCheck_eq b8261).symm.trans (by decide +kernel : numericMixedCheck b8261 = true), Bool.true_or]

private theorem pass8261 : (mixedCheck b8261 || distinguishes numericPairs b8261 || distinguishes area38Feature b8261) = true := by
  rw [baseline8261, Bool.true_or]

def b8262 : Bucket := ([5481, 382, 1434], [[9, 5, 5, 5, 4, 3, 3, 2, 2], [9, 9, 7, 5, 4, 1, 1, 1, 1]])

private theorem hs8262 : b8262.2.all (fun w => decide (numericShortKey w = b8262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8262 : (mixedCheck b8262 || distinguishes numericPairs b8262) = true := by
  rw [show mixedCheck b8262 = true from (numericMixedCheck_eq b8262).symm.trans (by decide +kernel : numericMixedCheck b8262 = true), Bool.true_or]

private theorem pass8262 : (mixedCheck b8262 || distinguishes numericPairs b8262 || distinguishes area38Feature b8262) = true := by
  rw [baseline8262, Bool.true_or]

def b8263 : Bucket := ([5481, 382, 1445], [[9, 7, 7, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs8263 : b8263.2.all (fun w => decide (numericShortKey w = b8263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8263 : (mixedCheck b8263 || distinguishes numericPairs b8263) = true := by
  rw [show mixedCheck b8263 = true from (numericMixedCheck_eq b8263).symm.trans (by decide +kernel : numericMixedCheck b8263 = true), Bool.true_or]

private theorem pass8263 : (mixedCheck b8263 || distinguishes numericPairs b8263 || distinguishes area38Feature b8263) = true := by
  rw [baseline8263, Bool.true_or]

def b8264 : Bucket := ([5481, 386, 1449], [[6, 6, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8264 : b8264.2.all (fun w => decide (numericShortKey w = b8264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8264 : (mixedCheck b8264 || distinguishes numericPairs b8264) = true := by
  rw [show mixedCheck b8264 = true from (numericMixedCheck_eq b8264).symm.trans (by decide +kernel : numericMixedCheck b8264 = true), Bool.true_or]

private theorem pass8264 : (mixedCheck b8264 || distinguishes numericPairs b8264 || distinguishes area38Feature b8264) = true := by
  rw [baseline8264, Bool.true_or]

def b8265 : Bucket := ([5481, 407, 1571], [[8, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8265 : b8265.2.all (fun w => decide (numericShortKey w = b8265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8265 : (mixedCheck b8265 || distinguishes numericPairs b8265) = true := by
  rw [show mixedCheck b8265 = true from (numericMixedCheck_eq b8265).symm.trans (by decide +kernel : numericMixedCheck b8265 = true), Bool.true_or]

private theorem pass8265 : (mixedCheck b8265 || distinguishes numericPairs b8265 || distinguishes area38Feature b8265) = true := by
  rw [baseline8265, Bool.true_or]

def b8266 : Bucket := ([5481, 417, 1682], [[10, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8266 : b8266.2.all (fun w => decide (numericShortKey w = b8266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8266 : (mixedCheck b8266 || distinguishes numericPairs b8266) = true := by
  rw [show mixedCheck b8266 = true from (numericMixedCheck_eq b8266).symm.trans (by decide +kernel : numericMixedCheck b8266 = true), Bool.true_or]

private theorem pass8266 : (mixedCheck b8266 || distinguishes numericPairs b8266 || distinguishes area38Feature b8266) = true := by
  rw [baseline8266, Bool.true_or]

def b8267 : Bucket := ([5481, 418, 1668], [[10, 9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8267 : b8267.2.all (fun w => decide (numericShortKey w = b8267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8267 : (mixedCheck b8267 || distinguishes numericPairs b8267) = true := by
  rw [show mixedCheck b8267 = true from (numericMixedCheck_eq b8267).symm.trans (by decide +kernel : numericMixedCheck b8267 = true), Bool.true_or]

private theorem pass8267 : (mixedCheck b8267 || distinguishes numericPairs b8267 || distinguishes area38Feature b8267) = true := by
  rw [baseline8267, Bool.true_or]

def b8268 : Bucket := ([5483, 393, 1490], [[7, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8268 : b8268.2.all (fun w => decide (numericShortKey w = b8268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8268 : (mixedCheck b8268 || distinguishes numericPairs b8268) = true := by
  rw [show mixedCheck b8268 = true from (numericMixedCheck_eq b8268).symm.trans (by decide +kernel : numericMixedCheck b8268 = true), Bool.true_or]

private theorem pass8268 : (mixedCheck b8268 || distinguishes numericPairs b8268 || distinguishes area38Feature b8268) = true := by
  rw [baseline8268, Bool.true_or]

def b8269 : Bucket := ([5484, 367, 1325], [[8, 7, 5, 4, 4, 4, 4, 1, 1]])

private theorem hs8269 : b8269.2.all (fun w => decide (numericShortKey w = b8269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8269 : (mixedCheck b8269 || distinguishes numericPairs b8269) = true := by
  rw [show mixedCheck b8269 = true from (numericMixedCheck_eq b8269).symm.trans (by decide +kernel : numericMixedCheck b8269 = true), Bool.true_or]

private theorem pass8269 : (mixedCheck b8269 || distinguishes numericPairs b8269 || distinguishes area38Feature b8269) = true := by
  rw [baseline8269, Bool.true_or]

def b8270 : Bucket := ([5484, 391, 1467], [[8, 7, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8270 : b8270.2.all (fun w => decide (numericShortKey w = b8270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8270 : (mixedCheck b8270 || distinguishes numericPairs b8270) = true := by
  rw [show mixedCheck b8270 = true from (numericMixedCheck_eq b8270).symm.trans (by decide +kernel : numericMixedCheck b8270 = true), Bool.true_or]

private theorem pass8270 : (mixedCheck b8270 || distinguishes numericPairs b8270 || distinguishes area38Feature b8270) = true := by
  rw [baseline8270, Bool.true_or]

def b8271 : Bucket := ([5484, 418, 1665], [[11, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8271 : b8271.2.all (fun w => decide (numericShortKey w = b8271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8271 : (mixedCheck b8271 || distinguishes numericPairs b8271) = true := by
  rw [show mixedCheck b8271 = true from (numericMixedCheck_eq b8271).symm.trans (by decide +kernel : numericMixedCheck b8271 = true), Bool.true_or]

private theorem pass8271 : (mixedCheck b8271 || distinguishes numericPairs b8271 || distinguishes area38Feature b8271) = true := by
  rw [baseline8271, Bool.true_or]

def b8272 : Bucket := ([5485, 384, 1439], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs8272 : b8272.2.all (fun w => decide (numericShortKey w = b8272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8272 : (mixedCheck b8272 || distinguishes numericPairs b8272) = true := by
  rw [show mixedCheck b8272 = true from (numericMixedCheck_eq b8272).symm.trans (by decide +kernel : numericMixedCheck b8272 = true), Bool.true_or]

private theorem pass8272 : (mixedCheck b8272 || distinguishes numericPairs b8272 || distinguishes area38Feature b8272) = true := by
  rw [baseline8272, Bool.true_or]

def b8273 : Bucket := ([5485, 405, 1541], [[8, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8273 : b8273.2.all (fun w => decide (numericShortKey w = b8273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8273 : (mixedCheck b8273 || distinguishes numericPairs b8273) = true := by
  rw [show mixedCheck b8273 = true from (numericMixedCheck_eq b8273).symm.trans (by decide +kernel : numericMixedCheck b8273 = true), Bool.true_or]

private theorem pass8273 : (mixedCheck b8273 || distinguishes numericPairs b8273 || distinguishes area38Feature b8273) = true := by
  rw [baseline8273, Bool.true_or]

def b8274 : Bucket := ([5486, 406, 1556], [[7, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8274 : b8274.2.all (fun w => decide (numericShortKey w = b8274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8274 : (mixedCheck b8274 || distinguishes numericPairs b8274) = true := by
  rw [show mixedCheck b8274 = true from (numericMixedCheck_eq b8274).symm.trans (by decide +kernel : numericMixedCheck b8274 = true), Bool.true_or]

private theorem pass8274 : (mixedCheck b8274 || distinguishes numericPairs b8274 || distinguishes area38Feature b8274) = true := by
  rw [baseline8274, Bool.true_or]

def b8275 : Bucket := ([5486, 409, 1588], [[9, 8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8275 : b8275.2.all (fun w => decide (numericShortKey w = b8275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8275 : (mixedCheck b8275 || distinguishes numericPairs b8275) = true := by
  rw [show mixedCheck b8275 = true from (numericMixedCheck_eq b8275).symm.trans (by decide +kernel : numericMixedCheck b8275 = true), Bool.true_or]

private theorem pass8275 : (mixedCheck b8275 || distinguishes numericPairs b8275 || distinguishes area38Feature b8275) = true := by
  rw [baseline8275, Bool.true_or]

def b8276 : Bucket := ([5486, 427, 1710], [[12, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8276 : b8276.2.all (fun w => decide (numericShortKey w = b8276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8276 : (mixedCheck b8276 || distinguishes numericPairs b8276) = true := by
  rw [show mixedCheck b8276 = true from (numericMixedCheck_eq b8276).symm.trans (by decide +kernel : numericMixedCheck b8276 = true), Bool.true_or]

private theorem pass8276 : (mixedCheck b8276 || distinguishes numericPairs b8276 || distinguishes area38Feature b8276) = true := by
  rw [baseline8276, Bool.true_or]

def b8277 : Bucket := ([5487, 411, 1610], [[11, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8277 : b8277.2.all (fun w => decide (numericShortKey w = b8277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8277 : (mixedCheck b8277 || distinguishes numericPairs b8277) = true := by
  rw [show mixedCheck b8277 = true from (numericMixedCheck_eq b8277).symm.trans (by decide +kernel : numericMixedCheck b8277 = true), Bool.true_or]

private theorem pass8277 : (mixedCheck b8277 || distinguishes numericPairs b8277 || distinguishes area38Feature b8277) = true := by
  rw [baseline8277, Bool.true_or]

def b8278 : Bucket := ([5487, 426, 1738], [[11, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8278 : b8278.2.all (fun w => decide (numericShortKey w = b8278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8278 : (mixedCheck b8278 || distinguishes numericPairs b8278) = true := by
  rw [show mixedCheck b8278 = true from (numericMixedCheck_eq b8278).symm.trans (by decide +kernel : numericMixedCheck b8278 = true), Bool.true_or]

private theorem pass8278 : (mixedCheck b8278 || distinguishes numericPairs b8278 || distinguishes area38Feature b8278) = true := by
  rw [baseline8278, Bool.true_or]

def b8279 : Bucket := ([5488, 377, 1395], [[8, 5, 5, 5, 5, 3, 2, 2, 2, 1]])

private theorem hs8279 : b8279.2.all (fun w => decide (numericShortKey w = b8279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8279 : (mixedCheck b8279 || distinguishes numericPairs b8279) = true := by
  rw [show mixedCheck b8279 = true from (numericMixedCheck_eq b8279).symm.trans (by decide +kernel : numericMixedCheck b8279 = true), Bool.true_or]

private theorem pass8279 : (mixedCheck b8279 || distinguishes numericPairs b8279 || distinguishes area38Feature b8279) = true := by
  rw [baseline8279, Bool.true_or]

def b8280 : Bucket := ([5488, 398, 1559], [[9, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8280 : b8280.2.all (fun w => decide (numericShortKey w = b8280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8280 : (mixedCheck b8280 || distinguishes numericPairs b8280) = true := by
  rw [show mixedCheck b8280 = true from (numericMixedCheck_eq b8280).symm.trans (by decide +kernel : numericMixedCheck b8280 = true), Bool.true_or]

private theorem pass8280 : (mixedCheck b8280 || distinguishes numericPairs b8280 || distinguishes area38Feature b8280) = true := by
  rw [baseline8280, Bool.true_or]

def b8281 : Bucket := ([5488, 411, 1608], [[9, 8, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8281 : b8281.2.all (fun w => decide (numericShortKey w = b8281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8281 : (mixedCheck b8281 || distinguishes numericPairs b8281) = true := by
  rw [show mixedCheck b8281 = true from (numericMixedCheck_eq b8281).symm.trans (by decide +kernel : numericMixedCheck b8281 = true), Bool.true_or]

private theorem pass8281 : (mixedCheck b8281 || distinguishes numericPairs b8281 || distinguishes area38Feature b8281) = true := by
  rw [baseline8281, Bool.true_or]

def b8282 : Bucket := ([5488, 411, 1628], [[9, 8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8282 : b8282.2.all (fun w => decide (numericShortKey w = b8282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8282 : (mixedCheck b8282 || distinguishes numericPairs b8282) = true := by
  rw [show mixedCheck b8282 = true from (numericMixedCheck_eq b8282).symm.trans (by decide +kernel : numericMixedCheck b8282 = true), Bool.true_or]

private theorem pass8282 : (mixedCheck b8282 || distinguishes numericPairs b8282 || distinguishes area38Feature b8282) = true := by
  rw [baseline8282, Bool.true_or]

def b8283 : Bucket := ([5489, 373, 1368], [[8, 8, 7, 6, 4, 2, 1, 1, 1]])

private theorem hs8283 : b8283.2.all (fun w => decide (numericShortKey w = b8283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8283 : (mixedCheck b8283 || distinguishes numericPairs b8283) = true := by
  rw [show mixedCheck b8283 = true from (numericMixedCheck_eq b8283).symm.trans (by decide +kernel : numericMixedCheck b8283 = true), Bool.true_or]

private theorem pass8283 : (mixedCheck b8283 || distinguishes numericPairs b8283 || distinguishes area38Feature b8283) = true := by
  rw [baseline8283, Bool.true_or]

def b8284 : Bucket := ([5489, 421, 1718], [[12, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8284 : b8284.2.all (fun w => decide (numericShortKey w = b8284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8284 : (mixedCheck b8284 || distinguishes numericPairs b8284) = true := by
  rw [show mixedCheck b8284 = true from (numericMixedCheck_eq b8284).symm.trans (by decide +kernel : numericMixedCheck b8284 = true), Bool.true_or]

private theorem pass8284 : (mixedCheck b8284 || distinguishes numericPairs b8284 || distinguishes area38Feature b8284) = true := by
  rw [baseline8284, Bool.true_or]

def b8285 : Bucket := ([5490, 384, 1439], [[7, 7, 4, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs8285 : b8285.2.all (fun w => decide (numericShortKey w = b8285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8285 : (mixedCheck b8285 || distinguishes numericPairs b8285) = true := by
  rw [show mixedCheck b8285 = true from (numericMixedCheck_eq b8285).symm.trans (by decide +kernel : numericMixedCheck b8285 = true), Bool.true_or]

private theorem pass8285 : (mixedCheck b8285 || distinguishes numericPairs b8285 || distinguishes area38Feature b8285) = true := by
  rw [baseline8285, Bool.true_or]

def b8286 : Bucket := ([5491, 408, 1624], [[9, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8286 : b8286.2.all (fun w => decide (numericShortKey w = b8286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8286 : (mixedCheck b8286 || distinguishes numericPairs b8286) = true := by
  rw [show mixedCheck b8286 = true from (numericMixedCheck_eq b8286).symm.trans (by decide +kernel : numericMixedCheck b8286 = true), Bool.true_or]

private theorem pass8286 : (mixedCheck b8286 || distinguishes numericPairs b8286 || distinguishes area38Feature b8286) = true := by
  rw [baseline8286, Bool.true_or]

def b8287 : Bucket := ([5493, 390, 1472], [[9, 8, 8, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8287 : b8287.2.all (fun w => decide (numericShortKey w = b8287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8287 : (mixedCheck b8287 || distinguishes numericPairs b8287) = true := by
  rw [show mixedCheck b8287 = true from (numericMixedCheck_eq b8287).symm.trans (by decide +kernel : numericMixedCheck b8287 = true), Bool.true_or]

private theorem pass8287 : (mixedCheck b8287 || distinguishes numericPairs b8287 || distinguishes area38Feature b8287) = true := by
  rw [baseline8287, Bool.true_or]

def b8288 : Bucket := ([5493, 396, 1484], [[7, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8288 : b8288.2.all (fun w => decide (numericShortKey w = b8288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8288 : (mixedCheck b8288 || distinguishes numericPairs b8288) = true := by
  rw [show mixedCheck b8288 = true from (numericMixedCheck_eq b8288).symm.trans (by decide +kernel : numericMixedCheck b8288 = true), Bool.true_or]

private theorem pass8288 : (mixedCheck b8288 || distinguishes numericPairs b8288 || distinguishes area38Feature b8288) = true := by
  rw [baseline8288, Bool.true_or]

def b8289 : Bucket := ([5493, 398, 1551], [[10, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs8289 : b8289.2.all (fun w => decide (numericShortKey w = b8289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8289 : (mixedCheck b8289 || distinguishes numericPairs b8289) = true := by
  rw [show mixedCheck b8289 = true from (numericMixedCheck_eq b8289).symm.trans (by decide +kernel : numericMixedCheck b8289 = true), Bool.true_or]

private theorem pass8289 : (mixedCheck b8289 || distinguishes numericPairs b8289 || distinguishes area38Feature b8289) = true := by
  rw [baseline8289, Bool.true_or]

def b8290 : Bucket := ([5493, 428, 1744], [[13, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8290 : b8290.2.all (fun w => decide (numericShortKey w = b8290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8290 : (mixedCheck b8290 || distinguishes numericPairs b8290) = true := by
  rw [show mixedCheck b8290 = true from (numericMixedCheck_eq b8290).symm.trans (by decide +kernel : numericMixedCheck b8290 = true), Bool.true_or]

private theorem pass8290 : (mixedCheck b8290 || distinguishes numericPairs b8290 || distinguishes area38Feature b8290) = true := by
  rw [baseline8290, Bool.true_or]

def b8291 : Bucket := ([5495, 395, 1497], [[7, 6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8291 : b8291.2.all (fun w => decide (numericShortKey w = b8291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8291 : (mixedCheck b8291 || distinguishes numericPairs b8291) = true := by
  rw [show mixedCheck b8291 = true from (numericMixedCheck_eq b8291).symm.trans (by decide +kernel : numericMixedCheck b8291 = true), Bool.true_or]

private theorem pass8291 : (mixedCheck b8291 || distinguishes numericPairs b8291 || distinguishes area38Feature b8291) = true := by
  rw [baseline8291, Bool.true_or]

def b8292 : Bucket := ([5495, 412, 1660], [[11, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8292 : b8292.2.all (fun w => decide (numericShortKey w = b8292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8292 : (mixedCheck b8292 || distinguishes numericPairs b8292) = true := by
  rw [show mixedCheck b8292 = true from (numericMixedCheck_eq b8292).symm.trans (by decide +kernel : numericMixedCheck b8292 = true), Bool.true_or]

private theorem pass8292 : (mixedCheck b8292 || distinguishes numericPairs b8292 || distinguishes area38Feature b8292) = true := by
  rw [baseline8292, Bool.true_or]

def b8293 : Bucket := ([5496, 374, 1385], [[8, 5, 5, 5, 5, 3, 3, 2, 1, 1]])

private theorem hs8293 : b8293.2.all (fun w => decide (numericShortKey w = b8293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8293 : (mixedCheck b8293 || distinguishes numericPairs b8293) = true := by
  rw [show mixedCheck b8293 = true from (numericMixedCheck_eq b8293).symm.trans (by decide +kernel : numericMixedCheck b8293 = true), Bool.true_or]

private theorem pass8293 : (mixedCheck b8293 || distinguishes numericPairs b8293 || distinguishes area38Feature b8293) = true := by
  rw [baseline8293, Bool.true_or]

def b8294 : Bucket := ([5496, 391, 1460], [[7, 7, 6, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs8294 : b8294.2.all (fun w => decide (numericShortKey w = b8294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8294 : (mixedCheck b8294 || distinguishes numericPairs b8294) = true := by
  rw [show mixedCheck b8294 = true from (numericMixedCheck_eq b8294).symm.trans (by decide +kernel : numericMixedCheck b8294 = true), Bool.true_or]

private theorem pass8294 : (mixedCheck b8294 || distinguishes numericPairs b8294 || distinguishes area38Feature b8294) = true := by
  rw [baseline8294, Bool.true_or]

def b8295 : Bucket := ([5496, 392, 1454], [[8, 6, 6, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8295 : b8295.2.all (fun w => decide (numericShortKey w = b8295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8295 : (mixedCheck b8295 || distinguishes numericPairs b8295) = true := by
  rw [show mixedCheck b8295 = true from (numericMixedCheck_eq b8295).symm.trans (by decide +kernel : numericMixedCheck b8295 = true), Bool.true_or]

private theorem pass8295 : (mixedCheck b8295 || distinguishes numericPairs b8295 || distinguishes area38Feature b8295) = true := by
  rw [baseline8295, Bool.true_or]

def b8296 : Bucket := ([5496, 399, 1558], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8296 : b8296.2.all (fun w => decide (numericShortKey w = b8296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8296 : (mixedCheck b8296 || distinguishes numericPairs b8296) = true := by
  rw [show mixedCheck b8296 = true from (numericMixedCheck_eq b8296).symm.trans (by decide +kernel : numericMixedCheck b8296 = true), Bool.true_or]

private theorem pass8296 : (mixedCheck b8296 || distinguishes numericPairs b8296 || distinguishes area38Feature b8296) = true := by
  rw [baseline8296, Bool.true_or]

def b8297 : Bucket := ([5497, 395, 1456], [[8, 7, 7, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8297 : b8297.2.all (fun w => decide (numericShortKey w = b8297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8297 : (mixedCheck b8297 || distinguishes numericPairs b8297) = true := by
  rw [show mixedCheck b8297 = true from (numericMixedCheck_eq b8297).symm.trans (by decide +kernel : numericMixedCheck b8297 = true), Bool.true_or]

private theorem pass8297 : (mixedCheck b8297 || distinguishes numericPairs b8297 || distinguishes area38Feature b8297) = true := by
  rw [baseline8297, Bool.true_or]

def b8298 : Bucket := ([5498, 381, 1413], [[8, 6, 5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs8298 : b8298.2.all (fun w => decide (numericShortKey w = b8298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8298 : (mixedCheck b8298 || distinguishes numericPairs b8298) = true := by
  rw [show mixedCheck b8298 = true from (numericMixedCheck_eq b8298).symm.trans (by decide +kernel : numericMixedCheck b8298 = true), Bool.true_or]

private theorem pass8298 : (mixedCheck b8298 || distinguishes numericPairs b8298 || distinguishes area38Feature b8298) = true := by
  rw [baseline8298, Bool.true_or]

def b8299 : Bucket := ([5499, 379, 1393], [[7, 5, 5, 5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs8299 : b8299.2.all (fun w => decide (numericShortKey w = b8299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8299 : (mixedCheck b8299 || distinguishes numericPairs b8299) = true := by
  rw [show mixedCheck b8299 = true from (numericMixedCheck_eq b8299).symm.trans (by decide +kernel : numericMixedCheck b8299 = true), Bool.true_or]

private theorem pass8299 : (mixedCheck b8299 || distinguishes numericPairs b8299 || distinguishes area38Feature b8299) = true := by
  rw [baseline8299, Bool.true_or]

def b8300 : Bucket := ([5499, 408, 1592], [[10, 7, 7, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8300 : b8300.2.all (fun w => decide (numericShortKey w = b8300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8300 : (mixedCheck b8300 || distinguishes numericPairs b8300) = true := by
  rw [show mixedCheck b8300 = true from (numericMixedCheck_eq b8300).symm.trans (by decide +kernel : numericMixedCheck b8300 = true), Bool.true_or]

private theorem pass8300 : (mixedCheck b8300 || distinguishes numericPairs b8300 || distinguishes area38Feature b8300) = true := by
  rw [baseline8300, Bool.true_or]

def b8301 : Bucket := ([5500, 414, 1631], [[9, 9, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8301 : b8301.2.all (fun w => decide (numericShortKey w = b8301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8301 : (mixedCheck b8301 || distinguishes numericPairs b8301) = true := by
  rw [show mixedCheck b8301 = true from (numericMixedCheck_eq b8301).symm.trans (by decide +kernel : numericMixedCheck b8301 = true), Bool.true_or]

private theorem pass8301 : (mixedCheck b8301 || distinguishes numericPairs b8301 || distinguishes area38Feature b8301) = true := by
  rw [baseline8301, Bool.true_or]

def b8302 : Bucket := ([5501, 398, 1517], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs8302 : b8302.2.all (fun w => decide (numericShortKey w = b8302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8302 : (mixedCheck b8302 || distinguishes numericPairs b8302) = true := by
  rw [show mixedCheck b8302 = true from (numericMixedCheck_eq b8302).symm.trans (by decide +kernel : numericMixedCheck b8302 = true), Bool.true_or]

private theorem pass8302 : (mixedCheck b8302 || distinguishes numericPairs b8302 || distinguishes area38Feature b8302) = true := by
  rw [baseline8302, Bool.true_or]

def b8303 : Bucket := ([5501, 415, 1639], [[9, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8303 : b8303.2.all (fun w => decide (numericShortKey w = b8303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8303 : (mixedCheck b8303 || distinguishes numericPairs b8303) = true := by
  rw [show mixedCheck b8303 = true from (numericMixedCheck_eq b8303).symm.trans (by decide +kernel : numericMixedCheck b8303 = true), Bool.true_or]

private theorem pass8303 : (mixedCheck b8303 || distinguishes numericPairs b8303 || distinguishes area38Feature b8303) = true := by
  rw [baseline8303, Bool.true_or]

def b8304 : Bucket := ([5502, 402, 1568], [[9, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8304 : b8304.2.all (fun w => decide (numericShortKey w = b8304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8304 : (mixedCheck b8304 || distinguishes numericPairs b8304) = true := by
  rw [show mixedCheck b8304 = true from (numericMixedCheck_eq b8304).symm.trans (by decide +kernel : numericMixedCheck b8304 = true), Bool.true_or]

private theorem pass8304 : (mixedCheck b8304 || distinguishes numericPairs b8304 || distinguishes area38Feature b8304) = true := by
  rw [baseline8304, Bool.true_or]

def b8305 : Bucket := ([5503, 372, 1364], [[7, 6, 5, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs8305 : b8305.2.all (fun w => decide (numericShortKey w = b8305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8305 : (mixedCheck b8305 || distinguishes numericPairs b8305) = true := by
  rw [show mixedCheck b8305 = true from (numericMixedCheck_eq b8305).symm.trans (by decide +kernel : numericMixedCheck b8305 = true), Bool.true_or]

private theorem pass8305 : (mixedCheck b8305 || distinguishes numericPairs b8305 || distinguishes area38Feature b8305) = true := by
  rw [baseline8305, Bool.true_or]

def b8306 : Bucket := ([5503, 377, 1372], [[8, 6, 6, 4, 3, 3, 3, 3, 2]])

private theorem hs8306 : b8306.2.all (fun w => decide (numericShortKey w = b8306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8306 : (mixedCheck b8306 || distinguishes numericPairs b8306) = true := by
  rw [show mixedCheck b8306 = true from (numericMixedCheck_eq b8306).symm.trans (by decide +kernel : numericMixedCheck b8306 = true), Bool.true_or]

private theorem pass8306 : (mixedCheck b8306 || distinguishes numericPairs b8306 || distinguishes area38Feature b8306) = true := by
  rw [baseline8306, Bool.true_or]

def b8307 : Bucket := ([5503, 406, 1603], [[8, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8307 : b8307.2.all (fun w => decide (numericShortKey w = b8307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8307 : (mixedCheck b8307 || distinguishes numericPairs b8307) = true := by
  rw [show mixedCheck b8307 = true from (numericMixedCheck_eq b8307).symm.trans (by decide +kernel : numericMixedCheck b8307 = true), Bool.true_or]

private theorem pass8307 : (mixedCheck b8307 || distinguishes numericPairs b8307 || distinguishes area38Feature b8307) = true := by
  rw [baseline8307, Bool.true_or]

def b8308 : Bucket := ([5503, 417, 1636], [[9, 9, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8308 : b8308.2.all (fun w => decide (numericShortKey w = b8308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8308 : (mixedCheck b8308 || distinguishes numericPairs b8308) = true := by
  rw [show mixedCheck b8308 = true from (numericMixedCheck_eq b8308).symm.trans (by decide +kernel : numericMixedCheck b8308 = true), Bool.true_or]

private theorem pass8308 : (mixedCheck b8308 || distinguishes numericPairs b8308 || distinguishes area38Feature b8308) = true := by
  rw [baseline8308, Bool.true_or]

def b8309 : Bucket := ([5504, 412, 1648], [[9, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8309 : b8309.2.all (fun w => decide (numericShortKey w = b8309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8309 : (mixedCheck b8309 || distinguishes numericPairs b8309) = true := by
  rw [show mixedCheck b8309 = true from (numericMixedCheck_eq b8309).symm.trans (by decide +kernel : numericMixedCheck b8309 = true), Bool.true_or]

private theorem pass8309 : (mixedCheck b8309 || distinguishes numericPairs b8309 || distinguishes area38Feature b8309) = true := by
  rw [baseline8309, Bool.true_or]

def b8310 : Bucket := ([5505, 383, 1440], [[9, 5, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs8310 : b8310.2.all (fun w => decide (numericShortKey w = b8310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8310 : (mixedCheck b8310 || distinguishes numericPairs b8310) = true := by
  rw [show mixedCheck b8310 = true from (numericMixedCheck_eq b8310).symm.trans (by decide +kernel : numericMixedCheck b8310 = true), Bool.true_or]

private theorem pass8310 : (mixedCheck b8310 || distinguishes numericPairs b8310 || distinguishes area38Feature b8310) = true := by
  rw [baseline8310, Bool.true_or]

def b8311 : Bucket := ([5505, 396, 1547], [[8, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8311 : b8311.2.all (fun w => decide (numericShortKey w = b8311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8311 : (mixedCheck b8311 || distinguishes numericPairs b8311) = true := by
  rw [show mixedCheck b8311 = true from (numericMixedCheck_eq b8311).symm.trans (by decide +kernel : numericMixedCheck b8311 = true), Bool.true_or]

private theorem pass8311 : (mixedCheck b8311 || distinguishes numericPairs b8311 || distinguishes area38Feature b8311) = true := by
  rw [baseline8311, Bool.true_or]

def b8312 : Bucket := ([5506, 387, 1460], [[7, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8312 : b8312.2.all (fun w => decide (numericShortKey w = b8312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8312 : (mixedCheck b8312 || distinguishes numericPairs b8312) = true := by
  rw [show mixedCheck b8312 = true from (numericMixedCheck_eq b8312).symm.trans (by decide +kernel : numericMixedCheck b8312 = true), Bool.true_or]

private theorem pass8312 : (mixedCheck b8312 || distinguishes numericPairs b8312 || distinguishes area38Feature b8312) = true := by
  rw [baseline8312, Bool.true_or]

def b8313 : Bucket := ([5506, 401, 1509], [[7, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8313 : b8313.2.all (fun w => decide (numericShortKey w = b8313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8313 : (mixedCheck b8313 || distinguishes numericPairs b8313) = true := by
  rw [show mixedCheck b8313 = true from (numericMixedCheck_eq b8313).symm.trans (by decide +kernel : numericMixedCheck b8313 = true), Bool.true_or]

private theorem pass8313 : (mixedCheck b8313 || distinguishes numericPairs b8313 || distinguishes area38Feature b8313) = true := by
  rw [baseline8313, Bool.true_or]

def b8314 : Bucket := ([5507, 373, 1383], [[9, 6, 6, 6, 4, 4, 1, 1, 1]])

private theorem hs8314 : b8314.2.all (fun w => decide (numericShortKey w = b8314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8314 : (mixedCheck b8314 || distinguishes numericPairs b8314) = true := by
  rw [show mixedCheck b8314 = true from (numericMixedCheck_eq b8314).symm.trans (by decide +kernel : numericMixedCheck b8314 = true), Bool.true_or]

private theorem pass8314 : (mixedCheck b8314 || distinguishes numericPairs b8314 || distinguishes area38Feature b8314) = true := by
  rw [baseline8314, Bool.true_or]

def b8315 : Bucket := ([5507, 411, 1640], [[11, 8, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8315 : b8315.2.all (fun w => decide (numericShortKey w = b8315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8315 : (mixedCheck b8315 || distinguishes numericPairs b8315) = true := by
  rw [show mixedCheck b8315 = true from (numericMixedCheck_eq b8315).symm.trans (by decide +kernel : numericMixedCheck b8315 = true), Bool.true_or]

private theorem pass8315 : (mixedCheck b8315 || distinguishes numericPairs b8315 || distinguishes area38Feature b8315) = true := by
  rw [baseline8315, Bool.true_or]

def b8316 : Bucket := ([5507, 412, 1652], [[11, 8, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8316 : b8316.2.all (fun w => decide (numericShortKey w = b8316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8316 : (mixedCheck b8316 || distinguishes numericPairs b8316) = true := by
  rw [show mixedCheck b8316 = true from (numericMixedCheck_eq b8316).symm.trans (by decide +kernel : numericMixedCheck b8316 = true), Bool.true_or]

private theorem pass8316 : (mixedCheck b8316 || distinguishes numericPairs b8316 || distinguishes area38Feature b8316) = true := by
  rw [baseline8316, Bool.true_or]

def b8317 : Bucket := ([5507, 422, 1697], [[10, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8317 : b8317.2.all (fun w => decide (numericShortKey w = b8317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8317 : (mixedCheck b8317 || distinguishes numericPairs b8317) = true := by
  rw [show mixedCheck b8317 = true from (numericMixedCheck_eq b8317).symm.trans (by decide +kernel : numericMixedCheck b8317 = true), Bool.true_or]

private theorem pass8317 : (mixedCheck b8317 || distinguishes numericPairs b8317 || distinguishes area38Feature b8317) = true := by
  rw [baseline8317, Bool.true_or]

def b8318 : Bucket := ([5507, 424, 1697], [[11, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8318 : b8318.2.all (fun w => decide (numericShortKey w = b8318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8318 : (mixedCheck b8318 || distinguishes numericPairs b8318) = true := by
  rw [show mixedCheck b8318 = true from (numericMixedCheck_eq b8318).symm.trans (by decide +kernel : numericMixedCheck b8318 = true), Bool.true_or]

private theorem pass8318 : (mixedCheck b8318 || distinguishes numericPairs b8318 || distinguishes area38Feature b8318) = true := by
  rw [baseline8318, Bool.true_or]

def b8319 : Bucket := ([5507, 429, 1725], [[12, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8319 : b8319.2.all (fun w => decide (numericShortKey w = b8319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8319 : (mixedCheck b8319 || distinguishes numericPairs b8319) = true := by
  rw [show mixedCheck b8319 = true from (numericMixedCheck_eq b8319).symm.trans (by decide +kernel : numericMixedCheck b8319 = true), Bool.true_or]

private theorem pass8319 : (mixedCheck b8319 || distinguishes numericPairs b8319 || distinguishes area38Feature b8319) = true := by
  rw [baseline8319, Bool.true_or]

def chunk64 : List Bucket := [b8192, b8193, b8194, b8195, b8196, b8197, b8198, b8199, b8200, b8201, b8202, b8203, b8204, b8205, b8206, b8207, b8208, b8209, b8210, b8211, b8212, b8213, b8214, b8215, b8216, b8217, b8218, b8219, b8220, b8221, b8222, b8223, b8224, b8225, b8226, b8227, b8228, b8229, b8230, b8231, b8232, b8233, b8234, b8235, b8236, b8237, b8238, b8239, b8240, b8241, b8242, b8243, b8244, b8245, b8246, b8247, b8248, b8249, b8250, b8251, b8252, b8253, b8254, b8255, b8256, b8257, b8258, b8259, b8260, b8261, b8262, b8263, b8264, b8265, b8266, b8267, b8268, b8269, b8270, b8271, b8272, b8273, b8274, b8275, b8276, b8277, b8278, b8279, b8280, b8281, b8282, b8283, b8284, b8285, b8286, b8287, b8288, b8289, b8290, b8291, b8292, b8293, b8294, b8295, b8296, b8297, b8298, b8299, b8300, b8301, b8302, b8303, b8304, b8305, b8306, b8307, b8308, b8309, b8310, b8311, b8312, b8313, b8314, b8315, b8316, b8317, b8318, b8319]

theorem chunk64_checks : chunk64.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk64, List.all_cons, List.all_nil, Bool.true_and, pass8192, pass8193, pass8194, pass8195, pass8196, pass8197, pass8198, pass8199, pass8200, pass8201, pass8202, pass8203, pass8204, pass8205, pass8206, pass8207, pass8208, pass8209, pass8210, pass8211, pass8212, pass8213, pass8214, pass8215, pass8216, pass8217, pass8218, pass8219, pass8220, pass8221, pass8222, pass8223, pass8224, pass8225, pass8226, pass8227, pass8228, pass8229, pass8230, pass8231, pass8232, pass8233, pass8234, pass8235, pass8236, pass8237, pass8238, pass8239, pass8240, pass8241, pass8242, pass8243, pass8244, pass8245, pass8246, pass8247, pass8248, pass8249, pass8250, pass8251, pass8252, pass8253, pass8254, pass8255, pass8256, pass8257, pass8258, pass8259, pass8260, pass8261, pass8262, pass8263, pass8264, pass8265, pass8266, pass8267, pass8268, pass8269, pass8270, pass8271, pass8272, pass8273, pass8274, pass8275, pass8276, pass8277, pass8278, pass8279, pass8280, pass8281, pass8282, pass8283, pass8284, pass8285, pass8286, pass8287, pass8288, pass8289, pass8290, pass8291, pass8292, pass8293, pass8294, pass8295, pass8296, pass8297, pass8298, pass8299, pass8300, pass8301, pass8302, pass8303, pass8304, pass8305, pass8306, pass8307, pass8308, pass8309, pass8310, pass8311, pass8312, pass8313, pass8314, pass8315, pass8316, pass8317, pass8318, pass8319]

theorem chunk64_keys : chunk64.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk64, List.all_cons, List.all_nil, Bool.true_and, hs8192, hs8193, hs8194, hs8195, hs8196, hs8197, hs8198, hs8199, hs8200, hs8201, hs8202, hs8203, hs8204, hs8205, hs8206, hs8207, hs8208, hs8209, hs8210, hs8211, hs8212, hs8213, hs8214, hs8215, hs8216, hs8217, hs8218, hs8219, hs8220, hs8221, hs8222, hs8223, hs8224, hs8225, hs8226, hs8227, hs8228, hs8229, hs8230, hs8231, hs8232, hs8233, hs8234, hs8235, hs8236, hs8237, hs8238, hs8239, hs8240, hs8241, hs8242, hs8243, hs8244, hs8245, hs8246, hs8247, hs8248, hs8249, hs8250, hs8251, hs8252, hs8253, hs8254, hs8255, hs8256, hs8257, hs8258, hs8259, hs8260, hs8261, hs8262, hs8263, hs8264, hs8265, hs8266, hs8267, hs8268, hs8269, hs8270, hs8271, hs8272, hs8273, hs8274, hs8275, hs8276, hs8277, hs8278, hs8279, hs8280, hs8281, hs8282, hs8283, hs8284, hs8285, hs8286, hs8287, hs8288, hs8289, hs8290, hs8291, hs8292, hs8293, hs8294, hs8295, hs8296, hs8297, hs8298, hs8299, hs8300, hs8301, hs8302, hs8303, hs8304, hs8305, hs8306, hs8307, hs8308, hs8309, hs8310, hs8311, hs8312, hs8313, hs8314, hs8315, hs8316, hs8317, hs8318, hs8319]

end AllDiagrams.NumericCompact38
