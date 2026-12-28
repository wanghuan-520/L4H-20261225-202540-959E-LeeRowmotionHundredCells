import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7168 : Bucket := ([4855, 366, 1316], [[8, 8, 8, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7168 : b7168.2.all (fun w => decide (numericShortKey w = b7168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7168 : (mixedCheck b7168 || distinguishes numericPairs b7168) = true := by
  rw [show mixedCheck b7168 = true from (numericMixedCheck_eq b7168).symm.trans (by decide +kernel : numericMixedCheck b7168 = true), Bool.true_or]

private theorem pass7168 : (mixedCheck b7168 || distinguishes numericPairs b7168 || distinguishes (singletonReturnSignature [32]) b7168) = true := by
  rw [baseline7168, Bool.true_or]

def b7169 : Bucket := ([4855, 391, 1457], [[8, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7169 : b7169.2.all (fun w => decide (numericShortKey w = b7169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7169 : (mixedCheck b7169 || distinguishes numericPairs b7169) = true := by
  rw [show mixedCheck b7169 = true from (numericMixedCheck_eq b7169).symm.trans (by decide +kernel : numericMixedCheck b7169 = true), Bool.true_or]

private theorem pass7169 : (mixedCheck b7169 || distinguishes numericPairs b7169 || distinguishes (singletonReturnSignature [32]) b7169) = true := by
  rw [baseline7169, Bool.true_or]

def b7170 : Bucket := ([4856, 382, 1436], [[10, 7, 3, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7170 : b7170.2.all (fun w => decide (numericShortKey w = b7170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7170 : (mixedCheck b7170 || distinguishes numericPairs b7170) = true := by
  rw [show mixedCheck b7170 = true from (numericMixedCheck_eq b7170).symm.trans (by decide +kernel : numericMixedCheck b7170 = true), Bool.true_or]

private theorem pass7170 : (mixedCheck b7170 || distinguishes numericPairs b7170 || distinguishes (singletonReturnSignature [32]) b7170) = true := by
  rw [baseline7170, Bool.true_or]

def b7171 : Bucket := ([4856, 393, 1519], [[10, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7171 : b7171.2.all (fun w => decide (numericShortKey w = b7171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7171 : (mixedCheck b7171 || distinguishes numericPairs b7171) = true := by
  rw [show mixedCheck b7171 = true from (numericMixedCheck_eq b7171).symm.trans (by decide +kernel : numericMixedCheck b7171 = true), Bool.true_or]

private theorem pass7171 : (mixedCheck b7171 || distinguishes numericPairs b7171 || distinguishes (singletonReturnSignature [32]) b7171) = true := by
  rw [baseline7171, Bool.true_or]

def b7172 : Bucket := ([4857, 387, 1430], [[7, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7172 : b7172.2.all (fun w => decide (numericShortKey w = b7172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7172 : (mixedCheck b7172 || distinguishes numericPairs b7172) = true := by
  rw [show mixedCheck b7172 = true from (numericMixedCheck_eq b7172).symm.trans (by decide +kernel : numericMixedCheck b7172 = true), Bool.true_or]

private theorem pass7172 : (mixedCheck b7172 || distinguishes numericPairs b7172 || distinguishes (singletonReturnSignature [32]) b7172) = true := by
  rw [baseline7172, Bool.true_or]

def b7173 : Bucket := ([4857, 389, 1475], [[9, 9, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7173 : b7173.2.all (fun w => decide (numericShortKey w = b7173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7173 : (mixedCheck b7173 || distinguishes numericPairs b7173) = true := by
  rw [show mixedCheck b7173 = true from (numericMixedCheck_eq b7173).symm.trans (by decide +kernel : numericMixedCheck b7173 = true), Bool.true_or]

private theorem pass7173 : (mixedCheck b7173 || distinguishes numericPairs b7173 || distinguishes (singletonReturnSignature [32]) b7173) = true := by
  rw [baseline7173, Bool.true_or]

def b7174 : Bucket := ([4859, 386, 1495], [[9, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7174 : b7174.2.all (fun w => decide (numericShortKey w = b7174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7174 : (mixedCheck b7174 || distinguishes numericPairs b7174) = true := by
  rw [show mixedCheck b7174 = true from (numericMixedCheck_eq b7174).symm.trans (by decide +kernel : numericMixedCheck b7174 = true), Bool.true_or]

private theorem pass7174 : (mixedCheck b7174 || distinguishes numericPairs b7174 || distinguishes (singletonReturnSignature [32]) b7174) = true := by
  rw [baseline7174, Bool.true_or]

def b7175 : Bucket := ([4859, 392, 1485], [[10, 9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7175 : b7175.2.all (fun w => decide (numericShortKey w = b7175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7175 : (mixedCheck b7175 || distinguishes numericPairs b7175) = true := by
  rw [show mixedCheck b7175 = true from (numericMixedCheck_eq b7175).symm.trans (by decide +kernel : numericMixedCheck b7175 = true), Bool.true_or]

private theorem pass7175 : (mixedCheck b7175 || distinguishes numericPairs b7175 || distinguishes (singletonReturnSignature [32]) b7175) = true := by
  rw [baseline7175, Bool.true_or]

def b7176 : Bucket := ([4859, 395, 1495], [[9, 9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7176 : b7176.2.all (fun w => decide (numericShortKey w = b7176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7176 : (mixedCheck b7176 || distinguishes numericPairs b7176) = true := by
  rw [show mixedCheck b7176 = true from (numericMixedCheck_eq b7176).symm.trans (by decide +kernel : numericMixedCheck b7176 = true), Bool.true_or]

private theorem pass7176 : (mixedCheck b7176 || distinguishes numericPairs b7176 || distinguishes (singletonReturnSignature [32]) b7176) = true := by
  rw [baseline7176, Bool.true_or]

def b7177 : Bucket := ([4860, 375, 1385], [[9, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7177 : b7177.2.all (fun w => decide (numericShortKey w = b7177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7177 : (mixedCheck b7177 || distinguishes numericPairs b7177) = true := by
  rw [show mixedCheck b7177 = true from (numericMixedCheck_eq b7177).symm.trans (by decide +kernel : numericMixedCheck b7177 = true), Bool.true_or]

private theorem pass7177 : (mixedCheck b7177 || distinguishes numericPairs b7177 || distinguishes (singletonReturnSignature [32]) b7177) = true := by
  rw [baseline7177, Bool.true_or]

def b7178 : Bucket := ([4860, 376, 1429], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7178 : b7178.2.all (fun w => decide (numericShortKey w = b7178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7178 : (mixedCheck b7178 || distinguishes numericPairs b7178) = true := by
  rw [show mixedCheck b7178 = true from (numericMixedCheck_eq b7178).symm.trans (by decide +kernel : numericMixedCheck b7178 = true), Bool.true_or]

private theorem pass7178 : (mixedCheck b7178 || distinguishes numericPairs b7178 || distinguishes (singletonReturnSignature [32]) b7178) = true := by
  rw [baseline7178, Bool.true_or]

def b7179 : Bucket := ([4860, 385, 1444], [[9, 8, 6, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7179 : b7179.2.all (fun w => decide (numericShortKey w = b7179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7179 : (mixedCheck b7179 || distinguishes numericPairs b7179) = true := by
  rw [show mixedCheck b7179 = true from (numericMixedCheck_eq b7179).symm.trans (by decide +kernel : numericMixedCheck b7179 = true), Bool.true_or]

private theorem pass7179 : (mixedCheck b7179 || distinguishes numericPairs b7179 || distinguishes (singletonReturnSignature [32]) b7179) = true := by
  rw [baseline7179, Bool.true_or]

def b7180 : Bucket := ([4860, 387, 1432], [[8, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7180 : b7180.2.all (fun w => decide (numericShortKey w = b7180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7180 : (mixedCheck b7180 || distinguishes numericPairs b7180) = true := by
  rw [show mixedCheck b7180 = true from (numericMixedCheck_eq b7180).symm.trans (by decide +kernel : numericMixedCheck b7180 = true), Bool.true_or]

private theorem pass7180 : (mixedCheck b7180 || distinguishes numericPairs b7180 || distinguishes (singletonReturnSignature [32]) b7180) = true := by
  rw [baseline7180, Bool.true_or]

def b7181 : Bucket := ([4860, 393, 1523], [[10, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7181 : b7181.2.all (fun w => decide (numericShortKey w = b7181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7181 : (mixedCheck b7181 || distinguishes numericPairs b7181) = true := by
  rw [show mixedCheck b7181 = true from (numericMixedCheck_eq b7181).symm.trans (by decide +kernel : numericMixedCheck b7181 = true), Bool.true_or]

private theorem pass7181 : (mixedCheck b7181 || distinguishes numericPairs b7181 || distinguishes (singletonReturnSignature [32]) b7181) = true := by
  rw [baseline7181, Bool.true_or]

def b7182 : Bucket := ([4861, 363, 1324], [[9, 8, 7, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs7182 : b7182.2.all (fun w => decide (numericShortKey w = b7182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7182 : (mixedCheck b7182 || distinguishes numericPairs b7182) = true := by
  rw [show mixedCheck b7182 = true from (numericMixedCheck_eq b7182).symm.trans (by decide +kernel : numericMixedCheck b7182 = true), Bool.true_or]

private theorem pass7182 : (mixedCheck b7182 || distinguishes numericPairs b7182 || distinguishes (singletonReturnSignature [32]) b7182) = true := by
  rw [baseline7182, Bool.true_or]

def b7183 : Bucket := ([4863, 405, 1578], [[12, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7183 : b7183.2.all (fun w => decide (numericShortKey w = b7183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7183 : (mixedCheck b7183 || distinguishes numericPairs b7183) = true := by
  rw [show mixedCheck b7183 = true from (numericMixedCheck_eq b7183).symm.trans (by decide +kernel : numericMixedCheck b7183 = true), Bool.true_or]

private theorem pass7183 : (mixedCheck b7183 || distinguishes numericPairs b7183 || distinguishes (singletonReturnSignature [32]) b7183) = true := by
  rw [baseline7183, Bool.true_or]

def b7184 : Bucket := ([4864, 381, 1440], [[10, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7184 : b7184.2.all (fun w => decide (numericShortKey w = b7184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7184 : (mixedCheck b7184 || distinguishes numericPairs b7184) = true := by
  rw [show mixedCheck b7184 = true from (numericMixedCheck_eq b7184).symm.trans (by decide +kernel : numericMixedCheck b7184 = true), Bool.true_or]

private theorem pass7184 : (mixedCheck b7184 || distinguishes numericPairs b7184 || distinguishes (singletonReturnSignature [32]) b7184) = true := by
  rw [baseline7184, Bool.true_or]

def b7185 : Bucket := ([4864, 386, 1470], [[9, 8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7185 : b7185.2.all (fun w => decide (numericShortKey w = b7185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7185 : (mixedCheck b7185 || distinguishes numericPairs b7185) = true := by
  rw [show mixedCheck b7185 = true from (numericMixedCheck_eq b7185).symm.trans (by decide +kernel : numericMixedCheck b7185 = true), Bool.true_or]

private theorem pass7185 : (mixedCheck b7185 || distinguishes numericPairs b7185 || distinguishes (singletonReturnSignature [32]) b7185) = true := by
  rw [baseline7185, Bool.true_or]

def b7186 : Bucket := ([4864, 400, 1540], [[10, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7186 : b7186.2.all (fun w => decide (numericShortKey w = b7186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7186 : (mixedCheck b7186 || distinguishes numericPairs b7186) = true := by
  rw [show mixedCheck b7186 = true from (numericMixedCheck_eq b7186).symm.trans (by decide +kernel : numericMixedCheck b7186 = true), Bool.true_or]

private theorem pass7186 : (mixedCheck b7186 || distinguishes numericPairs b7186 || distinguishes (singletonReturnSignature [32]) b7186) = true := by
  rw [baseline7186, Bool.true_or]

def b7187 : Bucket := ([4865, 366, 1350], [[9, 8, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs7187 : b7187.2.all (fun w => decide (numericShortKey w = b7187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7187 : (mixedCheck b7187 || distinguishes numericPairs b7187) = true := by
  rw [show mixedCheck b7187 = true from (numericMixedCheck_eq b7187).symm.trans (by decide +kernel : numericMixedCheck b7187 = true), Bool.true_or]

private theorem pass7187 : (mixedCheck b7187 || distinguishes numericPairs b7187 || distinguishes (singletonReturnSignature [32]) b7187) = true := by
  rw [baseline7187, Bool.true_or]

def b7188 : Bucket := ([4865, 387, 1465], [[8, 8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7188 : b7188.2.all (fun w => decide (numericShortKey w = b7188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7188 : (mixedCheck b7188 || distinguishes numericPairs b7188) = true := by
  rw [show mixedCheck b7188 = true from (numericMixedCheck_eq b7188).symm.trans (by decide +kernel : numericMixedCheck b7188 = true), Bool.true_or]

private theorem pass7188 : (mixedCheck b7188 || distinguishes numericPairs b7188 || distinguishes (singletonReturnSignature [32]) b7188) = true := by
  rw [baseline7188, Bool.true_or]

def b7189 : Bucket := ([4865, 396, 1561], [[11, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7189 : b7189.2.all (fun w => decide (numericShortKey w = b7189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7189 : (mixedCheck b7189 || distinguishes numericPairs b7189) = true := by
  rw [show mixedCheck b7189 = true from (numericMixedCheck_eq b7189).symm.trans (by decide +kernel : numericMixedCheck b7189 = true), Bool.true_or]

private theorem pass7189 : (mixedCheck b7189 || distinguishes numericPairs b7189 || distinguishes (singletonReturnSignature [32]) b7189) = true := by
  rw [baseline7189, Bool.true_or]

def b7190 : Bucket := ([4865, 400, 1553], [[12, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7190 : b7190.2.all (fun w => decide (numericShortKey w = b7190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7190 : (mixedCheck b7190 || distinguishes numericPairs b7190) = true := by
  rw [show mixedCheck b7190 = true from (numericMixedCheck_eq b7190).symm.trans (by decide +kernel : numericMixedCheck b7190 = true), Bool.true_or]

private theorem pass7190 : (mixedCheck b7190 || distinguishes numericPairs b7190 || distinguishes (singletonReturnSignature [32]) b7190) = true := by
  rw [baseline7190, Bool.true_or]

def b7191 : Bucket := ([4865, 404, 1606], [[12, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7191 : b7191.2.all (fun w => decide (numericShortKey w = b7191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7191 : (mixedCheck b7191 || distinguishes numericPairs b7191) = true := by
  rw [show mixedCheck b7191 = true from (numericMixedCheck_eq b7191).symm.trans (by decide +kernel : numericMixedCheck b7191 = true), Bool.true_or]

private theorem pass7191 : (mixedCheck b7191 || distinguishes numericPairs b7191 || distinguishes (singletonReturnSignature [32]) b7191) = true := by
  rw [baseline7191, Bool.true_or]

def b7192 : Bucket := ([4866, 368, 1352], [[7, 7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs7192 : b7192.2.all (fun w => decide (numericShortKey w = b7192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7192 : (mixedCheck b7192 || distinguishes numericPairs b7192) = true := by
  rw [show mixedCheck b7192 = true from (numericMixedCheck_eq b7192).symm.trans (by decide +kernel : numericMixedCheck b7192 = true), Bool.true_or]

private theorem pass7192 : (mixedCheck b7192 || distinguishes numericPairs b7192 || distinguishes (singletonReturnSignature [32]) b7192) = true := by
  rw [baseline7192, Bool.true_or]

def b7193 : Bucket := ([4866, 395, 1529], [[9, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7193 : b7193.2.all (fun w => decide (numericShortKey w = b7193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7193 : (mixedCheck b7193 || distinguishes numericPairs b7193) = true := by
  rw [show mixedCheck b7193 = true from (numericMixedCheck_eq b7193).symm.trans (by decide +kernel : numericMixedCheck b7193 = true), Bool.true_or]

private theorem pass7193 : (mixedCheck b7193 || distinguishes numericPairs b7193 || distinguishes (singletonReturnSignature [32]) b7193) = true := by
  rw [baseline7193, Bool.true_or]

def b7194 : Bucket := ([4866, 404, 1588], [[11, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7194 : b7194.2.all (fun w => decide (numericShortKey w = b7194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7194 : (mixedCheck b7194 || distinguishes numericPairs b7194) = true := by
  rw [show mixedCheck b7194 = true from (numericMixedCheck_eq b7194).symm.trans (by decide +kernel : numericMixedCheck b7194 = true), Bool.true_or]

private theorem pass7194 : (mixedCheck b7194 || distinguishes numericPairs b7194 || distinguishes (singletonReturnSignature [32]) b7194) = true := by
  rw [baseline7194, Bool.true_or]

def b7195 : Bucket := ([4867, 353, 1251], [[8, 7, 7, 6, 3, 3, 1, 1, 1]])

private theorem hs7195 : b7195.2.all (fun w => decide (numericShortKey w = b7195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7195 : (mixedCheck b7195 || distinguishes numericPairs b7195) = true := by
  rw [show mixedCheck b7195 = true from (numericMixedCheck_eq b7195).symm.trans (by decide +kernel : numericMixedCheck b7195 = true), Bool.true_or]

private theorem pass7195 : (mixedCheck b7195 || distinguishes numericPairs b7195 || distinguishes (singletonReturnSignature [32]) b7195) = true := by
  rw [baseline7195, Bool.true_or]

def b7196 : Bucket := ([4869, 376, 1425], [[9, 6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7196 : b7196.2.all (fun w => decide (numericShortKey w = b7196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7196 : (mixedCheck b7196 || distinguishes numericPairs b7196) = true := by
  rw [show mixedCheck b7196 = true from (numericMixedCheck_eq b7196).symm.trans (by decide +kernel : numericMixedCheck b7196 = true), Bool.true_or]

private theorem pass7196 : (mixedCheck b7196 || distinguishes numericPairs b7196 || distinguishes (singletonReturnSignature [32]) b7196) = true := by
  rw [baseline7196, Bool.true_or]

def b7197 : Bucket := ([4870, 360, 1280], [[7, 7, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs7197 : b7197.2.all (fun w => decide (numericShortKey w = b7197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7197 : (mixedCheck b7197 || distinguishes numericPairs b7197) = true := by
  rw [show mixedCheck b7197 = true from (numericMixedCheck_eq b7197).symm.trans (by decide +kernel : numericMixedCheck b7197 = true), Bool.true_or]

private theorem pass7197 : (mixedCheck b7197 || distinguishes numericPairs b7197 || distinguishes (singletonReturnSignature [32]) b7197) = true := by
  rw [baseline7197, Bool.true_or]

def b7198 : Bucket := ([4870, 379, 1418], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7198 : b7198.2.all (fun w => decide (numericShortKey w = b7198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7198 : (mixedCheck b7198 || distinguishes numericPairs b7198) = true := by
  rw [show mixedCheck b7198 = true from (numericMixedCheck_eq b7198).symm.trans (by decide +kernel : numericMixedCheck b7198 = true), Bool.true_or]

private theorem pass7198 : (mixedCheck b7198 || distinguishes numericPairs b7198 || distinguishes (singletonReturnSignature [32]) b7198) = true := by
  rw [baseline7198, Bool.true_or]

def b7199 : Bucket := ([4870, 381, 1429], [[10, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs7199 : b7199.2.all (fun w => decide (numericShortKey w = b7199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7199 : (mixedCheck b7199 || distinguishes numericPairs b7199) = true := by
  rw [show mixedCheck b7199 = true from (numericMixedCheck_eq b7199).symm.trans (by decide +kernel : numericMixedCheck b7199 = true), Bool.true_or]

private theorem pass7199 : (mixedCheck b7199 || distinguishes numericPairs b7199 || distinguishes (singletonReturnSignature [32]) b7199) = true := by
  rw [baseline7199, Bool.true_or]

def b7200 : Bucket := ([4870, 393, 1474], [[9, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7200 : b7200.2.all (fun w => decide (numericShortKey w = b7200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7200 : (mixedCheck b7200 || distinguishes numericPairs b7200) = true := by
  rw [show mixedCheck b7200 = true from (numericMixedCheck_eq b7200).symm.trans (by decide +kernel : numericMixedCheck b7200 = true), Bool.true_or]

private theorem pass7200 : (mixedCheck b7200 || distinguishes numericPairs b7200 || distinguishes (singletonReturnSignature [32]) b7200) = true := by
  rw [baseline7200, Bool.true_or]

def b7201 : Bucket := ([4871, 378, 1401], [[8, 8, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7201 : b7201.2.all (fun w => decide (numericShortKey w = b7201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7201 : (mixedCheck b7201 || distinguishes numericPairs b7201) = true := by
  rw [show mixedCheck b7201 = true from (numericMixedCheck_eq b7201).symm.trans (by decide +kernel : numericMixedCheck b7201 = true), Bool.true_or]

private theorem pass7201 : (mixedCheck b7201 || distinguishes numericPairs b7201 || distinguishes (singletonReturnSignature [32]) b7201) = true := by
  rw [baseline7201, Bool.true_or]

def b7202 : Bucket := ([4871, 396, 1498], [[10, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7202 : b7202.2.all (fun w => decide (numericShortKey w = b7202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7202 : (mixedCheck b7202 || distinguishes numericPairs b7202) = true := by
  rw [show mixedCheck b7202 = true from (numericMixedCheck_eq b7202).symm.trans (by decide +kernel : numericMixedCheck b7202 = true), Bool.true_or]

private theorem pass7202 : (mixedCheck b7202 || distinguishes numericPairs b7202 || distinguishes (singletonReturnSignature [32]) b7202) = true := by
  rw [baseline7202, Bool.true_or]

def b7203 : Bucket := ([4871, 396, 1556], [[12, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7203 : b7203.2.all (fun w => decide (numericShortKey w = b7203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7203 : (mixedCheck b7203 || distinguishes numericPairs b7203) = true := by
  rw [show mixedCheck b7203 = true from (numericMixedCheck_eq b7203).symm.trans (by decide +kernel : numericMixedCheck b7203 = true), Bool.true_or]

private theorem pass7203 : (mixedCheck b7203 || distinguishes numericPairs b7203 || distinguishes (singletonReturnSignature [32]) b7203) = true := by
  rw [baseline7203, Bool.true_or]

def b7204 : Bucket := ([4872, 363, 1314], [[6, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7204 : b7204.2.all (fun w => decide (numericShortKey w = b7204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7204 : (mixedCheck b7204 || distinguishes numericPairs b7204) = true := by
  rw [show mixedCheck b7204 = true from (numericMixedCheck_eq b7204).symm.trans (by decide +kernel : numericMixedCheck b7204 = true), Bool.true_or]

private theorem pass7204 : (mixedCheck b7204 || distinguishes numericPairs b7204 || distinguishes (singletonReturnSignature [32]) b7204) = true := by
  rw [baseline7204, Bool.true_or]

def b7205 : Bucket := ([4873, 358, 1299], [[9, 5, 5, 5, 5, 3, 2, 2, 1], [9, 8, 6, 5, 5, 1, 1, 1, 1]])

private theorem hs7205 : b7205.2.all (fun w => decide (numericShortKey w = b7205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7205 : (mixedCheck b7205 || distinguishes numericPairs b7205) = true := by
  rw [show mixedCheck b7205 = true from (numericMixedCheck_eq b7205).symm.trans (by decide +kernel : numericMixedCheck b7205 = true), Bool.true_or]

private theorem pass7205 : (mixedCheck b7205 || distinguishes numericPairs b7205 || distinguishes (singletonReturnSignature [32]) b7205) = true := by
  rw [baseline7205, Bool.true_or]

def b7206 : Bucket := ([4873, 374, 1376], [[8, 7, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7206 : b7206.2.all (fun w => decide (numericShortKey w = b7206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7206 : (mixedCheck b7206 || distinguishes numericPairs b7206) = true := by
  rw [show mixedCheck b7206 = true from (numericMixedCheck_eq b7206).symm.trans (by decide +kernel : numericMixedCheck b7206 = true), Bool.true_or]

private theorem pass7206 : (mixedCheck b7206 || distinguishes numericPairs b7206 || distinguishes (singletonReturnSignature [32]) b7206) = true := by
  rw [baseline7206, Bool.true_or]

def b7207 : Bucket := ([4873, 379, 1390], [[7, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7207 : b7207.2.all (fun w => decide (numericShortKey w = b7207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7207 : (mixedCheck b7207 || distinguishes numericPairs b7207) = true := by
  rw [show mixedCheck b7207 = true from (numericMixedCheck_eq b7207).symm.trans (by decide +kernel : numericMixedCheck b7207 = true), Bool.true_or]

private theorem pass7207 : (mixedCheck b7207 || distinguishes numericPairs b7207 || distinguishes (singletonReturnSignature [32]) b7207) = true := by
  rw [baseline7207, Bool.true_or]

def b7208 : Bucket := ([4873, 383, 1459], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7208 : b7208.2.all (fun w => decide (numericShortKey w = b7208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7208 : (mixedCheck b7208 || distinguishes numericPairs b7208) = true := by
  rw [show mixedCheck b7208 = true from (numericMixedCheck_eq b7208).symm.trans (by decide +kernel : numericMixedCheck b7208 = true), Bool.true_or]

private theorem pass7208 : (mixedCheck b7208 || distinguishes numericPairs b7208 || distinguishes (singletonReturnSignature [32]) b7208) = true := by
  rw [baseline7208, Bool.true_or]

def b7209 : Bucket := ([4874, 384, 1441], [[8, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7209 : b7209.2.all (fun w => decide (numericShortKey w = b7209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7209 : (mixedCheck b7209 || distinguishes numericPairs b7209) = true := by
  rw [show mixedCheck b7209 = true from (numericMixedCheck_eq b7209).symm.trans (by decide +kernel : numericMixedCheck b7209 = true), Bool.true_or]

private theorem pass7209 : (mixedCheck b7209 || distinguishes numericPairs b7209 || distinguishes (singletonReturnSignature [32]) b7209) = true := by
  rw [baseline7209, Bool.true_or]

def b7210 : Bucket := ([4874, 389, 1484], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7210 : b7210.2.all (fun w => decide (numericShortKey w = b7210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7210 : (mixedCheck b7210 || distinguishes numericPairs b7210) = true := by
  rw [show mixedCheck b7210 = true from (numericMixedCheck_eq b7210).symm.trans (by decide +kernel : numericMixedCheck b7210 = true), Bool.true_or]

private theorem pass7210 : (mixedCheck b7210 || distinguishes numericPairs b7210 || distinguishes (singletonReturnSignature [32]) b7210) = true := by
  rw [baseline7210, Bool.true_or]

def b7211 : Bucket := ([4876, 357, 1291], [[7, 5, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7211 : b7211.2.all (fun w => decide (numericShortKey w = b7211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7211 : (mixedCheck b7211 || distinguishes numericPairs b7211) = true := by
  rw [show mixedCheck b7211 = true from (numericMixedCheck_eq b7211).symm.trans (by decide +kernel : numericMixedCheck b7211 = true), Bool.true_or]

private theorem pass7211 : (mixedCheck b7211 || distinguishes numericPairs b7211 || distinguishes (singletonReturnSignature [32]) b7211) = true := by
  rw [baseline7211, Bool.true_or]

def b7212 : Bucket := ([4877, 391, 1491], [[8, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7212 : b7212.2.all (fun w => decide (numericShortKey w = b7212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7212 : (mixedCheck b7212 || distinguishes numericPairs b7212) = true := by
  rw [show mixedCheck b7212 = true from (numericMixedCheck_eq b7212).symm.trans (by decide +kernel : numericMixedCheck b7212 = true), Bool.true_or]

private theorem pass7212 : (mixedCheck b7212 || distinguishes numericPairs b7212 || distinguishes (singletonReturnSignature [32]) b7212) = true := by
  rw [baseline7212, Bool.true_or]

def b7213 : Bucket := ([4878, 354, 1269], [[7, 5, 5, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs7213 : b7213.2.all (fun w => decide (numericShortKey w = b7213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7213 : (mixedCheck b7213 || distinguishes numericPairs b7213) = true := by
  rw [show mixedCheck b7213 = true from (numericMixedCheck_eq b7213).symm.trans (by decide +kernel : numericMixedCheck b7213 = true), Bool.true_or]

private theorem pass7213 : (mixedCheck b7213 || distinguishes numericPairs b7213 || distinguishes (singletonReturnSignature [32]) b7213) = true := by
  rw [baseline7213, Bool.true_or]

def b7214 : Bucket := ([4879, 388, 1514], [[10, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7214 : b7214.2.all (fun w => decide (numericShortKey w = b7214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7214 : (mixedCheck b7214 || distinguishes numericPairs b7214) = true := by
  rw [show mixedCheck b7214 = true from (numericMixedCheck_eq b7214).symm.trans (by decide +kernel : numericMixedCheck b7214 = true), Bool.true_or]

private theorem pass7214 : (mixedCheck b7214 || distinguishes numericPairs b7214 || distinguishes (singletonReturnSignature [32]) b7214) = true := by
  rw [baseline7214, Bool.true_or]

def b7215 : Bucket := ([4879, 403, 1574], [[12, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7215 : b7215.2.all (fun w => decide (numericShortKey w = b7215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7215 : (mixedCheck b7215 || distinguishes numericPairs b7215) = true := by
  rw [show mixedCheck b7215 = true from (numericMixedCheck_eq b7215).symm.trans (by decide +kernel : numericMixedCheck b7215 = true), Bool.true_or]

private theorem pass7215 : (mixedCheck b7215 || distinguishes numericPairs b7215 || distinguishes (singletonReturnSignature [32]) b7215) = true := by
  rw [baseline7215, Bool.true_or]

def b7216 : Bucket := ([4880, 389, 1481], [[8, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7216 : b7216.2.all (fun w => decide (numericShortKey w = b7216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7216 : (mixedCheck b7216 || distinguishes numericPairs b7216) = true := by
  rw [show mixedCheck b7216 = true from (numericMixedCheck_eq b7216).symm.trans (by decide +kernel : numericMixedCheck b7216 = true), Bool.true_or]

private theorem pass7216 : (mixedCheck b7216 || distinguishes numericPairs b7216 || distinguishes (singletonReturnSignature [32]) b7216) = true := by
  rw [baseline7216, Bool.true_or]

def b7217 : Bucket := ([4880, 399, 1516], [[10, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7217 : b7217.2.all (fun w => decide (numericShortKey w = b7217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7217 : (mixedCheck b7217 || distinguishes numericPairs b7217) = true := by
  rw [show mixedCheck b7217 = true from (numericMixedCheck_eq b7217).symm.trans (by decide +kernel : numericMixedCheck b7217 = true), Bool.true_or]

private theorem pass7217 : (mixedCheck b7217 || distinguishes numericPairs b7217 || distinguishes (singletonReturnSignature [32]) b7217) = true := by
  rw [baseline7217, Bool.true_or]

def b7218 : Bucket := ([4881, 352, 1239], [[7, 6, 6, 6, 4, 3, 2, 1, 1, 1]])

private theorem hs7218 : b7218.2.all (fun w => decide (numericShortKey w = b7218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7218 : (mixedCheck b7218 || distinguishes numericPairs b7218) = true := by
  rw [show mixedCheck b7218 = true from (numericMixedCheck_eq b7218).symm.trans (by decide +kernel : numericMixedCheck b7218 = true), Bool.true_or]

private theorem pass7218 : (mixedCheck b7218 || distinguishes numericPairs b7218 || distinguishes (singletonReturnSignature [32]) b7218) = true := by
  rw [baseline7218, Bool.true_or]

def b7219 : Bucket := ([4882, 354, 1248], [[8, 7, 5, 5, 4, 3, 3, 2], [8, 8, 7, 5, 4, 2, 2, 1]])

private theorem hs7219 : b7219.2.all (fun w => decide (numericShortKey w = b7219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7219 : (mixedCheck b7219 || distinguishes numericPairs b7219) = true := by
  rw [show mixedCheck b7219 = true from (numericMixedCheck_eq b7219).symm.trans (by decide +kernel : numericMixedCheck b7219 = true), Bool.true_or]

private theorem pass7219 : (mixedCheck b7219 || distinguishes numericPairs b7219 || distinguishes (singletonReturnSignature [32]) b7219) = true := by
  rw [baseline7219, Bool.true_or]

def b7220 : Bucket := ([4882, 363, 1316], [[7, 7, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs7220 : b7220.2.all (fun w => decide (numericShortKey w = b7220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7220 : (mixedCheck b7220 || distinguishes numericPairs b7220) = true := by
  rw [show mixedCheck b7220 = true from (numericMixedCheck_eq b7220).symm.trans (by decide +kernel : numericMixedCheck b7220 = true), Bool.true_or]

private theorem pass7220 : (mixedCheck b7220 || distinguishes numericPairs b7220 || distinguishes (singletonReturnSignature [32]) b7220) = true := by
  rw [baseline7220, Bool.true_or]

def b7221 : Bucket := ([4882, 386, 1458], [[9, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7221 : b7221.2.all (fun w => decide (numericShortKey w = b7221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7221 : (mixedCheck b7221 || distinguishes numericPairs b7221) = true := by
  rw [show mixedCheck b7221 = true from (numericMixedCheck_eq b7221).symm.trans (by decide +kernel : numericMixedCheck b7221 = true), Bool.true_or]

private theorem pass7221 : (mixedCheck b7221 || distinguishes numericPairs b7221 || distinguishes (singletonReturnSignature [32]) b7221) = true := by
  rw [baseline7221, Bool.true_or]

def b7222 : Bucket := ([4883, 391, 1518], [[10, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7222 : b7222.2.all (fun w => decide (numericShortKey w = b7222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7222 : (mixedCheck b7222 || distinguishes numericPairs b7222) = true := by
  rw [show mixedCheck b7222 = true from (numericMixedCheck_eq b7222).symm.trans (by decide +kernel : numericMixedCheck b7222 = true), Bool.true_or]

private theorem pass7222 : (mixedCheck b7222 || distinguishes numericPairs b7222 || distinguishes (singletonReturnSignature [32]) b7222) = true := by
  rw [baseline7222, Bool.true_or]

def b7223 : Bucket := ([4884, 379, 1399], [[7, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7223 : b7223.2.all (fun w => decide (numericShortKey w = b7223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7223 : (mixedCheck b7223 || distinguishes numericPairs b7223) = true := by
  rw [show mixedCheck b7223 = true from (numericMixedCheck_eq b7223).symm.trans (by decide +kernel : numericMixedCheck b7223 = true), Bool.true_or]

private theorem pass7223 : (mixedCheck b7223 || distinguishes numericPairs b7223 || distinguishes (singletonReturnSignature [32]) b7223) = true := by
  rw [baseline7223, Bool.true_or]

def b7224 : Bucket := ([4884, 388, 1484], [[8, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7224 : b7224.2.all (fun w => decide (numericShortKey w = b7224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7224 : (mixedCheck b7224 || distinguishes numericPairs b7224) = true := by
  rw [show mixedCheck b7224 = true from (numericMixedCheck_eq b7224).symm.trans (by decide +kernel : numericMixedCheck b7224 = true), Bool.true_or]

private theorem pass7224 : (mixedCheck b7224 || distinguishes numericPairs b7224 || distinguishes (singletonReturnSignature [32]) b7224) = true := by
  rw [baseline7224, Bool.true_or]

def b7225 : Bucket := ([4884, 394, 1512], [[11, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7225 : b7225.2.all (fun w => decide (numericShortKey w = b7225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7225 : (mixedCheck b7225 || distinguishes numericPairs b7225) = true := by
  rw [show mixedCheck b7225 = true from (numericMixedCheck_eq b7225).symm.trans (by decide +kernel : numericMixedCheck b7225 = true), Bool.true_or]

private theorem pass7225 : (mixedCheck b7225 || distinguishes numericPairs b7225 || distinguishes (singletonReturnSignature [32]) b7225) = true := by
  rw [baseline7225, Bool.true_or]

def b7226 : Bucket := ([4884, 401, 1546], [[11, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7226 : b7226.2.all (fun w => decide (numericShortKey w = b7226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7226 : (mixedCheck b7226 || distinguishes numericPairs b7226) = true := by
  rw [show mixedCheck b7226 = true from (numericMixedCheck_eq b7226).symm.trans (by decide +kernel : numericMixedCheck b7226 = true), Bool.true_or]

private theorem pass7226 : (mixedCheck b7226 || distinguishes numericPairs b7226 || distinguishes (singletonReturnSignature [32]) b7226) = true := by
  rw [baseline7226, Bool.true_or]

def b7227 : Bucket := ([4885, 365, 1307], [[8, 7, 6, 3, 3, 3, 3, 2, 2]])

private theorem hs7227 : b7227.2.all (fun w => decide (numericShortKey w = b7227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7227 : (mixedCheck b7227 || distinguishes numericPairs b7227) = true := by
  rw [show mixedCheck b7227 = true from (numericMixedCheck_eq b7227).symm.trans (by decide +kernel : numericMixedCheck b7227 = true), Bool.true_or]

private theorem pass7227 : (mixedCheck b7227 || distinguishes numericPairs b7227 || distinguishes (singletonReturnSignature [32]) b7227) = true := by
  rw [baseline7227, Bool.true_or]

def b7228 : Bucket := ([4885, 368, 1379], [[9, 5, 5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs7228 : b7228.2.all (fun w => decide (numericShortKey w = b7228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7228 : (mixedCheck b7228 || distinguishes numericPairs b7228) = true := by
  rw [show mixedCheck b7228 = true from (numericMixedCheck_eq b7228).symm.trans (by decide +kernel : numericMixedCheck b7228 = true), Bool.true_or]

private theorem pass7228 : (mixedCheck b7228 || distinguishes numericPairs b7228 || distinguishes (singletonReturnSignature [32]) b7228) = true := by
  rw [baseline7228, Bool.true_or]

def b7229 : Bucket := ([4885, 393, 1489], [[9, 9, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7229 : b7229.2.all (fun w => decide (numericShortKey w = b7229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7229 : (mixedCheck b7229 || distinguishes numericPairs b7229) = true := by
  rw [show mixedCheck b7229 = true from (numericMixedCheck_eq b7229).symm.trans (by decide +kernel : numericMixedCheck b7229 = true), Bool.true_or]

private theorem pass7229 : (mixedCheck b7229 || distinguishes numericPairs b7229 || distinguishes (singletonReturnSignature [32]) b7229) = true := by
  rw [baseline7229, Bool.true_or]

def b7230 : Bucket := ([4885, 405, 1564], [[12, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7230 : b7230.2.all (fun w => decide (numericShortKey w = b7230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7230 : (mixedCheck b7230 || distinguishes numericPairs b7230) = true := by
  rw [show mixedCheck b7230 = true from (numericMixedCheck_eq b7230).symm.trans (by decide +kernel : numericMixedCheck b7230 = true), Bool.true_or]

private theorem pass7230 : (mixedCheck b7230 || distinguishes numericPairs b7230 || distinguishes (singletonReturnSignature [32]) b7230) = true := by
  rw [baseline7230, Bool.true_or]

def b7231 : Bucket := ([4886, 359, 1275], [[8, 8, 5, 5, 4, 3, 2, 2], [8, 8, 6, 5, 4, 2, 2, 2]])

private theorem hs7231 : b7231.2.all (fun w => decide (numericShortKey w = b7231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7231 : (mixedCheck b7231 || distinguishes numericPairs b7231) = true := by
  rw [show mixedCheck b7231 = true from (numericMixedCheck_eq b7231).symm.trans (by decide +kernel : numericMixedCheck b7231 = true), Bool.true_or]

private theorem pass7231 : (mixedCheck b7231 || distinguishes numericPairs b7231 || distinguishes (singletonReturnSignature [32]) b7231) = true := by
  rw [baseline7231, Bool.true_or]

def b7232 : Bucket := ([4886, 400, 1549], [[10, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7232 : b7232.2.all (fun w => decide (numericShortKey w = b7232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7232 : (mixedCheck b7232 || distinguishes numericPairs b7232) = true := by
  rw [show mixedCheck b7232 = true from (numericMixedCheck_eq b7232).symm.trans (by decide +kernel : numericMixedCheck b7232 = true), Bool.true_or]

private theorem pass7232 : (mixedCheck b7232 || distinguishes numericPairs b7232 || distinguishes (singletonReturnSignature [32]) b7232) = true := by
  rw [baseline7232, Bool.true_or]

def b7233 : Bucket := ([4887, 370, 1362], [[7, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7233 : b7233.2.all (fun w => decide (numericShortKey w = b7233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7233 : (mixedCheck b7233 || distinguishes numericPairs b7233) = true := by
  rw [show mixedCheck b7233 = true from (numericMixedCheck_eq b7233).symm.trans (by decide +kernel : numericMixedCheck b7233 = true), Bool.true_or]

private theorem pass7233 : (mixedCheck b7233 || distinguishes numericPairs b7233 || distinguishes (singletonReturnSignature [32]) b7233) = true := by
  rw [baseline7233, Bool.true_or]

def b7234 : Bucket := ([4887, 377, 1442], [[9, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7234 : b7234.2.all (fun w => decide (numericShortKey w = b7234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7234 : (mixedCheck b7234 || distinguishes numericPairs b7234) = true := by
  rw [show mixedCheck b7234 = true from (numericMixedCheck_eq b7234).symm.trans (by decide +kernel : numericMixedCheck b7234 = true), Bool.true_or]

private theorem pass7234 : (mixedCheck b7234 || distinguishes numericPairs b7234 || distinguishes (singletonReturnSignature [32]) b7234) = true := by
  rw [baseline7234, Bool.true_or]

def b7235 : Bucket := ([4888, 361, 1291], [[7, 5, 5, 5, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs7235 : b7235.2.all (fun w => decide (numericShortKey w = b7235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7235 : (mixedCheck b7235 || distinguishes numericPairs b7235) = true := by
  rw [show mixedCheck b7235 = true from (numericMixedCheck_eq b7235).symm.trans (by decide +kernel : numericMixedCheck b7235 = true), Bool.true_or]

private theorem pass7235 : (mixedCheck b7235 || distinguishes numericPairs b7235 || distinguishes (singletonReturnSignature [32]) b7235) = true := by
  rw [baseline7235, Bool.true_or]

def b7236 : Bucket := ([4888, 378, 1387], [[7, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7236 : b7236.2.all (fun w => decide (numericShortKey w = b7236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7236 : (mixedCheck b7236 || distinguishes numericPairs b7236) = true := by
  rw [show mixedCheck b7236 = true from (numericMixedCheck_eq b7236).symm.trans (by decide +kernel : numericMixedCheck b7236 = true), Bool.true_or]

private theorem pass7236 : (mixedCheck b7236 || distinguishes numericPairs b7236 || distinguishes (singletonReturnSignature [32]) b7236) = true := by
  rw [baseline7236, Bool.true_or]

def b7237 : Bucket := ([4888, 379, 1418], [[8, 8, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7237 : b7237.2.all (fun w => decide (numericShortKey w = b7237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7237 : (mixedCheck b7237 || distinguishes numericPairs b7237) = true := by
  rw [show mixedCheck b7237 = true from (numericMixedCheck_eq b7237).symm.trans (by decide +kernel : numericMixedCheck b7237 = true), Bool.true_or]

private theorem pass7237 : (mixedCheck b7237 || distinguishes numericPairs b7237 || distinguishes (singletonReturnSignature [32]) b7237) = true := by
  rw [baseline7237, Bool.true_or]

def b7238 : Bucket := ([4889, 356, 1252], [[8, 7, 6, 5, 3, 3, 3, 2], [8, 8, 7, 4, 4, 3, 2, 1]])

private theorem hs7238 : b7238.2.all (fun w => decide (numericShortKey w = b7238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7238 : (mixedCheck b7238 || distinguishes numericPairs b7238) = true := by
  rw [show mixedCheck b7238 = true from (numericMixedCheck_eq b7238).symm.trans (by decide +kernel : numericMixedCheck b7238 = true), Bool.true_or]

private theorem pass7238 : (mixedCheck b7238 || distinguishes numericPairs b7238 || distinguishes (singletonReturnSignature [32]) b7238) = true := by
  rw [baseline7238, Bool.true_or]

def b7239 : Bucket := ([4890, 353, 1244], [[7, 6, 5, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs7239 : b7239.2.all (fun w => decide (numericShortKey w = b7239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7239 : (mixedCheck b7239 || distinguishes numericPairs b7239) = true := by
  rw [show mixedCheck b7239 = true from (numericMixedCheck_eq b7239).symm.trans (by decide +kernel : numericMixedCheck b7239 = true), Bool.true_or]

private theorem pass7239 : (mixedCheck b7239 || distinguishes numericPairs b7239 || distinguishes (singletonReturnSignature [32]) b7239) = true := by
  rw [baseline7239, Bool.true_or]

def b7240 : Bucket := ([4890, 358, 1293], [[9, 5, 5, 4, 4, 3, 3, 3, 1], [9, 8, 8, 5, 3, 1, 1, 1, 1]])

private theorem hs7240 : b7240.2.all (fun w => decide (numericShortKey w = b7240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7240 : (mixedCheck b7240 || distinguishes numericPairs b7240) = true := by
  rw [show mixedCheck b7240 = true from (numericMixedCheck_eq b7240).symm.trans (by decide +kernel : numericMixedCheck b7240 = true), Bool.true_or]

private theorem pass7240 : (mixedCheck b7240 || distinguishes numericPairs b7240 || distinguishes (singletonReturnSignature [32]) b7240) = true := by
  rw [baseline7240, Bool.true_or]

def b7241 : Bucket := ([4891, 355, 1249], [[7, 6, 6, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs7241 : b7241.2.all (fun w => decide (numericShortKey w = b7241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7241 : (mixedCheck b7241 || distinguishes numericPairs b7241) = true := by
  rw [show mixedCheck b7241 = true from (numericMixedCheck_eq b7241).symm.trans (by decide +kernel : numericMixedCheck b7241 = true), Bool.true_or]

private theorem pass7241 : (mixedCheck b7241 || distinguishes numericPairs b7241 || distinguishes (singletonReturnSignature [32]) b7241) = true := by
  rw [baseline7241, Bool.true_or]

def b7242 : Bucket := ([4892, 377, 1374], [[7, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7242 : b7242.2.all (fun w => decide (numericShortKey w = b7242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7242 : (mixedCheck b7242 || distinguishes numericPairs b7242) = true := by
  rw [show mixedCheck b7242 = true from (numericMixedCheck_eq b7242).symm.trans (by decide +kernel : numericMixedCheck b7242 = true), Bool.true_or]

private theorem pass7242 : (mixedCheck b7242 || distinguishes numericPairs b7242 || distinguishes (singletonReturnSignature [32]) b7242) = true := by
  rw [baseline7242, Bool.true_or]

def b7243 : Bucket := ([4893, 364, 1308], [[8, 8, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs7243 : b7243.2.all (fun w => decide (numericShortKey w = b7243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7243 : (mixedCheck b7243 || distinguishes numericPairs b7243) = true := by
  rw [show mixedCheck b7243 = true from (numericMixedCheck_eq b7243).symm.trans (by decide +kernel : numericMixedCheck b7243 = true), Bool.true_or]

private theorem pass7243 : (mixedCheck b7243 || distinguishes numericPairs b7243 || distinguishes (singletonReturnSignature [32]) b7243) = true := by
  rw [baseline7243, Bool.true_or]

def b7244 : Bucket := ([4894, 378, 1434], [[9, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7244 : b7244.2.all (fun w => decide (numericShortKey w = b7244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7244 : (mixedCheck b7244 || distinguishes numericPairs b7244) = true := by
  rw [show mixedCheck b7244 = true from (numericMixedCheck_eq b7244).symm.trans (by decide +kernel : numericMixedCheck b7244 = true), Bool.true_or]

private theorem pass7244 : (mixedCheck b7244 || distinguishes numericPairs b7244 || distinguishes (singletonReturnSignature [32]) b7244) = true := by
  rw [baseline7244, Bool.true_or]

def b7245 : Bucket := ([4894, 379, 1389], [[7, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7245 : b7245.2.all (fun w => decide (numericShortKey w = b7245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7245 : (mixedCheck b7245 || distinguishes numericPairs b7245) = true := by
  rw [show mixedCheck b7245 = true from (numericMixedCheck_eq b7245).symm.trans (by decide +kernel : numericMixedCheck b7245 = true), Bool.true_or]

private theorem pass7245 : (mixedCheck b7245 || distinguishes numericPairs b7245 || distinguishes (singletonReturnSignature [32]) b7245) = true := by
  rw [baseline7245, Bool.true_or]

def b7246 : Bucket := ([4894, 386, 1460], [[9, 8, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7246 : b7246.2.all (fun w => decide (numericShortKey w = b7246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7246 : (mixedCheck b7246 || distinguishes numericPairs b7246) = true := by
  rw [show mixedCheck b7246 = true from (numericMixedCheck_eq b7246).symm.trans (by decide +kernel : numericMixedCheck b7246 = true), Bool.true_or]

private theorem pass7246 : (mixedCheck b7246 || distinguishes numericPairs b7246 || distinguishes (singletonReturnSignature [32]) b7246) = true := by
  rw [baseline7246, Bool.true_or]

def b7247 : Bucket := ([4894, 390, 1526], [[11, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7247 : b7247.2.all (fun w => decide (numericShortKey w = b7247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7247 : (mixedCheck b7247 || distinguishes numericPairs b7247) = true := by
  rw [show mixedCheck b7247 = true from (numericMixedCheck_eq b7247).symm.trans (by decide +kernel : numericMixedCheck b7247 = true), Bool.true_or]

private theorem pass7247 : (mixedCheck b7247 || distinguishes numericPairs b7247 || distinguishes (singletonReturnSignature [32]) b7247) = true := by
  rw [baseline7247, Bool.true_or]

def b7248 : Bucket := ([4895, 372, 1375], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7248 : b7248.2.all (fun w => decide (numericShortKey w = b7248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7248 : (mixedCheck b7248 || distinguishes numericPairs b7248) = true := by
  rw [show mixedCheck b7248 = true from (numericMixedCheck_eq b7248).symm.trans (by decide +kernel : numericMixedCheck b7248 = true), Bool.true_or]

private theorem pass7248 : (mixedCheck b7248 || distinguishes numericPairs b7248 || distinguishes (singletonReturnSignature [32]) b7248) = true := by
  rw [baseline7248, Bool.true_or]

def b7249 : Bucket := ([4895, 382, 1466], [[8, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7249 : b7249.2.all (fun w => decide (numericShortKey w = b7249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7249 : (mixedCheck b7249 || distinguishes numericPairs b7249) = true := by
  rw [show mixedCheck b7249 = true from (numericMixedCheck_eq b7249).symm.trans (by decide +kernel : numericMixedCheck b7249 = true), Bool.true_or]

private theorem pass7249 : (mixedCheck b7249 || distinguishes numericPairs b7249 || distinguishes (singletonReturnSignature [32]) b7249) = true := by
  rw [baseline7249, Bool.true_or]

def b7250 : Bucket := ([4895, 398, 1553], [[10, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7250 : b7250.2.all (fun w => decide (numericShortKey w = b7250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7250 : (mixedCheck b7250 || distinguishes numericPairs b7250) = true := by
  rw [show mixedCheck b7250 = true from (numericMixedCheck_eq b7250).symm.trans (by decide +kernel : numericMixedCheck b7250 = true), Bool.true_or]

private theorem pass7250 : (mixedCheck b7250 || distinguishes numericPairs b7250 || distinguishes (singletonReturnSignature [32]) b7250) = true := by
  rw [baseline7250, Bool.true_or]

def b7251 : Bucket := ([4896, 368, 1346], [[7, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7251 : b7251.2.all (fun w => decide (numericShortKey w = b7251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7251 : (mixedCheck b7251 || distinguishes numericPairs b7251) = true := by
  rw [show mixedCheck b7251 = true from (numericMixedCheck_eq b7251).symm.trans (by decide +kernel : numericMixedCheck b7251 = true), Bool.true_or]

private theorem pass7251 : (mixedCheck b7251 || distinguishes numericPairs b7251 || distinguishes (singletonReturnSignature [32]) b7251) = true := by
  rw [baseline7251, Bool.true_or]

def b7252 : Bucket := ([4896, 374, 1382], [[7, 7, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7252 : b7252.2.all (fun w => decide (numericShortKey w = b7252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7252 : (mixedCheck b7252 || distinguishes numericPairs b7252) = true := by
  rw [show mixedCheck b7252 = true from (numericMixedCheck_eq b7252).symm.trans (by decide +kernel : numericMixedCheck b7252 = true), Bool.true_or]

private theorem pass7252 : (mixedCheck b7252 || distinguishes numericPairs b7252 || distinguishes (singletonReturnSignature [32]) b7252) = true := by
  rw [baseline7252, Bool.true_or]

def b7253 : Bucket := ([4897, 368, 1380], [[10, 5, 5, 5, 5, 3, 1, 1, 1, 1], [10, 6, 6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs7253 : b7253.2.all (fun w => decide (numericShortKey w = b7253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7253 : (mixedCheck b7253 || distinguishes numericPairs b7253) = true := by
  rw [show mixedCheck b7253 = true from (numericMixedCheck_eq b7253).symm.trans (by decide +kernel : numericMixedCheck b7253 = true), Bool.true_or]

private theorem pass7253 : (mixedCheck b7253 || distinguishes numericPairs b7253 || distinguishes (singletonReturnSignature [32]) b7253) = true := by
  rw [baseline7253, Bool.true_or]

def b7254 : Bucket := ([4898, 353, 1245], [[8, 6, 6, 6, 3, 3, 3, 1, 1]])

private theorem hs7254 : b7254.2.all (fun w => decide (numericShortKey w = b7254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7254 : (mixedCheck b7254 || distinguishes numericPairs b7254) = true := by
  rw [show mixedCheck b7254 = true from (numericMixedCheck_eq b7254).symm.trans (by decide +kernel : numericMixedCheck b7254 = true), Bool.true_or]

private theorem pass7254 : (mixedCheck b7254 || distinguishes numericPairs b7254 || distinguishes (singletonReturnSignature [32]) b7254) = true := by
  rw [baseline7254, Bool.true_or]

def b7255 : Bucket := ([4898, 359, 1282], [[7, 6, 6, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7255 : b7255.2.all (fun w => decide (numericShortKey w = b7255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7255 : (mixedCheck b7255 || distinguishes numericPairs b7255) = true := by
  rw [show mixedCheck b7255 = true from (numericMixedCheck_eq b7255).symm.trans (by decide +kernel : numericMixedCheck b7255 = true), Bool.true_or]

private theorem pass7255 : (mixedCheck b7255 || distinguishes numericPairs b7255 || distinguishes (singletonReturnSignature [32]) b7255) = true := by
  rw [baseline7255, Bool.true_or]

def b7256 : Bucket := ([4898, 381, 1440], [[9, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7256 : b7256.2.all (fun w => decide (numericShortKey w = b7256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7256 : (mixedCheck b7256 || distinguishes numericPairs b7256) = true := by
  rw [show mixedCheck b7256 = true from (numericMixedCheck_eq b7256).symm.trans (by decide +kernel : numericMixedCheck b7256 = true), Bool.true_or]

private theorem pass7256 : (mixedCheck b7256 || distinguishes numericPairs b7256 || distinguishes (singletonReturnSignature [32]) b7256) = true := by
  rw [baseline7256, Bool.true_or]

def b7257 : Bucket := ([4900, 358, 1278], [[7, 7, 6, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs7257 : b7257.2.all (fun w => decide (numericShortKey w = b7257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7257 : (mixedCheck b7257 || distinguishes numericPairs b7257) = true := by
  rw [show mixedCheck b7257 = true from (numericMixedCheck_eq b7257).symm.trans (by decide +kernel : numericMixedCheck b7257 = true), Bool.true_or]

private theorem pass7257 : (mixedCheck b7257 || distinguishes numericPairs b7257 || distinguishes (singletonReturnSignature [32]) b7257) = true := by
  rw [baseline7257, Bool.true_or]

def b7258 : Bucket := ([4900, 358, 1282], [[7, 6, 6, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs7258 : b7258.2.all (fun w => decide (numericShortKey w = b7258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7258 : (mixedCheck b7258 || distinguishes numericPairs b7258) = true := by
  rw [show mixedCheck b7258 = true from (numericMixedCheck_eq b7258).symm.trans (by decide +kernel : numericMixedCheck b7258 = true), Bool.true_or]

private theorem pass7258 : (mixedCheck b7258 || distinguishes numericPairs b7258 || distinguishes (singletonReturnSignature [32]) b7258) = true := by
  rw [baseline7258, Bool.true_or]

def b7259 : Bucket := ([4900, 362, 1307], [[8, 7, 7, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs7259 : b7259.2.all (fun w => decide (numericShortKey w = b7259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7259 : (mixedCheck b7259 || distinguishes numericPairs b7259) = true := by
  rw [show mixedCheck b7259 = true from (numericMixedCheck_eq b7259).symm.trans (by decide +kernel : numericMixedCheck b7259 = true), Bool.true_or]

private theorem pass7259 : (mixedCheck b7259 || distinguishes numericPairs b7259 || distinguishes (singletonReturnSignature [32]) b7259) = true := by
  rw [baseline7259, Bool.true_or]

def b7260 : Bucket := ([4900, 375, 1370], [[8, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7260 : b7260.2.all (fun w => decide (numericShortKey w = b7260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7260 : (mixedCheck b7260 || distinguishes numericPairs b7260) = true := by
  rw [show mixedCheck b7260 = true from (numericMixedCheck_eq b7260).symm.trans (by decide +kernel : numericMixedCheck b7260 = true), Bool.true_or]

private theorem pass7260 : (mixedCheck b7260 || distinguishes numericPairs b7260 || distinguishes (singletonReturnSignature [32]) b7260) = true := by
  rw [baseline7260, Bool.true_or]

def b7261 : Bucket := ([4900, 380, 1414], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7261 : b7261.2.all (fun w => decide (numericShortKey w = b7261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7261 : (mixedCheck b7261 || distinguishes numericPairs b7261) = true := by
  rw [show mixedCheck b7261 = true from (numericMixedCheck_eq b7261).symm.trans (by decide +kernel : numericMixedCheck b7261 = true), Bool.true_or]

private theorem pass7261 : (mixedCheck b7261 || distinguishes numericPairs b7261 || distinguishes (singletonReturnSignature [32]) b7261) = true := by
  rw [baseline7261, Bool.true_or]

def b7262 : Bucket := ([4900, 382, 1412], [[7, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7262 : b7262.2.all (fun w => decide (numericShortKey w = b7262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7262 : (mixedCheck b7262 || distinguishes numericPairs b7262) = true := by
  rw [show mixedCheck b7262 = true from (numericMixedCheck_eq b7262).symm.trans (by decide +kernel : numericMixedCheck b7262 = true), Bool.true_or]

private theorem pass7262 : (mixedCheck b7262 || distinguishes numericPairs b7262 || distinguishes (singletonReturnSignature [32]) b7262) = true := by
  rw [baseline7262, Bool.true_or]

def b7263 : Bucket := ([4900, 403, 1558], [[11, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7263 : b7263.2.all (fun w => decide (numericShortKey w = b7263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7263 : (mixedCheck b7263 || distinguishes numericPairs b7263) = true := by
  rw [show mixedCheck b7263 = true from (numericMixedCheck_eq b7263).symm.trans (by decide +kernel : numericMixedCheck b7263 = true), Bool.true_or]

private theorem pass7263 : (mixedCheck b7263 || distinguishes numericPairs b7263 || distinguishes (singletonReturnSignature [32]) b7263) = true := by
  rw [baseline7263, Bool.true_or]

def b7264 : Bucket := ([4901, 391, 1490], [[9, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7264 : b7264.2.all (fun w => decide (numericShortKey w = b7264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7264 : (mixedCheck b7264 || distinguishes numericPairs b7264) = true := by
  rw [show mixedCheck b7264 = true from (numericMixedCheck_eq b7264).symm.trans (by decide +kernel : numericMixedCheck b7264 = true), Bool.true_or]

private theorem pass7264 : (mixedCheck b7264 || distinguishes numericPairs b7264 || distinguishes (singletonReturnSignature [32]) b7264) = true := by
  rw [baseline7264, Bool.true_or]

def b7265 : Bucket := ([4901, 393, 1514], [[10, 9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7265 : b7265.2.all (fun w => decide (numericShortKey w = b7265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7265 : (mixedCheck b7265 || distinguishes numericPairs b7265) = true := by
  rw [show mixedCheck b7265 = true from (numericMixedCheck_eq b7265).symm.trans (by decide +kernel : numericMixedCheck b7265 = true), Bool.true_or]

private theorem pass7265 : (mixedCheck b7265 || distinguishes numericPairs b7265 || distinguishes (singletonReturnSignature [32]) b7265) = true := by
  rw [baseline7265, Bool.true_or]

def b7266 : Bucket := ([4903, 363, 1296], [[7, 7, 7, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs7266 : b7266.2.all (fun w => decide (numericShortKey w = b7266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7266 : (mixedCheck b7266 || distinguishes numericPairs b7266) = true := by
  rw [show mixedCheck b7266 = true from (numericMixedCheck_eq b7266).symm.trans (by decide +kernel : numericMixedCheck b7266 = true), Bool.true_or]

private theorem pass7266 : (mixedCheck b7266 || distinguishes numericPairs b7266 || distinguishes (singletonReturnSignature [32]) b7266) = true := by
  rw [baseline7266, Bool.true_or]

def b7267 : Bucket := ([4903, 367, 1317], [[8, 8, 7, 3, 3, 3, 2, 2, 1]])

private theorem hs7267 : b7267.2.all (fun w => decide (numericShortKey w = b7267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7267 : (mixedCheck b7267 || distinguishes numericPairs b7267) = true := by
  rw [show mixedCheck b7267 = true from (numericMixedCheck_eq b7267).symm.trans (by decide +kernel : numericMixedCheck b7267 = true), Bool.true_or]

private theorem pass7267 : (mixedCheck b7267 || distinguishes numericPairs b7267 || distinguishes (singletonReturnSignature [32]) b7267) = true := by
  rw [baseline7267, Bool.true_or]

def b7268 : Bucket := ([4903, 382, 1426], [[7, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7268 : b7268.2.all (fun w => decide (numericShortKey w = b7268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7268 : (mixedCheck b7268 || distinguishes numericPairs b7268) = true := by
  rw [show mixedCheck b7268 = true from (numericMixedCheck_eq b7268).symm.trans (by decide +kernel : numericMixedCheck b7268 = true), Bool.true_or]

private theorem pass7268 : (mixedCheck b7268 || distinguishes numericPairs b7268 || distinguishes (singletonReturnSignature [32]) b7268) = true := by
  rw [baseline7268, Bool.true_or]

def b7269 : Bucket := ([4904, 390, 1496], [[8, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7269 : b7269.2.all (fun w => decide (numericShortKey w = b7269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7269 : (mixedCheck b7269 || distinguishes numericPairs b7269) = true := by
  rw [show mixedCheck b7269 = true from (numericMixedCheck_eq b7269).symm.trans (by decide +kernel : numericMixedCheck b7269 = true), Bool.true_or]

private theorem pass7269 : (mixedCheck b7269 || distinguishes numericPairs b7269 || distinguishes (singletonReturnSignature [32]) b7269) = true := by
  rw [baseline7269, Bool.true_or]

def b7270 : Bucket := ([4905, 368, 1347], [[6, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7270 : b7270.2.all (fun w => decide (numericShortKey w = b7270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7270 : (mixedCheck b7270 || distinguishes numericPairs b7270) = true := by
  rw [show mixedCheck b7270 = true from (numericMixedCheck_eq b7270).symm.trans (by decide +kernel : numericMixedCheck b7270 = true), Bool.true_or]

private theorem pass7270 : (mixedCheck b7270 || distinguishes numericPairs b7270 || distinguishes (singletonReturnSignature [32]) b7270) = true := by
  rw [baseline7270, Bool.true_or]

def b7271 : Bucket := ([4905, 389, 1481], [[9, 9, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7271 : b7271.2.all (fun w => decide (numericShortKey w = b7271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7271 : (mixedCheck b7271 || distinguishes numericPairs b7271) = true := by
  rw [show mixedCheck b7271 = true from (numericMixedCheck_eq b7271).symm.trans (by decide +kernel : numericMixedCheck b7271 = true), Bool.true_or]

private theorem pass7271 : (mixedCheck b7271 || distinguishes numericPairs b7271 || distinguishes (singletonReturnSignature [32]) b7271) = true := by
  rw [baseline7271, Bool.true_or]

def b7272 : Bucket := ([4905, 389, 1511], [[9, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7272 : b7272.2.all (fun w => decide (numericShortKey w = b7272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7272 : (mixedCheck b7272 || distinguishes numericPairs b7272) = true := by
  rw [show mixedCheck b7272 = true from (numericMixedCheck_eq b7272).symm.trans (by decide +kernel : numericMixedCheck b7272 = true), Bool.true_or]

private theorem pass7272 : (mixedCheck b7272 || distinguishes numericPairs b7272 || distinguishes (singletonReturnSignature [32]) b7272) = true := by
  rw [baseline7272, Bool.true_or]

def b7273 : Bucket := ([4905, 396, 1554], [[10, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7273 : b7273.2.all (fun w => decide (numericShortKey w = b7273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7273 : (mixedCheck b7273 || distinguishes numericPairs b7273) = true := by
  rw [show mixedCheck b7273 = true from (numericMixedCheck_eq b7273).symm.trans (by decide +kernel : numericMixedCheck b7273 = true), Bool.true_or]

private theorem pass7273 : (mixedCheck b7273 || distinguishes numericPairs b7273 || distinguishes (singletonReturnSignature [32]) b7273) = true := by
  rw [baseline7273, Bool.true_or]

def b7274 : Bucket := ([4905, 403, 1585], [[11, 8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7274 : b7274.2.all (fun w => decide (numericShortKey w = b7274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7274 : (mixedCheck b7274 || distinguishes numericPairs b7274) = true := by
  rw [show mixedCheck b7274 = true from (numericMixedCheck_eq b7274).symm.trans (by decide +kernel : numericMixedCheck b7274 = true), Bool.true_or]

private theorem pass7274 : (mixedCheck b7274 || distinguishes numericPairs b7274 || distinguishes (singletonReturnSignature [32]) b7274) = true := by
  rw [baseline7274, Bool.true_or]

def b7275 : Bucket := ([4905, 404, 1578], [[12, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7275 : b7275.2.all (fun w => decide (numericShortKey w = b7275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7275 : (mixedCheck b7275 || distinguishes numericPairs b7275) = true := by
  rw [show mixedCheck b7275 = true from (numericMixedCheck_eq b7275).symm.trans (by decide +kernel : numericMixedCheck b7275 = true), Bool.true_or]

private theorem pass7275 : (mixedCheck b7275 || distinguishes numericPairs b7275 || distinguishes (singletonReturnSignature [32]) b7275) = true := by
  rw [baseline7275, Bool.true_or]

def b7276 : Bucket := ([4906, 382, 1456], [[8, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7276 : b7276.2.all (fun w => decide (numericShortKey w = b7276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7276 : (mixedCheck b7276 || distinguishes numericPairs b7276) = true := by
  rw [show mixedCheck b7276 = true from (numericMixedCheck_eq b7276).symm.trans (by decide +kernel : numericMixedCheck b7276 = true), Bool.true_or]

private theorem pass7276 : (mixedCheck b7276 || distinguishes numericPairs b7276 || distinguishes (singletonReturnSignature [32]) b7276) = true := by
  rw [baseline7276, Bool.true_or]

def b7277 : Bucket := ([4907, 378, 1395], [[6, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7277 : b7277.2.all (fun w => decide (numericShortKey w = b7277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7277 : (mixedCheck b7277 || distinguishes numericPairs b7277) = true := by
  rw [show mixedCheck b7277 = true from (numericMixedCheck_eq b7277).symm.trans (by decide +kernel : numericMixedCheck b7277 = true), Bool.true_or]

private theorem pass7277 : (mixedCheck b7277 || distinguishes numericPairs b7277 || distinguishes (singletonReturnSignature [32]) b7277) = true := by
  rw [baseline7277, Bool.true_or]

def b7278 : Bucket := ([4907, 386, 1442], [[10, 9, 3, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7278 : b7278.2.all (fun w => decide (numericShortKey w = b7278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7278 : (mixedCheck b7278 || distinguishes numericPairs b7278) = true := by
  rw [show mixedCheck b7278 = true from (numericMixedCheck_eq b7278).symm.trans (by decide +kernel : numericMixedCheck b7278 = true), Bool.true_or]

private theorem pass7278 : (mixedCheck b7278 || distinguishes numericPairs b7278 || distinguishes (singletonReturnSignature [32]) b7278) = true := by
  rw [baseline7278, Bool.true_or]

def b7279 : Bucket := ([4908, 358, 1281], [[8, 8, 6, 4, 4, 4, 1, 1, 1]])

private theorem hs7279 : b7279.2.all (fun w => decide (numericShortKey w = b7279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7279 : (mixedCheck b7279 || distinguishes numericPairs b7279) = true := by
  rw [show mixedCheck b7279 = true from (numericMixedCheck_eq b7279).symm.trans (by decide +kernel : numericMixedCheck b7279 = true), Bool.true_or]

private theorem pass7279 : (mixedCheck b7279 || distinguishes numericPairs b7279 || distinguishes (singletonReturnSignature [32]) b7279) = true := by
  rw [baseline7279, Bool.true_or]

def b7280 : Bucket := ([4908, 369, 1355], [[7, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7280 : b7280.2.all (fun w => decide (numericShortKey w = b7280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7280 : (mixedCheck b7280 || distinguishes numericPairs b7280) = true := by
  rw [show mixedCheck b7280 = true from (numericMixedCheck_eq b7280).symm.trans (by decide +kernel : numericMixedCheck b7280 = true), Bool.true_or]

private theorem pass7280 : (mixedCheck b7280 || distinguishes numericPairs b7280 || distinguishes (singletonReturnSignature [32]) b7280) = true := by
  rw [baseline7280, Bool.true_or]

def b7281 : Bucket := ([4909, 351, 1241], [[7, 6, 6, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs7281 : b7281.2.all (fun w => decide (numericShortKey w = b7281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7281 : (mixedCheck b7281 || distinguishes numericPairs b7281) = true := by
  rw [show mixedCheck b7281 = true from (numericMixedCheck_eq b7281).symm.trans (by decide +kernel : numericMixedCheck b7281 = true), Bool.true_or]

private theorem pass7281 : (mixedCheck b7281 || distinguishes numericPairs b7281 || distinguishes (singletonReturnSignature [32]) b7281) = true := by
  rw [baseline7281, Bool.true_or]

def b7282 : Bucket := ([4909, 392, 1501], [[8, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7282 : b7282.2.all (fun w => decide (numericShortKey w = b7282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7282 : (mixedCheck b7282 || distinguishes numericPairs b7282) = true := by
  rw [show mixedCheck b7282 = true from (numericMixedCheck_eq b7282).symm.trans (by decide +kernel : numericMixedCheck b7282 = true), Bool.true_or]

private theorem pass7282 : (mixedCheck b7282 || distinguishes numericPairs b7282 || distinguishes (singletonReturnSignature [32]) b7282) = true := by
  rw [baseline7282, Bool.true_or]

def b7283 : Bucket := ([4911, 385, 1460], [[10, 10, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7283 : b7283.2.all (fun w => decide (numericShortKey w = b7283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7283 : (mixedCheck b7283 || distinguishes numericPairs b7283) = true := by
  rw [show mixedCheck b7283 = true from (numericMixedCheck_eq b7283).symm.trans (by decide +kernel : numericMixedCheck b7283 = true), Bool.true_or]

private theorem pass7283 : (mixedCheck b7283 || distinguishes numericPairs b7283 || distinguishes (singletonReturnSignature [32]) b7283) = true := by
  rw [baseline7283, Bool.true_or]

def b7284 : Bucket := ([4911, 396, 1546], [[10, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7284 : b7284.2.all (fun w => decide (numericShortKey w = b7284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7284 : (mixedCheck b7284 || distinguishes numericPairs b7284) = true := by
  rw [show mixedCheck b7284 = true from (numericMixedCheck_eq b7284).symm.trans (by decide +kernel : numericMixedCheck b7284 = true), Bool.true_or]

private theorem pass7284 : (mixedCheck b7284 || distinguishes numericPairs b7284 || distinguishes (singletonReturnSignature [32]) b7284) = true := by
  rw [baseline7284, Bool.true_or]

def b7285 : Bucket := ([4913, 384, 1429], [[8, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7285 : b7285.2.all (fun w => decide (numericShortKey w = b7285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7285 : (mixedCheck b7285 || distinguishes numericPairs b7285) = true := by
  rw [show mixedCheck b7285 = true from (numericMixedCheck_eq b7285).symm.trans (by decide +kernel : numericMixedCheck b7285 = true), Bool.true_or]

private theorem pass7285 : (mixedCheck b7285 || distinguishes numericPairs b7285 || distinguishes (singletonReturnSignature [32]) b7285) = true := by
  rw [baseline7285, Bool.true_or]

def b7286 : Bucket := ([4914, 390, 1440], [[8, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7286 : b7286.2.all (fun w => decide (numericShortKey w = b7286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7286 : (mixedCheck b7286 || distinguishes numericPairs b7286) = true := by
  rw [show mixedCheck b7286 = true from (numericMixedCheck_eq b7286).symm.trans (by decide +kernel : numericMixedCheck b7286 = true), Bool.true_or]

private theorem pass7286 : (mixedCheck b7286 || distinguishes numericPairs b7286 || distinguishes (singletonReturnSignature [32]) b7286) = true := by
  rw [baseline7286, Bool.true_or]

def b7287 : Bucket := ([4914, 395, 1557], [[11, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7287 : b7287.2.all (fun w => decide (numericShortKey w = b7287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7287 : (mixedCheck b7287 || distinguishes numericPairs b7287) = true := by
  rw [show mixedCheck b7287 = true from (numericMixedCheck_eq b7287).symm.trans (by decide +kernel : numericMixedCheck b7287 = true), Bool.true_or]

private theorem pass7287 : (mixedCheck b7287 || distinguishes numericPairs b7287 || distinguishes (singletonReturnSignature [32]) b7287) = true := by
  rw [baseline7287, Bool.true_or]

def b7288 : Bucket := ([4915, 408, 1621], [[13, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7288 : b7288.2.all (fun w => decide (numericShortKey w = b7288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7288 : (mixedCheck b7288 || distinguishes numericPairs b7288) = true := by
  rw [show mixedCheck b7288 = true from (numericMixedCheck_eq b7288).symm.trans (by decide +kernel : numericMixedCheck b7288 = true), Bool.true_or]

private theorem pass7288 : (mixedCheck b7288 || distinguishes numericPairs b7288 || distinguishes (singletonReturnSignature [32]) b7288) = true := by
  rw [baseline7288, Bool.true_or]

def b7289 : Bucket := ([4917, 380, 1422], [[8, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7289 : b7289.2.all (fun w => decide (numericShortKey w = b7289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7289 : (mixedCheck b7289 || distinguishes numericPairs b7289) = true := by
  rw [show mixedCheck b7289 = true from (numericMixedCheck_eq b7289).symm.trans (by decide +kernel : numericMixedCheck b7289 = true), Bool.true_or]

private theorem pass7289 : (mixedCheck b7289 || distinguishes numericPairs b7289 || distinguishes (singletonReturnSignature [32]) b7289) = true := by
  rw [baseline7289, Bool.true_or]

def b7290 : Bucket := ([4917, 384, 1471], [[8, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7290 : b7290.2.all (fun w => decide (numericShortKey w = b7290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7290 : (mixedCheck b7290 || distinguishes numericPairs b7290) = true := by
  rw [show mixedCheck b7290 = true from (numericMixedCheck_eq b7290).symm.trans (by decide +kernel : numericMixedCheck b7290 = true), Bool.true_or]

private theorem pass7290 : (mixedCheck b7290 || distinguishes numericPairs b7290 || distinguishes (singletonReturnSignature [32]) b7290) = true := by
  rw [baseline7290, Bool.true_or]

def b7291 : Bucket := ([4917, 403, 1559], [[11, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7291 : b7291.2.all (fun w => decide (numericShortKey w = b7291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7291 : (mixedCheck b7291 || distinguishes numericPairs b7291) = true := by
  rw [show mixedCheck b7291 = true from (numericMixedCheck_eq b7291).symm.trans (by decide +kernel : numericMixedCheck b7291 = true), Bool.true_or]

private theorem pass7291 : (mixedCheck b7291 || distinguishes numericPairs b7291 || distinguishes (singletonReturnSignature [32]) b7291) = true := by
  rw [baseline7291, Bool.true_or]

def b7292 : Bucket := ([4919, 387, 1441], [[8, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7292 : b7292.2.all (fun w => decide (numericShortKey w = b7292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7292 : (mixedCheck b7292 || distinguishes numericPairs b7292) = true := by
  rw [show mixedCheck b7292 = true from (numericMixedCheck_eq b7292).symm.trans (by decide +kernel : numericMixedCheck b7292 = true), Bool.true_or]

private theorem pass7292 : (mixedCheck b7292 || distinguishes numericPairs b7292 || distinguishes (singletonReturnSignature [32]) b7292) = true := by
  rw [baseline7292, Bool.true_or]

def b7293 : Bucket := ([4919, 387, 1463], [[8, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7293 : b7293.2.all (fun w => decide (numericShortKey w = b7293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7293 : (mixedCheck b7293 || distinguishes numericPairs b7293) = true := by
  rw [show mixedCheck b7293 = true from (numericMixedCheck_eq b7293).symm.trans (by decide +kernel : numericMixedCheck b7293 = true), Bool.true_or]

private theorem pass7293 : (mixedCheck b7293 || distinguishes numericPairs b7293 || distinguishes (singletonReturnSignature [32]) b7293) = true := by
  rw [baseline7293, Bool.true_or]

def b7294 : Bucket := ([4919, 394, 1487], [[9, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7294 : b7294.2.all (fun w => decide (numericShortKey w = b7294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7294 : (mixedCheck b7294 || distinguishes numericPairs b7294) = true := by
  rw [show mixedCheck b7294 = true from (numericMixedCheck_eq b7294).symm.trans (by decide +kernel : numericMixedCheck b7294 = true), Bool.true_or]

private theorem pass7294 : (mixedCheck b7294 || distinguishes numericPairs b7294 || distinguishes (singletonReturnSignature [32]) b7294) = true := by
  rw [baseline7294, Bool.true_or]

def b7295 : Bucket := ([4920, 352, 1269], [[9, 6, 5, 5, 5, 4, 1, 1, 1], [9, 6, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs7295 : b7295.2.all (fun w => decide (numericShortKey w = b7295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7295 : (mixedCheck b7295 || distinguishes numericPairs b7295) = true := by
  rw [show mixedCheck b7295 = true from (numericMixedCheck_eq b7295).symm.trans (by decide +kernel : numericMixedCheck b7295 = true), Bool.true_or]

private theorem pass7295 : (mixedCheck b7295 || distinguishes numericPairs b7295 || distinguishes (singletonReturnSignature [32]) b7295) = true := by
  rw [baseline7295, Bool.true_or]

def chunk56 : List Bucket := [b7168, b7169, b7170, b7171, b7172, b7173, b7174, b7175, b7176, b7177, b7178, b7179, b7180, b7181, b7182, b7183, b7184, b7185, b7186, b7187, b7188, b7189, b7190, b7191, b7192, b7193, b7194, b7195, b7196, b7197, b7198, b7199, b7200, b7201, b7202, b7203, b7204, b7205, b7206, b7207, b7208, b7209, b7210, b7211, b7212, b7213, b7214, b7215, b7216, b7217, b7218, b7219, b7220, b7221, b7222, b7223, b7224, b7225, b7226, b7227, b7228, b7229, b7230, b7231, b7232, b7233, b7234, b7235, b7236, b7237, b7238, b7239, b7240, b7241, b7242, b7243, b7244, b7245, b7246, b7247, b7248, b7249, b7250, b7251, b7252, b7253, b7254, b7255, b7256, b7257, b7258, b7259, b7260, b7261, b7262, b7263, b7264, b7265, b7266, b7267, b7268, b7269, b7270, b7271, b7272, b7273, b7274, b7275, b7276, b7277, b7278, b7279, b7280, b7281, b7282, b7283, b7284, b7285, b7286, b7287, b7288, b7289, b7290, b7291, b7292, b7293, b7294, b7295]

theorem chunk56_checks : chunk56.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk56, List.all_cons, List.all_nil, Bool.true_and, pass7168, pass7169, pass7170, pass7171, pass7172, pass7173, pass7174, pass7175, pass7176, pass7177, pass7178, pass7179, pass7180, pass7181, pass7182, pass7183, pass7184, pass7185, pass7186, pass7187, pass7188, pass7189, pass7190, pass7191, pass7192, pass7193, pass7194, pass7195, pass7196, pass7197, pass7198, pass7199, pass7200, pass7201, pass7202, pass7203, pass7204, pass7205, pass7206, pass7207, pass7208, pass7209, pass7210, pass7211, pass7212, pass7213, pass7214, pass7215, pass7216, pass7217, pass7218, pass7219, pass7220, pass7221, pass7222, pass7223, pass7224, pass7225, pass7226, pass7227, pass7228, pass7229, pass7230, pass7231, pass7232, pass7233, pass7234, pass7235, pass7236, pass7237, pass7238, pass7239, pass7240, pass7241, pass7242, pass7243, pass7244, pass7245, pass7246, pass7247, pass7248, pass7249, pass7250, pass7251, pass7252, pass7253, pass7254, pass7255, pass7256, pass7257, pass7258, pass7259, pass7260, pass7261, pass7262, pass7263, pass7264, pass7265, pass7266, pass7267, pass7268, pass7269, pass7270, pass7271, pass7272, pass7273, pass7274, pass7275, pass7276, pass7277, pass7278, pass7279, pass7280, pass7281, pass7282, pass7283, pass7284, pass7285, pass7286, pass7287, pass7288, pass7289, pass7290, pass7291, pass7292, pass7293, pass7294, pass7295]

theorem chunk56_keys : chunk56.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk56, List.all_cons, List.all_nil, Bool.true_and, hs7168, hs7169, hs7170, hs7171, hs7172, hs7173, hs7174, hs7175, hs7176, hs7177, hs7178, hs7179, hs7180, hs7181, hs7182, hs7183, hs7184, hs7185, hs7186, hs7187, hs7188, hs7189, hs7190, hs7191, hs7192, hs7193, hs7194, hs7195, hs7196, hs7197, hs7198, hs7199, hs7200, hs7201, hs7202, hs7203, hs7204, hs7205, hs7206, hs7207, hs7208, hs7209, hs7210, hs7211, hs7212, hs7213, hs7214, hs7215, hs7216, hs7217, hs7218, hs7219, hs7220, hs7221, hs7222, hs7223, hs7224, hs7225, hs7226, hs7227, hs7228, hs7229, hs7230, hs7231, hs7232, hs7233, hs7234, hs7235, hs7236, hs7237, hs7238, hs7239, hs7240, hs7241, hs7242, hs7243, hs7244, hs7245, hs7246, hs7247, hs7248, hs7249, hs7250, hs7251, hs7252, hs7253, hs7254, hs7255, hs7256, hs7257, hs7258, hs7259, hs7260, hs7261, hs7262, hs7263, hs7264, hs7265, hs7266, hs7267, hs7268, hs7269, hs7270, hs7271, hs7272, hs7273, hs7274, hs7275, hs7276, hs7277, hs7278, hs7279, hs7280, hs7281, hs7282, hs7283, hs7284, hs7285, hs7286, hs7287, hs7288, hs7289, hs7290, hs7291, hs7292, hs7293, hs7294, hs7295]

end AllDiagrams.NumericCompact37
