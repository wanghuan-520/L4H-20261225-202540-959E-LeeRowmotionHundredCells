import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6144 : Bucket := ([4241, 350, 1289], [[10, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6144 : b6144.2.all (fun w => decide (numericShortKey w = b6144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6144 : (mixedCheck b6144 || distinguishes numericPairs b6144) = true := by
  rw [show mixedCheck b6144 = true from (numericMixedCheck_eq b6144).symm.trans (by decide +kernel : numericMixedCheck b6144 = true), Bool.true_or]

private theorem pass6144 : (mixedCheck b6144 || distinguishes numericPairs b6144 || distinguishes (singletonReturnSignature [10,15]) b6144) = true := by
  rw [baseline6144, Bool.true_or]

def b6145 : Bucket := ([4241, 355, 1316], [[9, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6145 : b6145.2.all (fun w => decide (numericShortKey w = b6145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6145 : (mixedCheck b6145 || distinguishes numericPairs b6145) = true := by
  rw [show mixedCheck b6145 = true from (numericMixedCheck_eq b6145).symm.trans (by decide +kernel : numericMixedCheck b6145 = true), Bool.true_or]

private theorem pass6145 : (mixedCheck b6145 || distinguishes numericPairs b6145 || distinguishes (singletonReturnSignature [10,15]) b6145) = true := by
  rw [baseline6145, Bool.true_or]

def b6146 : Bucket := ([4242, 337, 1187], [[7, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6146 : b6146.2.all (fun w => decide (numericShortKey w = b6146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6146 : (mixedCheck b6146 || distinguishes numericPairs b6146) = true := by
  rw [show mixedCheck b6146 = true from (numericMixedCheck_eq b6146).symm.trans (by decide +kernel : numericMixedCheck b6146 = true), Bool.true_or]

private theorem pass6146 : (mixedCheck b6146 || distinguishes numericPairs b6146 || distinguishes (singletonReturnSignature [10,15]) b6146) = true := by
  rw [baseline6146, Bool.true_or]

def b6147 : Bucket := ([4243, 328, 1135], [[8, 7, 5, 3, 3, 3, 3, 2, 1]])

private theorem hs6147 : b6147.2.all (fun w => decide (numericShortKey w = b6147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6147 : (mixedCheck b6147 || distinguishes numericPairs b6147) = true := by
  rw [show mixedCheck b6147 = true from (numericMixedCheck_eq b6147).symm.trans (by decide +kernel : numericMixedCheck b6147 = true), Bool.true_or]

private theorem pass6147 : (mixedCheck b6147 || distinguishes numericPairs b6147 || distinguishes (singletonReturnSignature [10,15]) b6147) = true := by
  rw [baseline6147, Bool.true_or]

def b6148 : Bucket := ([4243, 354, 1322], [[10, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6148 : b6148.2.all (fun w => decide (numericShortKey w = b6148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6148 : (mixedCheck b6148 || distinguishes numericPairs b6148) = true := by
  rw [show mixedCheck b6148 = true from (numericMixedCheck_eq b6148).symm.trans (by decide +kernel : numericMixedCheck b6148 = true), Bool.true_or]

private theorem pass6148 : (mixedCheck b6148 || distinguishes numericPairs b6148 || distinguishes (singletonReturnSignature [10,15]) b6148) = true := by
  rw [baseline6148, Bool.true_or]

def b6149 : Bucket := ([4244, 358, 1340], [[11, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6149 : b6149.2.all (fun w => decide (numericShortKey w = b6149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6149 : (mixedCheck b6149 || distinguishes numericPairs b6149) = true := by
  rw [show mixedCheck b6149 = true from (numericMixedCheck_eq b6149).symm.trans (by decide +kernel : numericMixedCheck b6149 = true), Bool.true_or]

private theorem pass6149 : (mixedCheck b6149 || distinguishes numericPairs b6149 || distinguishes (singletonReturnSignature [10,15]) b6149) = true := by
  rw [baseline6149, Bool.true_or]

def b6150 : Bucket := ([4245, 332, 1177], [[7, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6150 : b6150.2.all (fun w => decide (numericShortKey w = b6150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6150 : (mixedCheck b6150 || distinguishes numericPairs b6150) = true := by
  rw [show mixedCheck b6150 = true from (numericMixedCheck_eq b6150).symm.trans (by decide +kernel : numericMixedCheck b6150 = true), Bool.true_or]

private theorem pass6150 : (mixedCheck b6150 || distinguishes numericPairs b6150 || distinguishes (singletonReturnSignature [10,15]) b6150) = true := by
  rw [baseline6150, Bool.true_or]

def b6151 : Bucket := ([4245, 334, 1183], [[8, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6151 : b6151.2.all (fun w => decide (numericShortKey w = b6151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6151 : (mixedCheck b6151 || distinguishes numericPairs b6151) = true := by
  rw [show mixedCheck b6151 = true from (numericMixedCheck_eq b6151).symm.trans (by decide +kernel : numericMixedCheck b6151 = true), Bool.true_or]

private theorem pass6151 : (mixedCheck b6151 || distinguishes numericPairs b6151 || distinguishes (singletonReturnSignature [10,15]) b6151) = true := by
  rw [baseline6151, Bool.true_or]

def b6152 : Bucket := ([4245, 336, 1169], [[8, 7, 6, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6152 : b6152.2.all (fun w => decide (numericShortKey w = b6152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6152 : (mixedCheck b6152 || distinguishes numericPairs b6152) = true := by
  rw [show mixedCheck b6152 = true from (numericMixedCheck_eq b6152).symm.trans (by decide +kernel : numericMixedCheck b6152 = true), Bool.true_or]

private theorem pass6152 : (mixedCheck b6152 || distinguishes numericPairs b6152 || distinguishes (singletonReturnSignature [10,15]) b6152) = true := by
  rw [baseline6152, Bool.true_or]

def b6153 : Bucket := ([4245, 342, 1206], [[8, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6153 : b6153.2.all (fun w => decide (numericShortKey w = b6153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6153 : (mixedCheck b6153 || distinguishes numericPairs b6153) = true := by
  rw [show mixedCheck b6153 = true from (numericMixedCheck_eq b6153).symm.trans (by decide +kernel : numericMixedCheck b6153 = true), Bool.true_or]

private theorem pass6153 : (mixedCheck b6153 || distinguishes numericPairs b6153 || distinguishes (singletonReturnSignature [10,15]) b6153) = true := by
  rw [baseline6153, Bool.true_or]

def b6154 : Bucket := ([4245, 344, 1236], [[7, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6154 : b6154.2.all (fun w => decide (numericShortKey w = b6154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6154 : (mixedCheck b6154 || distinguishes numericPairs b6154) = true := by
  rw [show mixedCheck b6154 = true from (numericMixedCheck_eq b6154).symm.trans (by decide +kernel : numericMixedCheck b6154 = true), Bool.true_or]

private theorem pass6154 : (mixedCheck b6154 || distinguishes numericPairs b6154 || distinguishes (singletonReturnSignature [10,15]) b6154) = true := by
  rw [baseline6154, Bool.true_or]

def b6155 : Bucket := ([4245, 344, 1247], [[8, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6155 : b6155.2.all (fun w => decide (numericShortKey w = b6155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6155 : (mixedCheck b6155 || distinguishes numericPairs b6155) = true := by
  rw [show mixedCheck b6155 = true from (numericMixedCheck_eq b6155).symm.trans (by decide +kernel : numericMixedCheck b6155 = true), Bool.true_or]

private theorem pass6155 : (mixedCheck b6155 || distinguishes numericPairs b6155 || distinguishes (singletonReturnSignature [10,15]) b6155) = true := by
  rw [baseline6155, Bool.true_or]

def b6156 : Bucket := ([4245, 351, 1257], [[8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6156 : b6156.2.all (fun w => decide (numericShortKey w = b6156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6156 : (mixedCheck b6156 || distinguishes numericPairs b6156) = true := by
  rw [show mixedCheck b6156 = true from (numericMixedCheck_eq b6156).symm.trans (by decide +kernel : numericMixedCheck b6156 = true), Bool.true_or]

private theorem pass6156 : (mixedCheck b6156 || distinguishes numericPairs b6156 || distinguishes (singletonReturnSignature [10,15]) b6156) = true := by
  rw [baseline6156, Bool.true_or]

def b6157 : Bucket := ([4246, 338, 1204], [[7, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6157 : b6157.2.all (fun w => decide (numericShortKey w = b6157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6157 : (mixedCheck b6157 || distinguishes numericPairs b6157) = true := by
  rw [show mixedCheck b6157 = true from (numericMixedCheck_eq b6157).symm.trans (by decide +kernel : numericMixedCheck b6157 = true), Bool.true_or]

private theorem pass6157 : (mixedCheck b6157 || distinguishes numericPairs b6157 || distinguishes (singletonReturnSignature [10,15]) b6157) = true := by
  rw [baseline6157, Bool.true_or]

def b6158 : Bucket := ([4246, 354, 1300], [[9, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6158 : b6158.2.all (fun w => decide (numericShortKey w = b6158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6158 : (mixedCheck b6158 || distinguishes numericPairs b6158) = true := by
  rw [show mixedCheck b6158 = true from (numericMixedCheck_eq b6158).symm.trans (by decide +kernel : numericMixedCheck b6158 = true), Bool.true_or]

private theorem pass6158 : (mixedCheck b6158 || distinguishes numericPairs b6158 || distinguishes (singletonReturnSignature [10,15]) b6158) = true := by
  rw [baseline6158, Bool.true_or]

def b6159 : Bucket := ([4247, 347, 1269], [[10, 7, 6, 2, 2, 2, 2, 2, 1, 1], [10, 8, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6159 : b6159.2.all (fun w => decide (numericShortKey w = b6159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6159 : (mixedCheck b6159 || distinguishes numericPairs b6159) = true := by
  rw [show mixedCheck b6159 = true from (numericMixedCheck_eq b6159).symm.trans (by decide +kernel : numericMixedCheck b6159 = true), Bool.true_or]

private theorem pass6159 : (mixedCheck b6159 || distinguishes numericPairs b6159 || distinguishes (singletonReturnSignature [10,15]) b6159) = true := by
  rw [baseline6159, Bool.true_or]

def b6160 : Bucket := ([4247, 361, 1362], [[11, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6160 : b6160.2.all (fun w => decide (numericShortKey w = b6160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6160 : (mixedCheck b6160 || distinguishes numericPairs b6160) = true := by
  rw [show mixedCheck b6160 = true from (numericMixedCheck_eq b6160).symm.trans (by decide +kernel : numericMixedCheck b6160 = true), Bool.true_or]

private theorem pass6160 : (mixedCheck b6160 || distinguishes numericPairs b6160 || distinguishes (singletonReturnSignature [10,15]) b6160) = true := by
  rw [baseline6160, Bool.true_or]

def b6161 : Bucket := ([4249, 341, 1223], [[8, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6161 : b6161.2.all (fun w => decide (numericShortKey w = b6161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6161 : (mixedCheck b6161 || distinguishes numericPairs b6161) = true := by
  rw [show mixedCheck b6161 = true from (numericMixedCheck_eq b6161).symm.trans (by decide +kernel : numericMixedCheck b6161 = true), Bool.true_or]

private theorem pass6161 : (mixedCheck b6161 || distinguishes numericPairs b6161 || distinguishes (singletonReturnSignature [10,15]) b6161) = true := by
  rw [baseline6161, Bool.true_or]

def b6162 : Bucket := ([4250, 325, 1135], [[7, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6162 : b6162.2.all (fun w => decide (numericShortKey w = b6162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6162 : (mixedCheck b6162 || distinguishes numericPairs b6162) = true := by
  rw [show mixedCheck b6162 = true from (numericMixedCheck_eq b6162).symm.trans (by decide +kernel : numericMixedCheck b6162 = true), Bool.true_or]

private theorem pass6162 : (mixedCheck b6162 || distinguishes numericPairs b6162 || distinguishes (singletonReturnSignature [10,15]) b6162) = true := by
  rw [baseline6162, Bool.true_or]

def b6163 : Bucket := ([4250, 335, 1181], [[7, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6163 : b6163.2.all (fun w => decide (numericShortKey w = b6163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6163 : (mixedCheck b6163 || distinguishes numericPairs b6163) = true := by
  rw [show mixedCheck b6163 = true from (numericMixedCheck_eq b6163).symm.trans (by decide +kernel : numericMixedCheck b6163 = true), Bool.true_or]

private theorem pass6163 : (mixedCheck b6163 || distinguishes numericPairs b6163 || distinguishes (singletonReturnSignature [10,15]) b6163) = true := by
  rw [baseline6163, Bool.true_or]

def b6164 : Bucket := ([4250, 340, 1209], [[7, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6164 : b6164.2.all (fun w => decide (numericShortKey w = b6164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6164 : (mixedCheck b6164 || distinguishes numericPairs b6164) = true := by
  rw [show mixedCheck b6164 = true from (numericMixedCheck_eq b6164).symm.trans (by decide +kernel : numericMixedCheck b6164 = true), Bool.true_or]

private theorem pass6164 : (mixedCheck b6164 || distinguishes numericPairs b6164 || distinguishes (singletonReturnSignature [10,15]) b6164) = true := by
  rw [baseline6164, Bool.true_or]

def b6165 : Bucket := ([4250, 343, 1236], [[7, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6165 : b6165.2.all (fun w => decide (numericShortKey w = b6165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6165 : (mixedCheck b6165 || distinguishes numericPairs b6165) = true := by
  rw [show mixedCheck b6165 = true from (numericMixedCheck_eq b6165).symm.trans (by decide +kernel : numericMixedCheck b6165 = true), Bool.true_or]

private theorem pass6165 : (mixedCheck b6165 || distinguishes numericPairs b6165 || distinguishes (singletonReturnSignature [10,15]) b6165) = true := by
  rw [baseline6165, Bool.true_or]

def b6166 : Bucket := ([4250, 349, 1260], [[8, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6166 : b6166.2.all (fun w => decide (numericShortKey w = b6166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6166 : (mixedCheck b6166 || distinguishes numericPairs b6166) = true := by
  rw [show mixedCheck b6166 = true from (numericMixedCheck_eq b6166).symm.trans (by decide +kernel : numericMixedCheck b6166 = true), Bool.true_or]

private theorem pass6166 : (mixedCheck b6166 || distinguishes numericPairs b6166 || distinguishes (singletonReturnSignature [10,15]) b6166) = true := by
  rw [baseline6166, Bool.true_or]

def b6167 : Bucket := ([4251, 323, 1113], [[7, 6, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs6167 : b6167.2.all (fun w => decide (numericShortKey w = b6167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6167 : (mixedCheck b6167 || distinguishes numericPairs b6167) = true := by
  rw [show mixedCheck b6167 = true from (numericMixedCheck_eq b6167).symm.trans (by decide +kernel : numericMixedCheck b6167 = true), Bool.true_or]

private theorem pass6167 : (mixedCheck b6167 || distinguishes numericPairs b6167 || distinguishes (singletonReturnSignature [10,15]) b6167) = true := by
  rw [baseline6167, Bool.true_or]

def b6168 : Bucket := ([4251, 332, 1168], [[8, 6, 6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs6168 : b6168.2.all (fun w => decide (numericShortKey w = b6168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6168 : (mixedCheck b6168 || distinguishes numericPairs b6168) = true := by
  rw [show mixedCheck b6168 = true from (numericMixedCheck_eq b6168).symm.trans (by decide +kernel : numericMixedCheck b6168 = true), Bool.true_or]

private theorem pass6168 : (mixedCheck b6168 || distinguishes numericPairs b6168 || distinguishes (singletonReturnSignature [10,15]) b6168) = true := by
  rw [baseline6168, Bool.true_or]

def b6169 : Bucket := ([4252, 355, 1305], [[9, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6169 : b6169.2.all (fun w => decide (numericShortKey w = b6169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6169 : (mixedCheck b6169 || distinguishes numericPairs b6169) = true := by
  rw [show mixedCheck b6169 = true from (numericMixedCheck_eq b6169).symm.trans (by decide +kernel : numericMixedCheck b6169 = true), Bool.true_or]

private theorem pass6169 : (mixedCheck b6169 || distinguishes numericPairs b6169 || distinguishes (singletonReturnSignature [10,15]) b6169) = true := by
  rw [baseline6169, Bool.true_or]

def b6170 : Bucket := ([4252, 363, 1369], [[12, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6170 : b6170.2.all (fun w => decide (numericShortKey w = b6170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6170 : (mixedCheck b6170 || distinguishes numericPairs b6170) = true := by
  rw [show mixedCheck b6170 = true from (numericMixedCheck_eq b6170).symm.trans (by decide +kernel : numericMixedCheck b6170 = true), Bool.true_or]

private theorem pass6170 : (mixedCheck b6170 || distinguishes numericPairs b6170 || distinguishes (singletonReturnSignature [10,15]) b6170) = true := by
  rw [baseline6170, Bool.true_or]

def b6171 : Bucket := ([4253, 338, 1195], [[7, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6171 : b6171.2.all (fun w => decide (numericShortKey w = b6171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6171 : (mixedCheck b6171 || distinguishes numericPairs b6171) = true := by
  rw [show mixedCheck b6171 = true from (numericMixedCheck_eq b6171).symm.trans (by decide +kernel : numericMixedCheck b6171 = true), Bool.true_or]

private theorem pass6171 : (mixedCheck b6171 || distinguishes numericPairs b6171 || distinguishes (singletonReturnSignature [10,15]) b6171) = true := by
  rw [baseline6171, Bool.true_or]

def b6172 : Bucket := ([4253, 344, 1262], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6172 : b6172.2.all (fun w => decide (numericShortKey w = b6172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6172 : (mixedCheck b6172 || distinguishes numericPairs b6172) = true := by
  rw [show mixedCheck b6172 = true from (numericMixedCheck_eq b6172).symm.trans (by decide +kernel : numericMixedCheck b6172 = true), Bool.true_or]

private theorem pass6172 : (mixedCheck b6172 || distinguishes numericPairs b6172 || distinguishes (singletonReturnSignature [10,15]) b6172) = true := by
  rw [baseline6172, Bool.true_or]

def b6173 : Bucket := ([4253, 360, 1353], [[12, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6173 : b6173.2.all (fun w => decide (numericShortKey w = b6173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6173 : (mixedCheck b6173 || distinguishes numericPairs b6173) = true := by
  rw [show mixedCheck b6173 = true from (numericMixedCheck_eq b6173).symm.trans (by decide +kernel : numericMixedCheck b6173 = true), Bool.true_or]

private theorem pass6173 : (mixedCheck b6173 || distinguishes numericPairs b6173 || distinguishes (singletonReturnSignature [10,15]) b6173) = true := by
  rw [baseline6173, Bool.true_or]

def b6174 : Bucket := ([4254, 358, 1344], [[11, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6174 : b6174.2.all (fun w => decide (numericShortKey w = b6174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6174 : (mixedCheck b6174 || distinguishes numericPairs b6174) = true := by
  rw [show mixedCheck b6174 = true from (numericMixedCheck_eq b6174).symm.trans (by decide +kernel : numericMixedCheck b6174 = true), Bool.true_or]

private theorem pass6174 : (mixedCheck b6174 || distinguishes numericPairs b6174 || distinguishes (singletonReturnSignature [10,15]) b6174) = true := by
  rw [baseline6174, Bool.true_or]

def b6175 : Bucket := ([4255, 329, 1144], [[7, 7, 5, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs6175 : b6175.2.all (fun w => decide (numericShortKey w = b6175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6175 : (mixedCheck b6175 || distinguishes numericPairs b6175) = true := by
  rw [show mixedCheck b6175 = true from (numericMixedCheck_eq b6175).symm.trans (by decide +kernel : numericMixedCheck b6175 = true), Bool.true_or]

private theorem pass6175 : (mixedCheck b6175 || distinguishes numericPairs b6175 || distinguishes (singletonReturnSignature [10,15]) b6175) = true := by
  rw [baseline6175, Bool.true_or]

def b6176 : Bucket := ([4255, 334, 1169], [[8, 6, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs6176 : b6176.2.all (fun w => decide (numericShortKey w = b6176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6176 : (mixedCheck b6176 || distinguishes numericPairs b6176) = true := by
  rw [show mixedCheck b6176 = true from (numericMixedCheck_eq b6176).symm.trans (by decide +kernel : numericMixedCheck b6176 = true), Bool.true_or]

private theorem pass6176 : (mixedCheck b6176 || distinguishes numericPairs b6176 || distinguishes (singletonReturnSignature [10,15]) b6176) = true := by
  rw [baseline6176, Bool.true_or]

def b6177 : Bucket := ([4256, 330, 1158], [[8, 6, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6177 : b6177.2.all (fun w => decide (numericShortKey w = b6177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6177 : (mixedCheck b6177 || distinguishes numericPairs b6177) = true := by
  rw [show mixedCheck b6177 = true from (numericMixedCheck_eq b6177).symm.trans (by decide +kernel : numericMixedCheck b6177 = true), Bool.true_or]

private theorem pass6177 : (mixedCheck b6177 || distinguishes numericPairs b6177 || distinguishes (singletonReturnSignature [10,15]) b6177) = true := by
  rw [baseline6177, Bool.true_or]

def b6178 : Bucket := ([4256, 339, 1192], [[7, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6178 : b6178.2.all (fun w => decide (numericShortKey w = b6178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6178 : (mixedCheck b6178 || distinguishes numericPairs b6178) = true := by
  rw [show mixedCheck b6178 = true from (numericMixedCheck_eq b6178).symm.trans (by decide +kernel : numericMixedCheck b6178 = true), Bool.true_or]

private theorem pass6178 : (mixedCheck b6178 || distinguishes numericPairs b6178 || distinguishes (singletonReturnSignature [10,15]) b6178) = true := by
  rw [baseline6178, Bool.true_or]

def b6179 : Bucket := ([4256, 342, 1250], [[9, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6179 : b6179.2.all (fun w => decide (numericShortKey w = b6179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6179 : (mixedCheck b6179 || distinguishes numericPairs b6179) = true := by
  rw [show mixedCheck b6179 = true from (numericMixedCheck_eq b6179).symm.trans (by decide +kernel : numericMixedCheck b6179 = true), Bool.true_or]

private theorem pass6179 : (mixedCheck b6179 || distinguishes numericPairs b6179 || distinguishes (singletonReturnSignature [10,15]) b6179) = true := by
  rw [baseline6179, Bool.true_or]

def b6180 : Bucket := ([4257, 325, 1144], [[8, 5, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs6180 : b6180.2.all (fun w => decide (numericShortKey w = b6180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6180 : (mixedCheck b6180 || distinguishes numericPairs b6180) = true := by
  rw [show mixedCheck b6180 = true from (numericMixedCheck_eq b6180).symm.trans (by decide +kernel : numericMixedCheck b6180 = true), Bool.true_or]

private theorem pass6180 : (mixedCheck b6180 || distinguishes numericPairs b6180 || distinguishes (singletonReturnSignature [10,15]) b6180) = true := by
  rw [baseline6180, Bool.true_or]

def b6181 : Bucket := ([4258, 327, 1139], [[7, 7, 5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs6181 : b6181.2.all (fun w => decide (numericShortKey w = b6181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6181 : (mixedCheck b6181 || distinguishes numericPairs b6181) = true := by
  rw [show mixedCheck b6181 = true from (numericMixedCheck_eq b6181).symm.trans (by decide +kernel : numericMixedCheck b6181 = true), Bool.true_or]

private theorem pass6181 : (mixedCheck b6181 || distinguishes numericPairs b6181 || distinguishes (singletonReturnSignature [10,15]) b6181) = true := by
  rw [baseline6181, Bool.true_or]

def b6182 : Bucket := ([4258, 357, 1335], [[10, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6182 : b6182.2.all (fun w => decide (numericShortKey w = b6182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6182 : (mixedCheck b6182 || distinguishes numericPairs b6182) = true := by
  rw [show mixedCheck b6182 = true from (numericMixedCheck_eq b6182).symm.trans (by decide +kernel : numericMixedCheck b6182 = true), Bool.true_or]

private theorem pass6182 : (mixedCheck b6182 || distinguishes numericPairs b6182 || distinguishes (singletonReturnSignature [10,15]) b6182) = true := by
  rw [baseline6182, Bool.true_or]

def b6183 : Bucket := ([4258, 358, 1352], [[11, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6183 : b6183.2.all (fun w => decide (numericShortKey w = b6183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6183 : (mixedCheck b6183 || distinguishes numericPairs b6183) = true := by
  rw [show mixedCheck b6183 = true from (numericMixedCheck_eq b6183).symm.trans (by decide +kernel : numericMixedCheck b6183 = true), Bool.true_or]

private theorem pass6183 : (mixedCheck b6183 || distinguishes numericPairs b6183 || distinguishes (singletonReturnSignature [10,15]) b6183) = true := by
  rw [baseline6183, Bool.true_or]

def b6184 : Bucket := ([4259, 326, 1129], [[8, 8, 7, 4, 3, 2, 1, 1, 1]])

private theorem hs6184 : b6184.2.all (fun w => decide (numericShortKey w = b6184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6184 : (mixedCheck b6184 || distinguishes numericPairs b6184) = true := by
  rw [show mixedCheck b6184 = true from (numericMixedCheck_eq b6184).symm.trans (by decide +kernel : numericMixedCheck b6184 = true), Bool.true_or]

private theorem pass6184 : (mixedCheck b6184 || distinguishes numericPairs b6184 || distinguishes (singletonReturnSignature [10,15]) b6184) = true := by
  rw [baseline6184, Bool.true_or]

def b6185 : Bucket := ([4259, 347, 1254], [[9, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6185 : b6185.2.all (fun w => decide (numericShortKey w = b6185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6185 : (mixedCheck b6185 || distinguishes numericPairs b6185) = true := by
  rw [show mixedCheck b6185 = true from (numericMixedCheck_eq b6185).symm.trans (by decide +kernel : numericMixedCheck b6185 = true), Bool.true_or]

private theorem pass6185 : (mixedCheck b6185 || distinguishes numericPairs b6185 || distinguishes (singletonReturnSignature [10,15]) b6185) = true := by
  rw [baseline6185, Bool.true_or]

def b6186 : Bucket := ([4259, 363, 1368], [[12, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6186 : b6186.2.all (fun w => decide (numericShortKey w = b6186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6186 : (mixedCheck b6186 || distinguishes numericPairs b6186) = true := by
  rw [show mixedCheck b6186 = true from (numericMixedCheck_eq b6186).symm.trans (by decide +kernel : numericMixedCheck b6186 = true), Bool.true_or]

private theorem pass6186 : (mixedCheck b6186 || distinguishes numericPairs b6186 || distinguishes (singletonReturnSignature [10,15]) b6186) = true := by
  rw [baseline6186, Bool.true_or]

def b6187 : Bucket := ([4261, 351, 1282], [[10, 9, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6187 : b6187.2.all (fun w => decide (numericShortKey w = b6187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6187 : (mixedCheck b6187 || distinguishes numericPairs b6187) = true := by
  rw [show mixedCheck b6187 = true from (numericMixedCheck_eq b6187).symm.trans (by decide +kernel : numericMixedCheck b6187 = true), Bool.true_or]

private theorem pass6187 : (mixedCheck b6187 || distinguishes numericPairs b6187 || distinguishes (singletonReturnSignature [10,15]) b6187) = true := by
  rw [baseline6187, Bool.true_or]

def b6188 : Bucket := ([4265, 332, 1178], [[7, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6188 : b6188.2.all (fun w => decide (numericShortKey w = b6188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6188 : (mixedCheck b6188 || distinguishes numericPairs b6188) = true := by
  rw [show mixedCheck b6188 = true from (numericMixedCheck_eq b6188).symm.trans (by decide +kernel : numericMixedCheck b6188 = true), Bool.true_or]

private theorem pass6188 : (mixedCheck b6188 || distinguishes numericPairs b6188 || distinguishes (singletonReturnSignature [10,15]) b6188) = true := by
  rw [baseline6188, Bool.true_or]

def b6189 : Bucket := ([4265, 335, 1187], [[9, 5, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs6189 : b6189.2.all (fun w => decide (numericShortKey w = b6189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6189 : (mixedCheck b6189 || distinguishes numericPairs b6189) = true := by
  rw [show mixedCheck b6189 = true from (numericMixedCheck_eq b6189).symm.trans (by decide +kernel : numericMixedCheck b6189 = true), Bool.true_or]

private theorem pass6189 : (mixedCheck b6189 || distinguishes numericPairs b6189 || distinguishes (singletonReturnSignature [10,15]) b6189) = true := by
  rw [baseline6189, Bool.true_or]

def b6190 : Bucket := ([4265, 338, 1182], [[8, 8, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs6190 : b6190.2.all (fun w => decide (numericShortKey w = b6190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6190 : (mixedCheck b6190 || distinguishes numericPairs b6190) = true := by
  rw [show mixedCheck b6190 = true from (numericMixedCheck_eq b6190).symm.trans (by decide +kernel : numericMixedCheck b6190 = true), Bool.true_or]

private theorem pass6190 : (mixedCheck b6190 || distinguishes numericPairs b6190 || distinguishes (singletonReturnSignature [10,15]) b6190) = true := by
  rw [baseline6190, Bool.true_or]

def b6191 : Bucket := ([4265, 341, 1215], [[7, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6191 : b6191.2.all (fun w => decide (numericShortKey w = b6191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6191 : (mixedCheck b6191 || distinguishes numericPairs b6191) = true := by
  rw [show mixedCheck b6191 = true from (numericMixedCheck_eq b6191).symm.trans (by decide +kernel : numericMixedCheck b6191 = true), Bool.true_or]

private theorem pass6191 : (mixedCheck b6191 || distinguishes numericPairs b6191 || distinguishes (singletonReturnSignature [10,15]) b6191) = true := by
  rw [baseline6191, Bool.true_or]

def b6192 : Bucket := ([4266, 333, 1174], [[7, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6192 : b6192.2.all (fun w => decide (numericShortKey w = b6192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6192 : (mixedCheck b6192 || distinguishes numericPairs b6192) = true := by
  rw [show mixedCheck b6192 = true from (numericMixedCheck_eq b6192).symm.trans (by decide +kernel : numericMixedCheck b6192 = true), Bool.true_or]

private theorem pass6192 : (mixedCheck b6192 || distinguishes numericPairs b6192 || distinguishes (singletonReturnSignature [10,15]) b6192) = true := by
  rw [baseline6192, Bool.true_or]

def b6193 : Bucket := ([4268, 321, 1121], [[9, 6, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs6193 : b6193.2.all (fun w => decide (numericShortKey w = b6193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6193 : (mixedCheck b6193 || distinguishes numericPairs b6193) = true := by
  rw [show mixedCheck b6193 = true from (numericMixedCheck_eq b6193).symm.trans (by decide +kernel : numericMixedCheck b6193 = true), Bool.true_or]

private theorem pass6193 : (mixedCheck b6193 || distinguishes numericPairs b6193 || distinguishes (singletonReturnSignature [10,15]) b6193) = true := by
  rw [baseline6193, Bool.true_or]

def b6194 : Bucket := ([4268, 345, 1247], [[9, 9, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6194 : b6194.2.all (fun w => decide (numericShortKey w = b6194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6194 : (mixedCheck b6194 || distinguishes numericPairs b6194) = true := by
  rw [show mixedCheck b6194 = true from (numericMixedCheck_eq b6194).symm.trans (by decide +kernel : numericMixedCheck b6194 = true), Bool.true_or]

private theorem pass6194 : (mixedCheck b6194 || distinguishes numericPairs b6194 || distinguishes (singletonReturnSignature [10,15]) b6194) = true := by
  rw [baseline6194, Bool.true_or]

def b6195 : Bucket := ([4270, 332, 1175], [[9, 5, 5, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 1, 1, 1, 1]])

private theorem hs6195 : b6195.2.all (fun w => decide (numericShortKey w = b6195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6195 : (mixedCheck b6195 || distinguishes numericPairs b6195) = true := by
  rw [show mixedCheck b6195 = true from (numericMixedCheck_eq b6195).symm.trans (by decide +kernel : numericMixedCheck b6195 = true), Bool.true_or]

private theorem pass6195 : (mixedCheck b6195 || distinguishes numericPairs b6195 || distinguishes (singletonReturnSignature [10,15]) b6195) = true := by
  rw [baseline6195, Bool.true_or]

def b6196 : Bucket := ([4270, 336, 1184], [[7, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6196 : b6196.2.all (fun w => decide (numericShortKey w = b6196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6196 : (mixedCheck b6196 || distinguishes numericPairs b6196) = true := by
  rw [show mixedCheck b6196 = true from (numericMixedCheck_eq b6196).symm.trans (by decide +kernel : numericMixedCheck b6196 = true), Bool.true_or]

private theorem pass6196 : (mixedCheck b6196 || distinguishes numericPairs b6196 || distinguishes (singletonReturnSignature [10,15]) b6196) = true := by
  rw [baseline6196, Bool.true_or]

def b6197 : Bucket := ([4271, 330, 1164], [[7, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6197 : b6197.2.all (fun w => decide (numericShortKey w = b6197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6197 : (mixedCheck b6197 || distinguishes numericPairs b6197) = true := by
  rw [show mixedCheck b6197 = true from (numericMixedCheck_eq b6197).symm.trans (by decide +kernel : numericMixedCheck b6197 = true), Bool.true_or]

private theorem pass6197 : (mixedCheck b6197 || distinguishes numericPairs b6197 || distinguishes (singletonReturnSignature [10,15]) b6197) = true := by
  rw [baseline6197, Bool.true_or]

def b6198 : Bucket := ([4271, 352, 1281], [[9, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6198 : b6198.2.all (fun w => decide (numericShortKey w = b6198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6198 : (mixedCheck b6198 || distinguishes numericPairs b6198) = true := by
  rw [show mixedCheck b6198 = true from (numericMixedCheck_eq b6198).symm.trans (by decide +kernel : numericMixedCheck b6198 = true), Bool.true_or]

private theorem pass6198 : (mixedCheck b6198 || distinguishes numericPairs b6198 || distinguishes (singletonReturnSignature [10,15]) b6198) = true := by
  rw [baseline6198, Bool.true_or]

def b6199 : Bucket := ([4271, 362, 1366], [[12, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6199 : b6199.2.all (fun w => decide (numericShortKey w = b6199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6199 : (mixedCheck b6199 || distinguishes numericPairs b6199) = true := by
  rw [show mixedCheck b6199 = true from (numericMixedCheck_eq b6199).symm.trans (by decide +kernel : numericMixedCheck b6199 = true), Bool.true_or]

private theorem pass6199 : (mixedCheck b6199 || distinguishes numericPairs b6199 || distinguishes (singletonReturnSignature [10,15]) b6199) = true := by
  rw [baseline6199, Bool.true_or]

def b6200 : Bucket := ([4272, 348, 1270], [[9, 8, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6200 : b6200.2.all (fun w => decide (numericShortKey w = b6200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6200 : (mixedCheck b6200 || distinguishes numericPairs b6200) = true := by
  rw [show mixedCheck b6200 = true from (numericMixedCheck_eq b6200).symm.trans (by decide +kernel : numericMixedCheck b6200 = true), Bool.true_or]

private theorem pass6200 : (mixedCheck b6200 || distinguishes numericPairs b6200 || distinguishes (singletonReturnSignature [10,15]) b6200) = true := by
  rw [baseline6200, Bool.true_or]

def b6201 : Bucket := ([4272, 350, 1288], [[9, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6201 : b6201.2.all (fun w => decide (numericShortKey w = b6201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6201 : (mixedCheck b6201 || distinguishes numericPairs b6201) = true := by
  rw [show mixedCheck b6201 = true from (numericMixedCheck_eq b6201).symm.trans (by decide +kernel : numericMixedCheck b6201 = true), Bool.true_or]

private theorem pass6201 : (mixedCheck b6201 || distinguishes numericPairs b6201 || distinguishes (singletonReturnSignature [10,15]) b6201) = true := by
  rw [baseline6201, Bool.true_or]

def b6202 : Bucket := ([4272, 359, 1331], [[11, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6202 : b6202.2.all (fun w => decide (numericShortKey w = b6202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6202 : (mixedCheck b6202 || distinguishes numericPairs b6202) = true := by
  rw [show mixedCheck b6202 = true from (numericMixedCheck_eq b6202).symm.trans (by decide +kernel : numericMixedCheck b6202 = true), Bool.true_or]

private theorem pass6202 : (mixedCheck b6202 || distinguishes numericPairs b6202 || distinguishes (singletonReturnSignature [10,15]) b6202) = true := by
  rw [baseline6202, Bool.true_or]

def b6203 : Bucket := ([4273, 333, 1160], [[8, 8, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs6203 : b6203.2.all (fun w => decide (numericShortKey w = b6203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6203 : (mixedCheck b6203 || distinguishes numericPairs b6203) = true := by
  rw [show mixedCheck b6203 = true from (numericMixedCheck_eq b6203).symm.trans (by decide +kernel : numericMixedCheck b6203 = true), Bool.true_or]

private theorem pass6203 : (mixedCheck b6203 || distinguishes numericPairs b6203 || distinguishes (singletonReturnSignature [10,15]) b6203) = true := by
  rw [baseline6203, Bool.true_or]

def b6204 : Bucket := ([4273, 338, 1190], [[8, 8, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6204 : b6204.2.all (fun w => decide (numericShortKey w = b6204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6204 : (mixedCheck b6204 || distinguishes numericPairs b6204) = true := by
  rw [show mixedCheck b6204 = true from (numericMixedCheck_eq b6204).symm.trans (by decide +kernel : numericMixedCheck b6204 = true), Bool.true_or]

private theorem pass6204 : (mixedCheck b6204 || distinguishes numericPairs b6204 || distinguishes (singletonReturnSignature [10,15]) b6204) = true := by
  rw [baseline6204, Bool.true_or]

def b6205 : Bucket := ([4273, 355, 1322], [[11, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6205 : b6205.2.all (fun w => decide (numericShortKey w = b6205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6205 : (mixedCheck b6205 || distinguishes numericPairs b6205) = true := by
  rw [show mixedCheck b6205 = true from (numericMixedCheck_eq b6205).symm.trans (by decide +kernel : numericMixedCheck b6205 = true), Bool.true_or]

private theorem pass6205 : (mixedCheck b6205 || distinguishes numericPairs b6205 || distinguishes (singletonReturnSignature [10,15]) b6205) = true := by
  rw [baseline6205, Bool.true_or]

def b6206 : Bucket := ([4274, 320, 1090], [[8, 7, 6, 4, 4, 3, 2, 1], [8, 7, 6, 5, 3, 3, 2, 1]])

private theorem hs6206 : b6206.2.all (fun w => decide (numericShortKey w = b6206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6206 : (mixedCheck b6206 || distinguishes numericPairs b6206) = true := by
  rw [show mixedCheck b6206 = true from (numericMixedCheck_eq b6206).symm.trans (by decide +kernel : numericMixedCheck b6206 = true), Bool.true_or]

private theorem pass6206 : (mixedCheck b6206 || distinguishes numericPairs b6206 || distinguishes (singletonReturnSignature [10,15]) b6206) = true := by
  rw [baseline6206, Bool.true_or]

def b6207 : Bucket := ([4275, 330, 1169], [[9, 5, 5, 5, 3, 3, 2, 2, 1], [9, 8, 6, 4, 4, 1, 1, 1, 1]])

private theorem hs6207 : b6207.2.all (fun w => decide (numericShortKey w = b6207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6207 : (mixedCheck b6207 || distinguishes numericPairs b6207) = true := by
  rw [show mixedCheck b6207 = true from (numericMixedCheck_eq b6207).symm.trans (by decide +kernel : numericMixedCheck b6207 = true), Bool.true_or]

private theorem pass6207 : (mixedCheck b6207 || distinguishes numericPairs b6207 || distinguishes (singletonReturnSignature [10,15]) b6207) = true := by
  rw [baseline6207, Bool.true_or]

def b6208 : Bucket := ([4275, 354, 1277], [[9, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6208 : b6208.2.all (fun w => decide (numericShortKey w = b6208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6208 : (mixedCheck b6208 || distinguishes numericPairs b6208) = true := by
  rw [show mixedCheck b6208 = true from (numericMixedCheck_eq b6208).symm.trans (by decide +kernel : numericMixedCheck b6208 = true), Bool.true_or]

private theorem pass6208 : (mixedCheck b6208 || distinguishes numericPairs b6208 || distinguishes (singletonReturnSignature [10,15]) b6208) = true := by
  rw [baseline6208, Bool.true_or]

def b6209 : Bucket := ([4275, 359, 1336], [[10, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6209 : b6209.2.all (fun w => decide (numericShortKey w = b6209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6209 : (mixedCheck b6209 || distinguishes numericPairs b6209) = true := by
  rw [show mixedCheck b6209 = true from (numericMixedCheck_eq b6209).symm.trans (by decide +kernel : numericMixedCheck b6209 = true), Bool.true_or]

private theorem pass6209 : (mixedCheck b6209 || distinguishes numericPairs b6209 || distinguishes (singletonReturnSignature [10,15]) b6209) = true := by
  rw [baseline6209, Bool.true_or]

def b6210 : Bucket := ([4275, 359, 1355], [[11, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6210 : b6210.2.all (fun w => decide (numericShortKey w = b6210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6210 : (mixedCheck b6210 || distinguishes numericPairs b6210) = true := by
  rw [show mixedCheck b6210 = true from (numericMixedCheck_eq b6210).symm.trans (by decide +kernel : numericMixedCheck b6210 = true), Bool.true_or]

private theorem pass6210 : (mixedCheck b6210 || distinguishes numericPairs b6210 || distinguishes (singletonReturnSignature [10,15]) b6210) = true := by
  rw [baseline6210, Bool.true_or]

def b6211 : Bucket := ([4276, 354, 1328], [[10, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6211 : b6211.2.all (fun w => decide (numericShortKey w = b6211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6211 : (mixedCheck b6211 || distinguishes numericPairs b6211) = true := by
  rw [show mixedCheck b6211 = true from (numericMixedCheck_eq b6211).symm.trans (by decide +kernel : numericMixedCheck b6211 = true), Bool.true_or]

private theorem pass6211 : (mixedCheck b6211 || distinguishes numericPairs b6211 || distinguishes (singletonReturnSignature [10,15]) b6211) = true := by
  rw [baseline6211, Bool.true_or]

def b6212 : Bucket := ([4277, 327, 1127], [[8, 6, 5, 5, 3, 2, 2, 2, 2]])

private theorem hs6212 : b6212.2.all (fun w => decide (numericShortKey w = b6212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6212 : (mixedCheck b6212 || distinguishes numericPairs b6212) = true := by
  rw [show mixedCheck b6212 = true from (numericMixedCheck_eq b6212).symm.trans (by decide +kernel : numericMixedCheck b6212 = true), Bool.true_or]

private theorem pass6212 : (mixedCheck b6212 || distinguishes numericPairs b6212 || distinguishes (singletonReturnSignature [10,15]) b6212) = true := by
  rw [baseline6212, Bool.true_or]

def b6213 : Bucket := ([4277, 347, 1266], [[10, 7, 3, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6213 : b6213.2.all (fun w => decide (numericShortKey w = b6213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6213 : (mixedCheck b6213 || distinguishes numericPairs b6213) = true := by
  rw [show mixedCheck b6213 = true from (numericMixedCheck_eq b6213).symm.trans (by decide +kernel : numericMixedCheck b6213 = true), Bool.true_or]

private theorem pass6213 : (mixedCheck b6213 || distinguishes numericPairs b6213 || distinguishes (singletonReturnSignature [10,15]) b6213) = true := by
  rw [baseline6213, Bool.true_or]

def b6214 : Bucket := ([4278, 329, 1156], [[7, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs6214 : b6214.2.all (fun w => decide (numericShortKey w = b6214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6214 : (mixedCheck b6214 || distinguishes numericPairs b6214) = true := by
  rw [show mixedCheck b6214 = true from (numericMixedCheck_eq b6214).symm.trans (by decide +kernel : numericMixedCheck b6214 = true), Bool.true_or]

private theorem pass6214 : (mixedCheck b6214 || distinguishes numericPairs b6214 || distinguishes (singletonReturnSignature [10,15]) b6214) = true := by
  rw [baseline6214, Bool.true_or]

def b6215 : Bucket := ([4278, 350, 1282], [[9, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6215 : b6215.2.all (fun w => decide (numericShortKey w = b6215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6215 : (mixedCheck b6215 || distinguishes numericPairs b6215) = true := by
  rw [show mixedCheck b6215 = true from (numericMixedCheck_eq b6215).symm.trans (by decide +kernel : numericMixedCheck b6215 = true), Bool.true_or]

private theorem pass6215 : (mixedCheck b6215 || distinguishes numericPairs b6215 || distinguishes (singletonReturnSignature [10,15]) b6215) = true := by
  rw [baseline6215, Bool.true_or]

def b6216 : Bucket := ([4280, 332, 1180], [[9, 5, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs6216 : b6216.2.all (fun w => decide (numericShortKey w = b6216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6216 : (mixedCheck b6216 || distinguishes numericPairs b6216) = true := by
  rw [show mixedCheck b6216 = true from (numericMixedCheck_eq b6216).symm.trans (by decide +kernel : numericMixedCheck b6216 = true), Bool.true_or]

private theorem pass6216 : (mixedCheck b6216 || distinguishes numericPairs b6216 || distinguishes (singletonReturnSignature [10,15]) b6216) = true := by
  rw [baseline6216, Bool.true_or]

def b6217 : Bucket := ([4280, 340, 1213], [[7, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6217 : b6217.2.all (fun w => decide (numericShortKey w = b6217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6217 : (mixedCheck b6217 || distinguishes numericPairs b6217) = true := by
  rw [show mixedCheck b6217 = true from (numericMixedCheck_eq b6217).symm.trans (by decide +kernel : numericMixedCheck b6217 = true), Bool.true_or]

private theorem pass6217 : (mixedCheck b6217 || distinguishes numericPairs b6217 || distinguishes (singletonReturnSignature [10,15]) b6217) = true := by
  rw [baseline6217, Bool.true_or]

def b6218 : Bucket := ([4282, 344, 1236], [[7, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6218 : b6218.2.all (fun w => decide (numericShortKey w = b6218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6218 : (mixedCheck b6218 || distinguishes numericPairs b6218) = true := by
  rw [show mixedCheck b6218 = true from (numericMixedCheck_eq b6218).symm.trans (by decide +kernel : numericMixedCheck b6218 = true), Bool.true_or]

private theorem pass6218 : (mixedCheck b6218 || distinguishes numericPairs b6218 || distinguishes (singletonReturnSignature [10,15]) b6218) = true := by
  rw [baseline6218, Bool.true_or]

def b6219 : Bucket := ([4283, 330, 1178], [[9, 5, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs6219 : b6219.2.all (fun w => decide (numericShortKey w = b6219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6219 : (mixedCheck b6219 || distinguishes numericPairs b6219) = true := by
  rw [show mixedCheck b6219 = true from (numericMixedCheck_eq b6219).symm.trans (by decide +kernel : numericMixedCheck b6219 = true), Bool.true_or]

private theorem pass6219 : (mixedCheck b6219 || distinguishes numericPairs b6219 || distinguishes (singletonReturnSignature [10,15]) b6219) = true := by
  rw [baseline6219, Bool.true_or]

def b6220 : Bucket := ([4284, 324, 1138], [[8, 6, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs6220 : b6220.2.all (fun w => decide (numericShortKey w = b6220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6220 : (mixedCheck b6220 || distinguishes numericPairs b6220) = true := by
  rw [show mixedCheck b6220 = true from (numericMixedCheck_eq b6220).symm.trans (by decide +kernel : numericMixedCheck b6220 = true), Bool.true_or]

private theorem pass6220 : (mixedCheck b6220 || distinguishes numericPairs b6220 || distinguishes (singletonReturnSignature [10,15]) b6220) = true := by
  rw [baseline6220, Bool.true_or]

def b6221 : Bucket := ([4284, 361, 1359], [[11, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6221 : b6221.2.all (fun w => decide (numericShortKey w = b6221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6221 : (mixedCheck b6221 || distinguishes numericPairs b6221) = true := by
  rw [show mixedCheck b6221 = true from (numericMixedCheck_eq b6221).symm.trans (by decide +kernel : numericMixedCheck b6221 = true), Bool.true_or]

private theorem pass6221 : (mixedCheck b6221 || distinguishes numericPairs b6221 || distinguishes (singletonReturnSignature [10,15]) b6221) = true := by
  rw [baseline6221, Bool.true_or]

def b6222 : Bucket := ([4285, 329, 1149], [[7, 7, 5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs6222 : b6222.2.all (fun w => decide (numericShortKey w = b6222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6222 : (mixedCheck b6222 || distinguishes numericPairs b6222) = true := by
  rw [show mixedCheck b6222 = true from (numericMixedCheck_eq b6222).symm.trans (by decide +kernel : numericMixedCheck b6222 = true), Bool.true_or]

private theorem pass6222 : (mixedCheck b6222 || distinguishes numericPairs b6222 || distinguishes (singletonReturnSignature [10,15]) b6222) = true := by
  rw [baseline6222, Bool.true_or]

def b6223 : Bucket := ([4285, 337, 1203], [[9, 9, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6223 : b6223.2.all (fun w => decide (numericShortKey w = b6223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6223 : (mixedCheck b6223 || distinguishes numericPairs b6223) = true := by
  rw [show mixedCheck b6223 = true from (numericMixedCheck_eq b6223).symm.trans (by decide +kernel : numericMixedCheck b6223 = true), Bool.true_or]

private theorem pass6223 : (mixedCheck b6223 || distinguishes numericPairs b6223 || distinguishes (singletonReturnSignature [10,15]) b6223) = true := by
  rw [baseline6223, Bool.true_or]

def b6224 : Bucket := ([4285, 354, 1315], [[11, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6224 : b6224.2.all (fun w => decide (numericShortKey w = b6224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6224 : (mixedCheck b6224 || distinguishes numericPairs b6224) = true := by
  rw [show mixedCheck b6224 = true from (numericMixedCheck_eq b6224).symm.trans (by decide +kernel : numericMixedCheck b6224 = true), Bool.true_or]

private theorem pass6224 : (mixedCheck b6224 || distinguishes numericPairs b6224 || distinguishes (singletonReturnSignature [10,15]) b6224) = true := by
  rw [baseline6224, Bool.true_or]

def b6225 : Bucket := ([4287, 322, 1110], [[8, 7, 7, 5, 3, 2, 1, 1, 1]])

private theorem hs6225 : b6225.2.all (fun w => decide (numericShortKey w = b6225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6225 : (mixedCheck b6225 || distinguishes numericPairs b6225) = true := by
  rw [show mixedCheck b6225 = true from (numericMixedCheck_eq b6225).symm.trans (by decide +kernel : numericMixedCheck b6225 = true), Bool.true_or]

private theorem pass6225 : (mixedCheck b6225 || distinguishes numericPairs b6225 || distinguishes (singletonReturnSignature [10,15]) b6225) = true := by
  rw [baseline6225, Bool.true_or]

def b6226 : Bucket := ([4288, 328, 1159], [[7, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6226 : b6226.2.all (fun w => decide (numericShortKey w = b6226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6226 : (mixedCheck b6226 || distinguishes numericPairs b6226) = true := by
  rw [show mixedCheck b6226 = true from (numericMixedCheck_eq b6226).symm.trans (by decide +kernel : numericMixedCheck b6226 = true), Bool.true_or]

private theorem pass6226 : (mixedCheck b6226 || distinguishes numericPairs b6226 || distinguishes (singletonReturnSignature [10,15]) b6226) = true := by
  rw [baseline6226, Bool.true_or]

def b6227 : Bucket := ([4289, 331, 1149], [[7, 7, 5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs6227 : b6227.2.all (fun w => decide (numericShortKey w = b6227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6227 : (mixedCheck b6227 || distinguishes numericPairs b6227) = true := by
  rw [show mixedCheck b6227 = true from (numericMixedCheck_eq b6227).symm.trans (by decide +kernel : numericMixedCheck b6227 = true), Bool.true_or]

private theorem pass6227 : (mixedCheck b6227 || distinguishes numericPairs b6227 || distinguishes (singletonReturnSignature [10,15]) b6227) = true := by
  rw [baseline6227, Bool.true_or]

def b6228 : Bucket := ([4289, 349, 1280], [[9, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6228 : b6228.2.all (fun w => decide (numericShortKey w = b6228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6228 : (mixedCheck b6228 || distinguishes numericPairs b6228) = true := by
  rw [show mixedCheck b6228 = true from (numericMixedCheck_eq b6228).symm.trans (by decide +kernel : numericMixedCheck b6228 = true), Bool.true_or]

private theorem pass6228 : (mixedCheck b6228 || distinguishes numericPairs b6228 || distinguishes (singletonReturnSignature [10,15]) b6228) = true := by
  rw [baseline6228, Bool.true_or]

def b6229 : Bucket := ([4290, 339, 1213], [[8, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6229 : b6229.2.all (fun w => decide (numericShortKey w = b6229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6229 : (mixedCheck b6229 || distinguishes numericPairs b6229) = true := by
  rw [show mixedCheck b6229 = true from (numericMixedCheck_eq b6229).symm.trans (by decide +kernel : numericMixedCheck b6229 = true), Bool.true_or]

private theorem pass6229 : (mixedCheck b6229 || distinguishes numericPairs b6229 || distinguishes (singletonReturnSignature [10,15]) b6229) = true := by
  rw [baseline6229, Bool.true_or]

def b6230 : Bucket := ([4290, 351, 1297], [[11, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6230 : b6230.2.all (fun w => decide (numericShortKey w = b6230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6230 : (mixedCheck b6230 || distinguishes numericPairs b6230) = true := by
  rw [show mixedCheck b6230 = true from (numericMixedCheck_eq b6230).symm.trans (by decide +kernel : numericMixedCheck b6230 = true), Bool.true_or]

private theorem pass6230 : (mixedCheck b6230 || distinguishes numericPairs b6230 || distinguishes (singletonReturnSignature [10,15]) b6230) = true := by
  rw [baseline6230, Bool.true_or]

def b6231 : Bucket := ([4291, 341, 1213], [[9, 9, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs6231 : b6231.2.all (fun w => decide (numericShortKey w = b6231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6231 : (mixedCheck b6231 || distinguishes numericPairs b6231) = true := by
  rw [show mixedCheck b6231 = true from (numericMixedCheck_eq b6231).symm.trans (by decide +kernel : numericMixedCheck b6231 = true), Bool.true_or]

private theorem pass6231 : (mixedCheck b6231 || distinguishes numericPairs b6231 || distinguishes (singletonReturnSignature [10,15]) b6231) = true := by
  rw [baseline6231, Bool.true_or]

def b6232 : Bucket := ([4292, 334, 1166], [[9, 7, 7, 3, 2, 2, 2, 2, 1], [9, 8, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs6232 : b6232.2.all (fun w => decide (numericShortKey w = b6232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6232 : (mixedCheck b6232 || distinguishes numericPairs b6232) = true := by
  rw [show mixedCheck b6232 = true from (numericMixedCheck_eq b6232).symm.trans (by decide +kernel : numericMixedCheck b6232 = true), Bool.true_or]

private theorem pass6232 : (mixedCheck b6232 || distinguishes numericPairs b6232 || distinguishes (singletonReturnSignature [10,15]) b6232) = true := by
  rw [baseline6232, Bool.true_or]

def b6233 : Bucket := ([4292, 352, 1312], [[10, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6233 : b6233.2.all (fun w => decide (numericShortKey w = b6233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6233 : (mixedCheck b6233 || distinguishes numericPairs b6233) = true := by
  rw [show mixedCheck b6233 = true from (numericMixedCheck_eq b6233).symm.trans (by decide +kernel : numericMixedCheck b6233 = true), Bool.true_or]

private theorem pass6233 : (mixedCheck b6233 || distinguishes numericPairs b6233 || distinguishes (singletonReturnSignature [10,15]) b6233) = true := by
  rw [baseline6233, Bool.true_or]

def b6234 : Bucket := ([4293, 348, 1251], [[9, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6234 : b6234.2.all (fun w => decide (numericShortKey w = b6234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6234 : (mixedCheck b6234 || distinguishes numericPairs b6234) = true := by
  rw [show mixedCheck b6234 = true from (numericMixedCheck_eq b6234).symm.trans (by decide +kernel : numericMixedCheck b6234 = true), Bool.true_or]

private theorem pass6234 : (mixedCheck b6234 || distinguishes numericPairs b6234 || distinguishes (singletonReturnSignature [10,15]) b6234) = true := by
  rw [baseline6234, Bool.true_or]

def b6235 : Bucket := ([4293, 360, 1365], [[12, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6235 : b6235.2.all (fun w => decide (numericShortKey w = b6235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6235 : (mixedCheck b6235 || distinguishes numericPairs b6235) = true := by
  rw [show mixedCheck b6235 = true from (numericMixedCheck_eq b6235).symm.trans (by decide +kernel : numericMixedCheck b6235 = true), Bool.true_or]

private theorem pass6235 : (mixedCheck b6235 || distinguishes numericPairs b6235 || distinguishes (singletonReturnSignature [10,15]) b6235) = true := by
  rw [baseline6235, Bool.true_or]

def b6236 : Bucket := ([4293, 363, 1355], [[12, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6236 : b6236.2.all (fun w => decide (numericShortKey w = b6236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6236 : (mixedCheck b6236 || distinguishes numericPairs b6236) = true := by
  rw [show mixedCheck b6236 = true from (numericMixedCheck_eq b6236).symm.trans (by decide +kernel : numericMixedCheck b6236 = true), Bool.true_or]

private theorem pass6236 : (mixedCheck b6236 || distinguishes numericPairs b6236 || distinguishes (singletonReturnSignature [10,15]) b6236) = true := by
  rw [baseline6236, Bool.true_or]

def b6237 : Bucket := ([4294, 341, 1230], [[8, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6237 : b6237.2.all (fun w => decide (numericShortKey w = b6237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6237 : (mixedCheck b6237 || distinguishes numericPairs b6237) = true := by
  rw [show mixedCheck b6237 = true from (numericMixedCheck_eq b6237).symm.trans (by decide +kernel : numericMixedCheck b6237 = true), Bool.true_or]

private theorem pass6237 : (mixedCheck b6237 || distinguishes numericPairs b6237 || distinguishes (singletonReturnSignature [10,15]) b6237) = true := by
  rw [baseline6237, Bool.true_or]

def b6238 : Bucket := ([4295, 332, 1176], [[7, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6238 : b6238.2.all (fun w => decide (numericShortKey w = b6238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6238 : (mixedCheck b6238 || distinguishes numericPairs b6238) = true := by
  rw [show mixedCheck b6238 = true from (numericMixedCheck_eq b6238).symm.trans (by decide +kernel : numericMixedCheck b6238 = true), Bool.true_or]

private theorem pass6238 : (mixedCheck b6238 || distinguishes numericPairs b6238 || distinguishes (singletonReturnSignature [10,15]) b6238) = true := by
  rw [baseline6238, Bool.true_or]

def b6239 : Bucket := ([4295, 333, 1178], [[9, 6, 4, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs6239 : b6239.2.all (fun w => decide (numericShortKey w = b6239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6239 : (mixedCheck b6239 || distinguishes numericPairs b6239) = true := by
  rw [show mixedCheck b6239 = true from (numericMixedCheck_eq b6239).symm.trans (by decide +kernel : numericMixedCheck b6239 = true), Bool.true_or]

private theorem pass6239 : (mixedCheck b6239 || distinguishes numericPairs b6239 || distinguishes (singletonReturnSignature [10,15]) b6239) = true := by
  rw [baseline6239, Bool.true_or]

def b6240 : Bucket := ([4295, 337, 1197], [[7, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6240 : b6240.2.all (fun w => decide (numericShortKey w = b6240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6240 : (mixedCheck b6240 || distinguishes numericPairs b6240) = true := by
  rw [show mixedCheck b6240 = true from (numericMixedCheck_eq b6240).symm.trans (by decide +kernel : numericMixedCheck b6240 = true), Bool.true_or]

private theorem pass6240 : (mixedCheck b6240 || distinguishes numericPairs b6240 || distinguishes (singletonReturnSignature [10,15]) b6240) = true := by
  rw [baseline6240, Bool.true_or]

def b6241 : Bucket := ([4295, 339, 1208], [[7, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6241 : b6241.2.all (fun w => decide (numericShortKey w = b6241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6241 : (mixedCheck b6241 || distinguishes numericPairs b6241) = true := by
  rw [show mixedCheck b6241 = true from (numericMixedCheck_eq b6241).symm.trans (by decide +kernel : numericMixedCheck b6241 = true), Bool.true_or]

private theorem pass6241 : (mixedCheck b6241 || distinguishes numericPairs b6241 || distinguishes (singletonReturnSignature [10,15]) b6241) = true := by
  rw [baseline6241, Bool.true_or]

def b6242 : Bucket := ([4295, 355, 1335], [[11, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6242 : b6242.2.all (fun w => decide (numericShortKey w = b6242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6242 : (mixedCheck b6242 || distinguishes numericPairs b6242) = true := by
  rw [show mixedCheck b6242 = true from (numericMixedCheck_eq b6242).symm.trans (by decide +kernel : numericMixedCheck b6242 = true), Bool.true_or]

private theorem pass6242 : (mixedCheck b6242 || distinguishes numericPairs b6242 || distinguishes (singletonReturnSignature [10,15]) b6242) = true := by
  rw [baseline6242, Bool.true_or]

def b6243 : Bucket := ([4297, 346, 1246], [[7, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6243 : b6243.2.all (fun w => decide (numericShortKey w = b6243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6243 : (mixedCheck b6243 || distinguishes numericPairs b6243) = true := by
  rw [show mixedCheck b6243 = true from (numericMixedCheck_eq b6243).symm.trans (by decide +kernel : numericMixedCheck b6243 = true), Bool.true_or]

private theorem pass6243 : (mixedCheck b6243 || distinguishes numericPairs b6243 || distinguishes (singletonReturnSignature [10,15]) b6243) = true := by
  rw [baseline6243, Bool.true_or]

def b6244 : Bucket := ([4299, 337, 1220], [[8, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6244 : b6244.2.all (fun w => decide (numericShortKey w = b6244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6244 : (mixedCheck b6244 || distinguishes numericPairs b6244) = true := by
  rw [show mixedCheck b6244 = true from (numericMixedCheck_eq b6244).symm.trans (by decide +kernel : numericMixedCheck b6244 = true), Bool.true_or]

private theorem pass6244 : (mixedCheck b6244 || distinguishes numericPairs b6244 || distinguishes (singletonReturnSignature [10,15]) b6244) = true := by
  rw [baseline6244, Bool.true_or]

def b6245 : Bucket := ([4301, 331, 1174], [[8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs6245 : b6245.2.all (fun w => decide (numericShortKey w = b6245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6245 : (mixedCheck b6245 || distinguishes numericPairs b6245) = true := by
  rw [show mixedCheck b6245 = true from (numericMixedCheck_eq b6245).symm.trans (by decide +kernel : numericMixedCheck b6245 = true), Bool.true_or]

private theorem pass6245 : (mixedCheck b6245 || distinguishes numericPairs b6245 || distinguishes (singletonReturnSignature [10,15]) b6245) = true := by
  rw [baseline6245, Bool.true_or]

def b6246 : Bucket := ([4301, 341, 1223], [[7, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6246 : b6246.2.all (fun w => decide (numericShortKey w = b6246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6246 : (mixedCheck b6246 || distinguishes numericPairs b6246) = true := by
  rw [show mixedCheck b6246 = true from (numericMixedCheck_eq b6246).symm.trans (by decide +kernel : numericMixedCheck b6246 = true), Bool.true_or]

private theorem pass6246 : (mixedCheck b6246 || distinguishes numericPairs b6246 || distinguishes (singletonReturnSignature [10,15]) b6246) = true := by
  rw [baseline6246, Bool.true_or]

def b6247 : Bucket := ([4301, 362, 1363], [[12, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6247 : b6247.2.all (fun w => decide (numericShortKey w = b6247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6247 : (mixedCheck b6247 || distinguishes numericPairs b6247) = true := by
  rw [show mixedCheck b6247 = true from (numericMixedCheck_eq b6247).symm.trans (by decide +kernel : numericMixedCheck b6247 = true), Bool.true_or]

private theorem pass6247 : (mixedCheck b6247 || distinguishes numericPairs b6247 || distinguishes (singletonReturnSignature [10,15]) b6247) = true := by
  rw [baseline6247, Bool.true_or]

def b6248 : Bucket := ([4302, 333, 1181], [[9, 6, 6, 5, 2, 2, 2, 2, 1], [9, 8, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs6248 : b6248.2.all (fun w => decide (numericShortKey w = b6248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6248 : (mixedCheck b6248 || distinguishes numericPairs b6248) = true := by
  rw [show mixedCheck b6248 = true from (numericMixedCheck_eq b6248).symm.trans (by decide +kernel : numericMixedCheck b6248 = true), Bool.true_or]

private theorem pass6248 : (mixedCheck b6248 || distinguishes numericPairs b6248 || distinguishes (singletonReturnSignature [10,15]) b6248) = true := by
  rw [baseline6248, Bool.true_or]

def b6249 : Bucket := ([4302, 359, 1354], [[12, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], [12, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6249 : b6249.2.all (fun w => decide (numericShortKey w = b6249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6249 : (mixedCheck b6249 || distinguishes numericPairs b6249) = true := by
  rw [show mixedCheck b6249 = true from (numericMixedCheck_eq b6249).symm.trans (by decide +kernel : numericMixedCheck b6249 = true), Bool.true_or]

private theorem pass6249 : (mixedCheck b6249 || distinguishes numericPairs b6249 || distinguishes (singletonReturnSignature [10,15]) b6249) = true := by
  rw [baseline6249, Bool.true_or]

def b6250 : Bucket := ([4303, 337, 1224], [[9, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6250 : b6250.2.all (fun w => decide (numericShortKey w = b6250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6250 : (mixedCheck b6250 || distinguishes numericPairs b6250) = true := by
  rw [show mixedCheck b6250 = true from (numericMixedCheck_eq b6250).symm.trans (by decide +kernel : numericMixedCheck b6250 = true), Bool.true_or]

private theorem pass6250 : (mixedCheck b6250 || distinguishes numericPairs b6250 || distinguishes (singletonReturnSignature [10,15]) b6250) = true := by
  rw [baseline6250, Bool.true_or]

def b6251 : Bucket := ([4303, 363, 1376], [[12, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6251 : b6251.2.all (fun w => decide (numericShortKey w = b6251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6251 : (mixedCheck b6251 || distinguishes numericPairs b6251) = true := by
  rw [show mixedCheck b6251 = true from (numericMixedCheck_eq b6251).symm.trans (by decide +kernel : numericMixedCheck b6251 = true), Bool.true_or]

private theorem pass6251 : (mixedCheck b6251 || distinguishes numericPairs b6251 || distinguishes (singletonReturnSignature [10,15]) b6251) = true := by
  rw [baseline6251, Bool.true_or]

def b6252 : Bucket := ([4305, 339, 1225], [[8, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6252 : b6252.2.all (fun w => decide (numericShortKey w = b6252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6252 : (mixedCheck b6252 || distinguishes numericPairs b6252) = true := by
  rw [show mixedCheck b6252 = true from (numericMixedCheck_eq b6252).symm.trans (by decide +kernel : numericMixedCheck b6252 = true), Bool.true_or]

private theorem pass6252 : (mixedCheck b6252 || distinguishes numericPairs b6252 || distinguishes (singletonReturnSignature [10,15]) b6252) = true := by
  rw [baseline6252, Bool.true_or]

def b6253 : Bucket := ([4305, 353, 1329], [[10, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6253 : b6253.2.all (fun w => decide (numericShortKey w = b6253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6253 : (mixedCheck b6253 || distinguishes numericPairs b6253) = true := by
  rw [show mixedCheck b6253 = true from (numericMixedCheck_eq b6253).symm.trans (by decide +kernel : numericMixedCheck b6253 = true), Bool.true_or]

private theorem pass6253 : (mixedCheck b6253 || distinguishes numericPairs b6253 || distinguishes (singletonReturnSignature [10,15]) b6253) = true := by
  rw [baseline6253, Bool.true_or]

def b6254 : Bucket := ([4305, 359, 1341], [[10, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6254 : b6254.2.all (fun w => decide (numericShortKey w = b6254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6254 : (mixedCheck b6254 || distinguishes numericPairs b6254) = true := by
  rw [show mixedCheck b6254 = true from (numericMixedCheck_eq b6254).symm.trans (by decide +kernel : numericMixedCheck b6254 = true), Bool.true_or]

private theorem pass6254 : (mixedCheck b6254 || distinguishes numericPairs b6254 || distinguishes (singletonReturnSignature [10,15]) b6254) = true := by
  rw [baseline6254, Bool.true_or]

def b6255 : Bucket := ([4305, 362, 1365], [[12, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6255 : b6255.2.all (fun w => decide (numericShortKey w = b6255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6255 : (mixedCheck b6255 || distinguishes numericPairs b6255) = true := by
  rw [show mixedCheck b6255 = true from (numericMixedCheck_eq b6255).symm.trans (by decide +kernel : numericMixedCheck b6255 = true), Bool.true_or]

private theorem pass6255 : (mixedCheck b6255 || distinguishes numericPairs b6255 || distinguishes (singletonReturnSignature [10,15]) b6255) = true := by
  rw [baseline6255, Bool.true_or]

def b6256 : Bucket := ([4306, 343, 1256], [[10, 5, 5, 5, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs6256 : b6256.2.all (fun w => decide (numericShortKey w = b6256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6256 : (mixedCheck b6256 || distinguishes numericPairs b6256) = true := by
  rw [show mixedCheck b6256 = true from (numericMixedCheck_eq b6256).symm.trans (by decide +kernel : numericMixedCheck b6256 = true), Bool.true_or]

private theorem pass6256 : (mixedCheck b6256 || distinguishes numericPairs b6256 || distinguishes (singletonReturnSignature [10,15]) b6256) = true := by
  rw [baseline6256, Bool.true_or]

def b6257 : Bucket := ([4306, 354, 1326], [[10, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6257 : b6257.2.all (fun w => decide (numericShortKey w = b6257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6257 : (mixedCheck b6257 || distinguishes numericPairs b6257) = true := by
  rw [show mixedCheck b6257 = true from (numericMixedCheck_eq b6257).symm.trans (by decide +kernel : numericMixedCheck b6257 = true), Bool.true_or]

private theorem pass6257 : (mixedCheck b6257 || distinguishes numericPairs b6257 || distinguishes (singletonReturnSignature [10,15]) b6257) = true := by
  rw [baseline6257, Bool.true_or]

def b6258 : Bucket := ([4308, 337, 1179], [[9, 7, 6, 3, 2, 2, 2, 2, 2], [9, 9, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs6258 : b6258.2.all (fun w => decide (numericShortKey w = b6258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6258 : (mixedCheck b6258 || distinguishes numericPairs b6258) = true := by
  rw [show mixedCheck b6258 = true from (numericMixedCheck_eq b6258).symm.trans (by decide +kernel : numericMixedCheck b6258 = true), Bool.true_or]

private theorem pass6258 : (mixedCheck b6258 || distinguishes numericPairs b6258 || distinguishes (singletonReturnSignature [10,15]) b6258) = true := by
  rw [baseline6258, Bool.true_or]

def b6259 : Bucket := ([4308, 337, 1207], [[7, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6259 : b6259.2.all (fun w => decide (numericShortKey w = b6259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6259 : (mixedCheck b6259 || distinguishes numericPairs b6259) = true := by
  rw [show mixedCheck b6259 = true from (numericMixedCheck_eq b6259).symm.trans (by decide +kernel : numericMixedCheck b6259 = true), Bool.true_or]

private theorem pass6259 : (mixedCheck b6259 || distinguishes numericPairs b6259 || distinguishes (singletonReturnSignature [10,15]) b6259) = true := by
  rw [baseline6259, Bool.true_or]

def b6260 : Bucket := ([4309, 321, 1108], [[7, 6, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs6260 : b6260.2.all (fun w => decide (numericShortKey w = b6260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6260 : (mixedCheck b6260 || distinguishes numericPairs b6260) = true := by
  rw [show mixedCheck b6260 = true from (numericMixedCheck_eq b6260).symm.trans (by decide +kernel : numericMixedCheck b6260 = true), Bool.true_or]

private theorem pass6260 : (mixedCheck b6260 || distinguishes numericPairs b6260 || distinguishes (singletonReturnSignature [10,15]) b6260) = true := by
  rw [baseline6260, Bool.true_or]

def b6261 : Bucket := ([4310, 327, 1134], [[8, 6, 5, 4, 4, 2, 2, 2, 2]])

private theorem hs6261 : b6261.2.all (fun w => decide (numericShortKey w = b6261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6261 : (mixedCheck b6261 || distinguishes numericPairs b6261) = true := by
  rw [show mixedCheck b6261 = true from (numericMixedCheck_eq b6261).symm.trans (by decide +kernel : numericMixedCheck b6261 = true), Bool.true_or]

private theorem pass6261 : (mixedCheck b6261 || distinguishes numericPairs b6261 || distinguishes (singletonReturnSignature [10,15]) b6261) = true := by
  rw [baseline6261, Bool.true_or]

def b6262 : Bucket := ([4310, 329, 1163], [[7, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1], [9, 5, 5, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 3, 1, 1, 1, 1]])

private theorem hs6262 : b6262.2.all (fun w => decide (numericShortKey w = b6262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6262 : (mixedCheck b6262 || distinguishes numericPairs b6262) = true := by
  have pass : numericMixedCheck b6262 = true :=
    numericMixedCheck_of_triple (a := [7, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]) (b := [9, 5, 5, 4, 3, 3, 3, 2, 1]) (c := [9, 8, 7, 4, 3, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [7, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1] [9, 5, 5, 4, 3, 3, 3, 2, 1] 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (numericEmptyRows_ne_of_return [7, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1] [9, 8, 7, 4, 3, 1, 1, 1, 1] 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  rw [← numericMixedCheck_eq b6262, pass, Bool.true_or]

private theorem pass6262 : (mixedCheck b6262 || distinguishes numericPairs b6262 || distinguishes (singletonReturnSignature [10,15]) b6262) = true := by
  rw [baseline6262, Bool.true_or]

def b6263 : Bucket := ([4310, 332, 1180], [[7, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6263 : b6263.2.all (fun w => decide (numericShortKey w = b6263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6263 : (mixedCheck b6263 || distinguishes numericPairs b6263) = true := by
  rw [show mixedCheck b6263 = true from (numericMixedCheck_eq b6263).symm.trans (by decide +kernel : numericMixedCheck b6263 = true), Bool.true_or]

private theorem pass6263 : (mixedCheck b6263 || distinguishes numericPairs b6263 || distinguishes (singletonReturnSignature [10,15]) b6263) = true := by
  rw [baseline6263, Bool.true_or]

def b6264 : Bucket := ([4310, 339, 1211], [[8, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6264 : b6264.2.all (fun w => decide (numericShortKey w = b6264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6264 : (mixedCheck b6264 || distinguishes numericPairs b6264) = true := by
  rw [show mixedCheck b6264 = true from (numericMixedCheck_eq b6264).symm.trans (by decide +kernel : numericMixedCheck b6264 = true), Bool.true_or]

private theorem pass6264 : (mixedCheck b6264 || distinguishes numericPairs b6264 || distinguishes (singletonReturnSignature [10,15]) b6264) = true := by
  rw [baseline6264, Bool.true_or]

def b6265 : Bucket := ([4311, 325, 1143], [[9, 6, 4, 4, 4, 4, 2, 1, 1], [9, 7, 6, 6, 2, 2, 1, 1, 1]])

private theorem hs6265 : b6265.2.all (fun w => decide (numericShortKey w = b6265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6265 : (mixedCheck b6265 || distinguishes numericPairs b6265) = true := by
  rw [show mixedCheck b6265 = true from (numericMixedCheck_eq b6265).symm.trans (by decide +kernel : numericMixedCheck b6265 = true), Bool.true_or]

private theorem pass6265 : (mixedCheck b6265 || distinguishes numericPairs b6265 || distinguishes (singletonReturnSignature [10,15]) b6265) = true := by
  rw [baseline6265, Bool.true_or]

def b6266 : Bucket := ([4311, 348, 1288], [[8, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6266 : b6266.2.all (fun w => decide (numericShortKey w = b6266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6266 : (mixedCheck b6266 || distinguishes numericPairs b6266) = true := by
  rw [show mixedCheck b6266 = true from (numericMixedCheck_eq b6266).symm.trans (by decide +kernel : numericMixedCheck b6266 = true), Bool.true_or]

private theorem pass6266 : (mixedCheck b6266 || distinguishes numericPairs b6266 || distinguishes (singletonReturnSignature [10,15]) b6266) = true := by
  rw [baseline6266, Bool.true_or]

def b6267 : Bucket := ([4312, 347, 1292], [[9, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6267 : b6267.2.all (fun w => decide (numericShortKey w = b6267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6267 : (mixedCheck b6267 || distinguishes numericPairs b6267) = true := by
  rw [show mixedCheck b6267 = true from (numericMixedCheck_eq b6267).symm.trans (by decide +kernel : numericMixedCheck b6267 = true), Bool.true_or]

private theorem pass6267 : (mixedCheck b6267 || distinguishes numericPairs b6267 || distinguishes (singletonReturnSignature [10,15]) b6267) = true := by
  rw [baseline6267, Bool.true_or]

def b6268 : Bucket := ([4313, 357, 1346], [[11, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6268 : b6268.2.all (fun w => decide (numericShortKey w = b6268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6268 : (mixedCheck b6268 || distinguishes numericPairs b6268) = true := by
  rw [show mixedCheck b6268 = true from (numericMixedCheck_eq b6268).symm.trans (by decide +kernel : numericMixedCheck b6268 = true), Bool.true_or]

private theorem pass6268 : (mixedCheck b6268 || distinguishes numericPairs b6268 || distinguishes (singletonReturnSignature [10,15]) b6268) = true := by
  rw [baseline6268, Bool.true_or]

def b6269 : Bucket := ([4314, 353, 1293], [[9, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6269 : b6269.2.all (fun w => decide (numericShortKey w = b6269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6269 : (mixedCheck b6269 || distinguishes numericPairs b6269) = true := by
  rw [show mixedCheck b6269 = true from (numericMixedCheck_eq b6269).symm.trans (by decide +kernel : numericMixedCheck b6269 = true), Bool.true_or]

private theorem pass6269 : (mixedCheck b6269 || distinguishes numericPairs b6269 || distinguishes (singletonReturnSignature [10,15]) b6269) = true := by
  rw [baseline6269, Bool.true_or]

def b6270 : Bucket := ([4315, 334, 1189], [[9, 8, 7, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6270 : b6270.2.all (fun w => decide (numericShortKey w = b6270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6270 : (mixedCheck b6270 || distinguishes numericPairs b6270) = true := by
  rw [show mixedCheck b6270 = true from (numericMixedCheck_eq b6270).symm.trans (by decide +kernel : numericMixedCheck b6270 = true), Bool.true_or]

private theorem pass6270 : (mixedCheck b6270 || distinguishes numericPairs b6270 || distinguishes (singletonReturnSignature [10,15]) b6270) = true := by
  rw [baseline6270, Bool.true_or]

def b6271 : Bucket := ([4315, 338, 1208], [[7, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6271 : b6271.2.all (fun w => decide (numericShortKey w = b6271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6271 : (mixedCheck b6271 || distinguishes numericPairs b6271) = true := by
  rw [show mixedCheck b6271 = true from (numericMixedCheck_eq b6271).symm.trans (by decide +kernel : numericMixedCheck b6271 = true), Bool.true_or]

private theorem pass6271 : (mixedCheck b6271 || distinguishes numericPairs b6271 || distinguishes (singletonReturnSignature [10,15]) b6271) = true := by
  rw [baseline6271, Bool.true_or]

def chunk48 : List Bucket := [b6144, b6145, b6146, b6147, b6148, b6149, b6150, b6151, b6152, b6153, b6154, b6155, b6156, b6157, b6158, b6159, b6160, b6161, b6162, b6163, b6164, b6165, b6166, b6167, b6168, b6169, b6170, b6171, b6172, b6173, b6174, b6175, b6176, b6177, b6178, b6179, b6180, b6181, b6182, b6183, b6184, b6185, b6186, b6187, b6188, b6189, b6190, b6191, b6192, b6193, b6194, b6195, b6196, b6197, b6198, b6199, b6200, b6201, b6202, b6203, b6204, b6205, b6206, b6207, b6208, b6209, b6210, b6211, b6212, b6213, b6214, b6215, b6216, b6217, b6218, b6219, b6220, b6221, b6222, b6223, b6224, b6225, b6226, b6227, b6228, b6229, b6230, b6231, b6232, b6233, b6234, b6235, b6236, b6237, b6238, b6239, b6240, b6241, b6242, b6243, b6244, b6245, b6246, b6247, b6248, b6249, b6250, b6251, b6252, b6253, b6254, b6255, b6256, b6257, b6258, b6259, b6260, b6261, b6262, b6263, b6264, b6265, b6266, b6267, b6268, b6269, b6270, b6271]

theorem chunk48_checks : chunk48.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk48, List.all_cons, List.all_nil, Bool.true_and, pass6144, pass6145, pass6146, pass6147, pass6148, pass6149, pass6150, pass6151, pass6152, pass6153, pass6154, pass6155, pass6156, pass6157, pass6158, pass6159, pass6160, pass6161, pass6162, pass6163, pass6164, pass6165, pass6166, pass6167, pass6168, pass6169, pass6170, pass6171, pass6172, pass6173, pass6174, pass6175, pass6176, pass6177, pass6178, pass6179, pass6180, pass6181, pass6182, pass6183, pass6184, pass6185, pass6186, pass6187, pass6188, pass6189, pass6190, pass6191, pass6192, pass6193, pass6194, pass6195, pass6196, pass6197, pass6198, pass6199, pass6200, pass6201, pass6202, pass6203, pass6204, pass6205, pass6206, pass6207, pass6208, pass6209, pass6210, pass6211, pass6212, pass6213, pass6214, pass6215, pass6216, pass6217, pass6218, pass6219, pass6220, pass6221, pass6222, pass6223, pass6224, pass6225, pass6226, pass6227, pass6228, pass6229, pass6230, pass6231, pass6232, pass6233, pass6234, pass6235, pass6236, pass6237, pass6238, pass6239, pass6240, pass6241, pass6242, pass6243, pass6244, pass6245, pass6246, pass6247, pass6248, pass6249, pass6250, pass6251, pass6252, pass6253, pass6254, pass6255, pass6256, pass6257, pass6258, pass6259, pass6260, pass6261, pass6262, pass6263, pass6264, pass6265, pass6266, pass6267, pass6268, pass6269, pass6270, pass6271]

theorem chunk48_keys : chunk48.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk48, List.all_cons, List.all_nil, Bool.true_and, hs6144, hs6145, hs6146, hs6147, hs6148, hs6149, hs6150, hs6151, hs6152, hs6153, hs6154, hs6155, hs6156, hs6157, hs6158, hs6159, hs6160, hs6161, hs6162, hs6163, hs6164, hs6165, hs6166, hs6167, hs6168, hs6169, hs6170, hs6171, hs6172, hs6173, hs6174, hs6175, hs6176, hs6177, hs6178, hs6179, hs6180, hs6181, hs6182, hs6183, hs6184, hs6185, hs6186, hs6187, hs6188, hs6189, hs6190, hs6191, hs6192, hs6193, hs6194, hs6195, hs6196, hs6197, hs6198, hs6199, hs6200, hs6201, hs6202, hs6203, hs6204, hs6205, hs6206, hs6207, hs6208, hs6209, hs6210, hs6211, hs6212, hs6213, hs6214, hs6215, hs6216, hs6217, hs6218, hs6219, hs6220, hs6221, hs6222, hs6223, hs6224, hs6225, hs6226, hs6227, hs6228, hs6229, hs6230, hs6231, hs6232, hs6233, hs6234, hs6235, hs6236, hs6237, hs6238, hs6239, hs6240, hs6241, hs6242, hs6243, hs6244, hs6245, hs6246, hs6247, hs6248, hs6249, hs6250, hs6251, hs6252, hs6253, hs6254, hs6255, hs6256, hs6257, hs6258, hs6259, hs6260, hs6261, hs6262, hs6263, hs6264, hs6265, hs6266, hs6267, hs6268, hs6269, hs6270, hs6271]

end AllDiagrams.NumericCompact35
