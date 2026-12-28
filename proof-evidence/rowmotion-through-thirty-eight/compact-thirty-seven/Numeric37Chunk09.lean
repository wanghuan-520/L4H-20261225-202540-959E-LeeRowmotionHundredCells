import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1152 : Bucket := ([1831, 325, 893], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1152 : b1152.2.all (fun w => decide (numericShortKey w = b1152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1152 : (mixedCheck b1152 || distinguishes numericPairs b1152) = true := by
  rw [show mixedCheck b1152 = true from (numericMixedCheck_eq b1152).symm.trans (by decide +kernel : numericMixedCheck b1152 = true), Bool.true_or]

private theorem pass1152 : (mixedCheck b1152 || distinguishes numericPairs b1152 || distinguishes (singletonReturnSignature [32]) b1152) = true := by
  rw [baseline1152, Bool.true_or]

def b1153 : Bucket := ([1831, 336, 819], [[5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1153 : b1153.2.all (fun w => decide (numericShortKey w = b1153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1153 : (mixedCheck b1153 || distinguishes numericPairs b1153) = true := by
  rw [show mixedCheck b1153 = true from (numericMixedCheck_eq b1153).symm.trans (by decide +kernel : numericMixedCheck b1153 = true), Bool.true_or]

private theorem pass1153 : (mixedCheck b1153 || distinguishes numericPairs b1153 || distinguishes (singletonReturnSignature [32]) b1153) = true := by
  rw [baseline1153, Bool.true_or]

def b1154 : Bucket := ([1834, 324, 828], [[5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1154 : b1154.2.all (fun w => decide (numericShortKey w = b1154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1154 : (mixedCheck b1154 || distinguishes numericPairs b1154) = true := by
  rw [show mixedCheck b1154 = true from (numericMixedCheck_eq b1154).symm.trans (by decide +kernel : numericMixedCheck b1154 = true), Bool.true_or]

private theorem pass1154 : (mixedCheck b1154 || distinguishes numericPairs b1154 || distinguishes (singletonReturnSignature [32]) b1154) = true := by
  rw [baseline1154, Bool.true_or]

def b1155 : Bucket := ([1835, 317, 865], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1155 : b1155.2.all (fun w => decide (numericShortKey w = b1155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1155 : (mixedCheck b1155 || distinguishes numericPairs b1155) = true := by
  rw [show mixedCheck b1155 = true from (numericMixedCheck_eq b1155).symm.trans (by decide +kernel : numericMixedCheck b1155 = true), Bool.true_or]

private theorem pass1155 : (mixedCheck b1155 || distinguishes numericPairs b1155 || distinguishes (singletonReturnSignature [32]) b1155) = true := by
  rw [baseline1155, Bool.true_or]

def b1156 : Bucket := ([1835, 318, 846], [[4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1156 : b1156.2.all (fun w => decide (numericShortKey w = b1156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1156 : (mixedCheck b1156 || distinguishes numericPairs b1156) = true := by
  rw [show mixedCheck b1156 = true from (numericMixedCheck_eq b1156).symm.trans (by decide +kernel : numericMixedCheck b1156 = true), Bool.true_or]

private theorem pass1156 : (mixedCheck b1156 || distinguishes numericPairs b1156 || distinguishes (singletonReturnSignature [32]) b1156) = true := by
  rw [baseline1156, Bool.true_or]

def b1157 : Bucket := ([1835, 328, 869], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1157 : b1157.2.all (fun w => decide (numericShortKey w = b1157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1157 : (mixedCheck b1157 || distinguishes numericPairs b1157) = true := by
  rw [show mixedCheck b1157 = true from (numericMixedCheck_eq b1157).symm.trans (by decide +kernel : numericMixedCheck b1157 = true), Bool.true_or]

private theorem pass1157 : (mixedCheck b1157 || distinguishes numericPairs b1157 || distinguishes (singletonReturnSignature [32]) b1157) = true := by
  rw [baseline1157, Bool.true_or]

def b1158 : Bucket := ([1836, 350, 958], [[10, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1158 : b1158.2.all (fun w => decide (numericShortKey w = b1158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1158 : (mixedCheck b1158 || distinguishes numericPairs b1158) = true := by
  rw [show mixedCheck b1158 = true from (numericMixedCheck_eq b1158).symm.trans (by decide +kernel : numericMixedCheck b1158 = true), Bool.true_or]

private theorem pass1158 : (mixedCheck b1158 || distinguishes numericPairs b1158 || distinguishes (singletonReturnSignature [32]) b1158) = true := by
  rw [baseline1158, Bool.true_or]

def b1159 : Bucket := ([1836, 362, 911], [[8, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1159 : b1159.2.all (fun w => decide (numericShortKey w = b1159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1159 : (mixedCheck b1159 || distinguishes numericPairs b1159) = true := by
  rw [show mixedCheck b1159 = true from (numericMixedCheck_eq b1159).symm.trans (by decide +kernel : numericMixedCheck b1159 = true), Bool.true_or]

private theorem pass1159 : (mixedCheck b1159 || distinguishes numericPairs b1159 || distinguishes (singletonReturnSignature [32]) b1159) = true := by
  rw [baseline1159, Bool.true_or]

def b1160 : Bucket := ([1838, 325, 870], [[4, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1160 : b1160.2.all (fun w => decide (numericShortKey w = b1160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1160 : (mixedCheck b1160 || distinguishes numericPairs b1160) = true := by
  rw [show mixedCheck b1160 = true from (numericMixedCheck_eq b1160).symm.trans (by decide +kernel : numericMixedCheck b1160 = true), Bool.true_or]

private theorem pass1160 : (mixedCheck b1160 || distinguishes numericPairs b1160 || distinguishes (singletonReturnSignature [32]) b1160) = true := by
  rw [baseline1160, Bool.true_or]

def b1161 : Bucket := ([1839, 320, 856], [[4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1161 : b1161.2.all (fun w => decide (numericShortKey w = b1161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1161 : (mixedCheck b1161 || distinguishes numericPairs b1161) = true := by
  rw [show mixedCheck b1161 = true from (numericMixedCheck_eq b1161).symm.trans (by decide +kernel : numericMixedCheck b1161 = true), Bool.true_or]

private theorem pass1161 : (mixedCheck b1161 || distinguishes numericPairs b1161 || distinguishes (singletonReturnSignature [32]) b1161) = true := by
  rw [baseline1161, Bool.true_or]

def b1162 : Bucket := ([1840, 306, 836], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs1162 : b1162.2.all (fun w => decide (numericShortKey w = b1162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1162 : (mixedCheck b1162 || distinguishes numericPairs b1162) = true := by
  rw [show mixedCheck b1162 = true from (numericMixedCheck_eq b1162).symm.trans (by decide +kernel : numericMixedCheck b1162 = true), Bool.true_or]

private theorem pass1162 : (mixedCheck b1162 || distinguishes numericPairs b1162 || distinguishes (singletonReturnSignature [32]) b1162) = true := by
  rw [baseline1162, Bool.true_or]

def b1163 : Bucket := ([1843, 325, 869], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1163 : b1163.2.all (fun w => decide (numericShortKey w = b1163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1163 : (mixedCheck b1163 || distinguishes numericPairs b1163) = true := by
  rw [show mixedCheck b1163 = true from (numericMixedCheck_eq b1163).symm.trans (by decide +kernel : numericMixedCheck b1163 = true), Bool.true_or]

private theorem pass1163 : (mixedCheck b1163 || distinguishes numericPairs b1163 || distinguishes (singletonReturnSignature [32]) b1163) = true := by
  rw [baseline1163, Bool.true_or]

def b1164 : Bucket := ([1845, 283, 700], [[6, 6, 6, 6, 6, 5, 1, 1]])

private theorem hs1164 : b1164.2.all (fun w => decide (numericShortKey w = b1164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1164 : (mixedCheck b1164 || distinguishes numericPairs b1164) = true := by
  rw [show mixedCheck b1164 = true from (numericMixedCheck_eq b1164).symm.trans (by decide +kernel : numericMixedCheck b1164 = true), Bool.true_or]

private theorem pass1164 : (mixedCheck b1164 || distinguishes numericPairs b1164 || distinguishes (singletonReturnSignature [32]) b1164) = true := by
  rw [baseline1164, Bool.true_or]

def b1165 : Bucket := ([1845, 337, 910], [[8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1165 : b1165.2.all (fun w => decide (numericShortKey w = b1165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1165 : (mixedCheck b1165 || distinguishes numericPairs b1165) = true := by
  rw [show mixedCheck b1165 = true from (numericMixedCheck_eq b1165).symm.trans (by decide +kernel : numericMixedCheck b1165 = true), Bool.true_or]

private theorem pass1165 : (mixedCheck b1165 || distinguishes numericPairs b1165 || distinguishes (singletonReturnSignature [32]) b1165) = true := by
  rw [baseline1165, Bool.true_or]

def b1166 : Bucket := ([1845, 351, 924], [[9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1166 : b1166.2.all (fun w => decide (numericShortKey w = b1166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1166 : (mixedCheck b1166 || distinguishes numericPairs b1166) = true := by
  rw [show mixedCheck b1166 = true from (numericMixedCheck_eq b1166).symm.trans (by decide +kernel : numericMixedCheck b1166 = true), Bool.true_or]

private theorem pass1166 : (mixedCheck b1166 || distinguishes numericPairs b1166 || distinguishes (singletonReturnSignature [32]) b1166) = true := by
  rw [baseline1166, Bool.true_or]

def b1167 : Bucket := ([1845, 361, 919], [[8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1167 : b1167.2.all (fun w => decide (numericShortKey w = b1167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1167 : (mixedCheck b1167 || distinguishes numericPairs b1167) = true := by
  rw [show mixedCheck b1167 = true from (numericMixedCheck_eq b1167).symm.trans (by decide +kernel : numericMixedCheck b1167 = true), Bool.true_or]

private theorem pass1167 : (mixedCheck b1167 || distinguishes numericPairs b1167 || distinguishes (singletonReturnSignature [32]) b1167) = true := by
  rw [baseline1167, Bool.true_or]

def b1168 : Bucket := ([1846, 341, 882], [[9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1168 : b1168.2.all (fun w => decide (numericShortKey w = b1168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1168 : (mixedCheck b1168 || distinguishes numericPairs b1168) = true := by
  rw [show mixedCheck b1168 = true from (numericMixedCheck_eq b1168).symm.trans (by decide +kernel : numericMixedCheck b1168 = true), Bool.true_or]

private theorem pass1168 : (mixedCheck b1168 || distinguishes numericPairs b1168 || distinguishes (singletonReturnSignature [32]) b1168) = true := by
  rw [baseline1168, Bool.true_or]

def b1169 : Bucket := ([1847, 355, 914], [[8, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1169 : b1169.2.all (fun w => decide (numericShortKey w = b1169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1169 : (mixedCheck b1169 || distinguishes numericPairs b1169) = true := by
  rw [show mixedCheck b1169 = true from (numericMixedCheck_eq b1169).symm.trans (by decide +kernel : numericMixedCheck b1169 = true), Bool.true_or]

private theorem pass1169 : (mixedCheck b1169 || distinguishes numericPairs b1169 || distinguishes (singletonReturnSignature [32]) b1169) = true := by
  rw [baseline1169, Bool.true_or]

def b1170 : Bucket := ([1848, 310, 821], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1170 : b1170.2.all (fun w => decide (numericShortKey w = b1170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1170 : (mixedCheck b1170 || distinguishes numericPairs b1170) = true := by
  rw [show mixedCheck b1170 = true from (numericMixedCheck_eq b1170).symm.trans (by decide +kernel : numericMixedCheck b1170 = true), Bool.true_or]

private theorem pass1170 : (mixedCheck b1170 || distinguishes numericPairs b1170 || distinguishes (singletonReturnSignature [32]) b1170) = true := by
  rw [baseline1170, Bool.true_or]

def b1171 : Bucket := ([1848, 335, 820], [[5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1171 : b1171.2.all (fun w => decide (numericShortKey w = b1171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1171 : (mixedCheck b1171 || distinguishes numericPairs b1171) = true := by
  rw [show mixedCheck b1171 = true from (numericMixedCheck_eq b1171).symm.trans (by decide +kernel : numericMixedCheck b1171 = true), Bool.true_or]

private theorem pass1171 : (mixedCheck b1171 || distinguishes numericPairs b1171 || distinguishes (singletonReturnSignature [32]) b1171) = true := by
  rw [baseline1171, Bool.true_or]

def b1172 : Bucket := ([1848, 335, 900], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1172 : b1172.2.all (fun w => decide (numericShortKey w = b1172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1172 : (mixedCheck b1172 || distinguishes numericPairs b1172) = true := by
  rw [show mixedCheck b1172 = true from (numericMixedCheck_eq b1172).symm.trans (by decide +kernel : numericMixedCheck b1172 = true), Bool.true_or]

private theorem pass1172 : (mixedCheck b1172 || distinguishes numericPairs b1172 || distinguishes (singletonReturnSignature [32]) b1172) = true := by
  rw [baseline1172, Bool.true_or]

def b1173 : Bucket := ([1848, 350, 860], [[6, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1173 : b1173.2.all (fun w => decide (numericShortKey w = b1173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1173 : (mixedCheck b1173 || distinguishes numericPairs b1173) = true := by
  rw [show mixedCheck b1173 = true from (numericMixedCheck_eq b1173).symm.trans (by decide +kernel : numericMixedCheck b1173 = true), Bool.true_or]

private theorem pass1173 : (mixedCheck b1173 || distinguishes numericPairs b1173 || distinguishes (singletonReturnSignature [32]) b1173) = true := by
  rw [baseline1173, Bool.true_or]

def b1174 : Bucket := ([1850, 326, 881], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1174 : b1174.2.all (fun w => decide (numericShortKey w = b1174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1174 : (mixedCheck b1174 || distinguishes numericPairs b1174) = true := by
  rw [show mixedCheck b1174 = true from (numericMixedCheck_eq b1174).symm.trans (by decide +kernel : numericMixedCheck b1174 = true), Bool.true_or]

private theorem pass1174 : (mixedCheck b1174 || distinguishes numericPairs b1174 || distinguishes (singletonReturnSignature [32]) b1174) = true := by
  rw [baseline1174, Bool.true_or]

def b1175 : Bucket := ([1850, 358, 950], [[9, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1175 : b1175.2.all (fun w => decide (numericShortKey w = b1175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1175 : (mixedCheck b1175 || distinguishes numericPairs b1175) = true := by
  rw [show mixedCheck b1175 = true from (numericMixedCheck_eq b1175).symm.trans (by decide +kernel : numericMixedCheck b1175 = true), Bool.true_or]

private theorem pass1175 : (mixedCheck b1175 || distinguishes numericPairs b1175 || distinguishes (singletonReturnSignature [32]) b1175) = true := by
  rw [baseline1175, Bool.true_or]

def b1176 : Bucket := ([1854, 327, 832], [[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1176 : b1176.2.all (fun w => decide (numericShortKey w = b1176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1176 : (mixedCheck b1176 || distinguishes numericPairs b1176) = true := by
  rw [show mixedCheck b1176 = true from (numericMixedCheck_eq b1176).symm.trans (by decide +kernel : numericMixedCheck b1176 = true), Bool.true_or]

private theorem pass1176 : (mixedCheck b1176 || distinguishes numericPairs b1176 || distinguishes (singletonReturnSignature [32]) b1176) = true := by
  rw [baseline1176, Bool.true_or]

def b1177 : Bucket := ([1855, 318, 854], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1177 : b1177.2.all (fun w => decide (numericShortKey w = b1177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1177 : (mixedCheck b1177 || distinguishes numericPairs b1177) = true := by
  rw [show mixedCheck b1177 = true from (numericMixedCheck_eq b1177).symm.trans (by decide +kernel : numericMixedCheck b1177 = true), Bool.true_or]

private theorem pass1177 : (mixedCheck b1177 || distinguishes numericPairs b1177 || distinguishes (singletonReturnSignature [32]) b1177) = true := by
  rw [baseline1177, Bool.true_or]

def b1178 : Bucket := ([1855, 330, 907], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1178 : b1178.2.all (fun w => decide (numericShortKey w = b1178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1178 : (mixedCheck b1178 || distinguishes numericPairs b1178) = true := by
  rw [show mixedCheck b1178 = true from (numericMixedCheck_eq b1178).symm.trans (by decide +kernel : numericMixedCheck b1178 = true), Bool.true_or]

private theorem pass1178 : (mixedCheck b1178 || distinguishes numericPairs b1178 || distinguishes (singletonReturnSignature [32]) b1178) = true := by
  rw [baseline1178, Bool.true_or]

def b1179 : Bucket := ([1855, 336, 892], [[4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1179 : b1179.2.all (fun w => decide (numericShortKey w = b1179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1179 : (mixedCheck b1179 || distinguishes numericPairs b1179) = true := by
  rw [show mixedCheck b1179 = true from (numericMixedCheck_eq b1179).symm.trans (by decide +kernel : numericMixedCheck b1179 = true), Bool.true_or]

private theorem pass1179 : (mixedCheck b1179 || distinguishes numericPairs b1179 || distinguishes (singletonReturnSignature [32]) b1179) = true := by
  rw [baseline1179, Bool.true_or]

def b1180 : Bucket := ([1855, 337, 952], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1180 : b1180.2.all (fun w => decide (numericShortKey w = b1180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1180 : (mixedCheck b1180 || distinguishes numericPairs b1180) = true := by
  rw [show mixedCheck b1180 = true from (numericMixedCheck_eq b1180).symm.trans (by decide +kernel : numericMixedCheck b1180 = true), Bool.true_or]

private theorem pass1180 : (mixedCheck b1180 || distinguishes numericPairs b1180 || distinguishes (singletonReturnSignature [32]) b1180) = true := by
  rw [baseline1180, Bool.true_or]

def b1181 : Bucket := ([1855, 371, 1021], [[12, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1181 : b1181.2.all (fun w => decide (numericShortKey w = b1181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1181 : (mixedCheck b1181 || distinguishes numericPairs b1181) = true := by
  rw [show mixedCheck b1181 = true from (numericMixedCheck_eq b1181).symm.trans (by decide +kernel : numericMixedCheck b1181 = true), Bool.true_or]

private theorem pass1181 : (mixedCheck b1181 || distinguishes numericPairs b1181 || distinguishes (singletonReturnSignature [32]) b1181) = true := by
  rw [baseline1181, Bool.true_or]

def b1182 : Bucket := ([1856, 326, 848], [[5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1182 : b1182.2.all (fun w => decide (numericShortKey w = b1182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1182 : (mixedCheck b1182 || distinguishes numericPairs b1182) = true := by
  rw [show mixedCheck b1182 = true from (numericMixedCheck_eq b1182).symm.trans (by decide +kernel : numericMixedCheck b1182 = true), Bool.true_or]

private theorem pass1182 : (mixedCheck b1182 || distinguishes numericPairs b1182 || distinguishes (singletonReturnSignature [32]) b1182) = true := by
  rw [baseline1182, Bool.true_or]

def b1183 : Bucket := ([1858, 340, 916], [[9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1183 : b1183.2.all (fun w => decide (numericShortKey w = b1183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1183 : (mixedCheck b1183 || distinguishes numericPairs b1183) = true := by
  rw [show mixedCheck b1183 = true from (numericMixedCheck_eq b1183).symm.trans (by decide +kernel : numericMixedCheck b1183 = true), Bool.true_or]

private theorem pass1183 : (mixedCheck b1183 || distinguishes numericPairs b1183 || distinguishes (singletonReturnSignature [32]) b1183) = true := by
  rw [baseline1183, Bool.true_or]

def b1184 : Bucket := ([1860, 370, 976], [[13, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1184 : b1184.2.all (fun w => decide (numericShortKey w = b1184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1184 : (mixedCheck b1184 || distinguishes numericPairs b1184) = true := by
  rw [show mixedCheck b1184 = true from (numericMixedCheck_eq b1184).symm.trans (by decide +kernel : numericMixedCheck b1184 = true), Bool.true_or]

private theorem pass1184 : (mixedCheck b1184 || distinguishes numericPairs b1184 || distinguishes (singletonReturnSignature [32]) b1184) = true := by
  rw [baseline1184, Bool.true_or]

def b1185 : Bucket := ([1861, 312, 855], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs1185 : b1185.2.all (fun w => decide (numericShortKey w = b1185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1185 : (mixedCheck b1185 || distinguishes numericPairs b1185) = true := by
  rw [show mixedCheck b1185 = true from (numericMixedCheck_eq b1185).symm.trans (by decide +kernel : numericMixedCheck b1185 = true), Bool.true_or]

private theorem pass1185 : (mixedCheck b1185 || distinguishes numericPairs b1185 || distinguishes (singletonReturnSignature [32]) b1185) = true := by
  rw [baseline1185, Bool.true_or]

def b1186 : Bucket := ([1861, 329, 909], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1186 : b1186.2.all (fun w => decide (numericShortKey w = b1186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1186 : (mixedCheck b1186 || distinguishes numericPairs b1186) = true := by
  rw [show mixedCheck b1186 = true from (numericMixedCheck_eq b1186).symm.trans (by decide +kernel : numericMixedCheck b1186 = true), Bool.true_or]

private theorem pass1186 : (mixedCheck b1186 || distinguishes numericPairs b1186 || distinguishes (singletonReturnSignature [32]) b1186) = true := by
  rw [baseline1186, Bool.true_or]

def b1187 : Bucket := ([1861, 337, 961], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1187 : b1187.2.all (fun w => decide (numericShortKey w = b1187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1187 : (mixedCheck b1187 || distinguishes numericPairs b1187) = true := by
  rw [show mixedCheck b1187 = true from (numericMixedCheck_eq b1187).symm.trans (by decide +kernel : numericMixedCheck b1187 = true), Bool.true_or]

private theorem pass1187 : (mixedCheck b1187 || distinguishes numericPairs b1187 || distinguishes (singletonReturnSignature [32]) b1187) = true := by
  rw [baseline1187, Bool.true_or]

def b1188 : Bucket := ([1862, 347, 838], [[6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1188 : b1188.2.all (fun w => decide (numericShortKey w = b1188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1188 : (mixedCheck b1188 || distinguishes numericPairs b1188) = true := by
  rw [show mixedCheck b1188 = true from (numericMixedCheck_eq b1188).symm.trans (by decide +kernel : numericMixedCheck b1188 = true), Bool.true_or]

private theorem pass1188 : (mixedCheck b1188 || distinguishes numericPairs b1188 || distinguishes (singletonReturnSignature [32]) b1188) = true := by
  rw [baseline1188, Bool.true_or]

def b1189 : Bucket := ([1862, 371, 949], [[11, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1189 : b1189.2.all (fun w => decide (numericShortKey w = b1189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1189 : (mixedCheck b1189 || distinguishes numericPairs b1189) = true := by
  rw [show mixedCheck b1189 = true from (numericMixedCheck_eq b1189).symm.trans (by decide +kernel : numericMixedCheck b1189 = true), Bool.true_or]

private theorem pass1189 : (mixedCheck b1189 || distinguishes numericPairs b1189 || distinguishes (singletonReturnSignature [32]) b1189) = true := by
  rw [baseline1189, Bool.true_or]

def b1190 : Bucket := ([1863, 312, 834], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1190 : b1190.2.all (fun w => decide (numericShortKey w = b1190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1190 : (mixedCheck b1190 || distinguishes numericPairs b1190) = true := by
  rw [show mixedCheck b1190 = true from (numericMixedCheck_eq b1190).symm.trans (by decide +kernel : numericMixedCheck b1190 = true), Bool.true_or]

private theorem pass1190 : (mixedCheck b1190 || distinguishes numericPairs b1190 || distinguishes (singletonReturnSignature [32]) b1190) = true := by
  rw [baseline1190, Bool.true_or]

def b1191 : Bucket := ([1863, 322, 863], [[4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1191 : b1191.2.all (fun w => decide (numericShortKey w = b1191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1191 : (mixedCheck b1191 || distinguishes numericPairs b1191) = true := by
  rw [show mixedCheck b1191 = true from (numericMixedCheck_eq b1191).symm.trans (by decide +kernel : numericMixedCheck b1191 = true), Bool.true_or]

private theorem pass1191 : (mixedCheck b1191 || distinguishes numericPairs b1191 || distinguishes (singletonReturnSignature [32]) b1191) = true := by
  rw [baseline1191, Bool.true_or]

def b1192 : Bucket := ([1863, 345, 950], [[8, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1192 : b1192.2.all (fun w => decide (numericShortKey w = b1192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1192 : (mixedCheck b1192 || distinguishes numericPairs b1192) = true := by
  rw [show mixedCheck b1192 = true from (numericMixedCheck_eq b1192).symm.trans (by decide +kernel : numericMixedCheck b1192 = true), Bool.true_or]

private theorem pass1192 : (mixedCheck b1192 || distinguishes numericPairs b1192 || distinguishes (singletonReturnSignature [32]) b1192) = true := by
  rw [baseline1192, Bool.true_or]

def b1193 : Bucket := ([1863, 353, 917], [[11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1193 : b1193.2.all (fun w => decide (numericShortKey w = b1193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1193 : (mixedCheck b1193 || distinguishes numericPairs b1193) = true := by
  rw [show mixedCheck b1193 = true from (numericMixedCheck_eq b1193).symm.trans (by decide +kernel : numericMixedCheck b1193 = true), Bool.true_or]

private theorem pass1193 : (mixedCheck b1193 || distinguishes numericPairs b1193 || distinguishes (singletonReturnSignature [32]) b1193) = true := by
  rw [baseline1193, Bool.true_or]

def b1194 : Bucket := ([1864, 346, 970], [[9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1194 : b1194.2.all (fun w => decide (numericShortKey w = b1194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1194 : (mixedCheck b1194 || distinguishes numericPairs b1194) = true := by
  rw [show mixedCheck b1194 = true from (numericMixedCheck_eq b1194).symm.trans (by decide +kernel : numericMixedCheck b1194 = true), Bool.true_or]

private theorem pass1194 : (mixedCheck b1194 || distinguishes numericPairs b1194 || distinguishes (singletonReturnSignature [32]) b1194) = true := by
  rw [baseline1194, Bool.true_or]

def b1195 : Bucket := ([1865, 328, 876], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1195 : b1195.2.all (fun w => decide (numericShortKey w = b1195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1195 : (mixedCheck b1195 || distinguishes numericPairs b1195) = true := by
  rw [show mixedCheck b1195 = true from (numericMixedCheck_eq b1195).symm.trans (by decide +kernel : numericMixedCheck b1195 = true), Bool.true_or]

private theorem pass1195 : (mixedCheck b1195 || distinguishes numericPairs b1195 || distinguishes (singletonReturnSignature [32]) b1195) = true := by
  rw [baseline1195, Bool.true_or]

def b1196 : Bucket := ([1865, 347, 952], [[11, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1196 : b1196.2.all (fun w => decide (numericShortKey w = b1196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1196 : (mixedCheck b1196 || distinguishes numericPairs b1196) = true := by
  rw [show mixedCheck b1196 = true from (numericMixedCheck_eq b1196).symm.trans (by decide +kernel : numericMixedCheck b1196 = true), Bool.true_or]

private theorem pass1196 : (mixedCheck b1196 || distinguishes numericPairs b1196 || distinguishes (singletonReturnSignature [32]) b1196) = true := by
  rw [baseline1196, Bool.true_or]

def b1197 : Bucket := ([1866, 296, 768], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1197 : b1197.2.all (fun w => decide (numericShortKey w = b1197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1197 : (mixedCheck b1197 || distinguishes numericPairs b1197) = true := by
  rw [show mixedCheck b1197 = true from (numericMixedCheck_eq b1197).symm.trans (by decide +kernel : numericMixedCheck b1197 = true), Bool.true_or]

private theorem pass1197 : (mixedCheck b1197 || distinguishes numericPairs b1197 || distinguishes (singletonReturnSignature [32]) b1197) = true := by
  rw [baseline1197, Bool.true_or]

def b1198 : Bucket := ([1866, 318, 852], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1198 : b1198.2.all (fun w => decide (numericShortKey w = b1198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1198 : (mixedCheck b1198 || distinguishes numericPairs b1198) = true := by
  rw [show mixedCheck b1198 = true from (numericMixedCheck_eq b1198).symm.trans (by decide +kernel : numericMixedCheck b1198 = true), Bool.true_or]

private theorem pass1198 : (mixedCheck b1198 || distinguishes numericPairs b1198 || distinguishes (singletonReturnSignature [32]) b1198) = true := by
  rw [baseline1198, Bool.true_or]

def b1199 : Bucket := ([1866, 328, 814], [[5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1199 : b1199.2.all (fun w => decide (numericShortKey w = b1199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1199 : (mixedCheck b1199 || distinguishes numericPairs b1199) = true := by
  rw [show mixedCheck b1199 = true from (numericMixedCheck_eq b1199).symm.trans (by decide +kernel : numericMixedCheck b1199 = true), Bool.true_or]

private theorem pass1199 : (mixedCheck b1199 || distinguishes numericPairs b1199 || distinguishes (singletonReturnSignature [32]) b1199) = true := by
  rw [baseline1199, Bool.true_or]

def b1200 : Bucket := ([1867, 326, 909], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1200 : b1200.2.all (fun w => decide (numericShortKey w = b1200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1200 : (mixedCheck b1200 || distinguishes numericPairs b1200) = true := by
  rw [show mixedCheck b1200 = true from (numericMixedCheck_eq b1200).symm.trans (by decide +kernel : numericMixedCheck b1200 = true), Bool.true_or]

private theorem pass1200 : (mixedCheck b1200 || distinguishes numericPairs b1200 || distinguishes (singletonReturnSignature [32]) b1200) = true := by
  rw [baseline1200, Bool.true_or]

def b1201 : Bucket := ([1868, 318, 882], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1201 : b1201.2.all (fun w => decide (numericShortKey w = b1201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1201 : (mixedCheck b1201 || distinguishes numericPairs b1201) = true := by
  rw [show mixedCheck b1201 = true from (numericMixedCheck_eq b1201).symm.trans (by decide +kernel : numericMixedCheck b1201 = true), Bool.true_or]

private theorem pass1201 : (mixedCheck b1201 || distinguishes numericPairs b1201 || distinguishes (singletonReturnSignature [32]) b1201) = true := by
  rw [baseline1201, Bool.true_or]

def b1202 : Bucket := ([1868, 320, 830], [[5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1202 : b1202.2.all (fun w => decide (numericShortKey w = b1202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1202 : (mixedCheck b1202 || distinguishes numericPairs b1202) = true := by
  rw [show mixedCheck b1202 = true from (numericMixedCheck_eq b1202).symm.trans (by decide +kernel : numericMixedCheck b1202 = true), Bool.true_or]

private theorem pass1202 : (mixedCheck b1202 || distinguishes numericPairs b1202 || distinguishes (singletonReturnSignature [32]) b1202) = true := by
  rw [baseline1202, Bool.true_or]

def b1203 : Bucket := ([1868, 326, 871], [[6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1203 : b1203.2.all (fun w => decide (numericShortKey w = b1203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1203 : (mixedCheck b1203 || distinguishes numericPairs b1203) = true := by
  rw [show mixedCheck b1203 = true from (numericMixedCheck_eq b1203).symm.trans (by decide +kernel : numericMixedCheck b1203 = true), Bool.true_or]

private theorem pass1203 : (mixedCheck b1203 || distinguishes numericPairs b1203 || distinguishes (singletonReturnSignature [32]) b1203) = true := by
  rw [baseline1203, Bool.true_or]

def b1204 : Bucket := ([1868, 356, 916], [[8, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1204 : b1204.2.all (fun w => decide (numericShortKey w = b1204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1204 : (mixedCheck b1204 || distinguishes numericPairs b1204) = true := by
  rw [show mixedCheck b1204 = true from (numericMixedCheck_eq b1204).symm.trans (by decide +kernel : numericMixedCheck b1204 = true), Bool.true_or]

private theorem pass1204 : (mixedCheck b1204 || distinguishes numericPairs b1204 || distinguishes (singletonReturnSignature [32]) b1204) = true := by
  rw [baseline1204, Bool.true_or]

def b1205 : Bucket := ([1869, 327, 889], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1205 : b1205.2.all (fun w => decide (numericShortKey w = b1205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1205 : (mixedCheck b1205 || distinguishes numericPairs b1205) = true := by
  rw [show mixedCheck b1205 = true from (numericMixedCheck_eq b1205).symm.trans (by decide +kernel : numericMixedCheck b1205 = true), Bool.true_or]

private theorem pass1205 : (mixedCheck b1205 || distinguishes numericPairs b1205 || distinguishes (singletonReturnSignature [32]) b1205) = true := by
  rw [baseline1205, Bool.true_or]

def b1206 : Bucket := ([1869, 351, 910], [[9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1206 : b1206.2.all (fun w => decide (numericShortKey w = b1206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1206 : (mixedCheck b1206 || distinguishes numericPairs b1206) = true := by
  rw [show mixedCheck b1206 = true from (numericMixedCheck_eq b1206).symm.trans (by decide +kernel : numericMixedCheck b1206 = true), Bool.true_or]

private theorem pass1206 : (mixedCheck b1206 || distinguishes numericPairs b1206 || distinguishes (singletonReturnSignature [32]) b1206) = true := by
  rw [baseline1206, Bool.true_or]

def b1207 : Bucket := ([1870, 308, 840], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1207 : b1207.2.all (fun w => decide (numericShortKey w = b1207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1207 : (mixedCheck b1207 || distinguishes numericPairs b1207) = true := by
  rw [show mixedCheck b1207 = true from (numericMixedCheck_eq b1207).symm.trans (by decide +kernel : numericMixedCheck b1207 = true), Bool.true_or]

private theorem pass1207 : (mixedCheck b1207 || distinguishes numericPairs b1207 || distinguishes (singletonReturnSignature [32]) b1207) = true := by
  rw [baseline1207, Bool.true_or]

def b1208 : Bucket := ([1870, 328, 872], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1208 : b1208.2.all (fun w => decide (numericShortKey w = b1208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1208 : (mixedCheck b1208 || distinguishes numericPairs b1208) = true := by
  rw [show mixedCheck b1208 = true from (numericMixedCheck_eq b1208).symm.trans (by decide +kernel : numericMixedCheck b1208 = true), Bool.true_or]

private theorem pass1208 : (mixedCheck b1208 || distinguishes numericPairs b1208 || distinguishes (singletonReturnSignature [32]) b1208) = true := by
  rw [baseline1208, Bool.true_or]

def b1209 : Bucket := ([1870, 338, 897], [[4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1209 : b1209.2.all (fun w => decide (numericShortKey w = b1209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1209 : (mixedCheck b1209 || distinguishes numericPairs b1209) = true := by
  rw [show mixedCheck b1209 = true from (numericMixedCheck_eq b1209).symm.trans (by decide +kernel : numericMixedCheck b1209 = true), Bool.true_or]

private theorem pass1209 : (mixedCheck b1209 || distinguishes numericPairs b1209 || distinguishes (singletonReturnSignature [32]) b1209) = true := by
  rw [baseline1209, Bool.true_or]

def b1210 : Bucket := ([1870, 348, 924], [[9, 9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1210 : b1210.2.all (fun w => decide (numericShortKey w = b1210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1210 : (mixedCheck b1210 || distinguishes numericPairs b1210) = true := by
  rw [show mixedCheck b1210 = true from (numericMixedCheck_eq b1210).symm.trans (by decide +kernel : numericMixedCheck b1210 = true), Bool.true_or]

private theorem pass1210 : (mixedCheck b1210 || distinguishes numericPairs b1210 || distinguishes (singletonReturnSignature [32]) b1210) = true := by
  rw [baseline1210, Bool.true_or]

def b1211 : Bucket := ([1871, 353, 929], [[10, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1211 : b1211.2.all (fun w => decide (numericShortKey w = b1211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1211 : (mixedCheck b1211 || distinguishes numericPairs b1211) = true := by
  rw [show mixedCheck b1211 = true from (numericMixedCheck_eq b1211).symm.trans (by decide +kernel : numericMixedCheck b1211 = true), Bool.true_or]

private theorem pass1211 : (mixedCheck b1211 || distinguishes numericPairs b1211 || distinguishes (singletonReturnSignature [32]) b1211) = true := by
  rw [baseline1211, Bool.true_or]

def b1212 : Bucket := ([1871, 369, 984], [[13, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1212 : b1212.2.all (fun w => decide (numericShortKey w = b1212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1212 : (mixedCheck b1212 || distinguishes numericPairs b1212) = true := by
  rw [show mixedCheck b1212 = true from (numericMixedCheck_eq b1212).symm.trans (by decide +kernel : numericMixedCheck b1212 = true), Bool.true_or]

private theorem pass1212 : (mixedCheck b1212 || distinguishes numericPairs b1212 || distinguishes (singletonReturnSignature [32]) b1212) = true := by
  rw [baseline1212, Bool.true_or]

def b1213 : Bucket := ([1873, 325, 811], [[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1213 : b1213.2.all (fun w => decide (numericShortKey w = b1213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1213 : (mixedCheck b1213 || distinguishes numericPairs b1213) = true := by
  rw [show mixedCheck b1213 = true from (numericMixedCheck_eq b1213).symm.trans (by decide +kernel : numericMixedCheck b1213 = true), Bool.true_or]

private theorem pass1213 : (mixedCheck b1213 || distinguishes numericPairs b1213 || distinguishes (singletonReturnSignature [32]) b1213) = true := by
  rw [baseline1213, Bool.true_or]

def b1214 : Bucket := ([1873, 334, 896], [[4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1214 : b1214.2.all (fun w => decide (numericShortKey w = b1214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1214 : (mixedCheck b1214 || distinguishes numericPairs b1214) = true := by
  rw [show mixedCheck b1214 = true from (numericMixedCheck_eq b1214).symm.trans (by decide +kernel : numericMixedCheck b1214 = true), Bool.true_or]

private theorem pass1214 : (mixedCheck b1214 || distinguishes numericPairs b1214 || distinguishes (singletonReturnSignature [32]) b1214) = true := by
  rw [baseline1214, Bool.true_or]

def b1215 : Bucket := ([1875, 319, 861], [[4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], [4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1215 : b1215.2.all (fun w => decide (numericShortKey w = b1215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1215 : (mixedCheck b1215 || distinguishes numericPairs b1215) = true := by
  have pass : numericMixedCheck b1215 = true :=
    numericMixedCheck_of_doubleton (a := [4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]) (b := [4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_list_corner_return [4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1] [4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1] 96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b1215, pass, Bool.true_or]

private theorem pass1215 : (mixedCheck b1215 || distinguishes numericPairs b1215 || distinguishes (singletonReturnSignature [32]) b1215) = true := by
  rw [baseline1215, Bool.true_or]

def b1216 : Bucket := ([1875, 332, 825], [[6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1216 : b1216.2.all (fun w => decide (numericShortKey w = b1216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1216 : (mixedCheck b1216 || distinguishes numericPairs b1216) = true := by
  rw [show mixedCheck b1216 = true from (numericMixedCheck_eq b1216).symm.trans (by decide +kernel : numericMixedCheck b1216 = true), Bool.true_or]

private theorem pass1216 : (mixedCheck b1216 || distinguishes numericPairs b1216 || distinguishes (singletonReturnSignature [32]) b1216) = true := by
  rw [baseline1216, Bool.true_or]

def b1217 : Bucket := ([1876, 323, 806], [[5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1217 : b1217.2.all (fun w => decide (numericShortKey w = b1217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1217 : (mixedCheck b1217 || distinguishes numericPairs b1217) = true := by
  rw [show mixedCheck b1217 = true from (numericMixedCheck_eq b1217).symm.trans (by decide +kernel : numericMixedCheck b1217 = true), Bool.true_or]

private theorem pass1217 : (mixedCheck b1217 || distinguishes numericPairs b1217 || distinguishes (singletonReturnSignature [32]) b1217) = true := by
  rw [baseline1217, Bool.true_or]

def b1218 : Bucket := ([1876, 342, 846], [[5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1218 : b1218.2.all (fun w => decide (numericShortKey w = b1218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1218 : (mixedCheck b1218 || distinguishes numericPairs b1218) = true := by
  rw [show mixedCheck b1218 = true from (numericMixedCheck_eq b1218).symm.trans (by decide +kernel : numericMixedCheck b1218 = true), Bool.true_or]

private theorem pass1218 : (mixedCheck b1218 || distinguishes numericPairs b1218 || distinguishes (singletonReturnSignature [32]) b1218) = true := by
  rw [baseline1218, Bool.true_or]

def b1219 : Bucket := ([1876, 347, 880], [[5, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1219 : b1219.2.all (fun w => decide (numericShortKey w = b1219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1219 : (mixedCheck b1219 || distinguishes numericPairs b1219) = true := by
  rw [show mixedCheck b1219 = true from (numericMixedCheck_eq b1219).symm.trans (by decide +kernel : numericMixedCheck b1219 = true), Bool.true_or]

private theorem pass1219 : (mixedCheck b1219 || distinguishes numericPairs b1219 || distinguishes (singletonReturnSignature [32]) b1219) = true := by
  rw [baseline1219, Bool.true_or]

def b1220 : Bucket := ([1877, 375, 984], [[14, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1220 : b1220.2.all (fun w => decide (numericShortKey w = b1220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1220 : (mixedCheck b1220 || distinguishes numericPairs b1220) = true := by
  rw [show mixedCheck b1220 = true from (numericMixedCheck_eq b1220).symm.trans (by decide +kernel : numericMixedCheck b1220 = true), Bool.true_or]

private theorem pass1220 : (mixedCheck b1220 || distinguishes numericPairs b1220 || distinguishes (singletonReturnSignature [32]) b1220) = true := by
  rw [baseline1220, Bool.true_or]

def b1221 : Bucket := ([1879, 325, 887], [[4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1221 : b1221.2.all (fun w => decide (numericShortKey w = b1221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1221 : (mixedCheck b1221 || distinguishes numericPairs b1221) = true := by
  rw [show mixedCheck b1221 = true from (numericMixedCheck_eq b1221).symm.trans (by decide +kernel : numericMixedCheck b1221 = true), Bool.true_or]

private theorem pass1221 : (mixedCheck b1221 || distinguishes numericPairs b1221 || distinguishes (singletonReturnSignature [32]) b1221) = true := by
  rw [baseline1221, Bool.true_or]

def b1222 : Bucket := ([1880, 310, 842], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1222 : b1222.2.all (fun w => decide (numericShortKey w = b1222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1222 : (mixedCheck b1222 || distinguishes numericPairs b1222) = true := by
  rw [show mixedCheck b1222 = true from (numericMixedCheck_eq b1222).symm.trans (by decide +kernel : numericMixedCheck b1222 = true), Bool.true_or]

private theorem pass1222 : (mixedCheck b1222 || distinguishes numericPairs b1222 || distinguishes (singletonReturnSignature [32]) b1222) = true := by
  rw [baseline1222, Bool.true_or]

def b1223 : Bucket := ([1880, 339, 840], [[6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1223 : b1223.2.all (fun w => decide (numericShortKey w = b1223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1223 : (mixedCheck b1223 || distinguishes numericPairs b1223) = true := by
  rw [show mixedCheck b1223 = true from (numericMixedCheck_eq b1223).symm.trans (by decide +kernel : numericMixedCheck b1223 = true), Bool.true_or]

private theorem pass1223 : (mixedCheck b1223 || distinguishes numericPairs b1223 || distinguishes (singletonReturnSignature [32]) b1223) = true := by
  rw [baseline1223, Bool.true_or]

def b1224 : Bucket := ([1882, 284, 732], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1224 : b1224.2.all (fun w => decide (numericShortKey w = b1224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1224 : (mixedCheck b1224 || distinguishes numericPairs b1224) = true := by
  rw [show mixedCheck b1224 = true from (numericMixedCheck_eq b1224).symm.trans (by decide +kernel : numericMixedCheck b1224 = true), Bool.true_or]

private theorem pass1224 : (mixedCheck b1224 || distinguishes numericPairs b1224 || distinguishes (singletonReturnSignature [32]) b1224) = true := by
  rw [baseline1224, Bool.true_or]

def b1225 : Bucket := ([1883, 323, 864], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1225 : b1225.2.all (fun w => decide (numericShortKey w = b1225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1225 : (mixedCheck b1225 || distinguishes numericPairs b1225) = true := by
  rw [show mixedCheck b1225 = true from (numericMixedCheck_eq b1225).symm.trans (by decide +kernel : numericMixedCheck b1225 = true), Bool.true_or]

private theorem pass1225 : (mixedCheck b1225 || distinguishes numericPairs b1225 || distinguishes (singletonReturnSignature [32]) b1225) = true := by
  rw [baseline1225, Bool.true_or]

def b1226 : Bucket := ([1885, 342, 880], [[7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1226 : b1226.2.all (fun w => decide (numericShortKey w = b1226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1226 : (mixedCheck b1226 || distinguishes numericPairs b1226) = true := by
  rw [show mixedCheck b1226 = true from (numericMixedCheck_eq b1226).symm.trans (by decide +kernel : numericMixedCheck b1226 = true), Bool.true_or]

private theorem pass1226 : (mixedCheck b1226 || distinguishes numericPairs b1226 || distinguishes (singletonReturnSignature [32]) b1226) = true := by
  rw [baseline1226, Bool.true_or]

def b1227 : Bucket := ([1885, 343, 965], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1227 : b1227.2.all (fun w => decide (numericShortKey w = b1227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1227 : (mixedCheck b1227 || distinguishes numericPairs b1227) = true := by
  rw [show mixedCheck b1227 = true from (numericMixedCheck_eq b1227).symm.trans (by decide +kernel : numericMixedCheck b1227 = true), Bool.true_or]

private theorem pass1227 : (mixedCheck b1227 || distinguishes numericPairs b1227 || distinguishes (singletonReturnSignature [32]) b1227) = true := by
  rw [baseline1227, Bool.true_or]

def b1228 : Bucket := ([1885, 343, 979], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1228 : b1228.2.all (fun w => decide (numericShortKey w = b1228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1228 : (mixedCheck b1228 || distinguishes numericPairs b1228) = true := by
  rw [show mixedCheck b1228 = true from (numericMixedCheck_eq b1228).symm.trans (by decide +kernel : numericMixedCheck b1228 = true), Bool.true_or]

private theorem pass1228 : (mixedCheck b1228 || distinguishes numericPairs b1228 || distinguishes (singletonReturnSignature [32]) b1228) = true := by
  rw [baseline1228, Bool.true_or]

def b1229 : Bucket := ([1886, 318, 860], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1229 : b1229.2.all (fun w => decide (numericShortKey w = b1229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1229 : (mixedCheck b1229 || distinguishes numericPairs b1229) = true := by
  rw [show mixedCheck b1229 = true from (numericMixedCheck_eq b1229).symm.trans (by decide +kernel : numericMixedCheck b1229 = true), Bool.true_or]

private theorem pass1229 : (mixedCheck b1229 || distinguishes numericPairs b1229 || distinguishes (singletonReturnSignature [32]) b1229) = true := by
  rw [baseline1229, Bool.true_or]

def b1230 : Bucket := ([1886, 368, 970], [[11, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1230 : b1230.2.all (fun w => decide (numericShortKey w = b1230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1230 : (mixedCheck b1230 || distinguishes numericPairs b1230) = true := by
  rw [show mixedCheck b1230 = true from (numericMixedCheck_eq b1230).symm.trans (by decide +kernel : numericMixedCheck b1230 = true), Bool.true_or]

private theorem pass1230 : (mixedCheck b1230 || distinguishes numericPairs b1230 || distinguishes (singletonReturnSignature [32]) b1230) = true := by
  rw [baseline1230, Bool.true_or]

def b1231 : Bucket := ([1888, 370, 990], [[13, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1231 : b1231.2.all (fun w => decide (numericShortKey w = b1231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1231 : (mixedCheck b1231 || distinguishes numericPairs b1231) = true := by
  rw [show mixedCheck b1231 = true from (numericMixedCheck_eq b1231).symm.trans (by decide +kernel : numericMixedCheck b1231 = true), Bool.true_or]

private theorem pass1231 : (mixedCheck b1231 || distinguishes numericPairs b1231 || distinguishes (singletonReturnSignature [32]) b1231) = true := by
  rw [baseline1231, Bool.true_or]

def b1232 : Bucket := ([1895, 338, 914], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1232 : b1232.2.all (fun w => decide (numericShortKey w = b1232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1232 : (mixedCheck b1232 || distinguishes numericPairs b1232) = true := by
  rw [show mixedCheck b1232 = true from (numericMixedCheck_eq b1232).symm.trans (by decide +kernel : numericMixedCheck b1232 = true), Bool.true_or]

private theorem pass1232 : (mixedCheck b1232 || distinguishes numericPairs b1232 || distinguishes (singletonReturnSignature [32]) b1232) = true := by
  rw [baseline1232, Bool.true_or]

def b1233 : Bucket := ([1895, 371, 1045], [[12, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1233 : b1233.2.all (fun w => decide (numericShortKey w = b1233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1233 : (mixedCheck b1233 || distinguishes numericPairs b1233) = true := by
  rw [show mixedCheck b1233 = true from (numericMixedCheck_eq b1233).symm.trans (by decide +kernel : numericMixedCheck b1233 = true), Bool.true_or]

private theorem pass1233 : (mixedCheck b1233 || distinguishes numericPairs b1233 || distinguishes (singletonReturnSignature [32]) b1233) = true := by
  rw [baseline1233, Bool.true_or]

def b1234 : Bucket := ([1896, 343, 859], [[5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1234 : b1234.2.all (fun w => decide (numericShortKey w = b1234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1234 : (mixedCheck b1234 || distinguishes numericPairs b1234) = true := by
  rw [show mixedCheck b1234 = true from (numericMixedCheck_eq b1234).symm.trans (by decide +kernel : numericMixedCheck b1234 = true), Bool.true_or]

private theorem pass1234 : (mixedCheck b1234 || distinguishes numericPairs b1234 || distinguishes (singletonReturnSignature [32]) b1234) = true := by
  rw [baseline1234, Bool.true_or]

def b1235 : Bucket := ([1897, 336, 929], [[6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1235 : b1235.2.all (fun w => decide (numericShortKey w = b1235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1235 : (mixedCheck b1235 || distinguishes numericPairs b1235) = true := by
  rw [show mixedCheck b1235 = true from (numericMixedCheck_eq b1235).symm.trans (by decide +kernel : numericMixedCheck b1235 = true), Bool.true_or]

private theorem pass1235 : (mixedCheck b1235 || distinguishes numericPairs b1235 || distinguishes (singletonReturnSignature [32]) b1235) = true := by
  rw [baseline1235, Bool.true_or]

def b1236 : Bucket := ([1898, 330, 878], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1236 : b1236.2.all (fun w => decide (numericShortKey w = b1236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1236 : (mixedCheck b1236 || distinguishes numericPairs b1236) = true := by
  rw [show mixedCheck b1236 = true from (numericMixedCheck_eq b1236).symm.trans (by decide +kernel : numericMixedCheck b1236 = true), Bool.true_or]

private theorem pass1236 : (mixedCheck b1236 || distinguishes numericPairs b1236 || distinguishes (singletonReturnSignature [32]) b1236) = true := by
  rw [baseline1236, Bool.true_or]

def b1237 : Bucket := ([1899, 336, 853], [[5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1237 : b1237.2.all (fun w => decide (numericShortKey w = b1237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1237 : (mixedCheck b1237 || distinguishes numericPairs b1237) = true := by
  rw [show mixedCheck b1237 = true from (numericMixedCheck_eq b1237).symm.trans (by decide +kernel : numericMixedCheck b1237 = true), Bool.true_or]

private theorem pass1237 : (mixedCheck b1237 || distinguishes numericPairs b1237 || distinguishes (singletonReturnSignature [32]) b1237) = true := by
  rw [baseline1237, Bool.true_or]

def b1238 : Bucket := ([1900, 324, 881], [[4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1238 : b1238.2.all (fun w => decide (numericShortKey w = b1238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1238 : (mixedCheck b1238 || distinguishes numericPairs b1238) = true := by
  rw [show mixedCheck b1238 = true from (numericMixedCheck_eq b1238).symm.trans (by decide +kernel : numericMixedCheck b1238 = true), Bool.true_or]

private theorem pass1238 : (mixedCheck b1238 || distinguishes numericPairs b1238 || distinguishes (singletonReturnSignature [32]) b1238) = true := by
  rw [baseline1238, Bool.true_or]

def b1239 : Bucket := ([1900, 329, 894], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1239 : b1239.2.all (fun w => decide (numericShortKey w = b1239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1239 : (mixedCheck b1239 || distinguishes numericPairs b1239) = true := by
  rw [show mixedCheck b1239 = true from (numericMixedCheck_eq b1239).symm.trans (by decide +kernel : numericMixedCheck b1239 = true), Bool.true_or]

private theorem pass1239 : (mixedCheck b1239 || distinguishes numericPairs b1239 || distinguishes (singletonReturnSignature [32]) b1239) = true := by
  rw [baseline1239, Bool.true_or]

def b1240 : Bucket := ([1900, 335, 868], [[7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1240 : b1240.2.all (fun w => decide (numericShortKey w = b1240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1240 : (mixedCheck b1240 || distinguishes numericPairs b1240) = true := by
  rw [show mixedCheck b1240 = true from (numericMixedCheck_eq b1240).symm.trans (by decide +kernel : numericMixedCheck b1240 = true), Bool.true_or]

private theorem pass1240 : (mixedCheck b1240 || distinguishes numericPairs b1240 || distinguishes (singletonReturnSignature [32]) b1240) = true := by
  rw [baseline1240, Bool.true_or]

def b1241 : Bucket := ([1901, 328, 890], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1241 : b1241.2.all (fun w => decide (numericShortKey w = b1241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1241 : (mixedCheck b1241 || distinguishes numericPairs b1241) = true := by
  rw [show mixedCheck b1241 = true from (numericMixedCheck_eq b1241).symm.trans (by decide +kernel : numericMixedCheck b1241 = true), Bool.true_or]

private theorem pass1241 : (mixedCheck b1241 || distinguishes numericPairs b1241 || distinguishes (singletonReturnSignature [32]) b1241) = true := by
  rw [baseline1241, Bool.true_or]

def b1242 : Bucket := ([1901, 340, 842], [[6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1242 : b1242.2.all (fun w => decide (numericShortKey w = b1242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1242 : (mixedCheck b1242 || distinguishes numericPairs b1242) = true := by
  rw [show mixedCheck b1242 = true from (numericMixedCheck_eq b1242).symm.trans (by decide +kernel : numericMixedCheck b1242 = true), Bool.true_or]

private theorem pass1242 : (mixedCheck b1242 || distinguishes numericPairs b1242 || distinguishes (singletonReturnSignature [32]) b1242) = true := by
  rw [baseline1242, Bool.true_or]

def b1243 : Bucket := ([1901, 367, 971], [[8, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1243 : b1243.2.all (fun w => decide (numericShortKey w = b1243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1243 : (mixedCheck b1243 || distinguishes numericPairs b1243) = true := by
  rw [show mixedCheck b1243 = true from (numericMixedCheck_eq b1243).symm.trans (by decide +kernel : numericMixedCheck b1243 = true), Bool.true_or]

private theorem pass1243 : (mixedCheck b1243 || distinguishes numericPairs b1243 || distinguishes (singletonReturnSignature [32]) b1243) = true := by
  rw [baseline1243, Bool.true_or]

def b1244 : Bucket := ([1902, 324, 898], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1244 : b1244.2.all (fun w => decide (numericShortKey w = b1244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1244 : (mixedCheck b1244 || distinguishes numericPairs b1244) = true := by
  rw [show mixedCheck b1244 = true from (numericMixedCheck_eq b1244).symm.trans (by decide +kernel : numericMixedCheck b1244 = true), Bool.true_or]

private theorem pass1244 : (mixedCheck b1244 || distinguishes numericPairs b1244 || distinguishes (singletonReturnSignature [32]) b1244) = true := by
  rw [baseline1244, Bool.true_or]

def b1245 : Bucket := ([1905, 320, 811], [[6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1245 : b1245.2.all (fun w => decide (numericShortKey w = b1245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1245 : (mixedCheck b1245 || distinguishes numericPairs b1245) = true := by
  rw [show mixedCheck b1245 = true from (numericMixedCheck_eq b1245).symm.trans (by decide +kernel : numericMixedCheck b1245 = true), Bool.true_or]

private theorem pass1245 : (mixedCheck b1245 || distinguishes numericPairs b1245 || distinguishes (singletonReturnSignature [32]) b1245) = true := by
  rw [baseline1245, Bool.true_or]

def b1246 : Bucket := ([1906, 343, 875], [[5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1246 : b1246.2.all (fun w => decide (numericShortKey w = b1246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1246 : (mixedCheck b1246 || distinguishes numericPairs b1246) = true := by
  rw [show mixedCheck b1246 = true from (numericMixedCheck_eq b1246).symm.trans (by decide +kernel : numericMixedCheck b1246 = true), Bool.true_or]

private theorem pass1246 : (mixedCheck b1246 || distinguishes numericPairs b1246 || distinguishes (singletonReturnSignature [32]) b1246) = true := by
  rw [baseline1246, Bool.true_or]

def b1247 : Bucket := ([1906, 370, 988], [[12, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1247 : b1247.2.all (fun w => decide (numericShortKey w = b1247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1247 : (mixedCheck b1247 || distinguishes numericPairs b1247) = true := by
  rw [show mixedCheck b1247 = true from (numericMixedCheck_eq b1247).symm.trans (by decide +kernel : numericMixedCheck b1247 = true), Bool.true_or]

private theorem pass1247 : (mixedCheck b1247 || distinguishes numericPairs b1247 || distinguishes (singletonReturnSignature [32]) b1247) = true := by
  rw [baseline1247, Bool.true_or]

def b1248 : Bucket := ([1908, 342, 988], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1248 : b1248.2.all (fun w => decide (numericShortKey w = b1248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1248 : (mixedCheck b1248 || distinguishes numericPairs b1248) = true := by
  rw [show mixedCheck b1248 = true from (numericMixedCheck_eq b1248).symm.trans (by decide +kernel : numericMixedCheck b1248 = true), Bool.true_or]

private theorem pass1248 : (mixedCheck b1248 || distinguishes numericPairs b1248 || distinguishes (singletonReturnSignature [32]) b1248) = true := by
  rw [baseline1248, Bool.true_or]

def b1249 : Bucket := ([1908, 366, 928], [[9, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1249 : b1249.2.all (fun w => decide (numericShortKey w = b1249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1249 : (mixedCheck b1249 || distinguishes numericPairs b1249) = true := by
  rw [show mixedCheck b1249 = true from (numericMixedCheck_eq b1249).symm.trans (by decide +kernel : numericMixedCheck b1249 = true), Bool.true_or]

private theorem pass1249 : (mixedCheck b1249 || distinguishes numericPairs b1249 || distinguishes (singletonReturnSignature [32]) b1249) = true := by
  rw [baseline1249, Bool.true_or]

def b1250 : Bucket := ([1909, 322, 881], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1250 : b1250.2.all (fun w => decide (numericShortKey w = b1250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1250 : (mixedCheck b1250 || distinguishes numericPairs b1250) = true := by
  rw [show mixedCheck b1250 = true from (numericMixedCheck_eq b1250).symm.trans (by decide +kernel : numericMixedCheck b1250 = true), Bool.true_or]

private theorem pass1250 : (mixedCheck b1250 || distinguishes numericPairs b1250 || distinguishes (singletonReturnSignature [32]) b1250) = true := by
  rw [baseline1250, Bool.true_or]

def b1251 : Bucket := ([1910, 312, 864], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1251 : b1251.2.all (fun w => decide (numericShortKey w = b1251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1251 : (mixedCheck b1251 || distinguishes numericPairs b1251) = true := by
  rw [show mixedCheck b1251 = true from (numericMixedCheck_eq b1251).symm.trans (by decide +kernel : numericMixedCheck b1251 = true), Bool.true_or]

private theorem pass1251 : (mixedCheck b1251 || distinguishes numericPairs b1251 || distinguishes (singletonReturnSignature [32]) b1251) = true := by
  rw [baseline1251, Bool.true_or]

def b1252 : Bucket := ([1910, 317, 887], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1252 : b1252.2.all (fun w => decide (numericShortKey w = b1252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1252 : (mixedCheck b1252 || distinguishes numericPairs b1252) = true := by
  rw [show mixedCheck b1252 = true from (numericMixedCheck_eq b1252).symm.trans (by decide +kernel : numericMixedCheck b1252 = true), Bool.true_or]

private theorem pass1252 : (mixedCheck b1252 || distinguishes numericPairs b1252 || distinguishes (singletonReturnSignature [32]) b1252) = true := by
  rw [baseline1252, Bool.true_or]

def b1253 : Bucket := ([1912, 346, 970], [[6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1253 : b1253.2.all (fun w => decide (numericShortKey w = b1253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1253 : (mixedCheck b1253 || distinguishes numericPairs b1253) = true := by
  rw [show mixedCheck b1253 = true from (numericMixedCheck_eq b1253).symm.trans (by decide +kernel : numericMixedCheck b1253 = true), Bool.true_or]

private theorem pass1253 : (mixedCheck b1253 || distinguishes numericPairs b1253 || distinguishes (singletonReturnSignature [32]) b1253) = true := by
  rw [baseline1253, Bool.true_or]

def b1254 : Bucket := ([1914, 364, 952], [[8, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1254 : b1254.2.all (fun w => decide (numericShortKey w = b1254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1254 : (mixedCheck b1254 || distinguishes numericPairs b1254) = true := by
  rw [show mixedCheck b1254 = true from (numericMixedCheck_eq b1254).symm.trans (by decide +kernel : numericMixedCheck b1254 = true), Bool.true_or]

private theorem pass1254 : (mixedCheck b1254 || distinguishes numericPairs b1254 || distinguishes (singletonReturnSignature [32]) b1254) = true := by
  rw [baseline1254, Bool.true_or]

def b1255 : Bucket := ([1915, 325, 885], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1255 : b1255.2.all (fun w => decide (numericShortKey w = b1255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1255 : (mixedCheck b1255 || distinguishes numericPairs b1255) = true := by
  rw [show mixedCheck b1255 = true from (numericMixedCheck_eq b1255).symm.trans (by decide +kernel : numericMixedCheck b1255 = true), Bool.true_or]

private theorem pass1255 : (mixedCheck b1255 || distinguishes numericPairs b1255 || distinguishes (singletonReturnSignature [32]) b1255) = true := by
  rw [baseline1255, Bool.true_or]

def b1256 : Bucket := ([1915, 366, 967], [[8, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1256 : b1256.2.all (fun w => decide (numericShortKey w = b1256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1256 : (mixedCheck b1256 || distinguishes numericPairs b1256) = true := by
  rw [show mixedCheck b1256 = true from (numericMixedCheck_eq b1256).symm.trans (by decide +kernel : numericMixedCheck b1256 = true), Bool.true_or]

private theorem pass1256 : (mixedCheck b1256 || distinguishes numericPairs b1256 || distinguishes (singletonReturnSignature [32]) b1256) = true := by
  rw [baseline1256, Bool.true_or]

def b1257 : Bucket := ([1915, 373, 979], [[11, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1257 : b1257.2.all (fun w => decide (numericShortKey w = b1257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1257 : (mixedCheck b1257 || distinguishes numericPairs b1257) = true := by
  rw [show mixedCheck b1257 = true from (numericMixedCheck_eq b1257).symm.trans (by decide +kernel : numericMixedCheck b1257 = true), Bool.true_or]

private theorem pass1257 : (mixedCheck b1257 || distinguishes numericPairs b1257 || distinguishes (singletonReturnSignature [32]) b1257) = true := by
  rw [baseline1257, Bool.true_or]

def b1258 : Bucket := ([1916, 322, 815], [[6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1258 : b1258.2.all (fun w => decide (numericShortKey w = b1258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1258 : (mixedCheck b1258 || distinguishes numericPairs b1258) = true := by
  rw [show mixedCheck b1258 = true from (numericMixedCheck_eq b1258).symm.trans (by decide +kernel : numericMixedCheck b1258 = true), Bool.true_or]

private theorem pass1258 : (mixedCheck b1258 || distinguishes numericPairs b1258 || distinguishes (singletonReturnSignature [32]) b1258) = true := by
  rw [baseline1258, Bool.true_or]

def b1259 : Bucket := ([1916, 344, 994], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1259 : b1259.2.all (fun w => decide (numericShortKey w = b1259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1259 : (mixedCheck b1259 || distinguishes numericPairs b1259) = true := by
  rw [show mixedCheck b1259 = true from (numericMixedCheck_eq b1259).symm.trans (by decide +kernel : numericMixedCheck b1259 = true), Bool.true_or]

private theorem pass1259 : (mixedCheck b1259 || distinguishes numericPairs b1259 || distinguishes (singletonReturnSignature [32]) b1259) = true := by
  rw [baseline1259, Bool.true_or]

def b1260 : Bucket := ([1917, 331, 888], [[5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1260 : b1260.2.all (fun w => decide (numericShortKey w = b1260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1260 : (mixedCheck b1260 || distinguishes numericPairs b1260) = true := by
  rw [show mixedCheck b1260 = true from (numericMixedCheck_eq b1260).symm.trans (by decide +kernel : numericMixedCheck b1260 = true), Bool.true_or]

private theorem pass1260 : (mixedCheck b1260 || distinguishes numericPairs b1260 || distinguishes (singletonReturnSignature [32]) b1260) = true := by
  rw [baseline1260, Bool.true_or]

def b1261 : Bucket := ([1917, 332, 917], [[7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1261 : b1261.2.all (fun w => decide (numericShortKey w = b1261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1261 : (mixedCheck b1261 || distinguishes numericPairs b1261) = true := by
  rw [show mixedCheck b1261 = true from (numericMixedCheck_eq b1261).symm.trans (by decide +kernel : numericMixedCheck b1261 = true), Bool.true_or]

private theorem pass1261 : (mixedCheck b1261 || distinguishes numericPairs b1261 || distinguishes (singletonReturnSignature [32]) b1261) = true := by
  rw [baseline1261, Bool.true_or]

def b1262 : Bucket := ([1917, 375, 1009], [[14, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1262 : b1262.2.all (fun w => decide (numericShortKey w = b1262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1262 : (mixedCheck b1262 || distinguishes numericPairs b1262) = true := by
  rw [show mixedCheck b1262 = true from (numericMixedCheck_eq b1262).symm.trans (by decide +kernel : numericMixedCheck b1262 = true), Bool.true_or]

private theorem pass1262 : (mixedCheck b1262 || distinguishes numericPairs b1262 || distinguishes (singletonReturnSignature [32]) b1262) = true := by
  rw [baseline1262, Bool.true_or]

def b1263 : Bucket := ([1918, 340, 970], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1263 : b1263.2.all (fun w => decide (numericShortKey w = b1263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1263 : (mixedCheck b1263 || distinguishes numericPairs b1263) = true := by
  rw [show mixedCheck b1263 = true from (numericMixedCheck_eq b1263).symm.trans (by decide +kernel : numericMixedCheck b1263 = true), Bool.true_or]

private theorem pass1263 : (mixedCheck b1263 || distinguishes numericPairs b1263 || distinguishes (singletonReturnSignature [32]) b1263) = true := by
  rw [baseline1263, Bool.true_or]

def b1264 : Bucket := ([1918, 376, 1008], [[14, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1264 : b1264.2.all (fun w => decide (numericShortKey w = b1264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1264 : (mixedCheck b1264 || distinguishes numericPairs b1264) = true := by
  rw [show mixedCheck b1264 = true from (numericMixedCheck_eq b1264).symm.trans (by decide +kernel : numericMixedCheck b1264 = true), Bool.true_or]

private theorem pass1264 : (mixedCheck b1264 || distinguishes numericPairs b1264 || distinguishes (singletonReturnSignature [32]) b1264) = true := by
  rw [baseline1264, Bool.true_or]

def b1265 : Bucket := ([1919, 327, 894], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1265 : b1265.2.all (fun w => decide (numericShortKey w = b1265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1265 : (mixedCheck b1265 || distinguishes numericPairs b1265) = true := by
  rw [show mixedCheck b1265 = true from (numericMixedCheck_eq b1265).symm.trans (by decide +kernel : numericMixedCheck b1265 = true), Bool.true_or]

private theorem pass1265 : (mixedCheck b1265 || distinguishes numericPairs b1265 || distinguishes (singletonReturnSignature [32]) b1265) = true := by
  rw [baseline1265, Bool.true_or]

def b1266 : Bucket := ([1919, 329, 910], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1266 : b1266.2.all (fun w => decide (numericShortKey w = b1266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1266 : (mixedCheck b1266 || distinguishes numericPairs b1266) = true := by
  rw [show mixedCheck b1266 = true from (numericMixedCheck_eq b1266).symm.trans (by decide +kernel : numericMixedCheck b1266 = true), Bool.true_or]

private theorem pass1266 : (mixedCheck b1266 || distinguishes numericPairs b1266 || distinguishes (singletonReturnSignature [32]) b1266) = true := by
  rw [baseline1266, Bool.true_or]

def b1267 : Bucket := ([1921, 379, 1009], [[15, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1267 : b1267.2.all (fun w => decide (numericShortKey w = b1267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1267 : (mixedCheck b1267 || distinguishes numericPairs b1267) = true := by
  rw [show mixedCheck b1267 = true from (numericMixedCheck_eq b1267).symm.trans (by decide +kernel : numericMixedCheck b1267 = true), Bool.true_or]

private theorem pass1267 : (mixedCheck b1267 || distinguishes numericPairs b1267 || distinguishes (singletonReturnSignature [32]) b1267) = true := by
  rw [baseline1267, Bool.true_or]

def b1268 : Bucket := ([1923, 290, 741], [[5, 4, 4, 4, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs1268 : b1268.2.all (fun w => decide (numericShortKey w = b1268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1268 : (mixedCheck b1268 || distinguishes numericPairs b1268) = true := by
  rw [show mixedCheck b1268 = true from (numericMixedCheck_eq b1268).symm.trans (by decide +kernel : numericMixedCheck b1268 = true), Bool.true_or]

private theorem pass1268 : (mixedCheck b1268 || distinguishes numericPairs b1268 || distinguishes (singletonReturnSignature [32]) b1268) = true := by
  rw [baseline1268, Bool.true_or]

def b1269 : Bucket := ([1924, 331, 915], [[7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1269 : b1269.2.all (fun w => decide (numericShortKey w = b1269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1269 : (mixedCheck b1269 || distinguishes numericPairs b1269) = true := by
  rw [show mixedCheck b1269 = true from (numericMixedCheck_eq b1269).symm.trans (by decide +kernel : numericMixedCheck b1269 = true), Bool.true_or]

private theorem pass1269 : (mixedCheck b1269 || distinguishes numericPairs b1269 || distinguishes (singletonReturnSignature [32]) b1269) = true := by
  rw [baseline1269, Bool.true_or]

def b1270 : Bucket := ([1925, 324, 890], [[4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1270 : b1270.2.all (fun w => decide (numericShortKey w = b1270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1270 : (mixedCheck b1270 || distinguishes numericPairs b1270) = true := by
  rw [show mixedCheck b1270 = true from (numericMixedCheck_eq b1270).symm.trans (by decide +kernel : numericMixedCheck b1270 = true), Bool.true_or]

private theorem pass1270 : (mixedCheck b1270 || distinguishes numericPairs b1270 || distinguishes (singletonReturnSignature [32]) b1270) = true := by
  rw [baseline1270, Bool.true_or]

def b1271 : Bucket := ([1925, 333, 919], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1271 : b1271.2.all (fun w => decide (numericShortKey w = b1271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1271 : (mixedCheck b1271 || distinguishes numericPairs b1271) = true := by
  rw [show mixedCheck b1271 = true from (numericMixedCheck_eq b1271).symm.trans (by decide +kernel : numericMixedCheck b1271 = true), Bool.true_or]

private theorem pass1271 : (mixedCheck b1271 || distinguishes numericPairs b1271 || distinguishes (singletonReturnSignature [32]) b1271) = true := by
  rw [baseline1271, Bool.true_or]

def b1272 : Bucket := ([1925, 372, 987], [[11, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1272 : b1272.2.all (fun w => decide (numericShortKey w = b1272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1272 : (mixedCheck b1272 || distinguishes numericPairs b1272) = true := by
  rw [show mixedCheck b1272 = true from (numericMixedCheck_eq b1272).symm.trans (by decide +kernel : numericMixedCheck b1272 = true), Bool.true_or]

private theorem pass1272 : (mixedCheck b1272 || distinguishes numericPairs b1272 || distinguishes (singletonReturnSignature [32]) b1272) = true := by
  rw [baseline1272, Bool.true_or]

def b1273 : Bucket := ([1926, 316, 853], [[5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1273 : b1273.2.all (fun w => decide (numericShortKey w = b1273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1273 : (mixedCheck b1273 || distinguishes numericPairs b1273) = true := by
  rw [show mixedCheck b1273 = true from (numericMixedCheck_eq b1273).symm.trans (by decide +kernel : numericMixedCheck b1273 = true), Bool.true_or]

private theorem pass1273 : (mixedCheck b1273 || distinguishes numericPairs b1273 || distinguishes (singletonReturnSignature [32]) b1273) = true := by
  rw [baseline1273, Bool.true_or]

def b1274 : Bucket := ([1926, 328, 849], [[5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1274 : b1274.2.all (fun w => decide (numericShortKey w = b1274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1274 : (mixedCheck b1274 || distinguishes numericPairs b1274) = true := by
  rw [show mixedCheck b1274 = true from (numericMixedCheck_eq b1274).symm.trans (by decide +kernel : numericMixedCheck b1274 = true), Bool.true_or]

private theorem pass1274 : (mixedCheck b1274 || distinguishes numericPairs b1274 || distinguishes (singletonReturnSignature [32]) b1274) = true := by
  rw [baseline1274, Bool.true_or]

def b1275 : Bucket := ([1926, 348, 884], [[5, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1275 : b1275.2.all (fun w => decide (numericShortKey w = b1275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1275 : (mixedCheck b1275 || distinguishes numericPairs b1275) = true := by
  rw [show mixedCheck b1275 = true from (numericMixedCheck_eq b1275).symm.trans (by decide +kernel : numericMixedCheck b1275 = true), Bool.true_or]

private theorem pass1275 : (mixedCheck b1275 || distinguishes numericPairs b1275 || distinguishes (singletonReturnSignature [32]) b1275) = true := by
  rw [baseline1275, Bool.true_or]

def b1276 : Bucket := ([1929, 334, 917], [[4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1276 : b1276.2.all (fun w => decide (numericShortKey w = b1276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1276 : (mixedCheck b1276 || distinguishes numericPairs b1276) = true := by
  rw [show mixedCheck b1276 = true from (numericMixedCheck_eq b1276).symm.trans (by decide +kernel : numericMixedCheck b1276 = true), Bool.true_or]

private theorem pass1276 : (mixedCheck b1276 || distinguishes numericPairs b1276 || distinguishes (singletonReturnSignature [32]) b1276) = true := by
  rw [baseline1276, Bool.true_or]

def b1277 : Bucket := ([1930, 325, 892], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1277 : b1277.2.all (fun w => decide (numericShortKey w = b1277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1277 : (mixedCheck b1277 || distinguishes numericPairs b1277) = true := by
  rw [show mixedCheck b1277 = true from (numericMixedCheck_eq b1277).symm.trans (by decide +kernel : numericMixedCheck b1277 = true), Bool.true_or]

private theorem pass1277 : (mixedCheck b1277 || distinguishes numericPairs b1277 || distinguishes (singletonReturnSignature [32]) b1277) = true := by
  rw [baseline1277, Bool.true_or]

def b1278 : Bucket := ([1930, 328, 913], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1278 : b1278.2.all (fun w => decide (numericShortKey w = b1278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1278 : (mixedCheck b1278 || distinguishes numericPairs b1278) = true := by
  rw [show mixedCheck b1278 = true from (numericMixedCheck_eq b1278).symm.trans (by decide +kernel : numericMixedCheck b1278 = true), Bool.true_or]

private theorem pass1278 : (mixedCheck b1278 || distinguishes numericPairs b1278 || distinguishes (singletonReturnSignature [32]) b1278) = true := by
  rw [baseline1278, Bool.true_or]

def b1279 : Bucket := ([1930, 333, 909], [[4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1279 : b1279.2.all (fun w => decide (numericShortKey w = b1279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1279 : (mixedCheck b1279 || distinguishes numericPairs b1279) = true := by
  rw [show mixedCheck b1279 = true from (numericMixedCheck_eq b1279).symm.trans (by decide +kernel : numericMixedCheck b1279 = true), Bool.true_or]

private theorem pass1279 : (mixedCheck b1279 || distinguishes numericPairs b1279 || distinguishes (singletonReturnSignature [32]) b1279) = true := by
  rw [baseline1279, Bool.true_or]

def chunk09 : List Bucket := [b1152, b1153, b1154, b1155, b1156, b1157, b1158, b1159, b1160, b1161, b1162, b1163, b1164, b1165, b1166, b1167, b1168, b1169, b1170, b1171, b1172, b1173, b1174, b1175, b1176, b1177, b1178, b1179, b1180, b1181, b1182, b1183, b1184, b1185, b1186, b1187, b1188, b1189, b1190, b1191, b1192, b1193, b1194, b1195, b1196, b1197, b1198, b1199, b1200, b1201, b1202, b1203, b1204, b1205, b1206, b1207, b1208, b1209, b1210, b1211, b1212, b1213, b1214, b1215, b1216, b1217, b1218, b1219, b1220, b1221, b1222, b1223, b1224, b1225, b1226, b1227, b1228, b1229, b1230, b1231, b1232, b1233, b1234, b1235, b1236, b1237, b1238, b1239, b1240, b1241, b1242, b1243, b1244, b1245, b1246, b1247, b1248, b1249, b1250, b1251, b1252, b1253, b1254, b1255, b1256, b1257, b1258, b1259, b1260, b1261, b1262, b1263, b1264, b1265, b1266, b1267, b1268, b1269, b1270, b1271, b1272, b1273, b1274, b1275, b1276, b1277, b1278, b1279]

theorem chunk09_checks : chunk09.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk09, List.all_cons, List.all_nil, Bool.true_and, pass1152, pass1153, pass1154, pass1155, pass1156, pass1157, pass1158, pass1159, pass1160, pass1161, pass1162, pass1163, pass1164, pass1165, pass1166, pass1167, pass1168, pass1169, pass1170, pass1171, pass1172, pass1173, pass1174, pass1175, pass1176, pass1177, pass1178, pass1179, pass1180, pass1181, pass1182, pass1183, pass1184, pass1185, pass1186, pass1187, pass1188, pass1189, pass1190, pass1191, pass1192, pass1193, pass1194, pass1195, pass1196, pass1197, pass1198, pass1199, pass1200, pass1201, pass1202, pass1203, pass1204, pass1205, pass1206, pass1207, pass1208, pass1209, pass1210, pass1211, pass1212, pass1213, pass1214, pass1215, pass1216, pass1217, pass1218, pass1219, pass1220, pass1221, pass1222, pass1223, pass1224, pass1225, pass1226, pass1227, pass1228, pass1229, pass1230, pass1231, pass1232, pass1233, pass1234, pass1235, pass1236, pass1237, pass1238, pass1239, pass1240, pass1241, pass1242, pass1243, pass1244, pass1245, pass1246, pass1247, pass1248, pass1249, pass1250, pass1251, pass1252, pass1253, pass1254, pass1255, pass1256, pass1257, pass1258, pass1259, pass1260, pass1261, pass1262, pass1263, pass1264, pass1265, pass1266, pass1267, pass1268, pass1269, pass1270, pass1271, pass1272, pass1273, pass1274, pass1275, pass1276, pass1277, pass1278, pass1279]

theorem chunk09_keys : chunk09.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk09, List.all_cons, List.all_nil, Bool.true_and, hs1152, hs1153, hs1154, hs1155, hs1156, hs1157, hs1158, hs1159, hs1160, hs1161, hs1162, hs1163, hs1164, hs1165, hs1166, hs1167, hs1168, hs1169, hs1170, hs1171, hs1172, hs1173, hs1174, hs1175, hs1176, hs1177, hs1178, hs1179, hs1180, hs1181, hs1182, hs1183, hs1184, hs1185, hs1186, hs1187, hs1188, hs1189, hs1190, hs1191, hs1192, hs1193, hs1194, hs1195, hs1196, hs1197, hs1198, hs1199, hs1200, hs1201, hs1202, hs1203, hs1204, hs1205, hs1206, hs1207, hs1208, hs1209, hs1210, hs1211, hs1212, hs1213, hs1214, hs1215, hs1216, hs1217, hs1218, hs1219, hs1220, hs1221, hs1222, hs1223, hs1224, hs1225, hs1226, hs1227, hs1228, hs1229, hs1230, hs1231, hs1232, hs1233, hs1234, hs1235, hs1236, hs1237, hs1238, hs1239, hs1240, hs1241, hs1242, hs1243, hs1244, hs1245, hs1246, hs1247, hs1248, hs1249, hs1250, hs1251, hs1252, hs1253, hs1254, hs1255, hs1256, hs1257, hs1258, hs1259, hs1260, hs1261, hs1262, hs1263, hs1264, hs1265, hs1266, hs1267, hs1268, hs1269, hs1270, hs1271, hs1272, hs1273, hs1274, hs1275, hs1276, hs1277, hs1278, hs1279]

end AllDiagrams.NumericCompact37
