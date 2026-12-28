import PeriodPrefix

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6144 : Bucket := ([5006, 335, 1271], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6144 : b6144.2.all (fun w => decide (numericShortKey w = b6144.1)) = true := by decide +kernel

private theorem pass6144 : (mixedCheck b6144 || distinguishes numericPairs b6144) = true := by
  rw [show mixedCheck b6144 = true from (numericMixedCheck_eq b6144).symm.trans (by decide +kernel : numericMixedCheck b6144 = true), Bool.true_or]

def b6145 : Bucket := ([5031, 336, 1282], [[10, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6145 : b6145.2.all (fun w => decide (numericShortKey w = b6145.1)) = true := by decide +kernel

private theorem pass6145 : (mixedCheck b6145 || distinguishes numericPairs b6145) = true := by
  rw [show mixedCheck b6145 = true from (numericMixedCheck_eq b6145).symm.trans (by decide +kernel : numericMixedCheck b6145 = true), Bool.true_or]

def b6146 : Bucket := ([5033, 331, 1249], [[9, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6146 : b6146.2.all (fun w => decide (numericShortKey w = b6146.1)) = true := by decide +kernel

private theorem pass6146 : (mixedCheck b6146 || distinguishes numericPairs b6146) = true := by
  rw [show mixedCheck b6146 = true from (numericMixedCheck_eq b6146).symm.trans (by decide +kernel : numericMixedCheck b6146 = true), Bool.true_or]

def b6147 : Bucket := ([5033, 341, 1310], [[11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6147 : b6147.2.all (fun w => decide (numericShortKey w = b6147.1)) = true := by decide +kernel

private theorem pass6147 : (mixedCheck b6147 || distinguishes numericPairs b6147) = true := by
  rw [show mixedCheck b6147 = true from (numericMixedCheck_eq b6147).symm.trans (by decide +kernel : numericMixedCheck b6147 = true), Bool.true_or]

def b6148 : Bucket := ([5038, 338, 1288], [[10, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6148 : b6148.2.all (fun w => decide (numericShortKey w = b6148.1)) = true := by decide +kernel

private theorem pass6148 : (mixedCheck b6148 || distinguishes numericPairs b6148) = true := by
  rw [show mixedCheck b6148 = true from (numericMixedCheck_eq b6148).symm.trans (by decide +kernel : numericMixedCheck b6148 = true), Bool.true_or]

def b6149 : Bucket := ([5041, 337, 1286], [[10, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6149 : b6149.2.all (fun w => decide (numericShortKey w = b6149.1)) = true := by decide +kernel

private theorem pass6149 : (mixedCheck b6149 || distinguishes numericPairs b6149) = true := by
  rw [show mixedCheck b6149 = true from (numericMixedCheck_eq b6149).symm.trans (by decide +kernel : numericMixedCheck b6149 = true), Bool.true_or]

def b6150 : Bucket := ([5060, 330, 1240], [[9, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6150 : b6150.2.all (fun w => decide (numericShortKey w = b6150.1)) = true := by decide +kernel

private theorem pass6150 : (mixedCheck b6150 || distinguishes numericPairs b6150) = true := by
  rw [show mixedCheck b6150 = true from (numericMixedCheck_eq b6150).symm.trans (by decide +kernel : numericMixedCheck b6150 = true), Bool.true_or]

def b6151 : Bucket := ([5063, 329, 1229], [[9, 7, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs6151 : b6151.2.all (fun w => decide (numericShortKey w = b6151.1)) = true := by decide +kernel

private theorem pass6151 : (mixedCheck b6151 || distinguishes numericPairs b6151) = true := by
  rw [show mixedCheck b6151 = true from (numericMixedCheck_eq b6151).symm.trans (by decide +kernel : numericMixedCheck b6151 = true), Bool.true_or]

def b6152 : Bucket := ([5080, 332, 1257], [[10, 6, 4, 4, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6152 : b6152.2.all (fun w => decide (numericShortKey w = b6152.1)) = true := by decide +kernel

private theorem pass6152 : (mixedCheck b6152 || distinguishes numericPairs b6152) = true := by
  rw [show mixedCheck b6152 = true from (numericMixedCheck_eq b6152).symm.trans (by decide +kernel : numericMixedCheck b6152 = true), Bool.true_or]

def b6153 : Bucket := ([5084, 332, 1255], [[9, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6153 : b6153.2.all (fun w => decide (numericShortKey w = b6153.1)) = true := by decide +kernel

private theorem pass6153 : (mixedCheck b6153 || distinguishes numericPairs b6153) = true := by
  rw [show mixedCheck b6153 = true from (numericMixedCheck_eq b6153).symm.trans (by decide +kernel : numericMixedCheck b6153 = true), Bool.true_or]

def b6154 : Bucket := ([5088, 337, 1285], [[10, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6154 : b6154.2.all (fun w => decide (numericShortKey w = b6154.1)) = true := by decide +kernel

private theorem pass6154 : (mixedCheck b6154 || distinguishes numericPairs b6154) = true := by
  rw [show mixedCheck b6154 = true from (numericMixedCheck_eq b6154).symm.trans (by decide +kernel : numericMixedCheck b6154 = true), Bool.true_or]

def b6155 : Bucket := ([5096, 323, 1188], [[9, 7, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs6155 : b6155.2.all (fun w => decide (numericShortKey w = b6155.1)) = true := by decide +kernel

private theorem pass6155 : (mixedCheck b6155 || distinguishes numericPairs b6155) = true := by
  rw [show mixedCheck b6155 = true from (numericMixedCheck_eq b6155).symm.trans (by decide +kernel : numericMixedCheck b6155 = true), Bool.true_or]

def b6156 : Bucket := ([5106, 334, 1265], [[10, 7, 4, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6156 : b6156.2.all (fun w => decide (numericShortKey w = b6156.1)) = true := by decide +kernel

private theorem pass6156 : (mixedCheck b6156 || distinguishes numericPairs b6156) = true := by
  rw [show mixedCheck b6156 = true from (numericMixedCheck_eq b6156).symm.trans (by decide +kernel : numericMixedCheck b6156 = true), Bool.true_or]

def b6157 : Bucket := ([5141, 327, 1221], [[9, 7, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs6157 : b6157.2.all (fun w => decide (numericShortKey w = b6157.1)) = true := by decide +kernel

private theorem pass6157 : (mixedCheck b6157 || distinguishes numericPairs b6157) = true := by
  rw [show mixedCheck b6157 = true from (numericMixedCheck_eq b6157).symm.trans (by decide +kernel : numericMixedCheck b6157 = true), Bool.true_or]

def b6158 : Bucket := ([5151, 333, 1265], [[10, 6, 5, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6158 : b6158.2.all (fun w => decide (numericShortKey w = b6158.1)) = true := by decide +kernel

private theorem pass6158 : (mixedCheck b6158 || distinguishes numericPairs b6158) = true := by
  rw [show mixedCheck b6158 = true from (numericMixedCheck_eq b6158).symm.trans (by decide +kernel : numericMixedCheck b6158 = true), Bool.true_or]

def b6159 : Bucket := ([5162, 337, 1292], [[10, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6159 : b6159.2.all (fun w => decide (numericShortKey w = b6159.1)) = true := by decide +kernel

private theorem pass6159 : (mixedCheck b6159 || distinguishes numericPairs b6159) = true := by
  rw [show mixedCheck b6159 = true from (numericMixedCheck_eq b6159).symm.trans (by decide +kernel : numericMixedCheck b6159 = true), Bool.true_or]

def b6160 : Bucket := ([5192, 331, 1255], [[10, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs6160 : b6160.2.all (fun w => decide (numericShortKey w = b6160.1)) = true := by decide +kernel

private theorem pass6160 : (mixedCheck b6160 || distinguishes numericPairs b6160) = true := by
  rw [show mixedCheck b6160 = true from (numericMixedCheck_eq b6160).symm.trans (by decide +kernel : numericMixedCheck b6160 = true), Bool.true_or]

def b6161 : Bucket := ([5231, 327, 1226], [[9, 6, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs6161 : b6161.2.all (fun w => decide (numericShortKey w = b6161.1)) = true := by decide +kernel

private theorem pass6161 : (mixedCheck b6161 || distinguishes numericPairs b6161) = true := by
  rw [show mixedCheck b6161 = true from (numericMixedCheck_eq b6161).symm.trans (by decide +kernel : numericMixedCheck b6161 = true), Bool.true_or]

def chunk48 : List Bucket := [b6144, b6145, b6146, b6147, b6148, b6149, b6150, b6151, b6152, b6153, b6154, b6155, b6156, b6157, b6158, b6159, b6160, b6161]

theorem chunk48_checks : chunk48.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk48, List.all_cons, List.all_nil, Bool.true_and, pass6144, pass6145, pass6146, pass6147, pass6148, pass6149, pass6150, pass6151, pass6152, pass6153, pass6154, pass6155, pass6156, pass6157, pass6158, pass6159, pass6160, pass6161]

theorem chunk48_keys : chunk48.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk48, List.all_cons, List.all_nil, Bool.true_and, hs6144, hs6145, hs6146, hs6147, hs6148, hs6149, hs6150, hs6151, hs6152, hs6153, hs6154, hs6155, hs6156, hs6157, hs6158, hs6159, hs6160, hs6161]

end AllDiagrams.NumericCompact34
