import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1216 : Bucket := ([1246, 231, 595], [[9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1216 : b1216.2.all (fun w => decide (numericShortKey w = b1216.1)) = true := by decide +kernel

private theorem baseline1216 : (mixedCheck b1216 || distinguishes numericPairs b1216) = true := by
  rw [show mixedCheck b1216 = true from (numericMixedCheck_eq b1216).symm.trans (by decide +kernel : numericMixedCheck b1216 = true), Bool.true_or]

private theorem pass1216 : (mixedCheck b1216 || distinguishes numericPairs b1216 || distinguishes (singletonReturnKey 10) b1216) = true := by
  rw [baseline1216, Bool.true_or]

def b1217 : Bucket := ([1247, 212, 495], [[7, 6, 6, 2, 2, 2, 2, 2]])

private theorem hs1217 : b1217.2.all (fun w => decide (numericShortKey w = b1217.1)) = true := by decide +kernel

private theorem baseline1217 : (mixedCheck b1217 || distinguishes numericPairs b1217) = true := by
  rw [show mixedCheck b1217 = true from (numericMixedCheck_eq b1217).symm.trans (by decide +kernel : numericMixedCheck b1217 = true), Bool.true_or]

private theorem pass1217 : (mixedCheck b1217 || distinguishes numericPairs b1217 || distinguishes (singletonReturnKey 10) b1217) = true := by
  rw [baseline1217, Bool.true_or]

def b1218 : Bucket := ([1247, 218, 528], [[6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1218 : b1218.2.all (fun w => decide (numericShortKey w = b1218.1)) = true := by decide +kernel

private theorem baseline1218 : (mixedCheck b1218 || distinguishes numericPairs b1218) = true := by
  rw [show mixedCheck b1218 = true from (numericMixedCheck_eq b1218).symm.trans (by decide +kernel : numericMixedCheck b1218 = true), Bool.true_or]

private theorem pass1218 : (mixedCheck b1218 || distinguishes numericPairs b1218 || distinguishes (singletonReturnKey 10) b1218) = true := by
  rw [baseline1218, Bool.true_or]

def b1219 : Bucket := ([1247, 227, 585], [[8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1219 : b1219.2.all (fun w => decide (numericShortKey w = b1219.1)) = true := by decide +kernel

private theorem baseline1219 : (mixedCheck b1219 || distinguishes numericPairs b1219) = true := by
  rw [show mixedCheck b1219 = true from (numericMixedCheck_eq b1219).symm.trans (by decide +kernel : numericMixedCheck b1219 = true), Bool.true_or]

private theorem pass1219 : (mixedCheck b1219 || distinguishes numericPairs b1219 || distinguishes (singletonReturnKey 10) b1219) = true := by
  rw [baseline1219, Bool.true_or]

def b1220 : Bucket := ([1247, 227, 590], [[8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1220 : b1220.2.all (fun w => decide (numericShortKey w = b1220.1)) = true := by decide +kernel

private theorem baseline1220 : (mixedCheck b1220 || distinguishes numericPairs b1220) = true := by
  rw [show mixedCheck b1220 = true from (numericMixedCheck_eq b1220).symm.trans (by decide +kernel : numericMixedCheck b1220 = true), Bool.true_or]

private theorem pass1220 : (mixedCheck b1220 || distinguishes numericPairs b1220 || distinguishes (singletonReturnKey 10) b1220) = true := by
  rw [baseline1220, Bool.true_or]

def b1221 : Bucket := ([1248, 209, 503], [[5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1221 : b1221.2.all (fun w => decide (numericShortKey w = b1221.1)) = true := by decide +kernel

private theorem baseline1221 : (mixedCheck b1221 || distinguishes numericPairs b1221) = true := by
  rw [show mixedCheck b1221 = true from (numericMixedCheck_eq b1221).symm.trans (by decide +kernel : numericMixedCheck b1221 = true), Bool.true_or]

private theorem pass1221 : (mixedCheck b1221 || distinguishes numericPairs b1221 || distinguishes (singletonReturnKey 10) b1221) = true := by
  rw [baseline1221, Bool.true_or]

def b1222 : Bucket := ([1250, 228, 556], [[7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1222 : b1222.2.all (fun w => decide (numericShortKey w = b1222.1)) = true := by decide +kernel

private theorem baseline1222 : (mixedCheck b1222 || distinguishes numericPairs b1222) = true := by
  rw [show mixedCheck b1222 = true from (numericMixedCheck_eq b1222).symm.trans (by decide +kernel : numericMixedCheck b1222 = true), Bool.true_or]

private theorem pass1222 : (mixedCheck b1222 || distinguishes numericPairs b1222 || distinguishes (singletonReturnKey 10) b1222) = true := by
  rw [baseline1222, Bool.true_or]

def b1223 : Bucket := ([1251, 210, 507], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1223 : b1223.2.all (fun w => decide (numericShortKey w = b1223.1)) = true := by decide +kernel

private theorem baseline1223 : (mixedCheck b1223 || distinguishes numericPairs b1223) = true := by
  rw [show mixedCheck b1223 = true from (numericMixedCheck_eq b1223).symm.trans (by decide +kernel : numericMixedCheck b1223 = true), Bool.true_or]

private theorem pass1223 : (mixedCheck b1223 || distinguishes numericPairs b1223 || distinguishes (singletonReturnKey 10) b1223) = true := by
  rw [baseline1223, Bool.true_or]

def b1224 : Bucket := ([1251, 237, 616], [[11, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1224 : b1224.2.all (fun w => decide (numericShortKey w = b1224.1)) = true := by decide +kernel

private theorem baseline1224 : (mixedCheck b1224 || distinguishes numericPairs b1224) = true := by
  rw [show mixedCheck b1224 = true from (numericMixedCheck_eq b1224).symm.trans (by decide +kernel : numericMixedCheck b1224 = true), Bool.true_or]

private theorem pass1224 : (mixedCheck b1224 || distinguishes numericPairs b1224 || distinguishes (singletonReturnKey 10) b1224) = true := by
  rw [baseline1224, Bool.true_or]

def b1225 : Bucket := ([1252, 225, 549], [[7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1225 : b1225.2.all (fun w => decide (numericShortKey w = b1225.1)) = true := by decide +kernel

private theorem baseline1225 : (mixedCheck b1225 || distinguishes numericPairs b1225) = true := by
  rw [show mixedCheck b1225 = true from (numericMixedCheck_eq b1225).symm.trans (by decide +kernel : numericMixedCheck b1225 = true), Bool.true_or]

private theorem pass1225 : (mixedCheck b1225 || distinguishes numericPairs b1225 || distinguishes (singletonReturnKey 10) b1225) = true := by
  rw [baseline1225, Bool.true_or]

def b1226 : Bucket := ([1253, 224, 579], [[9, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1226 : b1226.2.all (fun w => decide (numericShortKey w = b1226.1)) = true := by decide +kernel

private theorem baseline1226 : (mixedCheck b1226 || distinguishes numericPairs b1226) = true := by
  rw [show mixedCheck b1226 = true from (numericMixedCheck_eq b1226).symm.trans (by decide +kernel : numericMixedCheck b1226 = true), Bool.true_or]

private theorem pass1226 : (mixedCheck b1226 || distinguishes numericPairs b1226 || distinguishes (singletonReturnKey 10) b1226) = true := by
  rw [baseline1226, Bool.true_or]

def b1227 : Bucket := ([1253, 225, 535], [[7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1227 : b1227.2.all (fun w => decide (numericShortKey w = b1227.1)) = true := by decide +kernel

private theorem baseline1227 : (mixedCheck b1227 || distinguishes numericPairs b1227) = true := by
  rw [show mixedCheck b1227 = true from (numericMixedCheck_eq b1227).symm.trans (by decide +kernel : numericMixedCheck b1227 = true), Bool.true_or]

private theorem pass1227 : (mixedCheck b1227 || distinguishes numericPairs b1227 || distinguishes (singletonReturnKey 10) b1227) = true := by
  rw [baseline1227, Bool.true_or]

def b1228 : Bucket := ([1254, 202, 474], [[6, 6, 4, 3, 3, 3, 3, 1]])

private theorem hs1228 : b1228.2.all (fun w => decide (numericShortKey w = b1228.1)) = true := by decide +kernel

private theorem baseline1228 : (mixedCheck b1228 || distinguishes numericPairs b1228) = true := by
  rw [show mixedCheck b1228 = true from (numericMixedCheck_eq b1228).symm.trans (by decide +kernel : numericMixedCheck b1228 = true), Bool.true_or]

private theorem pass1228 : (mixedCheck b1228 || distinguishes numericPairs b1228 || distinguishes (singletonReturnKey 10) b1228) = true := by
  rw [baseline1228, Bool.true_or]

def b1229 : Bucket := ([1254, 202, 490], [[7, 4, 4, 4, 4, 3, 2, 1]])

private theorem hs1229 : b1229.2.all (fun w => decide (numericShortKey w = b1229.1)) = true := by decide +kernel

private theorem baseline1229 : (mixedCheck b1229 || distinguishes numericPairs b1229) = true := by
  rw [show mixedCheck b1229 = true from (numericMixedCheck_eq b1229).symm.trans (by decide +kernel : numericMixedCheck b1229 = true), Bool.true_or]

private theorem pass1229 : (mixedCheck b1229 || distinguishes numericPairs b1229 || distinguishes (singletonReturnKey 10) b1229) = true := by
  rw [baseline1229, Bool.true_or]

def b1230 : Bucket := ([1254, 215, 519], [[5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1230 : b1230.2.all (fun w => decide (numericShortKey w = b1230.1)) = true := by decide +kernel

private theorem baseline1230 : (mixedCheck b1230 || distinguishes numericPairs b1230) = true := by
  rw [show mixedCheck b1230 = true from (numericMixedCheck_eq b1230).symm.trans (by decide +kernel : numericMixedCheck b1230 = true), Bool.true_or]

private theorem pass1230 : (mixedCheck b1230 || distinguishes numericPairs b1230 || distinguishes (singletonReturnKey 10) b1230) = true := by
  rw [baseline1230, Bool.true_or]

def b1231 : Bucket := ([1254, 216, 532], [[5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1231 : b1231.2.all (fun w => decide (numericShortKey w = b1231.1)) = true := by decide +kernel

private theorem baseline1231 : (mixedCheck b1231 || distinguishes numericPairs b1231) = true := by
  rw [show mixedCheck b1231 = true from (numericMixedCheck_eq b1231).symm.trans (by decide +kernel : numericMixedCheck b1231 = true), Bool.true_or]

private theorem pass1231 : (mixedCheck b1231 || distinguishes numericPairs b1231 || distinguishes (singletonReturnKey 10) b1231) = true := by
  rw [baseline1231, Bool.true_or]

def b1232 : Bucket := ([1255, 222, 525], [[7, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1232 : b1232.2.all (fun w => decide (numericShortKey w = b1232.1)) = true := by decide +kernel

private theorem baseline1232 : (mixedCheck b1232 || distinguishes numericPairs b1232) = true := by
  rw [show mixedCheck b1232 = true from (numericMixedCheck_eq b1232).symm.trans (by decide +kernel : numericMixedCheck b1232 = true), Bool.true_or]

private theorem pass1232 : (mixedCheck b1232 || distinguishes numericPairs b1232 || distinguishes (singletonReturnKey 10) b1232) = true := by
  rw [baseline1232, Bool.true_or]

def b1233 : Bucket := ([1256, 201, 479], [[6, 6, 4, 4, 4, 3, 1, 1]])

private theorem hs1233 : b1233.2.all (fun w => decide (numericShortKey w = b1233.1)) = true := by decide +kernel

private theorem baseline1233 : (mixedCheck b1233 || distinguishes numericPairs b1233) = true := by
  rw [show mixedCheck b1233 = true from (numericMixedCheck_eq b1233).symm.trans (by decide +kernel : numericMixedCheck b1233 = true), Bool.true_or]

private theorem pass1233 : (mixedCheck b1233 || distinguishes numericPairs b1233 || distinguishes (singletonReturnKey 10) b1233) = true := by
  rw [baseline1233, Bool.true_or]

def b1234 : Bucket := ([1256, 230, 590], [[10, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1234 : b1234.2.all (fun w => decide (numericShortKey w = b1234.1)) = true := by decide +kernel

private theorem baseline1234 : (mixedCheck b1234 || distinguishes numericPairs b1234) = true := by
  rw [show mixedCheck b1234 = true from (numericMixedCheck_eq b1234).symm.trans (by decide +kernel : numericMixedCheck b1234 = true), Bool.true_or]

private theorem pass1234 : (mixedCheck b1234 || distinguishes numericPairs b1234 || distinguishes (singletonReturnKey 10) b1234) = true := by
  rw [baseline1234, Bool.true_or]

def b1235 : Bucket := ([1257, 212, 515], [[5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1235 : b1235.2.all (fun w => decide (numericShortKey w = b1235.1)) = true := by decide +kernel

private theorem baseline1235 : (mixedCheck b1235 || distinguishes numericPairs b1235) = true := by
  rw [show mixedCheck b1235 = true from (numericMixedCheck_eq b1235).symm.trans (by decide +kernel : numericMixedCheck b1235 = true), Bool.true_or]

private theorem pass1235 : (mixedCheck b1235 || distinguishes numericPairs b1235 || distinguishes (singletonReturnKey 10) b1235) = true := by
  rw [baseline1235, Bool.true_or]

def b1236 : Bucket := ([1257, 213, 526], [[5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1236 : b1236.2.all (fun w => decide (numericShortKey w = b1236.1)) = true := by decide +kernel

private theorem baseline1236 : (mixedCheck b1236 || distinguishes numericPairs b1236) = true := by
  rw [show mixedCheck b1236 = true from (numericMixedCheck_eq b1236).symm.trans (by decide +kernel : numericMixedCheck b1236 = true), Bool.true_or]

private theorem pass1236 : (mixedCheck b1236 || distinguishes numericPairs b1236 || distinguishes (singletonReturnKey 10) b1236) = true := by
  rw [baseline1236, Bool.true_or]

def b1237 : Bucket := ([1257, 222, 526], [[6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1237 : b1237.2.all (fun w => decide (numericShortKey w = b1237.1)) = true := by decide +kernel

private theorem baseline1237 : (mixedCheck b1237 || distinguishes numericPairs b1237) = true := by
  rw [show mixedCheck b1237 = true from (numericMixedCheck_eq b1237).symm.trans (by decide +kernel : numericMixedCheck b1237 = true), Bool.true_or]

private theorem pass1237 : (mixedCheck b1237 || distinguishes numericPairs b1237 || distinguishes (singletonReturnKey 10) b1237) = true := by
  rw [baseline1237, Bool.true_or]

def b1238 : Bucket := ([1259, 209, 504], [[5, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1238 : b1238.2.all (fun w => decide (numericShortKey w = b1238.1)) = true := by decide +kernel

private theorem baseline1238 : (mixedCheck b1238 || distinguishes numericPairs b1238) = true := by
  rw [show mixedCheck b1238 = true from (numericMixedCheck_eq b1238).symm.trans (by decide +kernel : numericMixedCheck b1238 = true), Bool.true_or]

private theorem pass1238 : (mixedCheck b1238 || distinguishes numericPairs b1238 || distinguishes (singletonReturnKey 10) b1238) = true := by
  rw [baseline1238, Bool.true_or]

def b1239 : Bucket := ([1259, 211, 507], [[5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1239 : b1239.2.all (fun w => decide (numericShortKey w = b1239.1)) = true := by decide +kernel

private theorem baseline1239 : (mixedCheck b1239 || distinguishes numericPairs b1239) = true := by
  rw [show mixedCheck b1239 = true from (numericMixedCheck_eq b1239).symm.trans (by decide +kernel : numericMixedCheck b1239 = true), Bool.true_or]

private theorem pass1239 : (mixedCheck b1239 || distinguishes numericPairs b1239 || distinguishes (singletonReturnKey 10) b1239) = true := by
  rw [baseline1239, Bool.true_or]

def b1240 : Bucket := ([1260, 201, 472], [[6, 5, 4, 4, 4, 2, 2, 2]])

private theorem hs1240 : b1240.2.all (fun w => decide (numericShortKey w = b1240.1)) = true := by decide +kernel

private theorem baseline1240 : (mixedCheck b1240 || distinguishes numericPairs b1240) = true := by
  rw [show mixedCheck b1240 = true from (numericMixedCheck_eq b1240).symm.trans (by decide +kernel : numericMixedCheck b1240 = true), Bool.true_or]

private theorem pass1240 : (mixedCheck b1240 || distinguishes numericPairs b1240 || distinguishes (singletonReturnKey 10) b1240) = true := by
  rw [baseline1240, Bool.true_or]

def b1241 : Bucket := ([1260, 228, 592], [[8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1241 : b1241.2.all (fun w => decide (numericShortKey w = b1241.1)) = true := by decide +kernel

private theorem baseline1241 : (mixedCheck b1241 || distinguishes numericPairs b1241) = true := by
  rw [show mixedCheck b1241 = true from (numericMixedCheck_eq b1241).symm.trans (by decide +kernel : numericMixedCheck b1241 = true), Bool.true_or]

private theorem pass1241 : (mixedCheck b1241 || distinguishes numericPairs b1241 || distinguishes (singletonReturnKey 10) b1241) = true := by
  rw [baseline1241, Bool.true_or]

def b1242 : Bucket := ([1261, 204, 495], [[6, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs1242 : b1242.2.all (fun w => decide (numericShortKey w = b1242.1)) = true := by decide +kernel

private theorem baseline1242 : (mixedCheck b1242 || distinguishes numericPairs b1242) = true := by
  rw [show mixedCheck b1242 = true from (numericMixedCheck_eq b1242).symm.trans (by decide +kernel : numericMixedCheck b1242 = true), Bool.true_or]

private theorem pass1242 : (mixedCheck b1242 || distinguishes numericPairs b1242 || distinguishes (singletonReturnKey 10) b1242) = true := by
  rw [baseline1242, Bool.true_or]

def b1243 : Bucket := ([1263, 198, 468], [[6, 5, 5, 4, 4, 3, 1, 1]])

private theorem hs1243 : b1243.2.all (fun w => decide (numericShortKey w = b1243.1)) = true := by decide +kernel

private theorem baseline1243 : (mixedCheck b1243 || distinguishes numericPairs b1243) = true := by
  rw [show mixedCheck b1243 = true from (numericMixedCheck_eq b1243).symm.trans (by decide +kernel : numericMixedCheck b1243 = true), Bool.true_or]

private theorem pass1243 : (mixedCheck b1243 || distinguishes numericPairs b1243 || distinguishes (singletonReturnKey 10) b1243) = true := by
  rw [baseline1243, Bool.true_or]

def b1244 : Bucket := ([1263, 206, 498], [[5, 5, 4, 3, 3, 3, 2, 2, 1, 1], [5, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs1244 : b1244.2.all (fun w => decide (numericShortKey w = b1244.1)) = true := by decide +kernel

private theorem baseline1244 : (mixedCheck b1244 || distinguishes numericPairs b1244) = true := by
  have hleft := numericPairs_eq_prefix [5, 5, 4, 3, 3, 3, 2, 2, 1, 1] 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [5, 5, 4, 4, 3, 3, 2, 1, 1, 1] 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [5, 5, 4, 3, 3, 3, 2, 2, 1, 1] ≠ numericPairs [5, 5, 4, 4, 3, 3, 2, 1, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b1244 = true :=
    distinguishes_of_doubleton (a := [5, 5, 4, 3, 3, 3, 2, 2, 1, 1]) (b := [5, 5, 4, 4, 3, 3, 2, 1, 1, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass1244 : (mixedCheck b1244 || distinguishes numericPairs b1244 || distinguishes (singletonReturnKey 10) b1244) = true := by
  rw [baseline1244, Bool.true_or]

def b1245 : Bucket := ([1263, 231, 582], [[8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1245 : b1245.2.all (fun w => decide (numericShortKey w = b1245.1)) = true := by decide +kernel

private theorem baseline1245 : (mixedCheck b1245 || distinguishes numericPairs b1245) = true := by
  rw [show mixedCheck b1245 = true from (numericMixedCheck_eq b1245).symm.trans (by decide +kernel : numericMixedCheck b1245 = true), Bool.true_or]

private theorem pass1245 : (mixedCheck b1245 || distinguishes numericPairs b1245 || distinguishes (singletonReturnKey 10) b1245) = true := by
  rw [baseline1245, Bool.true_or]

def b1246 : Bucket := ([1264, 204, 498], [[7, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs1246 : b1246.2.all (fun w => decide (numericShortKey w = b1246.1)) = true := by decide +kernel

private theorem baseline1246 : (mixedCheck b1246 || distinguishes numericPairs b1246) = true := by
  rw [show mixedCheck b1246 = true from (numericMixedCheck_eq b1246).symm.trans (by decide +kernel : numericMixedCheck b1246 = true), Bool.true_or]

private theorem pass1246 : (mixedCheck b1246 || distinguishes numericPairs b1246 || distinguishes (singletonReturnKey 10) b1246) = true := by
  rw [baseline1246, Bool.true_or]

def b1247 : Bucket := ([1264, 228, 592], [[9, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1247 : b1247.2.all (fun w => decide (numericShortKey w = b1247.1)) = true := by decide +kernel

private theorem baseline1247 : (mixedCheck b1247 || distinguishes numericPairs b1247) = true := by
  rw [show mixedCheck b1247 = true from (numericMixedCheck_eq b1247).symm.trans (by decide +kernel : numericMixedCheck b1247 = true), Bool.true_or]

private theorem pass1247 : (mixedCheck b1247 || distinguishes numericPairs b1247 || distinguishes (singletonReturnKey 10) b1247) = true := by
  rw [baseline1247, Bool.true_or]

def b1248 : Bucket := ([1265, 213, 527], [[7, 7, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs1248 : b1248.2.all (fun w => decide (numericShortKey w = b1248.1)) = true := by decide +kernel

private theorem baseline1248 : (mixedCheck b1248 || distinguishes numericPairs b1248) = true := by
  rw [show mixedCheck b1248 = true from (numericMixedCheck_eq b1248).symm.trans (by decide +kernel : numericMixedCheck b1248 = true), Bool.true_or]

private theorem pass1248 : (mixedCheck b1248 || distinguishes numericPairs b1248 || distinguishes (singletonReturnKey 10) b1248) = true := by
  rw [baseline1248, Bool.true_or]

def b1249 : Bucket := ([1266, 237, 600], [[11, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1249 : b1249.2.all (fun w => decide (numericShortKey w = b1249.1)) = true := by decide +kernel

private theorem baseline1249 : (mixedCheck b1249 || distinguishes numericPairs b1249) = true := by
  rw [show mixedCheck b1249 = true from (numericMixedCheck_eq b1249).symm.trans (by decide +kernel : numericMixedCheck b1249 = true), Bool.true_or]

private theorem pass1249 : (mixedCheck b1249 || distinguishes numericPairs b1249 || distinguishes (singletonReturnKey 10) b1249) = true := by
  rw [baseline1249, Bool.true_or]

def b1250 : Bucket := ([1267, 207, 496], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1250 : b1250.2.all (fun w => decide (numericShortKey w = b1250.1)) = true := by decide +kernel

private theorem baseline1250 : (mixedCheck b1250 || distinguishes numericPairs b1250) = true := by
  rw [show mixedCheck b1250 = true from (numericMixedCheck_eq b1250).symm.trans (by decide +kernel : numericMixedCheck b1250 = true), Bool.true_or]

private theorem pass1250 : (mixedCheck b1250 || distinguishes numericPairs b1250 || distinguishes (singletonReturnKey 10) b1250) = true := by
  rw [baseline1250, Bool.true_or]

def b1251 : Bucket := ([1267, 216, 526], [[6, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1251 : b1251.2.all (fun w => decide (numericShortKey w = b1251.1)) = true := by decide +kernel

private theorem baseline1251 : (mixedCheck b1251 || distinguishes numericPairs b1251) = true := by
  rw [show mixedCheck b1251 = true from (numericMixedCheck_eq b1251).symm.trans (by decide +kernel : numericMixedCheck b1251 = true), Bool.true_or]

private theorem pass1251 : (mixedCheck b1251 || distinguishes numericPairs b1251 || distinguishes (singletonReturnKey 10) b1251) = true := by
  rw [baseline1251, Bool.true_or]

def b1252 : Bucket := ([1267, 219, 530], [[6, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1252 : b1252.2.all (fun w => decide (numericShortKey w = b1252.1)) = true := by decide +kernel

private theorem baseline1252 : (mixedCheck b1252 || distinguishes numericPairs b1252) = true := by
  rw [show mixedCheck b1252 = true from (numericMixedCheck_eq b1252).symm.trans (by decide +kernel : numericMixedCheck b1252 = true), Bool.true_or]

private theorem pass1252 : (mixedCheck b1252 || distinguishes numericPairs b1252 || distinguishes (singletonReturnKey 10) b1252) = true := by
  rw [baseline1252, Bool.true_or]

def b1253 : Bucket := ([1268, 205, 487], [[6, 6, 5, 5, 2, 2, 2, 1]])

private theorem hs1253 : b1253.2.all (fun w => decide (numericShortKey w = b1253.1)) = true := by decide +kernel

private theorem baseline1253 : (mixedCheck b1253 || distinguishes numericPairs b1253) = true := by
  rw [show mixedCheck b1253 = true from (numericMixedCheck_eq b1253).symm.trans (by decide +kernel : numericMixedCheck b1253 = true), Bool.true_or]

private theorem pass1253 : (mixedCheck b1253 || distinguishes numericPairs b1253 || distinguishes (singletonReturnKey 10) b1253) = true := by
  rw [baseline1253, Bool.true_or]

def b1254 : Bucket := ([1268, 206, 502], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1254 : b1254.2.all (fun w => decide (numericShortKey w = b1254.1)) = true := by decide +kernel

private theorem baseline1254 : (mixedCheck b1254 || distinguishes numericPairs b1254) = true := by
  rw [show mixedCheck b1254 = true from (numericMixedCheck_eq b1254).symm.trans (by decide +kernel : numericMixedCheck b1254 = true), Bool.true_or]

private theorem pass1254 : (mixedCheck b1254 || distinguishes numericPairs b1254 || distinguishes (singletonReturnKey 10) b1254) = true := by
  rw [baseline1254, Bool.true_or]

def b1255 : Bucket := ([1269, 219, 531], [[5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1255 : b1255.2.all (fun w => decide (numericShortKey w = b1255.1)) = true := by decide +kernel

private theorem baseline1255 : (mixedCheck b1255 || distinguishes numericPairs b1255) = true := by
  rw [show mixedCheck b1255 = true from (numericMixedCheck_eq b1255).symm.trans (by decide +kernel : numericMixedCheck b1255 = true), Bool.true_or]

private theorem pass1255 : (mixedCheck b1255 || distinguishes numericPairs b1255 || distinguishes (singletonReturnKey 10) b1255) = true := by
  rw [baseline1255, Bool.true_or]

def b1256 : Bucket := ([1270, 200, 477], [[7, 5, 4, 4, 4, 3, 2], [7, 7, 6, 5, 2, 1, 1]])

private theorem hs1256 : b1256.2.all (fun w => decide (numericShortKey w = b1256.1)) = true := by decide +kernel

private theorem baseline1256 : (mixedCheck b1256 || distinguishes numericPairs b1256) = true := by
  rw [show mixedCheck b1256 = true from (numericMixedCheck_eq b1256).symm.trans (by decide +kernel : numericMixedCheck b1256 = true), Bool.true_or]

private theorem pass1256 : (mixedCheck b1256 || distinguishes numericPairs b1256 || distinguishes (singletonReturnKey 10) b1256) = true := by
  rw [baseline1256, Bool.true_or]

def b1257 : Bucket := ([1270, 207, 506], [[7, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs1257 : b1257.2.all (fun w => decide (numericShortKey w = b1257.1)) = true := by decide +kernel

private theorem baseline1257 : (mixedCheck b1257 || distinguishes numericPairs b1257) = true := by
  rw [show mixedCheck b1257 = true from (numericMixedCheck_eq b1257).symm.trans (by decide +kernel : numericMixedCheck b1257 = true), Bool.true_or]

private theorem pass1257 : (mixedCheck b1257 || distinguishes numericPairs b1257 || distinguishes (singletonReturnKey 10) b1257) = true := by
  rw [baseline1257, Bool.true_or]

def b1258 : Bucket := ([1270, 213, 520], [[5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1258 : b1258.2.all (fun w => decide (numericShortKey w = b1258.1)) = true := by decide +kernel

private theorem baseline1258 : (mixedCheck b1258 || distinguishes numericPairs b1258) = true := by
  rw [show mixedCheck b1258 = true from (numericMixedCheck_eq b1258).symm.trans (by decide +kernel : numericMixedCheck b1258 = true), Bool.true_or]

private theorem pass1258 : (mixedCheck b1258 || distinguishes numericPairs b1258 || distinguishes (singletonReturnKey 10) b1258) = true := by
  rw [baseline1258, Bool.true_or]

def b1259 : Bucket := ([1271, 217, 529], [[5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1259 : b1259.2.all (fun w => decide (numericShortKey w = b1259.1)) = true := by decide +kernel

private theorem baseline1259 : (mixedCheck b1259 || distinguishes numericPairs b1259) = true := by
  rw [show mixedCheck b1259 = true from (numericMixedCheck_eq b1259).symm.trans (by decide +kernel : numericMixedCheck b1259 = true), Bool.true_or]

private theorem pass1259 : (mixedCheck b1259 || distinguishes numericPairs b1259 || distinguishes (singletonReturnKey 10) b1259) = true := by
  rw [baseline1259, Bool.true_or]

def b1260 : Bucket := ([1271, 220, 541], [[6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1260 : b1260.2.all (fun w => decide (numericShortKey w = b1260.1)) = true := by decide +kernel

private theorem baseline1260 : (mixedCheck b1260 || distinguishes numericPairs b1260) = true := by
  rw [show mixedCheck b1260 = true from (numericMixedCheck_eq b1260).symm.trans (by decide +kernel : numericMixedCheck b1260 = true), Bool.true_or]

private theorem pass1260 : (mixedCheck b1260 || distinguishes numericPairs b1260 || distinguishes (singletonReturnKey 10) b1260) = true := by
  rw [baseline1260, Bool.true_or]

def b1261 : Bucket := ([1271, 233, 608], [[10, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1261 : b1261.2.all (fun w => decide (numericShortKey w = b1261.1)) = true := by decide +kernel

private theorem baseline1261 : (mixedCheck b1261 || distinguishes numericPairs b1261) = true := by
  rw [show mixedCheck b1261 = true from (numericMixedCheck_eq b1261).symm.trans (by decide +kernel : numericMixedCheck b1261 = true), Bool.true_or]

private theorem pass1261 : (mixedCheck b1261 || distinguishes numericPairs b1261 || distinguishes (singletonReturnKey 10) b1261) = true := by
  rw [baseline1261, Bool.true_or]

def b1262 : Bucket := ([1272, 206, 506], [[6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1262 : b1262.2.all (fun w => decide (numericShortKey w = b1262.1)) = true := by decide +kernel

private theorem baseline1262 : (mixedCheck b1262 || distinguishes numericPairs b1262) = true := by
  rw [show mixedCheck b1262 = true from (numericMixedCheck_eq b1262).symm.trans (by decide +kernel : numericMixedCheck b1262 = true), Bool.true_or]

private theorem pass1262 : (mixedCheck b1262 || distinguishes numericPairs b1262 || distinguishes (singletonReturnKey 10) b1262) = true := by
  rw [baseline1262, Bool.true_or]

def b1263 : Bucket := ([1272, 222, 580], [[8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1263 : b1263.2.all (fun w => decide (numericShortKey w = b1263.1)) = true := by decide +kernel

private theorem baseline1263 : (mixedCheck b1263 || distinguishes numericPairs b1263) = true := by
  rw [show mixedCheck b1263 = true from (numericMixedCheck_eq b1263).symm.trans (by decide +kernel : numericMixedCheck b1263 = true), Bool.true_or]

private theorem pass1263 : (mixedCheck b1263 || distinguishes numericPairs b1263 || distinguishes (singletonReturnKey 10) b1263) = true := by
  rw [baseline1263, Bool.true_or]

def b1264 : Bucket := ([1273, 197, 468], [[7, 5, 5, 5, 4, 2, 1], [7, 6, 5, 5, 4, 1, 1]])

private theorem hs1264 : b1264.2.all (fun w => decide (numericShortKey w = b1264.1)) = true := by decide +kernel

private theorem baseline1264 : (mixedCheck b1264 || distinguishes numericPairs b1264) = true := by
  rw [show mixedCheck b1264 = true from (numericMixedCheck_eq b1264).symm.trans (by decide +kernel : numericMixedCheck b1264 = true), Bool.true_or]

private theorem pass1264 : (mixedCheck b1264 || distinguishes numericPairs b1264 || distinguishes (singletonReturnKey 10) b1264) = true := by
  rw [baseline1264, Bool.true_or]

def b1265 : Bucket := ([1273, 204, 482], [[6, 5, 5, 3, 3, 3, 2, 2]])

private theorem hs1265 : b1265.2.all (fun w => decide (numericShortKey w = b1265.1)) = true := by decide +kernel

private theorem baseline1265 : (mixedCheck b1265 || distinguishes numericPairs b1265) = true := by
  rw [show mixedCheck b1265 = true from (numericMixedCheck_eq b1265).symm.trans (by decide +kernel : numericMixedCheck b1265 = true), Bool.true_or]

private theorem pass1265 : (mixedCheck b1265 || distinguishes numericPairs b1265 || distinguishes (singletonReturnKey 10) b1265) = true := by
  rw [baseline1265, Bool.true_or]

def b1266 : Bucket := ([1273, 237, 610], [[11, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1266 : b1266.2.all (fun w => decide (numericShortKey w = b1266.1)) = true := by decide +kernel

private theorem baseline1266 : (mixedCheck b1266 || distinguishes numericPairs b1266) = true := by
  rw [show mixedCheck b1266 = true from (numericMixedCheck_eq b1266).symm.trans (by decide +kernel : numericMixedCheck b1266 = true), Bool.true_or]

private theorem pass1266 : (mixedCheck b1266 || distinguishes numericPairs b1266 || distinguishes (singletonReturnKey 10) b1266) = true := by
  rw [baseline1266, Bool.true_or]

def b1267 : Bucket := ([1274, 207, 491], [[6, 6, 6, 4, 2, 2, 2, 1]])

private theorem hs1267 : b1267.2.all (fun w => decide (numericShortKey w = b1267.1)) = true := by decide +kernel

private theorem baseline1267 : (mixedCheck b1267 || distinguishes numericPairs b1267) = true := by
  rw [show mixedCheck b1267 = true from (numericMixedCheck_eq b1267).symm.trans (by decide +kernel : numericMixedCheck b1267 = true), Bool.true_or]

private theorem pass1267 : (mixedCheck b1267 || distinguishes numericPairs b1267 || distinguishes (singletonReturnKey 10) b1267) = true := by
  rw [baseline1267, Bool.true_or]

def b1268 : Bucket := ([1274, 221, 542], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1268 : b1268.2.all (fun w => decide (numericShortKey w = b1268.1)) = true := by decide +kernel

private theorem baseline1268 : (mixedCheck b1268 || distinguishes numericPairs b1268) = true := by
  rw [show mixedCheck b1268 = true from (numericMixedCheck_eq b1268).symm.trans (by decide +kernel : numericMixedCheck b1268 = true), Bool.true_or]

private theorem pass1268 : (mixedCheck b1268 || distinguishes numericPairs b1268 || distinguishes (singletonReturnKey 10) b1268) = true := by
  rw [baseline1268, Bool.true_or]

def b1269 : Bucket := ([1275, 203, 476], [[7, 6, 4, 3, 3, 3, 3], [7, 7, 7, 3, 2, 2, 1]])

private theorem hs1269 : b1269.2.all (fun w => decide (numericShortKey w = b1269.1)) = true := by decide +kernel

private theorem baseline1269 : (mixedCheck b1269 || distinguishes numericPairs b1269) = true := by
  rw [show mixedCheck b1269 = true from (numericMixedCheck_eq b1269).symm.trans (by decide +kernel : numericMixedCheck b1269 = true), Bool.true_or]

private theorem pass1269 : (mixedCheck b1269 || distinguishes numericPairs b1269 || distinguishes (singletonReturnKey 10) b1269) = true := by
  rw [baseline1269, Bool.true_or]

def b1270 : Bucket := ([1277, 198, 467], [[6, 5, 4, 4, 3, 3, 3, 1]])

private theorem hs1270 : b1270.2.all (fun w => decide (numericShortKey w = b1270.1)) = true := by decide +kernel

private theorem baseline1270 : (mixedCheck b1270 || distinguishes numericPairs b1270) = true := by
  rw [show mixedCheck b1270 = true from (numericMixedCheck_eq b1270).symm.trans (by decide +kernel : numericMixedCheck b1270 = true), Bool.true_or]

private theorem pass1270 : (mixedCheck b1270 || distinguishes numericPairs b1270 || distinguishes (singletonReturnKey 10) b1270) = true := by
  rw [baseline1270, Bool.true_or]

def b1271 : Bucket := ([1277, 206, 504], [[7, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs1271 : b1271.2.all (fun w => decide (numericShortKey w = b1271.1)) = true := by decide +kernel

private theorem baseline1271 : (mixedCheck b1271 || distinguishes numericPairs b1271) = true := by
  rw [show mixedCheck b1271 = true from (numericMixedCheck_eq b1271).symm.trans (by decide +kernel : numericMixedCheck b1271 = true), Bool.true_or]

private theorem pass1271 : (mixedCheck b1271 || distinguishes numericPairs b1271 || distinguishes (singletonReturnKey 10) b1271) = true := by
  rw [baseline1271, Bool.true_or]

def b1272 : Bucket := ([1277, 220, 538], [[6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1272 : b1272.2.all (fun w => decide (numericShortKey w = b1272.1)) = true := by decide +kernel

private theorem baseline1272 : (mixedCheck b1272 || distinguishes numericPairs b1272) = true := by
  rw [show mixedCheck b1272 = true from (numericMixedCheck_eq b1272).symm.trans (by decide +kernel : numericMixedCheck b1272 = true), Bool.true_or]

private theorem pass1272 : (mixedCheck b1272 || distinguishes numericPairs b1272 || distinguishes (singletonReturnKey 10) b1272) = true := by
  rw [baseline1272, Bool.true_or]

def b1273 : Bucket := ([1278, 199, 471], [[7, 5, 5, 5, 3, 3, 1], [7, 6, 6, 4, 4, 1, 1]])

private theorem hs1273 : b1273.2.all (fun w => decide (numericShortKey w = b1273.1)) = true := by decide +kernel

private theorem baseline1273 : (mixedCheck b1273 || distinguishes numericPairs b1273) = true := by
  rw [show mixedCheck b1273 = true from (numericMixedCheck_eq b1273).symm.trans (by decide +kernel : numericMixedCheck b1273 = true), Bool.true_or]

private theorem pass1273 : (mixedCheck b1273 || distinguishes numericPairs b1273 || distinguishes (singletonReturnKey 10) b1273) = true := by
  rw [baseline1273, Bool.true_or]

def b1274 : Bucket := ([1278, 237, 606], [[11, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1274 : b1274.2.all (fun w => decide (numericShortKey w = b1274.1)) = true := by decide +kernel

private theorem baseline1274 : (mixedCheck b1274 || distinguishes numericPairs b1274) = true := by
  rw [show mixedCheck b1274 = true from (numericMixedCheck_eq b1274).symm.trans (by decide +kernel : numericMixedCheck b1274 = true), Bool.true_or]

private theorem pass1274 : (mixedCheck b1274 || distinguishes numericPairs b1274 || distinguishes (singletonReturnKey 10) b1274) = true := by
  rw [baseline1274, Bool.true_or]

def b1275 : Bucket := ([1279, 224, 543], [[6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1275 : b1275.2.all (fun w => decide (numericShortKey w = b1275.1)) = true := by decide +kernel

private theorem baseline1275 : (mixedCheck b1275 || distinguishes numericPairs b1275) = true := by
  rw [show mixedCheck b1275 = true from (numericMixedCheck_eq b1275).symm.trans (by decide +kernel : numericMixedCheck b1275 = true), Bool.true_or]

private theorem pass1275 : (mixedCheck b1275 || distinguishes numericPairs b1275 || distinguishes (singletonReturnKey 10) b1275) = true := by
  rw [baseline1275, Bool.true_or]

def b1276 : Bucket := ([1279, 229, 593], [[10, 3, 3, 3, 2, 2, 2, 2, 1, 1], [10, 8, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1276 : b1276.2.all (fun w => decide (numericShortKey w = b1276.1)) = true := by decide +kernel

private theorem baseline1276 : (mixedCheck b1276 || distinguishes numericPairs b1276) = true := by
  rw [show mixedCheck b1276 = true from (numericMixedCheck_eq b1276).symm.trans (by decide +kernel : numericMixedCheck b1276 = true), Bool.true_or]

private theorem pass1276 : (mixedCheck b1276 || distinguishes numericPairs b1276 || distinguishes (singletonReturnKey 10) b1276) = true := by
  rw [baseline1276, Bool.true_or]

def b1277 : Bucket := ([1280, 207, 506], [[6, 6, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs1277 : b1277.2.all (fun w => decide (numericShortKey w = b1277.1)) = true := by decide +kernel

private theorem baseline1277 : (mixedCheck b1277 || distinguishes numericPairs b1277) = true := by
  rw [show mixedCheck b1277 = true from (numericMixedCheck_eq b1277).symm.trans (by decide +kernel : numericMixedCheck b1277 = true), Bool.true_or]

private theorem pass1277 : (mixedCheck b1277 || distinguishes numericPairs b1277 || distinguishes (singletonReturnKey 10) b1277) = true := by
  rw [baseline1277, Bool.true_or]

def b1278 : Bucket := ([1280, 210, 512], [[6, 6, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1278 : b1278.2.all (fun w => decide (numericShortKey w = b1278.1)) = true := by decide +kernel

private theorem baseline1278 : (mixedCheck b1278 || distinguishes numericPairs b1278) = true := by
  rw [show mixedCheck b1278 = true from (numericMixedCheck_eq b1278).symm.trans (by decide +kernel : numericMixedCheck b1278 = true), Bool.true_or]

private theorem pass1278 : (mixedCheck b1278 || distinguishes numericPairs b1278 || distinguishes (singletonReturnKey 10) b1278) = true := by
  rw [baseline1278, Bool.true_or]

def b1279 : Bucket := ([1280, 230, 570], [[9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1279 : b1279.2.all (fun w => decide (numericShortKey w = b1279.1)) = true := by decide +kernel

private theorem baseline1279 : (mixedCheck b1279 || distinguishes numericPairs b1279) = true := by
  rw [show mixedCheck b1279 = true from (numericMixedCheck_eq b1279).symm.trans (by decide +kernel : numericMixedCheck b1279 = true), Bool.true_or]

private theorem pass1279 : (mixedCheck b1279 || distinguishes numericPairs b1279 || distinguishes (singletonReturnKey 10) b1279) = true := by
  rw [baseline1279, Bool.true_or]

def chunk19 : List Bucket := [b1216, b1217, b1218, b1219, b1220, b1221, b1222, b1223, b1224, b1225, b1226, b1227, b1228, b1229, b1230, b1231, b1232, b1233, b1234, b1235, b1236, b1237, b1238, b1239, b1240, b1241, b1242, b1243, b1244, b1245, b1246, b1247, b1248, b1249, b1250, b1251, b1252, b1253, b1254, b1255, b1256, b1257, b1258, b1259, b1260, b1261, b1262, b1263, b1264, b1265, b1266, b1267, b1268, b1269, b1270, b1271, b1272, b1273, b1274, b1275, b1276, b1277, b1278, b1279]

theorem chunk19_checks : chunk19.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, Bool.true_and, pass1216, pass1217, pass1218, pass1219, pass1220, pass1221, pass1222, pass1223, pass1224, pass1225, pass1226, pass1227, pass1228, pass1229, pass1230, pass1231, pass1232, pass1233, pass1234, pass1235, pass1236, pass1237, pass1238, pass1239, pass1240, pass1241, pass1242, pass1243, pass1244, pass1245, pass1246, pass1247, pass1248, pass1249, pass1250, pass1251, pass1252, pass1253, pass1254, pass1255, pass1256, pass1257, pass1258, pass1259, pass1260, pass1261, pass1262, pass1263, pass1264, pass1265, pass1266, pass1267, pass1268, pass1269, pass1270, pass1271, pass1272, pass1273, pass1274, pass1275, pass1276, pass1277, pass1278, pass1279]

theorem chunk19_keys : chunk19.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, Bool.true_and, hs1216, hs1217, hs1218, hs1219, hs1220, hs1221, hs1222, hs1223, hs1224, hs1225, hs1226, hs1227, hs1228, hs1229, hs1230, hs1231, hs1232, hs1233, hs1234, hs1235, hs1236, hs1237, hs1238, hs1239, hs1240, hs1241, hs1242, hs1243, hs1244, hs1245, hs1246, hs1247, hs1248, hs1249, hs1250, hs1251, hs1252, hs1253, hs1254, hs1255, hs1256, hs1257, hs1258, hs1259, hs1260, hs1261, hs1262, hs1263, hs1264, hs1265, hs1266, hs1267, hs1268, hs1269, hs1270, hs1271, hs1272, hs1273, hs1274, hs1275, hs1276, hs1277, hs1278, hs1279]

end AllDiagrams.NumericCompact29
