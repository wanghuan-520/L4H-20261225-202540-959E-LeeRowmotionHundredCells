import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1088 : Bucket := ([1186, 224, 554], [[7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1088 : b1088.2.all (fun w => decide (numericShortKey w = b1088.1)) = true := by decide +kernel

private theorem baseline1088 : (mixedCheck b1088 || distinguishes numericPairs b1088) = true := by
  rw [show mixedCheck b1088 = true from (numericMixedCheck_eq b1088).symm.trans (by decide +kernel : numericMixedCheck b1088 = true), Bool.true_or]

private theorem pass1088 : (mixedCheck b1088 || distinguishes numericPairs b1088 || distinguishes (singletonReturnKey 10) b1088) = true := by
  rw [baseline1088, Bool.true_or]

def b1089 : Bucket := ([1186, 229, 564], [[9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1089 : b1089.2.all (fun w => decide (numericShortKey w = b1089.1)) = true := by decide +kernel

private theorem baseline1089 : (mixedCheck b1089 || distinguishes numericPairs b1089) = true := by
  rw [show mixedCheck b1089 = true from (numericMixedCheck_eq b1089).symm.trans (by decide +kernel : numericMixedCheck b1089 = true), Bool.true_or]

private theorem pass1089 : (mixedCheck b1089 || distinguishes numericPairs b1089 || distinguishes (singletonReturnKey 10) b1089) = true := by
  rw [baseline1089, Bool.true_or]

def b1090 : Bucket := ([1187, 215, 507], [[5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1090 : b1090.2.all (fun w => decide (numericShortKey w = b1090.1)) = true := by decide +kernel

private theorem baseline1090 : (mixedCheck b1090 || distinguishes numericPairs b1090) = true := by
  rw [show mixedCheck b1090 = true from (numericMixedCheck_eq b1090).symm.trans (by decide +kernel : numericMixedCheck b1090 = true), Bool.true_or]

private theorem pass1090 : (mixedCheck b1090 || distinguishes numericPairs b1090 || distinguishes (singletonReturnKey 10) b1090) = true := by
  rw [baseline1090, Bool.true_or]

def b1091 : Bucket := ([1187, 233, 581], [[10, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1091 : b1091.2.all (fun w => decide (numericShortKey w = b1091.1)) = true := by decide +kernel

private theorem baseline1091 : (mixedCheck b1091 || distinguishes numericPairs b1091) = true := by
  rw [show mixedCheck b1091 = true from (numericMixedCheck_eq b1091).symm.trans (by decide +kernel : numericMixedCheck b1091 = true), Bool.true_or]

private theorem pass1091 : (mixedCheck b1091 || distinguishes numericPairs b1091 || distinguishes (singletonReturnKey 10) b1091) = true := by
  rw [baseline1091, Bool.true_or]

def b1092 : Bucket := ([1188, 228, 562], [[9, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1092 : b1092.2.all (fun w => decide (numericShortKey w = b1092.1)) = true := by decide +kernel

private theorem baseline1092 : (mixedCheck b1092 || distinguishes numericPairs b1092) = true := by
  rw [show mixedCheck b1092 = true from (numericMixedCheck_eq b1092).symm.trans (by decide +kernel : numericMixedCheck b1092 = true), Bool.true_or]

private theorem pass1092 : (mixedCheck b1092 || distinguishes numericPairs b1092 || distinguishes (singletonReturnKey 10) b1092) = true := by
  rw [baseline1092, Bool.true_or]

def b1093 : Bucket := ([1189, 207, 467], [[6, 6, 6, 3, 2, 2, 2, 2]])

private theorem hs1093 : b1093.2.all (fun w => decide (numericShortKey w = b1093.1)) = true := by decide +kernel

private theorem baseline1093 : (mixedCheck b1093 || distinguishes numericPairs b1093) = true := by
  rw [show mixedCheck b1093 = true from (numericMixedCheck_eq b1093).symm.trans (by decide +kernel : numericMixedCheck b1093 = true), Bool.true_or]

private theorem pass1093 : (mixedCheck b1093 || distinguishes numericPairs b1093 || distinguishes (singletonReturnKey 10) b1093) = true := by
  rw [baseline1093, Bool.true_or]

def b1094 : Bucket := ([1189, 210, 505], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1094 : b1094.2.all (fun w => decide (numericShortKey w = b1094.1)) = true := by decide +kernel

private theorem baseline1094 : (mixedCheck b1094 || distinguishes numericPairs b1094) = true := by
  rw [show mixedCheck b1094 = true from (numericMixedCheck_eq b1094).symm.trans (by decide +kernel : numericMixedCheck b1094 = true), Bool.true_or]

private theorem pass1094 : (mixedCheck b1094 || distinguishes numericPairs b1094 || distinguishes (singletonReturnKey 10) b1094) = true := by
  rw [baseline1094, Bool.true_or]

def b1095 : Bucket := ([1190, 225, 575], [[9, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1095 : b1095.2.all (fun w => decide (numericShortKey w = b1095.1)) = true := by decide +kernel

private theorem baseline1095 : (mixedCheck b1095 || distinguishes numericPairs b1095) = true := by
  rw [show mixedCheck b1095 = true from (numericMixedCheck_eq b1095).symm.trans (by decide +kernel : numericMixedCheck b1095 = true), Bool.true_or]

private theorem pass1095 : (mixedCheck b1095 || distinguishes numericPairs b1095 || distinguishes (singletonReturnKey 10) b1095) = true := by
  rw [baseline1095, Bool.true_or]

def b1096 : Bucket := ([1190, 236, 584], [[11, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1096 : b1096.2.all (fun w => decide (numericShortKey w = b1096.1)) = true := by decide +kernel

private theorem baseline1096 : (mixedCheck b1096 || distinguishes numericPairs b1096) = true := by
  rw [show mixedCheck b1096 = true from (numericMixedCheck_eq b1096).symm.trans (by decide +kernel : numericMixedCheck b1096 = true), Bool.true_or]

private theorem pass1096 : (mixedCheck b1096 || distinguishes numericPairs b1096 || distinguishes (singletonReturnKey 10) b1096) = true := by
  rw [baseline1096, Bool.true_or]

def b1097 : Bucket := ([1191, 205, 487], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1097 : b1097.2.all (fun w => decide (numericShortKey w = b1097.1)) = true := by decide +kernel

private theorem baseline1097 : (mixedCheck b1097 || distinguishes numericPairs b1097) = true := by
  rw [show mixedCheck b1097 = true from (numericMixedCheck_eq b1097).symm.trans (by decide +kernel : numericMixedCheck b1097 = true), Bool.true_or]

private theorem pass1097 : (mixedCheck b1097 || distinguishes numericPairs b1097 || distinguishes (singletonReturnKey 10) b1097) = true := by
  rw [baseline1097, Bool.true_or]

def b1098 : Bucket := ([1192, 201, 467], [[6, 6, 6, 5, 2, 2, 1, 1]])

private theorem hs1098 : b1098.2.all (fun w => decide (numericShortKey w = b1098.1)) = true := by decide +kernel

private theorem baseline1098 : (mixedCheck b1098 || distinguishes numericPairs b1098) = true := by
  rw [show mixedCheck b1098 = true from (numericMixedCheck_eq b1098).symm.trans (by decide +kernel : numericMixedCheck b1098 = true), Bool.true_or]

private theorem pass1098 : (mixedCheck b1098 || distinguishes numericPairs b1098 || distinguishes (singletonReturnKey 10) b1098) = true := by
  rw [baseline1098, Bool.true_or]

def b1099 : Bucket := ([1192, 201, 476], [[7, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs1099 : b1099.2.all (fun w => decide (numericShortKey w = b1099.1)) = true := by decide +kernel

private theorem baseline1099 : (mixedCheck b1099 || distinguishes numericPairs b1099) = true := by
  rw [show mixedCheck b1099 = true from (numericMixedCheck_eq b1099).symm.trans (by decide +kernel : numericMixedCheck b1099 = true), Bool.true_or]

private theorem pass1099 : (mixedCheck b1099 || distinguishes numericPairs b1099 || distinguishes (singletonReturnKey 10) b1099) = true := by
  rw [baseline1099, Bool.true_or]

def b1100 : Bucket := ([1192, 207, 495], [[7, 6, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs1100 : b1100.2.all (fun w => decide (numericShortKey w = b1100.1)) = true := by decide +kernel

private theorem baseline1100 : (mixedCheck b1100 || distinguishes numericPairs b1100) = true := by
  rw [show mixedCheck b1100 = true from (numericMixedCheck_eq b1100).symm.trans (by decide +kernel : numericMixedCheck b1100 = true), Bool.true_or]

private theorem pass1100 : (mixedCheck b1100 || distinguishes numericPairs b1100 || distinguishes (singletonReturnKey 10) b1100) = true := by
  rw [baseline1100, Bool.true_or]

def b1101 : Bucket := ([1192, 223, 554], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1101 : b1101.2.all (fun w => decide (numericShortKey w = b1101.1)) = true := by decide +kernel

private theorem baseline1101 : (mixedCheck b1101 || distinguishes numericPairs b1101) = true := by
  rw [show mixedCheck b1101 = true from (numericMixedCheck_eq b1101).symm.trans (by decide +kernel : numericMixedCheck b1101 = true), Bool.true_or]

private theorem pass1101 : (mixedCheck b1101 || distinguishes numericPairs b1101 || distinguishes (singletonReturnKey 10) b1101) = true := by
  rw [baseline1101, Bool.true_or]

def b1102 : Bucket := ([1193, 206, 495], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1102 : b1102.2.all (fun w => decide (numericShortKey w = b1102.1)) = true := by decide +kernel

private theorem baseline1102 : (mixedCheck b1102 || distinguishes numericPairs b1102) = true := by
  rw [show mixedCheck b1102 = true from (numericMixedCheck_eq b1102).symm.trans (by decide +kernel : numericMixedCheck b1102 = true), Bool.true_or]

private theorem pass1102 : (mixedCheck b1102 || distinguishes numericPairs b1102 || distinguishes (singletonReturnKey 10) b1102) = true := by
  rw [baseline1102, Bool.true_or]

def b1103 : Bucket := ([1193, 216, 507], [[6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1103 : b1103.2.all (fun w => decide (numericShortKey w = b1103.1)) = true := by decide +kernel

private theorem baseline1103 : (mixedCheck b1103 || distinguishes numericPairs b1103) = true := by
  rw [show mixedCheck b1103 = true from (numericMixedCheck_eq b1103).symm.trans (by decide +kernel : numericMixedCheck b1103 = true), Bool.true_or]

private theorem pass1103 : (mixedCheck b1103 || distinguishes numericPairs b1103 || distinguishes (singletonReturnKey 10) b1103) = true := by
  rw [baseline1103, Bool.true_or]

def b1104 : Bucket := ([1193, 221, 515], [[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1104 : b1104.2.all (fun w => decide (numericShortKey w = b1104.1)) = true := by decide +kernel

private theorem baseline1104 : (mixedCheck b1104 || distinguishes numericPairs b1104) = true := by
  rw [show mixedCheck b1104 = true from (numericMixedCheck_eq b1104).symm.trans (by decide +kernel : numericMixedCheck b1104 = true), Bool.true_or]

private theorem pass1104 : (mixedCheck b1104 || distinguishes numericPairs b1104 || distinguishes (singletonReturnKey 10) b1104) = true := by
  rw [baseline1104, Bool.true_or]

def b1105 : Bucket := ([1195, 207, 482], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1105 : b1105.2.all (fun w => decide (numericShortKey w = b1105.1)) = true := by decide +kernel

private theorem baseline1105 : (mixedCheck b1105 || distinguishes numericPairs b1105) = true := by
  rw [show mixedCheck b1105 = true from (numericMixedCheck_eq b1105).symm.trans (by decide +kernel : numericMixedCheck b1105 = true), Bool.true_or]

private theorem pass1105 : (mixedCheck b1105 || distinguishes numericPairs b1105 || distinguishes (singletonReturnKey 10) b1105) = true := by
  rw [baseline1105, Bool.true_or]

def b1106 : Bucket := ([1195, 210, 496], [[5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1106 : b1106.2.all (fun w => decide (numericShortKey w = b1106.1)) = true := by decide +kernel

private theorem baseline1106 : (mixedCheck b1106 || distinguishes numericPairs b1106) = true := by
  rw [show mixedCheck b1106 = true from (numericMixedCheck_eq b1106).symm.trans (by decide +kernel : numericMixedCheck b1106 = true), Bool.true_or]

private theorem pass1106 : (mixedCheck b1106 || distinguishes numericPairs b1106 || distinguishes (singletonReturnKey 10) b1106) = true := by
  rw [baseline1106, Bool.true_or]

def b1107 : Bucket := ([1195, 211, 509], [[5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1107 : b1107.2.all (fun w => decide (numericShortKey w = b1107.1)) = true := by decide +kernel

private theorem baseline1107 : (mixedCheck b1107 || distinguishes numericPairs b1107) = true := by
  rw [show mixedCheck b1107 = true from (numericMixedCheck_eq b1107).symm.trans (by decide +kernel : numericMixedCheck b1107 = true), Bool.true_or]

private theorem pass1107 : (mixedCheck b1107 || distinguishes numericPairs b1107 || distinguishes (singletonReturnKey 10) b1107) = true := by
  rw [baseline1107, Bool.true_or]

def b1108 : Bucket := ([1195, 231, 586], [[9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1108 : b1108.2.all (fun w => decide (numericShortKey w = b1108.1)) = true := by decide +kernel

private theorem baseline1108 : (mixedCheck b1108 || distinguishes numericPairs b1108) = true := by
  rw [show mixedCheck b1108 = true from (numericMixedCheck_eq b1108).symm.trans (by decide +kernel : numericMixedCheck b1108 = true), Bool.true_or]

private theorem pass1108 : (mixedCheck b1108 || distinguishes numericPairs b1108 || distinguishes (singletonReturnKey 10) b1108) = true := by
  rw [baseline1108, Bool.true_or]

def b1109 : Bucket := ([1195, 235, 590], [[10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1109 : b1109.2.all (fun w => decide (numericShortKey w = b1109.1)) = true := by decide +kernel

private theorem baseline1109 : (mixedCheck b1109 || distinguishes numericPairs b1109) = true := by
  rw [show mixedCheck b1109 = true from (numericMixedCheck_eq b1109).symm.trans (by decide +kernel : numericMixedCheck b1109 = true), Bool.true_or]

private theorem pass1109 : (mixedCheck b1109 || distinguishes numericPairs b1109 || distinguishes (singletonReturnKey 10) b1109) = true := by
  rw [baseline1109, Bool.true_or]

def b1110 : Bucket := ([1196, 202, 476], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1110 : b1110.2.all (fun w => decide (numericShortKey w = b1110.1)) = true := by decide +kernel

private theorem baseline1110 : (mixedCheck b1110 || distinguishes numericPairs b1110) = true := by
  rw [show mixedCheck b1110 = true from (numericMixedCheck_eq b1110).symm.trans (by decide +kernel : numericMixedCheck b1110 = true), Bool.true_or]

private theorem pass1110 : (mixedCheck b1110 || distinguishes numericPairs b1110 || distinguishes (singletonReturnKey 10) b1110) = true := by
  rw [baseline1110, Bool.true_or]

def b1111 : Bucket := ([1198, 200, 460], [[7, 5, 5, 3, 3, 3, 3], [7, 7, 7, 3, 3, 1, 1]])

private theorem hs1111 : b1111.2.all (fun w => decide (numericShortKey w = b1111.1)) = true := by decide +kernel

private theorem baseline1111 : (mixedCheck b1111 || distinguishes numericPairs b1111) = true := by
  rw [show mixedCheck b1111 = true from (numericMixedCheck_eq b1111).symm.trans (by decide +kernel : numericMixedCheck b1111 = true), Bool.true_or]

private theorem pass1111 : (mixedCheck b1111 || distinguishes numericPairs b1111 || distinguishes (singletonReturnKey 10) b1111) = true := by
  rw [baseline1111, Bool.true_or]

def b1112 : Bucket := ([1199, 227, 562], [[7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1112 : b1112.2.all (fun w => decide (numericShortKey w = b1112.1)) = true := by decide +kernel

private theorem baseline1112 : (mixedCheck b1112 || distinguishes numericPairs b1112) = true := by
  rw [show mixedCheck b1112 = true from (numericMixedCheck_eq b1112).symm.trans (by decide +kernel : numericMixedCheck b1112 = true), Bool.true_or]

private theorem pass1112 : (mixedCheck b1112 || distinguishes numericPairs b1112 || distinguishes (singletonReturnKey 10) b1112) = true := by
  rw [baseline1112, Bool.true_or]

def b1113 : Bucket := ([1199, 231, 578], [[9, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1113 : b1113.2.all (fun w => decide (numericShortKey w = b1113.1)) = true := by decide +kernel

private theorem baseline1113 : (mixedCheck b1113 || distinguishes numericPairs b1113) = true := by
  rw [show mixedCheck b1113 = true from (numericMixedCheck_eq b1113).symm.trans (by decide +kernel : numericMixedCheck b1113 = true), Bool.true_or]

private theorem pass1113 : (mixedCheck b1113 || distinguishes numericPairs b1113 || distinguishes (singletonReturnKey 10) b1113) = true := by
  rw [baseline1113, Bool.true_or]

def b1114 : Bucket := ([1200, 204, 481], [[5, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs1114 : b1114.2.all (fun w => decide (numericShortKey w = b1114.1)) = true := by decide +kernel

private theorem baseline1114 : (mixedCheck b1114 || distinguishes numericPairs b1114) = true := by
  rw [show mixedCheck b1114 = true from (numericMixedCheck_eq b1114).symm.trans (by decide +kernel : numericMixedCheck b1114 = true), Bool.true_or]

private theorem pass1114 : (mixedCheck b1114 || distinguishes numericPairs b1114 || distinguishes (singletonReturnKey 10) b1114) = true := by
  rw [baseline1114, Bool.true_or]

def b1115 : Bucket := ([1200, 205, 485], [[6, 6, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1115 : b1115.2.all (fun w => decide (numericShortKey w = b1115.1)) = true := by decide +kernel

private theorem baseline1115 : (mixedCheck b1115 || distinguishes numericPairs b1115) = true := by
  rw [show mixedCheck b1115 = true from (numericMixedCheck_eq b1115).symm.trans (by decide +kernel : numericMixedCheck b1115 = true), Bool.true_or]

private theorem pass1115 : (mixedCheck b1115 || distinguishes numericPairs b1115 || distinguishes (singletonReturnKey 10) b1115) = true := by
  rw [baseline1115, Bool.true_or]

def b1116 : Bucket := ([1200, 213, 502], [[5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1116 : b1116.2.all (fun w => decide (numericShortKey w = b1116.1)) = true := by decide +kernel

private theorem baseline1116 : (mixedCheck b1116 || distinguishes numericPairs b1116) = true := by
  rw [show mixedCheck b1116 = true from (numericMixedCheck_eq b1116).symm.trans (by decide +kernel : numericMixedCheck b1116 = true), Bool.true_or]

private theorem pass1116 : (mixedCheck b1116 || distinguishes numericPairs b1116 || distinguishes (singletonReturnKey 10) b1116) = true := by
  rw [baseline1116, Bool.true_or]

def b1117 : Bucket := ([1200, 226, 522], [[7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1117 : b1117.2.all (fun w => decide (numericShortKey w = b1117.1)) = true := by decide +kernel

private theorem baseline1117 : (mixedCheck b1117 || distinguishes numericPairs b1117) = true := by
  rw [show mixedCheck b1117 = true from (numericMixedCheck_eq b1117).symm.trans (by decide +kernel : numericMixedCheck b1117 = true), Bool.true_or]

private theorem pass1117 : (mixedCheck b1117 || distinguishes numericPairs b1117 || distinguishes (singletonReturnKey 10) b1117) = true := by
  rw [baseline1117, Bool.true_or]

def b1118 : Bucket := ([1201, 205, 483], [[5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1118 : b1118.2.all (fun w => decide (numericShortKey w = b1118.1)) = true := by decide +kernel

private theorem baseline1118 : (mixedCheck b1118 || distinguishes numericPairs b1118) = true := by
  rw [show mixedCheck b1118 = true from (numericMixedCheck_eq b1118).symm.trans (by decide +kernel : numericMixedCheck b1118 = true), Bool.true_or]

private theorem pass1118 : (mixedCheck b1118 || distinguishes numericPairs b1118 || distinguishes (singletonReturnKey 10) b1118) = true := by
  rw [baseline1118, Bool.true_or]

def b1119 : Bucket := ([1201, 207, 491], [[5, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1119 : b1119.2.all (fun w => decide (numericShortKey w = b1119.1)) = true := by decide +kernel

private theorem baseline1119 : (mixedCheck b1119 || distinguishes numericPairs b1119) = true := by
  rw [show mixedCheck b1119 = true from (numericMixedCheck_eq b1119).symm.trans (by decide +kernel : numericMixedCheck b1119 = true), Bool.true_or]

private theorem pass1119 : (mixedCheck b1119 || distinguishes numericPairs b1119 || distinguishes (singletonReturnKey 10) b1119) = true := by
  rw [baseline1119, Bool.true_or]

def b1120 : Bucket := ([1201, 222, 520], [[6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1120 : b1120.2.all (fun w => decide (numericShortKey w = b1120.1)) = true := by decide +kernel

private theorem baseline1120 : (mixedCheck b1120 || distinguishes numericPairs b1120) = true := by
  rw [show mixedCheck b1120 = true from (numericMixedCheck_eq b1120).symm.trans (by decide +kernel : numericMixedCheck b1120 = true), Bool.true_or]

private theorem pass1120 : (mixedCheck b1120 || distinguishes numericPairs b1120 || distinguishes (singletonReturnKey 10) b1120) = true := by
  rw [baseline1120, Bool.true_or]

def b1121 : Bucket := ([1201, 226, 567], [[8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1121 : b1121.2.all (fun w => decide (numericShortKey w = b1121.1)) = true := by decide +kernel

private theorem baseline1121 : (mixedCheck b1121 || distinguishes numericPairs b1121) = true := by
  rw [show mixedCheck b1121 = true from (numericMixedCheck_eq b1121).symm.trans (by decide +kernel : numericMixedCheck b1121 = true), Bool.true_or]

private theorem pass1121 : (mixedCheck b1121 || distinguishes numericPairs b1121 || distinguishes (singletonReturnKey 10) b1121) = true := by
  rw [baseline1121, Bool.true_or]

def b1122 : Bucket := ([1203, 214, 502], [[5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1122 : b1122.2.all (fun w => decide (numericShortKey w = b1122.1)) = true := by decide +kernel

private theorem baseline1122 : (mixedCheck b1122 || distinguishes numericPairs b1122) = true := by
  rw [show mixedCheck b1122 = true from (numericMixedCheck_eq b1122).symm.trans (by decide +kernel : numericMixedCheck b1122 = true), Bool.true_or]

private theorem pass1122 : (mixedCheck b1122 || distinguishes numericPairs b1122 || distinguishes (singletonReturnKey 10) b1122) = true := by
  rw [baseline1122, Bool.true_or]

def b1123 : Bucket := ([1204, 218, 511], [[6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1123 : b1123.2.all (fun w => decide (numericShortKey w = b1123.1)) = true := by decide +kernel

private theorem baseline1123 : (mixedCheck b1123 || distinguishes numericPairs b1123) = true := by
  rw [show mixedCheck b1123 = true from (numericMixedCheck_eq b1123).symm.trans (by decide +kernel : numericMixedCheck b1123 = true), Bool.true_or]

private theorem pass1123 : (mixedCheck b1123 || distinguishes numericPairs b1123 || distinguishes (singletonReturnKey 10) b1123) = true := by
  rw [baseline1123, Bool.true_or]

def b1124 : Bucket := ([1205, 224, 561], [[7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1124 : b1124.2.all (fun w => decide (numericShortKey w = b1124.1)) = true := by decide +kernel

private theorem baseline1124 : (mixedCheck b1124 || distinguishes numericPairs b1124) = true := by
  rw [show mixedCheck b1124 = true from (numericMixedCheck_eq b1124).symm.trans (by decide +kernel : numericMixedCheck b1124 = true), Bool.true_or]

private theorem pass1124 : (mixedCheck b1124 || distinguishes numericPairs b1124 || distinguishes (singletonReturnKey 10) b1124) = true := by
  rw [baseline1124, Bool.true_or]

def b1125 : Bucket := ([1206, 209, 500], [[5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1125 : b1125.2.all (fun w => decide (numericShortKey w = b1125.1)) = true := by decide +kernel

private theorem baseline1125 : (mixedCheck b1125 || distinguishes numericPairs b1125) = true := by
  rw [show mixedCheck b1125 = true from (numericMixedCheck_eq b1125).symm.trans (by decide +kernel : numericMixedCheck b1125 = true), Bool.true_or]

private theorem pass1125 : (mixedCheck b1125 || distinguishes numericPairs b1125 || distinguishes (singletonReturnKey 10) b1125) = true := by
  rw [baseline1125, Bool.true_or]

def b1126 : Bucket := ([1206, 230, 570], [[10, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1126 : b1126.2.all (fun w => decide (numericShortKey w = b1126.1)) = true := by decide +kernel

private theorem baseline1126 : (mixedCheck b1126 || distinguishes numericPairs b1126) = true := by
  rw [show mixedCheck b1126 = true from (numericMixedCheck_eq b1126).symm.trans (by decide +kernel : numericMixedCheck b1126 = true), Bool.true_or]

private theorem pass1126 : (mixedCheck b1126 || distinguishes numericPairs b1126 || distinguishes (singletonReturnKey 10) b1126) = true := by
  rw [baseline1126, Bool.true_or]

def b1127 : Bucket := ([1207, 232, 565], [[9, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1127 : b1127.2.all (fun w => decide (numericShortKey w = b1127.1)) = true := by decide +kernel

private theorem baseline1127 : (mixedCheck b1127 || distinguishes numericPairs b1127) = true := by
  rw [show mixedCheck b1127 = true from (numericMixedCheck_eq b1127).symm.trans (by decide +kernel : numericMixedCheck b1127 = true), Bool.true_or]

private theorem pass1127 : (mixedCheck b1127 || distinguishes numericPairs b1127 || distinguishes (singletonReturnKey 10) b1127) = true := by
  rw [baseline1127, Bool.true_or]

def b1128 : Bucket := ([1207, 232, 567], [[9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1128 : b1128.2.all (fun w => decide (numericShortKey w = b1128.1)) = true := by decide +kernel

private theorem baseline1128 : (mixedCheck b1128 || distinguishes numericPairs b1128) = true := by
  rw [show mixedCheck b1128 = true from (numericMixedCheck_eq b1128).symm.trans (by decide +kernel : numericMixedCheck b1128 = true), Bool.true_or]

private theorem pass1128 : (mixedCheck b1128 || distinguishes numericPairs b1128 || distinguishes (singletonReturnKey 10) b1128) = true := by
  rw [baseline1128, Bool.true_or]

def b1129 : Bucket := ([1208, 222, 566], [[9, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1129 : b1129.2.all (fun w => decide (numericShortKey w = b1129.1)) = true := by decide +kernel

private theorem baseline1129 : (mixedCheck b1129 || distinguishes numericPairs b1129) = true := by
  rw [show mixedCheck b1129 = true from (numericMixedCheck_eq b1129).symm.trans (by decide +kernel : numericMixedCheck b1129 = true), Bool.true_or]

private theorem pass1129 : (mixedCheck b1129 || distinguishes numericPairs b1129 || distinguishes (singletonReturnKey 10) b1129) = true := by
  rw [baseline1129, Bool.true_or]

def b1130 : Bucket := ([1209, 228, 561], [[8, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1130 : b1130.2.all (fun w => decide (numericShortKey w = b1130.1)) = true := by decide +kernel

private theorem baseline1130 : (mixedCheck b1130 || distinguishes numericPairs b1130) = true := by
  rw [show mixedCheck b1130 = true from (numericMixedCheck_eq b1130).symm.trans (by decide +kernel : numericMixedCheck b1130 = true), Bool.true_or]

private theorem pass1130 : (mixedCheck b1130 || distinguishes numericPairs b1130 || distinguishes (singletonReturnKey 10) b1130) = true := by
  rw [baseline1130, Bool.true_or]

def b1131 : Bucket := ([1211, 198, 459], [[6, 5, 4, 3, 3, 3, 3, 2]])

private theorem hs1131 : b1131.2.all (fun w => decide (numericShortKey w = b1131.1)) = true := by decide +kernel

private theorem baseline1131 : (mixedCheck b1131 || distinguishes numericPairs b1131) = true := by
  rw [show mixedCheck b1131 = true from (numericMixedCheck_eq b1131).symm.trans (by decide +kernel : numericMixedCheck b1131 = true), Bool.true_or]

private theorem pass1131 : (mixedCheck b1131 || distinguishes numericPairs b1131 || distinguishes (singletonReturnKey 10) b1131) = true := by
  rw [baseline1131, Bool.true_or]

def b1132 : Bucket := ([1211, 211, 507], [[5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1132 : b1132.2.all (fun w => decide (numericShortKey w = b1132.1)) = true := by decide +kernel

private theorem baseline1132 : (mixedCheck b1132 || distinguishes numericPairs b1132) = true := by
  rw [show mixedCheck b1132 = true from (numericMixedCheck_eq b1132).symm.trans (by decide +kernel : numericMixedCheck b1132 = true), Bool.true_or]

private theorem pass1132 : (mixedCheck b1132 || distinguishes numericPairs b1132 || distinguishes (singletonReturnKey 10) b1132) = true := by
  rw [baseline1132, Bool.true_or]

def b1133 : Bucket := ([1212, 207, 485], [[7, 7, 7, 2, 2, 2, 1, 1]])

private theorem hs1133 : b1133.2.all (fun w => decide (numericShortKey w = b1133.1)) = true := by decide +kernel

private theorem baseline1133 : (mixedCheck b1133 || distinguishes numericPairs b1133) = true := by
  rw [show mixedCheck b1133 = true from (numericMixedCheck_eq b1133).symm.trans (by decide +kernel : numericMixedCheck b1133 = true), Bool.true_or]

private theorem pass1133 : (mixedCheck b1133 || distinguishes numericPairs b1133 || distinguishes (singletonReturnKey 10) b1133) = true := by
  rw [baseline1133, Bool.true_or]

def b1134 : Bucket := ([1212, 236, 594], [[11, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1134 : b1134.2.all (fun w => decide (numericShortKey w = b1134.1)) = true := by decide +kernel

private theorem baseline1134 : (mixedCheck b1134 || distinguishes numericPairs b1134) = true := by
  rw [show mixedCheck b1134 = true from (numericMixedCheck_eq b1134).symm.trans (by decide +kernel : numericMixedCheck b1134 = true), Bool.true_or]

private theorem pass1134 : (mixedCheck b1134 || distinguishes numericPairs b1134 || distinguishes (singletonReturnKey 10) b1134) = true := by
  rw [baseline1134, Bool.true_or]

def b1135 : Bucket := ([1213, 212, 505], [[5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1135 : b1135.2.all (fun w => decide (numericShortKey w = b1135.1)) = true := by decide +kernel

private theorem baseline1135 : (mixedCheck b1135 || distinguishes numericPairs b1135) = true := by
  rw [show mixedCheck b1135 = true from (numericMixedCheck_eq b1135).symm.trans (by decide +kernel : numericMixedCheck b1135 = true), Bool.true_or]

private theorem pass1135 : (mixedCheck b1135 || distinguishes numericPairs b1135 || distinguishes (singletonReturnKey 10) b1135) = true := by
  rw [baseline1135, Bool.true_or]

def b1136 : Bucket := ([1213, 237, 595], [[12, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [12, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1136 : b1136.2.all (fun w => decide (numericShortKey w = b1136.1)) = true := by decide +kernel

private theorem baseline1136 : (mixedCheck b1136 || distinguishes numericPairs b1136) = true := by
  rw [show mixedCheck b1136 = true from (numericMixedCheck_eq b1136).symm.trans (by decide +kernel : numericMixedCheck b1136 = true), Bool.true_or]

private theorem pass1136 : (mixedCheck b1136 || distinguishes numericPairs b1136 || distinguishes (singletonReturnKey 10) b1136) = true := by
  rw [baseline1136, Bool.true_or]

def b1137 : Bucket := ([1214, 210, 505], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1137 : b1137.2.all (fun w => decide (numericShortKey w = b1137.1)) = true := by decide +kernel

private theorem baseline1137 : (mixedCheck b1137 || distinguishes numericPairs b1137) = true := by
  rw [show mixedCheck b1137 = true from (numericMixedCheck_eq b1137).symm.trans (by decide +kernel : numericMixedCheck b1137 = true), Bool.true_or]

private theorem pass1137 : (mixedCheck b1137 || distinguishes numericPairs b1137 || distinguishes (singletonReturnKey 10) b1137) = true := by
  rw [baseline1137, Bool.true_or]

def b1138 : Bucket := ([1214, 220, 564], [[8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1138 : b1138.2.all (fun w => decide (numericShortKey w = b1138.1)) = true := by decide +kernel

private theorem baseline1138 : (mixedCheck b1138 || distinguishes numericPairs b1138) = true := by
  rw [show mixedCheck b1138 = true from (numericMixedCheck_eq b1138).symm.trans (by decide +kernel : numericMixedCheck b1138 = true), Bool.true_or]

private theorem pass1138 : (mixedCheck b1138 || distinguishes numericPairs b1138 || distinguishes (singletonReturnKey 10) b1138) = true := by
  rw [baseline1138, Bool.true_or]

def b1139 : Bucket := ([1215, 204, 487], [[7, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs1139 : b1139.2.all (fun w => decide (numericShortKey w = b1139.1)) = true := by decide +kernel

private theorem baseline1139 : (mixedCheck b1139 || distinguishes numericPairs b1139) = true := by
  rw [show mixedCheck b1139 = true from (numericMixedCheck_eq b1139).symm.trans (by decide +kernel : numericMixedCheck b1139 = true), Bool.true_or]

private theorem pass1139 : (mixedCheck b1139 || distinguishes numericPairs b1139 || distinguishes (singletonReturnKey 10) b1139) = true := by
  rw [baseline1139, Bool.true_or]

def b1140 : Bucket := ([1215, 219, 556], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1140 : b1140.2.all (fun w => decide (numericShortKey w = b1140.1)) = true := by decide +kernel

private theorem baseline1140 : (mixedCheck b1140 || distinguishes numericPairs b1140) = true := by
  rw [show mixedCheck b1140 = true from (numericMixedCheck_eq b1140).symm.trans (by decide +kernel : numericMixedCheck b1140 = true), Bool.true_or]

private theorem pass1140 : (mixedCheck b1140 || distinguishes numericPairs b1140 || distinguishes (singletonReturnKey 10) b1140) = true := by
  rw [baseline1140, Bool.true_or]

def b1141 : Bucket := ([1215, 225, 555], [[8, 7, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1141 : b1141.2.all (fun w => decide (numericShortKey w = b1141.1)) = true := by decide +kernel

private theorem baseline1141 : (mixedCheck b1141 || distinguishes numericPairs b1141) = true := by
  rw [show mixedCheck b1141 = true from (numericMixedCheck_eq b1141).symm.trans (by decide +kernel : numericMixedCheck b1141 = true), Bool.true_or]

private theorem pass1141 : (mixedCheck b1141 || distinguishes numericPairs b1141 || distinguishes (singletonReturnKey 10) b1141) = true := by
  rw [baseline1141, Bool.true_or]

def b1142 : Bucket := ([1215, 233, 582], [[9, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1142 : b1142.2.all (fun w => decide (numericShortKey w = b1142.1)) = true := by decide +kernel

private theorem baseline1142 : (mixedCheck b1142 || distinguishes numericPairs b1142) = true := by
  rw [show mixedCheck b1142 = true from (numericMixedCheck_eq b1142).symm.trans (by decide +kernel : numericMixedCheck b1142 = true), Bool.true_or]

private theorem pass1142 : (mixedCheck b1142 || distinguishes numericPairs b1142 || distinguishes (singletonReturnKey 10) b1142) = true := by
  rw [baseline1142, Bool.true_or]

def b1143 : Bucket := ([1216, 218, 517], [[5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1143 : b1143.2.all (fun w => decide (numericShortKey w = b1143.1)) = true := by decide +kernel

private theorem baseline1143 : (mixedCheck b1143 || distinguishes numericPairs b1143) = true := by
  rw [show mixedCheck b1143 = true from (numericMixedCheck_eq b1143).symm.trans (by decide +kernel : numericMixedCheck b1143 = true), Bool.true_or]

private theorem pass1143 : (mixedCheck b1143 || distinguishes numericPairs b1143 || distinguishes (singletonReturnKey 10) b1143) = true := by
  rw [baseline1143, Bool.true_or]

def b1144 : Bucket := ([1217, 208, 497], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1144 : b1144.2.all (fun w => decide (numericShortKey w = b1144.1)) = true := by decide +kernel

private theorem baseline1144 : (mixedCheck b1144 || distinguishes numericPairs b1144) = true := by
  rw [show mixedCheck b1144 = true from (numericMixedCheck_eq b1144).symm.trans (by decide +kernel : numericMixedCheck b1144 = true), Bool.true_or]

private theorem pass1144 : (mixedCheck b1144 || distinguishes numericPairs b1144 || distinguishes (singletonReturnKey 10) b1144) = true := by
  rw [baseline1144, Bool.true_or]

def b1145 : Bucket := ([1218, 216, 520], [[7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1145 : b1145.2.all (fun w => decide (numericShortKey w = b1145.1)) = true := by decide +kernel

private theorem baseline1145 : (mixedCheck b1145 || distinguishes numericPairs b1145) = true := by
  rw [show mixedCheck b1145 = true from (numericMixedCheck_eq b1145).symm.trans (by decide +kernel : numericMixedCheck b1145 = true), Bool.true_or]

private theorem pass1145 : (mixedCheck b1145 || distinguishes numericPairs b1145 || distinguishes (singletonReturnKey 10) b1145) = true := by
  rw [baseline1145, Bool.true_or]

def b1146 : Bucket := ([1219, 208, 496], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1146 : b1146.2.all (fun w => decide (numericShortKey w = b1146.1)) = true := by decide +kernel

private theorem baseline1146 : (mixedCheck b1146 || distinguishes numericPairs b1146) = true := by
  rw [show mixedCheck b1146 = true from (numericMixedCheck_eq b1146).symm.trans (by decide +kernel : numericMixedCheck b1146 = true), Bool.true_or]

private theorem pass1146 : (mixedCheck b1146 || distinguishes numericPairs b1146 || distinguishes (singletonReturnKey 10) b1146) = true := by
  rw [baseline1146, Bool.true_or]

def b1147 : Bucket := ([1220, 201, 478], [[6, 5, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs1147 : b1147.2.all (fun w => decide (numericShortKey w = b1147.1)) = true := by decide +kernel

private theorem baseline1147 : (mixedCheck b1147 || distinguishes numericPairs b1147) = true := by
  rw [show mixedCheck b1147 = true from (numericMixedCheck_eq b1147).symm.trans (by decide +kernel : numericMixedCheck b1147 = true), Bool.true_or]

private theorem pass1147 : (mixedCheck b1147 || distinguishes numericPairs b1147 || distinguishes (singletonReturnKey 10) b1147) = true := by
  rw [baseline1147, Bool.true_or]

def b1148 : Bucket := ([1220, 213, 511], [[5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1148 : b1148.2.all (fun w => decide (numericShortKey w = b1148.1)) = true := by decide +kernel

private theorem baseline1148 : (mixedCheck b1148 || distinguishes numericPairs b1148) = true := by
  rw [show mixedCheck b1148 = true from (numericMixedCheck_eq b1148).symm.trans (by decide +kernel : numericMixedCheck b1148 = true), Bool.true_or]

private theorem pass1148 : (mixedCheck b1148 || distinguishes numericPairs b1148 || distinguishes (singletonReturnKey 10) b1148) = true := by
  rw [baseline1148, Bool.true_or]

def b1149 : Bucket := ([1221, 199, 473], [[6, 4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs1149 : b1149.2.all (fun w => decide (numericShortKey w = b1149.1)) = true := by decide +kernel

private theorem baseline1149 : (mixedCheck b1149 || distinguishes numericPairs b1149) = true := by
  rw [show mixedCheck b1149 = true from (numericMixedCheck_eq b1149).symm.trans (by decide +kernel : numericMixedCheck b1149 = true), Bool.true_or]

private theorem pass1149 : (mixedCheck b1149 || distinguishes numericPairs b1149 || distinguishes (singletonReturnKey 10) b1149) = true := by
  rw [baseline1149, Bool.true_or]

def b1150 : Bucket := ([1221, 203, 483], [[7, 5, 3, 3, 3, 3, 3, 2]])

private theorem hs1150 : b1150.2.all (fun w => decide (numericShortKey w = b1150.1)) = true := by decide +kernel

private theorem baseline1150 : (mixedCheck b1150 || distinguishes numericPairs b1150) = true := by
  rw [show mixedCheck b1150 = true from (numericMixedCheck_eq b1150).symm.trans (by decide +kernel : numericMixedCheck b1150 = true), Bool.true_or]

private theorem pass1150 : (mixedCheck b1150 || distinguishes numericPairs b1150 || distinguishes (singletonReturnKey 10) b1150) = true := by
  rw [baseline1150, Bool.true_or]

def b1151 : Bucket := ([1221, 228, 567], [[8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1151 : b1151.2.all (fun w => decide (numericShortKey w = b1151.1)) = true := by decide +kernel

private theorem baseline1151 : (mixedCheck b1151 || distinguishes numericPairs b1151) = true := by
  rw [show mixedCheck b1151 = true from (numericMixedCheck_eq b1151).symm.trans (by decide +kernel : numericMixedCheck b1151 = true), Bool.true_or]

private theorem pass1151 : (mixedCheck b1151 || distinguishes numericPairs b1151 || distinguishes (singletonReturnKey 10) b1151) = true := by
  rw [baseline1151, Bool.true_or]

def chunk17 : List Bucket := [b1088, b1089, b1090, b1091, b1092, b1093, b1094, b1095, b1096, b1097, b1098, b1099, b1100, b1101, b1102, b1103, b1104, b1105, b1106, b1107, b1108, b1109, b1110, b1111, b1112, b1113, b1114, b1115, b1116, b1117, b1118, b1119, b1120, b1121, b1122, b1123, b1124, b1125, b1126, b1127, b1128, b1129, b1130, b1131, b1132, b1133, b1134, b1135, b1136, b1137, b1138, b1139, b1140, b1141, b1142, b1143, b1144, b1145, b1146, b1147, b1148, b1149, b1150, b1151]

theorem chunk17_checks : chunk17.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, Bool.true_and, pass1088, pass1089, pass1090, pass1091, pass1092, pass1093, pass1094, pass1095, pass1096, pass1097, pass1098, pass1099, pass1100, pass1101, pass1102, pass1103, pass1104, pass1105, pass1106, pass1107, pass1108, pass1109, pass1110, pass1111, pass1112, pass1113, pass1114, pass1115, pass1116, pass1117, pass1118, pass1119, pass1120, pass1121, pass1122, pass1123, pass1124, pass1125, pass1126, pass1127, pass1128, pass1129, pass1130, pass1131, pass1132, pass1133, pass1134, pass1135, pass1136, pass1137, pass1138, pass1139, pass1140, pass1141, pass1142, pass1143, pass1144, pass1145, pass1146, pass1147, pass1148, pass1149, pass1150, pass1151]

theorem chunk17_keys : chunk17.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, Bool.true_and, hs1088, hs1089, hs1090, hs1091, hs1092, hs1093, hs1094, hs1095, hs1096, hs1097, hs1098, hs1099, hs1100, hs1101, hs1102, hs1103, hs1104, hs1105, hs1106, hs1107, hs1108, hs1109, hs1110, hs1111, hs1112, hs1113, hs1114, hs1115, hs1116, hs1117, hs1118, hs1119, hs1120, hs1121, hs1122, hs1123, hs1124, hs1125, hs1126, hs1127, hs1128, hs1129, hs1130, hs1131, hs1132, hs1133, hs1134, hs1135, hs1136, hs1137, hs1138, hs1139, hs1140, hs1141, hs1142, hs1143, hs1144, hs1145, hs1146, hs1147, hs1148, hs1149, hs1150, hs1151]

end AllDiagrams.NumericCompact29
