import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1024 : Bucket := ([1148, 222, 546], [[9, 7, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1024 : b1024.2.all (fun w => decide (numericShortKey w = b1024.1)) = true := by decide +kernel

private theorem baseline1024 : (mixedCheck b1024 || distinguishes numericPairs b1024) = true := by
  rw [show mixedCheck b1024 = true from (numericMixedCheck_eq b1024).symm.trans (by decide +kernel : numericMixedCheck b1024 = true), Bool.true_or]

private theorem pass1024 : (mixedCheck b1024 || distinguishes numericPairs b1024 || distinguishes (singletonReturnKey 10) b1024) = true := by
  rw [baseline1024, Bool.true_or]

def b1025 : Bucket := ([1149, 219, 543], [[7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1025 : b1025.2.all (fun w => decide (numericShortKey w = b1025.1)) = true := by decide +kernel

private theorem baseline1025 : (mixedCheck b1025 || distinguishes numericPairs b1025) = true := by
  rw [show mixedCheck b1025 = true from (numericMixedCheck_eq b1025).symm.trans (by decide +kernel : numericMixedCheck b1025 = true), Bool.true_or]

private theorem pass1025 : (mixedCheck b1025 || distinguishes numericPairs b1025 || distinguishes (singletonReturnKey 10) b1025) = true := by
  rw [baseline1025, Bool.true_or]

def b1026 : Bucket := ([1150, 212, 524], [[7, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1026 : b1026.2.all (fun w => decide (numericShortKey w = b1026.1)) = true := by decide +kernel

private theorem baseline1026 : (mixedCheck b1026 || distinguishes numericPairs b1026) = true := by
  rw [show mixedCheck b1026 = true from (numericMixedCheck_eq b1026).symm.trans (by decide +kernel : numericMixedCheck b1026 = true), Bool.true_or]

private theorem pass1026 : (mixedCheck b1026 || distinguishes numericPairs b1026 || distinguishes (singletonReturnKey 10) b1026) = true := by
  rw [baseline1026, Bool.true_or]

def b1027 : Bucket := ([1150, 216, 505], [[5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1027 : b1027.2.all (fun w => decide (numericShortKey w = b1027.1)) = true := by decide +kernel

private theorem baseline1027 : (mixedCheck b1027 || distinguishes numericPairs b1027) = true := by
  rw [show mixedCheck b1027 = true from (numericMixedCheck_eq b1027).symm.trans (by decide +kernel : numericMixedCheck b1027 = true), Bool.true_or]

private theorem pass1027 : (mixedCheck b1027 || distinguishes numericPairs b1027 || distinguishes (singletonReturnKey 10) b1027) = true := by
  rw [baseline1027, Bool.true_or]

def b1028 : Bucket := ([1150, 229, 546], [[9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1028 : b1028.2.all (fun w => decide (numericShortKey w = b1028.1)) = true := by decide +kernel

private theorem baseline1028 : (mixedCheck b1028 || distinguishes numericPairs b1028) = true := by
  rw [show mixedCheck b1028 = true from (numericMixedCheck_eq b1028).symm.trans (by decide +kernel : numericMixedCheck b1028 = true), Bool.true_or]

private theorem pass1028 : (mixedCheck b1028 || distinguishes numericPairs b1028 || distinguishes (singletonReturnKey 10) b1028) = true := by
  rw [baseline1028, Bool.true_or]

def b1029 : Bucket := ([1151, 208, 482], [[5, 5, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs1029 : b1029.2.all (fun w => decide (numericShortKey w = b1029.1)) = true := by decide +kernel

private theorem baseline1029 : (mixedCheck b1029 || distinguishes numericPairs b1029) = true := by
  rw [show mixedCheck b1029 = true from (numericMixedCheck_eq b1029).symm.trans (by decide +kernel : numericMixedCheck b1029 = true), Bool.true_or]

private theorem pass1029 : (mixedCheck b1029 || distinguishes numericPairs b1029 || distinguishes (singletonReturnKey 10) b1029) = true := by
  rw [baseline1029, Bool.true_or]

def b1030 : Bucket := ([1151, 217, 516], [[5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1030 : b1030.2.all (fun w => decide (numericShortKey w = b1030.1)) = true := by decide +kernel

private theorem baseline1030 : (mixedCheck b1030 || distinguishes numericPairs b1030) = true := by
  rw [show mixedCheck b1030 = true from (numericMixedCheck_eq b1030).symm.trans (by decide +kernel : numericMixedCheck b1030 = true), Bool.true_or]

private theorem pass1030 : (mixedCheck b1030 || distinguishes numericPairs b1030 || distinguishes (singletonReturnKey 10) b1030) = true := by
  rw [baseline1030, Bool.true_or]

def b1031 : Bucket := ([1151, 233, 582], [[10, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1031 : b1031.2.all (fun w => decide (numericShortKey w = b1031.1)) = true := by decide +kernel

private theorem baseline1031 : (mixedCheck b1031 || distinguishes numericPairs b1031) = true := by
  rw [show mixedCheck b1031 = true from (numericMixedCheck_eq b1031).symm.trans (by decide +kernel : numericMixedCheck b1031 = true), Bool.true_or]

private theorem pass1031 : (mixedCheck b1031 || distinguishes numericPairs b1031 || distinguishes (singletonReturnKey 10) b1031) = true := by
  rw [baseline1031, Bool.true_or]

def b1032 : Bucket := ([1152, 199, 460], [[6, 5, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs1032 : b1032.2.all (fun w => decide (numericShortKey w = b1032.1)) = true := by decide +kernel

private theorem baseline1032 : (mixedCheck b1032 || distinguishes numericPairs b1032) = true := by
  rw [show mixedCheck b1032 = true from (numericMixedCheck_eq b1032).symm.trans (by decide +kernel : numericMixedCheck b1032 = true), Bool.true_or]

private theorem pass1032 : (mixedCheck b1032 || distinguishes numericPairs b1032 || distinguishes (singletonReturnKey 10) b1032) = true := by
  rw [baseline1032, Bool.true_or]

def b1033 : Bucket := ([1152, 201, 448], [[6, 5, 5, 5, 2, 2, 2, 2]])

private theorem hs1033 : b1033.2.all (fun w => decide (numericShortKey w = b1033.1)) = true := by decide +kernel

private theorem baseline1033 : (mixedCheck b1033 || distinguishes numericPairs b1033) = true := by
  rw [show mixedCheck b1033 = true from (numericMixedCheck_eq b1033).symm.trans (by decide +kernel : numericMixedCheck b1033 = true), Bool.true_or]

private theorem pass1033 : (mixedCheck b1033 || distinguishes numericPairs b1033 || distinguishes (singletonReturnKey 10) b1033) = true := by
  rw [baseline1033, Bool.true_or]

def b1034 : Bucket := ([1152, 231, 551], [[9, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1034 : b1034.2.all (fun w => decide (numericShortKey w = b1034.1)) = true := by decide +kernel

private theorem baseline1034 : (mixedCheck b1034 || distinguishes numericPairs b1034) = true := by
  rw [show mixedCheck b1034 = true from (numericMixedCheck_eq b1034).symm.trans (by decide +kernel : numericMixedCheck b1034 = true), Bool.true_or]

private theorem pass1034 : (mixedCheck b1034 || distinguishes numericPairs b1034 || distinguishes (singletonReturnKey 10) b1034) = true := by
  rw [baseline1034, Bool.true_or]

def b1035 : Bucket := ([1154, 218, 542], [[7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1035 : b1035.2.all (fun w => decide (numericShortKey w = b1035.1)) = true := by decide +kernel

private theorem baseline1035 : (mixedCheck b1035 || distinguishes numericPairs b1035) = true := by
  rw [show mixedCheck b1035 = true from (numericMixedCheck_eq b1035).symm.trans (by decide +kernel : numericMixedCheck b1035 = true), Bool.true_or]

private theorem pass1035 : (mixedCheck b1035 || distinguishes numericPairs b1035 || distinguishes (singletonReturnKey 10) b1035) = true := by
  rw [baseline1035, Bool.true_or]

def b1036 : Bucket := ([1154, 230, 582], [[9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1036 : b1036.2.all (fun w => decide (numericShortKey w = b1036.1)) = true := by decide +kernel

private theorem baseline1036 : (mixedCheck b1036 || distinguishes numericPairs b1036) = true := by
  rw [show mixedCheck b1036 = true from (numericMixedCheck_eq b1036).symm.trans (by decide +kernel : numericMixedCheck b1036 = true), Bool.true_or]

private theorem pass1036 : (mixedCheck b1036 || distinguishes numericPairs b1036 || distinguishes (singletonReturnKey 10) b1036) = true := by
  rw [baseline1036, Bool.true_or]

def b1037 : Bucket := ([1155, 190, 432], [[7, 5, 4, 4, 4, 4, 1], [7, 6, 6, 6, 2, 1, 1]])

private theorem hs1037 : b1037.2.all (fun w => decide (numericShortKey w = b1037.1)) = true := by decide +kernel

private theorem baseline1037 : (mixedCheck b1037 || distinguishes numericPairs b1037) = true := by
  rw [show mixedCheck b1037 = true from (numericMixedCheck_eq b1037).symm.trans (by decide +kernel : numericMixedCheck b1037 = true), Bool.true_or]

private theorem pass1037 : (mixedCheck b1037 || distinguishes numericPairs b1037 || distinguishes (singletonReturnKey 10) b1037) = true := by
  rw [baseline1037, Bool.true_or]

def b1038 : Bucket := ([1155, 200, 460], [[5, 4, 4, 4, 3, 3, 2, 2, 1, 1], [5, 5, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs1038 : b1038.2.all (fun w => decide (numericShortKey w = b1038.1)) = true := by decide +kernel

private theorem baseline1038 : (mixedCheck b1038 || distinguishes numericPairs b1038) = true := by
  have hleft := numericPairs_eq_prefix [5, 4, 4, 4, 3, 3, 2, 2, 1, 1] 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [5, 5, 4, 4, 3, 3, 2, 2, 1] 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [5, 4, 4, 4, 3, 3, 2, 2, 1, 1] ≠ numericPairs [5, 5, 4, 4, 3, 3, 2, 2, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b1038 = true :=
    distinguishes_of_doubleton (a := [5, 4, 4, 4, 3, 3, 2, 2, 1, 1]) (b := [5, 5, 4, 4, 3, 3, 2, 2, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass1038 : (mixedCheck b1038 || distinguishes numericPairs b1038 || distinguishes (singletonReturnKey 10) b1038) = true := by
  rw [baseline1038, Bool.true_or]

def b1039 : Bucket := ([1155, 206, 485], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1039 : b1039.2.all (fun w => decide (numericShortKey w = b1039.1)) = true := by decide +kernel

private theorem baseline1039 : (mixedCheck b1039 || distinguishes numericPairs b1039) = true := by
  rw [show mixedCheck b1039 = true from (numericMixedCheck_eq b1039).symm.trans (by decide +kernel : numericMixedCheck b1039 = true), Bool.true_or]

private theorem pass1039 : (mixedCheck b1039 || distinguishes numericPairs b1039 || distinguishes (singletonReturnKey 10) b1039) = true := by
  rw [baseline1039, Bool.true_or]

def b1040 : Bucket := ([1155, 215, 515], [[5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1040 : b1040.2.all (fun w => decide (numericShortKey w = b1040.1)) = true := by decide +kernel

private theorem baseline1040 : (mixedCheck b1040 || distinguishes numericPairs b1040) = true := by
  rw [show mixedCheck b1040 = true from (numericMixedCheck_eq b1040).symm.trans (by decide +kernel : numericMixedCheck b1040 = true), Bool.true_or]

private theorem pass1040 : (mixedCheck b1040 || distinguishes numericPairs b1040 || distinguishes (singletonReturnKey 10) b1040) = true := by
  rw [baseline1040, Bool.true_or]

def b1041 : Bucket := ([1155, 215, 535], [[8, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs1041 : b1041.2.all (fun w => decide (numericShortKey w = b1041.1)) = true := by decide +kernel

private theorem baseline1041 : (mixedCheck b1041 || distinguishes numericPairs b1041) = true := by
  rw [show mixedCheck b1041 = true from (numericMixedCheck_eq b1041).symm.trans (by decide +kernel : numericMixedCheck b1041 = true), Bool.true_or]

private theorem pass1041 : (mixedCheck b1041 || distinguishes numericPairs b1041 || distinguishes (singletonReturnKey 10) b1041) = true := by
  rw [baseline1041, Bool.true_or]

def b1042 : Bucket := ([1155, 220, 505], [[6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1042 : b1042.2.all (fun w => decide (numericShortKey w = b1042.1)) = true := by decide +kernel

private theorem baseline1042 : (mixedCheck b1042 || distinguishes numericPairs b1042) = true := by
  rw [show mixedCheck b1042 = true from (numericMixedCheck_eq b1042).symm.trans (by decide +kernel : numericMixedCheck b1042 = true), Bool.true_or]

private theorem pass1042 : (mixedCheck b1042 || distinguishes numericPairs b1042 || distinguishes (singletonReturnKey 10) b1042) = true := by
  rw [baseline1042, Bool.true_or]

def b1043 : Bucket := ([1156, 210, 494], [[5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1043 : b1043.2.all (fun w => decide (numericShortKey w = b1043.1)) = true := by decide +kernel

private theorem baseline1043 : (mixedCheck b1043 || distinguishes numericPairs b1043) = true := by
  rw [show mixedCheck b1043 = true from (numericMixedCheck_eq b1043).symm.trans (by decide +kernel : numericMixedCheck b1043 = true), Bool.true_or]

private theorem pass1043 : (mixedCheck b1043 || distinguishes numericPairs b1043 || distinguishes (singletonReturnKey 10) b1043) = true := by
  rw [baseline1043, Bool.true_or]

def b1044 : Bucket := ([1156, 226, 550], [[7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1044 : b1044.2.all (fun w => decide (numericShortKey w = b1044.1)) = true := by decide +kernel

private theorem baseline1044 : (mixedCheck b1044 || distinguishes numericPairs b1044) = true := by
  rw [show mixedCheck b1044 = true from (numericMixedCheck_eq b1044).symm.trans (by decide +kernel : numericMixedCheck b1044 = true), Bool.true_or]

private theorem pass1044 : (mixedCheck b1044 || distinguishes numericPairs b1044 || distinguishes (singletonReturnKey 10) b1044) = true := by
  rw [baseline1044, Bool.true_or]

def b1045 : Bucket := ([1157, 224, 539], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 1], [10, 9, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1045 : b1045.2.all (fun w => decide (numericShortKey w = b1045.1)) = true := by decide +kernel

private theorem baseline1045 : (mixedCheck b1045 || distinguishes numericPairs b1045) = true := by
  rw [show mixedCheck b1045 = true from (numericMixedCheck_eq b1045).symm.trans (by decide +kernel : numericMixedCheck b1045 = true), Bool.true_or]

private theorem pass1045 : (mixedCheck b1045 || distinguishes numericPairs b1045 || distinguishes (singletonReturnKey 10) b1045) = true := by
  rw [baseline1045, Bool.true_or]

def b1046 : Bucket := ([1159, 221, 548], [[7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1046 : b1046.2.all (fun w => decide (numericShortKey w = b1046.1)) = true := by decide +kernel

private theorem baseline1046 : (mixedCheck b1046 || distinguishes numericPairs b1046) = true := by
  rw [show mixedCheck b1046 = true from (numericMixedCheck_eq b1046).symm.trans (by decide +kernel : numericMixedCheck b1046 = true), Bool.true_or]

private theorem pass1046 : (mixedCheck b1046 || distinguishes numericPairs b1046 || distinguishes (singletonReturnKey 10) b1046) = true := by
  rw [baseline1046, Bool.true_or]

def b1047 : Bucket := ([1159, 229, 543], [[9, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1047 : b1047.2.all (fun w => decide (numericShortKey w = b1047.1)) = true := by decide +kernel

private theorem baseline1047 : (mixedCheck b1047 || distinguishes numericPairs b1047) = true := by
  rw [show mixedCheck b1047 = true from (numericMixedCheck_eq b1047).symm.trans (by decide +kernel : numericMixedCheck b1047 = true), Bool.true_or]

private theorem pass1047 : (mixedCheck b1047 || distinguishes numericPairs b1047 || distinguishes (singletonReturnKey 10) b1047) = true := by
  rw [baseline1047, Bool.true_or]

def b1048 : Bucket := ([1161, 201, 470], [[5, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1048 : b1048.2.all (fun w => decide (numericShortKey w = b1048.1)) = true := by decide +kernel

private theorem baseline1048 : (mixedCheck b1048 || distinguishes numericPairs b1048) = true := by
  rw [show mixedCheck b1048 = true from (numericMixedCheck_eq b1048).symm.trans (by decide +kernel : numericMixedCheck b1048 = true), Bool.true_or]

private theorem pass1048 : (mixedCheck b1048 || distinguishes numericPairs b1048 || distinguishes (singletonReturnKey 10) b1048) = true := by
  rw [baseline1048, Bool.true_or]

def b1049 : Bucket := ([1161, 221, 546], [[7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1049 : b1049.2.all (fun w => decide (numericShortKey w = b1049.1)) = true := by decide +kernel

private theorem baseline1049 : (mixedCheck b1049 || distinguishes numericPairs b1049) = true := by
  rw [show mixedCheck b1049 = true from (numericMixedCheck_eq b1049).symm.trans (by decide +kernel : numericMixedCheck b1049 = true), Bool.true_or]

private theorem pass1049 : (mixedCheck b1049 || distinguishes numericPairs b1049 || distinguishes (singletonReturnKey 10) b1049) = true := by
  rw [baseline1049, Bool.true_or]

def b1050 : Bucket := ([1161, 228, 543], [[8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1050 : b1050.2.all (fun w => decide (numericShortKey w = b1050.1)) = true := by decide +kernel

private theorem baseline1050 : (mixedCheck b1050 || distinguishes numericPairs b1050) = true := by
  rw [show mixedCheck b1050 = true from (numericMixedCheck_eq b1050).symm.trans (by decide +kernel : numericMixedCheck b1050 = true), Bool.true_or]

private theorem pass1050 : (mixedCheck b1050 || distinguishes numericPairs b1050 || distinguishes (singletonReturnKey 10) b1050) = true := by
  rw [baseline1050, Bool.true_or]

def b1051 : Bucket := ([1162, 222, 532], [[9, 6, 2, 2, 2, 2, 2, 2, 2], [9, 9, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1051 : b1051.2.all (fun w => decide (numericShortKey w = b1051.1)) = true := by decide +kernel

private theorem baseline1051 : (mixedCheck b1051 || distinguishes numericPairs b1051) = true := by
  rw [show mixedCheck b1051 = true from (numericMixedCheck_eq b1051).symm.trans (by decide +kernel : numericMixedCheck b1051 = true), Bool.true_or]

private theorem pass1051 : (mixedCheck b1051 || distinguishes numericPairs b1051 || distinguishes (singletonReturnKey 10) b1051) = true := by
  rw [baseline1051, Bool.true_or]

def b1052 : Bucket := ([1162, 222, 560], [[8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1052 : b1052.2.all (fun w => decide (numericShortKey w = b1052.1)) = true := by decide +kernel

private theorem baseline1052 : (mixedCheck b1052 || distinguishes numericPairs b1052) = true := by
  rw [show mixedCheck b1052 = true from (numericMixedCheck_eq b1052).symm.trans (by decide +kernel : numericMixedCheck b1052 = true), Bool.true_or]

private theorem pass1052 : (mixedCheck b1052 || distinguishes numericPairs b1052 || distinguishes (singletonReturnKey 10) b1052) = true := by
  rw [baseline1052, Bool.true_or]

def b1053 : Bucket := ([1163, 222, 518], [[6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1053 : b1053.2.all (fun w => decide (numericShortKey w = b1053.1)) = true := by decide +kernel

private theorem baseline1053 : (mixedCheck b1053 || distinguishes numericPairs b1053) = true := by
  rw [show mixedCheck b1053 = true from (numericMixedCheck_eq b1053).symm.trans (by decide +kernel : numericMixedCheck b1053 = true), Bool.true_or]

private theorem pass1053 : (mixedCheck b1053 || distinguishes numericPairs b1053 || distinguishes (singletonReturnKey 10) b1053) = true := by
  rw [baseline1053, Bool.true_or]

def b1054 : Bucket := ([1165, 218, 539], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1054 : b1054.2.all (fun w => decide (numericShortKey w = b1054.1)) = true := by decide +kernel

private theorem baseline1054 : (mixedCheck b1054 || distinguishes numericPairs b1054) = true := by
  rw [show mixedCheck b1054 = true from (numericMixedCheck_eq b1054).symm.trans (by decide +kernel : numericMixedCheck b1054 = true), Bool.true_or]

private theorem pass1054 : (mixedCheck b1054 || distinguishes numericPairs b1054 || distinguishes (singletonReturnKey 10) b1054) = true := by
  rw [baseline1054, Bool.true_or]

def b1055 : Bucket := ([1166, 216, 540], [[7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1055 : b1055.2.all (fun w => decide (numericShortKey w = b1055.1)) = true := by decide +kernel

private theorem baseline1055 : (mixedCheck b1055 || distinguishes numericPairs b1055) = true := by
  rw [show mixedCheck b1055 = true from (numericMixedCheck_eq b1055).symm.trans (by decide +kernel : numericMixedCheck b1055 = true), Bool.true_or]

private theorem pass1055 : (mixedCheck b1055 || distinguishes numericPairs b1055 || distinguishes (singletonReturnKey 10) b1055) = true := by
  rw [baseline1055, Bool.true_or]

def b1056 : Bucket := ([1167, 216, 511], [[5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1056 : b1056.2.all (fun w => decide (numericShortKey w = b1056.1)) = true := by decide +kernel

private theorem baseline1056 : (mixedCheck b1056 || distinguishes numericPairs b1056) = true := by
  rw [show mixedCheck b1056 = true from (numericMixedCheck_eq b1056).symm.trans (by decide +kernel : numericMixedCheck b1056 = true), Bool.true_or]

private theorem pass1056 : (mixedCheck b1056 || distinguishes numericPairs b1056 || distinguishes (singletonReturnKey 10) b1056) = true := by
  rw [baseline1056, Bool.true_or]

def b1057 : Bucket := ([1169, 208, 487], [[5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1057 : b1057.2.all (fun w => decide (numericShortKey w = b1057.1)) = true := by decide +kernel

private theorem baseline1057 : (mixedCheck b1057 || distinguishes numericPairs b1057) = true := by
  rw [show mixedCheck b1057 = true from (numericMixedCheck_eq b1057).symm.trans (by decide +kernel : numericMixedCheck b1057 = true), Bool.true_or]

private theorem pass1057 : (mixedCheck b1057 || distinguishes numericPairs b1057 || distinguishes (singletonReturnKey 10) b1057) = true := by
  rw [baseline1057, Bool.true_or]

def b1058 : Bucket := ([1169, 214, 494], [[5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1058 : b1058.2.all (fun w => decide (numericShortKey w = b1058.1)) = true := by decide +kernel

private theorem baseline1058 : (mixedCheck b1058 || distinguishes numericPairs b1058) = true := by
  rw [show mixedCheck b1058 = true from (numericMixedCheck_eq b1058).symm.trans (by decide +kernel : numericMixedCheck b1058 = true), Bool.true_or]

private theorem pass1058 : (mixedCheck b1058 || distinguishes numericPairs b1058 || distinguishes (singletonReturnKey 10) b1058) = true := by
  rw [baseline1058, Bool.true_or]

def b1059 : Bucket := ([1169, 223, 521], [[6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1059 : b1059.2.all (fun w => decide (numericShortKey w = b1059.1)) = true := by decide +kernel

private theorem baseline1059 : (mixedCheck b1059 || distinguishes numericPairs b1059) = true := by
  rw [show mixedCheck b1059 = true from (numericMixedCheck_eq b1059).symm.trans (by decide +kernel : numericMixedCheck b1059 = true), Bool.true_or]

private theorem pass1059 : (mixedCheck b1059 || distinguishes numericPairs b1059 || distinguishes (singletonReturnKey 10) b1059) = true := by
  rw [baseline1059, Bool.true_or]

def b1060 : Bucket := ([1170, 208, 488], [[7, 7, 7, 3, 1, 1, 1, 1, 1]])

private theorem hs1060 : b1060.2.all (fun w => decide (numericShortKey w = b1060.1)) = true := by decide +kernel

private theorem baseline1060 : (mixedCheck b1060 || distinguishes numericPairs b1060) = true := by
  rw [show mixedCheck b1060 = true from (numericMixedCheck_eq b1060).symm.trans (by decide +kernel : numericMixedCheck b1060 = true), Bool.true_or]

private theorem pass1060 : (mixedCheck b1060 || distinguishes numericPairs b1060 || distinguishes (singletonReturnKey 10) b1060) = true := by
  rw [baseline1060, Bool.true_or]

def b1061 : Bucket := ([1171, 219, 547], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1061 : b1061.2.all (fun w => decide (numericShortKey w = b1061.1)) = true := by decide +kernel

private theorem baseline1061 : (mixedCheck b1061 || distinguishes numericPairs b1061) = true := by
  rw [show mixedCheck b1061 = true from (numericMixedCheck_eq b1061).symm.trans (by decide +kernel : numericMixedCheck b1061 = true), Bool.true_or]

private theorem pass1061 : (mixedCheck b1061 || distinguishes numericPairs b1061 || distinguishes (singletonReturnKey 10) b1061) = true := by
  rw [baseline1061, Bool.true_or]

def b1062 : Bucket := ([1171, 224, 539], [[9, 9, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1062 : b1062.2.all (fun w => decide (numericShortKey w = b1062.1)) = true := by decide +kernel

private theorem baseline1062 : (mixedCheck b1062 || distinguishes numericPairs b1062) = true := by
  rw [show mixedCheck b1062 = true from (numericMixedCheck_eq b1062).symm.trans (by decide +kernel : numericMixedCheck b1062 = true), Bool.true_or]

private theorem pass1062 : (mixedCheck b1062 || distinguishes numericPairs b1062 || distinguishes (singletonReturnKey 10) b1062) = true := by
  rw [baseline1062, Bool.true_or]

def b1063 : Bucket := ([1172, 223, 532], [[7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1063 : b1063.2.all (fun w => decide (numericShortKey w = b1063.1)) = true := by decide +kernel

private theorem baseline1063 : (mixedCheck b1063 || distinguishes numericPairs b1063) = true := by
  rw [show mixedCheck b1063 = true from (numericMixedCheck_eq b1063).symm.trans (by decide +kernel : numericMixedCheck b1063 = true), Bool.true_or]

private theorem pass1063 : (mixedCheck b1063 || distinguishes numericPairs b1063 || distinguishes (singletonReturnKey 10) b1063) = true := by
  rw [baseline1063, Bool.true_or]

def b1064 : Bucket := ([1173, 207, 484], [[5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs1064 : b1064.2.all (fun w => decide (numericShortKey w = b1064.1)) = true := by decide +kernel

private theorem baseline1064 : (mixedCheck b1064 || distinguishes numericPairs b1064) = true := by
  rw [show mixedCheck b1064 = true from (numericMixedCheck_eq b1064).symm.trans (by decide +kernel : numericMixedCheck b1064 = true), Bool.true_or]

private theorem pass1064 : (mixedCheck b1064 || distinguishes numericPairs b1064 || distinguishes (singletonReturnKey 10) b1064) = true := by
  rw [baseline1064, Bool.true_or]

def b1065 : Bucket := ([1173, 225, 543], [[8, 8, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1065 : b1065.2.all (fun w => decide (numericShortKey w = b1065.1)) = true := by decide +kernel

private theorem baseline1065 : (mixedCheck b1065 || distinguishes numericPairs b1065) = true := by
  rw [show mixedCheck b1065 = true from (numericMixedCheck_eq b1065).symm.trans (by decide +kernel : numericMixedCheck b1065 = true), Bool.true_or]

private theorem pass1065 : (mixedCheck b1065 || distinguishes numericPairs b1065 || distinguishes (singletonReturnKey 10) b1065) = true := by
  rw [baseline1065, Bool.true_or]

def b1066 : Bucket := ([1174, 205, 484], [[8, 4, 3, 3, 3, 3, 3, 2], [8, 8, 7, 2, 1, 1, 1, 1]])

private theorem hs1066 : b1066.2.all (fun w => decide (numericShortKey w = b1066.1)) = true := by decide +kernel

private theorem baseline1066 : (mixedCheck b1066 || distinguishes numericPairs b1066) = true := by
  rw [show mixedCheck b1066 = true from (numericMixedCheck_eq b1066).symm.trans (by decide +kernel : numericMixedCheck b1066 = true), Bool.true_or]

private theorem pass1066 : (mixedCheck b1066 || distinguishes numericPairs b1066 || distinguishes (singletonReturnKey 10) b1066) = true := by
  rw [baseline1066, Bool.true_or]

def b1067 : Bucket := ([1174, 222, 550], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1067 : b1067.2.all (fun w => decide (numericShortKey w = b1067.1)) = true := by decide +kernel

private theorem baseline1067 : (mixedCheck b1067 || distinguishes numericPairs b1067) = true := by
  rw [show mixedCheck b1067 = true from (numericMixedCheck_eq b1067).symm.trans (by decide +kernel : numericMixedCheck b1067 = true), Bool.true_or]

private theorem pass1067 : (mixedCheck b1067 || distinguishes numericPairs b1067 || distinguishes (singletonReturnKey 10) b1067) = true := by
  rw [baseline1067, Bool.true_or]

def b1068 : Bucket := ([1174, 224, 556], [[9, 8, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1068 : b1068.2.all (fun w => decide (numericShortKey w = b1068.1)) = true := by decide +kernel

private theorem baseline1068 : (mixedCheck b1068 || distinguishes numericPairs b1068) = true := by
  rw [show mixedCheck b1068 = true from (numericMixedCheck_eq b1068).symm.trans (by decide +kernel : numericMixedCheck b1068 = true), Bool.true_or]

private theorem pass1068 : (mixedCheck b1068 || distinguishes numericPairs b1068 || distinguishes (singletonReturnKey 10) b1068) = true := by
  rw [baseline1068, Bool.true_or]

def b1069 : Bucket := ([1175, 200, 457], [[6, 6, 5, 4, 3, 3, 2]])

private theorem hs1069 : b1069.2.all (fun w => decide (numericShortKey w = b1069.1)) = true := by decide +kernel

private theorem baseline1069 : (mixedCheck b1069 || distinguishes numericPairs b1069) = true := by
  rw [show mixedCheck b1069 = true from (numericMixedCheck_eq b1069).symm.trans (by decide +kernel : numericMixedCheck b1069 = true), Bool.true_or]

private theorem pass1069 : (mixedCheck b1069 || distinguishes numericPairs b1069 || distinguishes (singletonReturnKey 10) b1069) = true := by
  rw [baseline1069, Bool.true_or]

def b1070 : Bucket := ([1176, 207, 493], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1070 : b1070.2.all (fun w => decide (numericShortKey w = b1070.1)) = true := by decide +kernel

private theorem baseline1070 : (mixedCheck b1070 || distinguishes numericPairs b1070) = true := by
  rw [show mixedCheck b1070 = true from (numericMixedCheck_eq b1070).symm.trans (by decide +kernel : numericMixedCheck b1070 = true), Bool.true_or]

private theorem pass1070 : (mixedCheck b1070 || distinguishes numericPairs b1070 || distinguishes (singletonReturnKey 10) b1070) = true := by
  rw [baseline1070, Bool.true_or]

def b1071 : Bucket := ([1176, 226, 570], [[10, 3, 3, 3, 3, 3, 1, 1, 1, 1], [10, 6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1071 : b1071.2.all (fun w => decide (numericShortKey w = b1071.1)) = true := by decide +kernel

private theorem baseline1071 : (mixedCheck b1071 || distinguishes numericPairs b1071) = true := by
  rw [show mixedCheck b1071 = true from (numericMixedCheck_eq b1071).symm.trans (by decide +kernel : numericMixedCheck b1071 = true), Bool.true_or]

private theorem pass1071 : (mixedCheck b1071 || distinguishes numericPairs b1071 || distinguishes (singletonReturnKey 10) b1071) = true := by
  rw [baseline1071, Bool.true_or]

def b1072 : Bucket := ([1177, 220, 549], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1072 : b1072.2.all (fun w => decide (numericShortKey w = b1072.1)) = true := by decide +kernel

private theorem baseline1072 : (mixedCheck b1072 || distinguishes numericPairs b1072) = true := by
  rw [show mixedCheck b1072 = true from (numericMixedCheck_eq b1072).symm.trans (by decide +kernel : numericMixedCheck b1072 = true), Bool.true_or]

private theorem pass1072 : (mixedCheck b1072 || distinguishes numericPairs b1072 || distinguishes (singletonReturnKey 10) b1072) = true := by
  rw [baseline1072, Bool.true_or]

def b1073 : Bucket := ([1177, 225, 562], [[8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1073 : b1073.2.all (fun w => decide (numericShortKey w = b1073.1)) = true := by decide +kernel

private theorem baseline1073 : (mixedCheck b1073 || distinguishes numericPairs b1073) = true := by
  rw [show mixedCheck b1073 = true from (numericMixedCheck_eq b1073).symm.trans (by decide +kernel : numericMixedCheck b1073 = true), Bool.true_or]

private theorem pass1073 : (mixedCheck b1073 || distinguishes numericPairs b1073 || distinguishes (singletonReturnKey 10) b1073) = true := by
  rw [baseline1073, Bool.true_or]

def b1074 : Bucket := ([1178, 212, 491], [[5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1074 : b1074.2.all (fun w => decide (numericShortKey w = b1074.1)) = true := by decide +kernel

private theorem baseline1074 : (mixedCheck b1074 || distinguishes numericPairs b1074) = true := by
  rw [show mixedCheck b1074 = true from (numericMixedCheck_eq b1074).symm.trans (by decide +kernel : numericMixedCheck b1074 = true), Bool.true_or]

private theorem pass1074 : (mixedCheck b1074 || distinguishes numericPairs b1074 || distinguishes (singletonReturnKey 10) b1074) = true := by
  rw [baseline1074, Bool.true_or]

def b1075 : Bucket := ([1179, 204, 476], [[6, 6, 6, 5, 2, 1, 1, 1, 1]])

private theorem hs1075 : b1075.2.all (fun w => decide (numericShortKey w = b1075.1)) = true := by decide +kernel

private theorem baseline1075 : (mixedCheck b1075 || distinguishes numericPairs b1075) = true := by
  rw [show mixedCheck b1075 = true from (numericMixedCheck_eq b1075).symm.trans (by decide +kernel : numericMixedCheck b1075 = true), Bool.true_or]

private theorem pass1075 : (mixedCheck b1075 || distinguishes numericPairs b1075 || distinguishes (singletonReturnKey 10) b1075) = true := by
  rw [baseline1075, Bool.true_or]

def b1076 : Bucket := ([1181, 217, 511], [[6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1076 : b1076.2.all (fun w => decide (numericShortKey w = b1076.1)) = true := by decide +kernel

private theorem baseline1076 : (mixedCheck b1076 || distinguishes numericPairs b1076) = true := by
  rw [show mixedCheck b1076 = true from (numericMixedCheck_eq b1076).symm.trans (by decide +kernel : numericMixedCheck b1076 = true), Bool.true_or]

private theorem pass1076 : (mixedCheck b1076 || distinguishes numericPairs b1076 || distinguishes (singletonReturnKey 10) b1076) = true := by
  rw [baseline1076, Bool.true_or]

def b1077 : Bucket := ([1181, 221, 538], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1077 : b1077.2.all (fun w => decide (numericShortKey w = b1077.1)) = true := by decide +kernel

private theorem baseline1077 : (mixedCheck b1077 || distinguishes numericPairs b1077) = true := by
  rw [show mixedCheck b1077 = true from (numericMixedCheck_eq b1077).symm.trans (by decide +kernel : numericMixedCheck b1077 = true), Bool.true_or]

private theorem pass1077 : (mixedCheck b1077 || distinguishes numericPairs b1077 || distinguishes (singletonReturnKey 10) b1077) = true := by
  rw [baseline1077, Bool.true_or]

def b1078 : Bucket := ([1182, 207, 496], [[5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1078 : b1078.2.all (fun w => decide (numericShortKey w = b1078.1)) = true := by decide +kernel

private theorem baseline1078 : (mixedCheck b1078 || distinguishes numericPairs b1078) = true := by
  rw [show mixedCheck b1078 = true from (numericMixedCheck_eq b1078).symm.trans (by decide +kernel : numericMixedCheck b1078 = true), Bool.true_or]

private theorem pass1078 : (mixedCheck b1078 || distinguishes numericPairs b1078 || distinguishes (singletonReturnKey 10) b1078) = true := by
  rw [baseline1078, Bool.true_or]

def b1079 : Bucket := ([1182, 212, 500], [[5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1079 : b1079.2.all (fun w => decide (numericShortKey w = b1079.1)) = true := by decide +kernel

private theorem baseline1079 : (mixedCheck b1079 || distinguishes numericPairs b1079) = true := by
  rw [show mixedCheck b1079 = true from (numericMixedCheck_eq b1079).symm.trans (by decide +kernel : numericMixedCheck b1079 = true), Bool.true_or]

private theorem pass1079 : (mixedCheck b1079 || distinguishes numericPairs b1079 || distinguishes (singletonReturnKey 10) b1079) = true := by
  rw [baseline1079, Bool.true_or]

def b1080 : Bucket := ([1182, 223, 528], [[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1080 : b1080.2.all (fun w => decide (numericShortKey w = b1080.1)) = true := by decide +kernel

private theorem baseline1080 : (mixedCheck b1080 || distinguishes numericPairs b1080) = true := by
  rw [show mixedCheck b1080 = true from (numericMixedCheck_eq b1080).symm.trans (by decide +kernel : numericMixedCheck b1080 = true), Bool.true_or]

private theorem pass1080 : (mixedCheck b1080 || distinguishes numericPairs b1080 || distinguishes (singletonReturnKey 10) b1080) = true := by
  rw [baseline1080, Bool.true_or]

def b1081 : Bucket := ([1182, 234, 598], [[11, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], [11, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1081 : b1081.2.all (fun w => decide (numericShortKey w = b1081.1)) = true := by decide +kernel

private theorem baseline1081 : (mixedCheck b1081 || distinguishes numericPairs b1081) = true := by
  rw [show mixedCheck b1081 = true from (numericMixedCheck_eq b1081).symm.trans (by decide +kernel : numericMixedCheck b1081 = true), Bool.true_or]

private theorem pass1081 : (mixedCheck b1081 || distinguishes numericPairs b1081 || distinguishes (singletonReturnKey 10) b1081) = true := by
  rw [baseline1081, Bool.true_or]

def b1082 : Bucket := ([1183, 207, 493], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1082 : b1082.2.all (fun w => decide (numericShortKey w = b1082.1)) = true := by decide +kernel

private theorem baseline1082 : (mixedCheck b1082 || distinguishes numericPairs b1082) = true := by
  rw [show mixedCheck b1082 = true from (numericMixedCheck_eq b1082).symm.trans (by decide +kernel : numericMixedCheck b1082 = true), Bool.true_or]

private theorem pass1082 : (mixedCheck b1082 || distinguishes numericPairs b1082 || distinguishes (singletonReturnKey 10) b1082) = true := by
  rw [baseline1082, Bool.true_or]

def b1083 : Bucket := ([1183, 219, 506], [[6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1083 : b1083.2.all (fun w => decide (numericShortKey w = b1083.1)) = true := by decide +kernel

private theorem baseline1083 : (mixedCheck b1083 || distinguishes numericPairs b1083) = true := by
  rw [show mixedCheck b1083 = true from (numericMixedCheck_eq b1083).symm.trans (by decide +kernel : numericMixedCheck b1083 = true), Bool.true_or]

private theorem pass1083 : (mixedCheck b1083 || distinguishes numericPairs b1083 || distinguishes (singletonReturnKey 10) b1083) = true := by
  rw [baseline1083, Bool.true_or]

def b1084 : Bucket := ([1183, 233, 598], [[10, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1084 : b1084.2.all (fun w => decide (numericShortKey w = b1084.1)) = true := by decide +kernel

private theorem baseline1084 : (mixedCheck b1084 || distinguishes numericPairs b1084) = true := by
  rw [show mixedCheck b1084 = true from (numericMixedCheck_eq b1084).symm.trans (by decide +kernel : numericMixedCheck b1084 = true), Bool.true_or]

private theorem pass1084 : (mixedCheck b1084 || distinguishes numericPairs b1084 || distinguishes (singletonReturnKey 10) b1084) = true := by
  rw [baseline1084, Bool.true_or]

def b1085 : Bucket := ([1185, 205, 485], [[5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1085 : b1085.2.all (fun w => decide (numericShortKey w = b1085.1)) = true := by decide +kernel

private theorem baseline1085 : (mixedCheck b1085 || distinguishes numericPairs b1085) = true := by
  rw [show mixedCheck b1085 = true from (numericMixedCheck_eq b1085).symm.trans (by decide +kernel : numericMixedCheck b1085 = true), Bool.true_or]

private theorem pass1085 : (mixedCheck b1085 || distinguishes numericPairs b1085 || distinguishes (singletonReturnKey 10) b1085) = true := by
  rw [baseline1085, Bool.true_or]

def b1086 : Bucket := ([1185, 215, 540], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1086 : b1086.2.all (fun w => decide (numericShortKey w = b1086.1)) = true := by decide +kernel

private theorem baseline1086 : (mixedCheck b1086 || distinguishes numericPairs b1086) = true := by
  rw [show mixedCheck b1086 = true from (numericMixedCheck_eq b1086).symm.trans (by decide +kernel : numericMixedCheck b1086 = true), Bool.true_or]

private theorem pass1086 : (mixedCheck b1086 || distinguishes numericPairs b1086 || distinguishes (singletonReturnKey 10) b1086) = true := by
  rw [baseline1086, Bool.true_or]

def b1087 : Bucket := ([1185, 221, 550], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1087 : b1087.2.all (fun w => decide (numericShortKey w = b1087.1)) = true := by decide +kernel

private theorem baseline1087 : (mixedCheck b1087 || distinguishes numericPairs b1087) = true := by
  rw [show mixedCheck b1087 = true from (numericMixedCheck_eq b1087).symm.trans (by decide +kernel : numericMixedCheck b1087 = true), Bool.true_or]

private theorem pass1087 : (mixedCheck b1087 || distinguishes numericPairs b1087 || distinguishes (singletonReturnKey 10) b1087) = true := by
  rw [baseline1087, Bool.true_or]

def chunk16 : List Bucket := [b1024, b1025, b1026, b1027, b1028, b1029, b1030, b1031, b1032, b1033, b1034, b1035, b1036, b1037, b1038, b1039, b1040, b1041, b1042, b1043, b1044, b1045, b1046, b1047, b1048, b1049, b1050, b1051, b1052, b1053, b1054, b1055, b1056, b1057, b1058, b1059, b1060, b1061, b1062, b1063, b1064, b1065, b1066, b1067, b1068, b1069, b1070, b1071, b1072, b1073, b1074, b1075, b1076, b1077, b1078, b1079, b1080, b1081, b1082, b1083, b1084, b1085, b1086, b1087]

theorem chunk16_checks : chunk16.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, Bool.true_and, pass1024, pass1025, pass1026, pass1027, pass1028, pass1029, pass1030, pass1031, pass1032, pass1033, pass1034, pass1035, pass1036, pass1037, pass1038, pass1039, pass1040, pass1041, pass1042, pass1043, pass1044, pass1045, pass1046, pass1047, pass1048, pass1049, pass1050, pass1051, pass1052, pass1053, pass1054, pass1055, pass1056, pass1057, pass1058, pass1059, pass1060, pass1061, pass1062, pass1063, pass1064, pass1065, pass1066, pass1067, pass1068, pass1069, pass1070, pass1071, pass1072, pass1073, pass1074, pass1075, pass1076, pass1077, pass1078, pass1079, pass1080, pass1081, pass1082, pass1083, pass1084, pass1085, pass1086, pass1087]

theorem chunk16_keys : chunk16.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, Bool.true_and, hs1024, hs1025, hs1026, hs1027, hs1028, hs1029, hs1030, hs1031, hs1032, hs1033, hs1034, hs1035, hs1036, hs1037, hs1038, hs1039, hs1040, hs1041, hs1042, hs1043, hs1044, hs1045, hs1046, hs1047, hs1048, hs1049, hs1050, hs1051, hs1052, hs1053, hs1054, hs1055, hs1056, hs1057, hs1058, hs1059, hs1060, hs1061, hs1062, hs1063, hs1064, hs1065, hs1066, hs1067, hs1068, hs1069, hs1070, hs1071, hs1072, hs1073, hs1074, hs1075, hs1076, hs1077, hs1078, hs1079, hs1080, hs1081, hs1082, hs1083, hs1084, hs1085, hs1086, hs1087]

end AllDiagrams.NumericCompact29
