import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1024 : Bucket := ([1721, 322, 848], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1024 : b1024.2.all (fun w => decide (numericShortKey w = b1024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1024 : (mixedCheck b1024 || distinguishes numericPairs b1024) = true := by
  rw [show mixedCheck b1024 = true from (numericMixedCheck_eq b1024).symm.trans (by decide +kernel : numericMixedCheck b1024 = true), Bool.true_or]

private theorem pass1024 : (mixedCheck b1024 || distinguishes numericPairs b1024 || distinguishes (singletonReturnSignature [32]) b1024) = true := by
  rw [baseline1024, Bool.true_or]

def b1025 : Bucket := ([1722, 319, 815], [[4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1025 : b1025.2.all (fun w => decide (numericShortKey w = b1025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1025 : (mixedCheck b1025 || distinguishes numericPairs b1025) = true := by
  rw [show mixedCheck b1025 = true from (numericMixedCheck_eq b1025).symm.trans (by decide +kernel : numericMixedCheck b1025 = true), Bool.true_or]

private theorem pass1025 : (mixedCheck b1025 || distinguishes numericPairs b1025 || distinguishes (singletonReturnSignature [32]) b1025) = true := by
  rw [baseline1025, Bool.true_or]

def b1026 : Bucket := ([1722, 331, 833], [[4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1026 : b1026.2.all (fun w => decide (numericShortKey w = b1026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1026 : (mixedCheck b1026 || distinguishes numericPairs b1026) = true := by
  rw [show mixedCheck b1026 = true from (numericMixedCheck_eq b1026).symm.trans (by decide +kernel : numericMixedCheck b1026 = true), Bool.true_or]

private theorem pass1026 : (mixedCheck b1026 || distinguishes numericPairs b1026 || distinguishes (singletonReturnSignature [32]) b1026) = true := by
  rw [baseline1026, Bool.true_or]

def b1027 : Bucket := ([1722, 344, 782], [[6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1027 : b1027.2.all (fun w => decide (numericShortKey w = b1027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1027 : (mixedCheck b1027 || distinguishes numericPairs b1027) = true := by
  rw [show mixedCheck b1027 = true from (numericMixedCheck_eq b1027).symm.trans (by decide +kernel : numericMixedCheck b1027 = true), Bool.true_or]

private theorem pass1027 : (mixedCheck b1027 || distinguishes numericPairs b1027 || distinguishes (singletonReturnSignature [32]) b1027) = true := by
  rw [baseline1027, Bool.true_or]

def b1028 : Bucket := ([1723, 312, 803], [[4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1028 : b1028.2.all (fun w => decide (numericShortKey w = b1028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1028 : (mixedCheck b1028 || distinguishes numericPairs b1028) = true := by
  rw [show mixedCheck b1028 = true from (numericMixedCheck_eq b1028).symm.trans (by decide +kernel : numericMixedCheck b1028 = true), Bool.true_or]

private theorem pass1028 : (mixedCheck b1028 || distinguishes numericPairs b1028 || distinguishes (singletonReturnSignature [32]) b1028) = true := by
  rw [baseline1028, Bool.true_or]

def b1029 : Bucket := ([1725, 328, 834], [[4, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1029 : b1029.2.all (fun w => decide (numericShortKey w = b1029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1029 : (mixedCheck b1029 || distinguishes numericPairs b1029) = true := by
  rw [show mixedCheck b1029 = true from (numericMixedCheck_eq b1029).symm.trans (by decide +kernel : numericMixedCheck b1029 = true), Bool.true_or]

private theorem pass1029 : (mixedCheck b1029 || distinguishes numericPairs b1029 || distinguishes (singletonReturnSignature [32]) b1029) = true := by
  rw [baseline1029, Bool.true_or]

def b1030 : Bucket := ([1725, 351, 904], [[11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1030 : b1030.2.all (fun w => decide (numericShortKey w = b1030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1030 : (mixedCheck b1030 || distinguishes numericPairs b1030) = true := by
  rw [show mixedCheck b1030 = true from (numericMixedCheck_eq b1030).symm.trans (by decide +kernel : numericMixedCheck b1030 = true), Bool.true_or]

private theorem pass1030 : (mixedCheck b1030 || distinguishes numericPairs b1030 || distinguishes (singletonReturnSignature [32]) b1030) = true := by
  rw [baseline1030, Bool.true_or]

def b1031 : Bucket := ([1725, 357, 875], [[8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1031 : b1031.2.all (fun w => decide (numericShortKey w = b1031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1031 : (mixedCheck b1031 || distinguishes numericPairs b1031) = true := by
  rw [show mixedCheck b1031 = true from (numericMixedCheck_eq b1031).symm.trans (by decide +kernel : numericMixedCheck b1031 = true), Bool.true_or]

private theorem pass1031 : (mixedCheck b1031 || distinguishes numericPairs b1031 || distinguishes (singletonReturnSignature [32]) b1031) = true := by
  rw [baseline1031, Bool.true_or]

def b1032 : Bucket := ([1727, 325, 824], [[6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1032 : b1032.2.all (fun w => decide (numericShortKey w = b1032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1032 : (mixedCheck b1032 || distinguishes numericPairs b1032) = true := by
  rw [show mixedCheck b1032 = true from (numericMixedCheck_eq b1032).symm.trans (by decide +kernel : numericMixedCheck b1032 = true), Bool.true_or]

private theorem pass1032 : (mixedCheck b1032 || distinguishes numericPairs b1032 || distinguishes (singletonReturnSignature [32]) b1032) = true := by
  rw [baseline1032, Bool.true_or]

def b1033 : Bucket := ([1728, 307, 791], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1033 : b1033.2.all (fun w => decide (numericShortKey w = b1033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1033 : (mixedCheck b1033 || distinguishes numericPairs b1033) = true := by
  rw [show mixedCheck b1033 = true from (numericMixedCheck_eq b1033).symm.trans (by decide +kernel : numericMixedCheck b1033 = true), Bool.true_or]

private theorem pass1033 : (mixedCheck b1033 || distinguishes numericPairs b1033 || distinguishes (singletonReturnSignature [32]) b1033) = true := by
  rw [baseline1033, Bool.true_or]

def b1034 : Bucket := ([1728, 312, 772], [[5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1034 : b1034.2.all (fun w => decide (numericShortKey w = b1034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1034 : (mixedCheck b1034 || distinguishes numericPairs b1034) = true := by
  rw [show mixedCheck b1034 = true from (numericMixedCheck_eq b1034).symm.trans (by decide +kernel : numericMixedCheck b1034 = true), Bool.true_or]

private theorem pass1034 : (mixedCheck b1034 || distinguishes numericPairs b1034 || distinguishes (singletonReturnSignature [32]) b1034) = true := by
  rw [baseline1034, Bool.true_or]

def b1035 : Bucket := ([1729, 307, 814], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1035 : b1035.2.all (fun w => decide (numericShortKey w = b1035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1035 : (mixedCheck b1035 || distinguishes numericPairs b1035) = true := by
  rw [show mixedCheck b1035 = true from (numericMixedCheck_eq b1035).symm.trans (by decide +kernel : numericMixedCheck b1035 = true), Bool.true_or]

private theorem pass1035 : (mixedCheck b1035 || distinguishes numericPairs b1035 || distinguishes (singletonReturnSignature [32]) b1035) = true := by
  rw [baseline1035, Bool.true_or]

def b1036 : Bucket := ([1729, 336, 850], [[4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1036 : b1036.2.all (fun w => decide (numericShortKey w = b1036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1036 : (mixedCheck b1036 || distinguishes numericPairs b1036) = true := by
  rw [show mixedCheck b1036 = true from (numericMixedCheck_eq b1036).symm.trans (by decide +kernel : numericMixedCheck b1036 = true), Bool.true_or]

private theorem pass1036 : (mixedCheck b1036 || distinguishes numericPairs b1036 || distinguishes (singletonReturnSignature [32]) b1036) = true := by
  rw [baseline1036, Bool.true_or]

def b1037 : Bucket := ([1730, 291, 711], [[5, 5, 5, 4, 4, 4, 4, 3, 3]])

private theorem hs1037 : b1037.2.all (fun w => decide (numericShortKey w = b1037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1037 : (mixedCheck b1037 || distinguishes numericPairs b1037) = true := by
  rw [show mixedCheck b1037 = true from (numericMixedCheck_eq b1037).symm.trans (by decide +kernel : numericMixedCheck b1037 = true), Bool.true_or]

private theorem pass1037 : (mixedCheck b1037 || distinguishes numericPairs b1037 || distinguishes (singletonReturnSignature [32]) b1037) = true := by
  rw [baseline1037, Bool.true_or]

def b1038 : Bucket := ([1731, 365, 880], [[10, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1038 : b1038.2.all (fun w => decide (numericShortKey w = b1038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1038 : (mixedCheck b1038 || distinguishes numericPairs b1038) = true := by
  rw [show mixedCheck b1038 = true from (numericMixedCheck_eq b1038).symm.trans (by decide +kernel : numericMixedCheck b1038 = true), Bool.true_or]

private theorem pass1038 : (mixedCheck b1038 || distinguishes numericPairs b1038 || distinguishes (singletonReturnSignature [32]) b1038) = true := by
  rw [baseline1038, Bool.true_or]

def b1039 : Bucket := ([1732, 331, 899], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1039 : b1039.2.all (fun w => decide (numericShortKey w = b1039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1039 : (mixedCheck b1039 || distinguishes numericPairs b1039) = true := by
  rw [show mixedCheck b1039 = true from (numericMixedCheck_eq b1039).symm.trans (by decide +kernel : numericMixedCheck b1039 = true), Bool.true_or]

private theorem pass1039 : (mixedCheck b1039 || distinguishes numericPairs b1039 || distinguishes (singletonReturnSignature [32]) b1039) = true := by
  rw [baseline1039, Bool.true_or]

def b1040 : Bucket := ([1732, 358, 886], [[10, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1040 : b1040.2.all (fun w => decide (numericShortKey w = b1040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1040 : (mixedCheck b1040 || distinguishes numericPairs b1040) = true := by
  rw [show mixedCheck b1040 = true from (numericMixedCheck_eq b1040).symm.trans (by decide +kernel : numericMixedCheck b1040 = true), Bool.true_or]

private theorem pass1040 : (mixedCheck b1040 || distinguishes numericPairs b1040 || distinguishes (singletonReturnSignature [32]) b1040) = true := by
  rw [baseline1040, Bool.true_or]

def b1041 : Bucket := ([1734, 291, 708], [[5, 5, 5, 5, 5, 4, 4, 3, 1]])

private theorem hs1041 : b1041.2.all (fun w => decide (numericShortKey w = b1041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1041 : (mixedCheck b1041 || distinguishes numericPairs b1041) = true := by
  rw [show mixedCheck b1041 = true from (numericMixedCheck_eq b1041).symm.trans (by decide +kernel : numericMixedCheck b1041 = true), Bool.true_or]

private theorem pass1041 : (mixedCheck b1041 || distinguishes numericPairs b1041 || distinguishes (singletonReturnSignature [32]) b1041) = true := by
  rw [baseline1041, Bool.true_or]

def b1042 : Bucket := ([1734, 321, 835], [[7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1042 : b1042.2.all (fun w => decide (numericShortKey w = b1042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1042 : (mixedCheck b1042 || distinguishes numericPairs b1042) = true := by
  rw [show mixedCheck b1042 = true from (numericMixedCheck_eq b1042).symm.trans (by decide +kernel : numericMixedCheck b1042 = true), Bool.true_or]

private theorem pass1042 : (mixedCheck b1042 || distinguishes numericPairs b1042 || distinguishes (singletonReturnSignature [32]) b1042) = true := by
  rw [baseline1042, Bool.true_or]

def b1043 : Bucket := ([1734, 352, 904], [[11, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1043 : b1043.2.all (fun w => decide (numericShortKey w = b1043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1043 : (mixedCheck b1043 || distinguishes numericPairs b1043) = true := by
  rw [show mixedCheck b1043 = true from (numericMixedCheck_eq b1043).symm.trans (by decide +kernel : numericMixedCheck b1043 = true), Bool.true_or]

private theorem pass1043 : (mixedCheck b1043 || distinguishes numericPairs b1043 || distinguishes (singletonReturnSignature [32]) b1043) = true := by
  rw [baseline1043, Bool.true_or]

def b1044 : Bucket := ([1735, 287, 707], [[5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1044 : b1044.2.all (fun w => decide (numericShortKey w = b1044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1044 : (mixedCheck b1044 || distinguishes numericPairs b1044) = true := by
  rw [show mixedCheck b1044 = true from (numericMixedCheck_eq b1044).symm.trans (by decide +kernel : numericMixedCheck b1044 = true), Bool.true_or]

private theorem pass1044 : (mixedCheck b1044 || distinguishes numericPairs b1044 || distinguishes (singletonReturnSignature [32]) b1044) = true := by
  rw [baseline1044, Bool.true_or]

def b1045 : Bucket := ([1735, 311, 814], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1045 : b1045.2.all (fun w => decide (numericShortKey w = b1045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1045 : (mixedCheck b1045 || distinguishes numericPairs b1045) = true := by
  rw [show mixedCheck b1045 = true from (numericMixedCheck_eq b1045).symm.trans (by decide +kernel : numericMixedCheck b1045 = true), Bool.true_or]

private theorem pass1045 : (mixedCheck b1045 || distinguishes numericPairs b1045 || distinguishes (singletonReturnSignature [32]) b1045) = true := by
  rw [baseline1045, Bool.true_or]

def b1046 : Bucket := ([1735, 315, 842], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1046 : b1046.2.all (fun w => decide (numericShortKey w = b1046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1046 : (mixedCheck b1046 || distinguishes numericPairs b1046) = true := by
  rw [show mixedCheck b1046 = true from (numericMixedCheck_eq b1046).symm.trans (by decide +kernel : numericMixedCheck b1046 = true), Bool.true_or]

private theorem pass1046 : (mixedCheck b1046 || distinguishes numericPairs b1046 || distinguishes (singletonReturnSignature [32]) b1046) = true := by
  rw [baseline1046, Bool.true_or]

def b1047 : Bucket := ([1735, 323, 801], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1047 : b1047.2.all (fun w => decide (numericShortKey w = b1047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1047 : (mixedCheck b1047 || distinguishes numericPairs b1047) = true := by
  rw [show mixedCheck b1047 = true from (numericMixedCheck_eq b1047).symm.trans (by decide +kernel : numericMixedCheck b1047 = true), Bool.true_or]

private theorem pass1047 : (mixedCheck b1047 || distinguishes numericPairs b1047 || distinguishes (singletonReturnSignature [32]) b1047) = true := by
  rw [baseline1047, Bool.true_or]

def b1048 : Bucket := ([1735, 323, 849], [[6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1048 : b1048.2.all (fun w => decide (numericShortKey w = b1048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1048 : (mixedCheck b1048 || distinguishes numericPairs b1048) = true := by
  rw [show mixedCheck b1048 = true from (numericMixedCheck_eq b1048).symm.trans (by decide +kernel : numericMixedCheck b1048 = true), Bool.true_or]

private theorem pass1048 : (mixedCheck b1048 || distinguishes numericPairs b1048 || distinguishes (singletonReturnSignature [32]) b1048) = true := by
  rw [baseline1048, Bool.true_or]

def b1049 : Bucket := ([1735, 361, 904], [[12, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1049 : b1049.2.all (fun w => decide (numericShortKey w = b1049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1049 : (mixedCheck b1049 || distinguishes numericPairs b1049) = true := by
  rw [show mixedCheck b1049 = true from (numericMixedCheck_eq b1049).symm.trans (by decide +kernel : numericMixedCheck b1049 = true), Bool.true_or]

private theorem pass1049 : (mixedCheck b1049 || distinguishes numericPairs b1049 || distinguishes (singletonReturnSignature [32]) b1049) = true := by
  rw [baseline1049, Bool.true_or]

def b1050 : Bucket := ([1736, 298, 714], [[5, 5, 5, 5, 5, 3, 3, 3, 3]])

private theorem hs1050 : b1050.2.all (fun w => decide (numericShortKey w = b1050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1050 : (mixedCheck b1050 || distinguishes numericPairs b1050) = true := by
  rw [show mixedCheck b1050 = true from (numericMixedCheck_eq b1050).symm.trans (by decide +kernel : numericMixedCheck b1050 = true), Bool.true_or]

private theorem pass1050 : (mixedCheck b1050 || distinguishes numericPairs b1050 || distinguishes (singletonReturnSignature [32]) b1050) = true := by
  rw [baseline1050, Bool.true_or]

def b1051 : Bucket := ([1736, 330, 900], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1051 : b1051.2.all (fun w => decide (numericShortKey w = b1051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1051 : (mixedCheck b1051 || distinguishes numericPairs b1051) = true := by
  rw [show mixedCheck b1051 = true from (numericMixedCheck_eq b1051).symm.trans (by decide +kernel : numericMixedCheck b1051 = true), Bool.true_or]

private theorem pass1051 : (mixedCheck b1051 || distinguishes numericPairs b1051 || distinguishes (singletonReturnSignature [32]) b1051) = true := by
  rw [baseline1051, Bool.true_or]

def b1052 : Bucket := ([1737, 318, 822], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1052 : b1052.2.all (fun w => decide (numericShortKey w = b1052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1052 : (mixedCheck b1052 || distinguishes numericPairs b1052) = true := by
  rw [show mixedCheck b1052 = true from (numericMixedCheck_eq b1052).symm.trans (by decide +kernel : numericMixedCheck b1052 = true), Bool.true_or]

private theorem pass1052 : (mixedCheck b1052 || distinguishes numericPairs b1052 || distinguishes (singletonReturnSignature [32]) b1052) = true := by
  rw [baseline1052, Bool.true_or]

def b1053 : Bucket := ([1740, 332, 786], [[6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1053 : b1053.2.all (fun w => decide (numericShortKey w = b1053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1053 : (mixedCheck b1053 || distinguishes numericPairs b1053) = true := by
  rw [show mixedCheck b1053 = true from (numericMixedCheck_eq b1053).symm.trans (by decide +kernel : numericMixedCheck b1053 = true), Bool.true_or]

private theorem pass1053 : (mixedCheck b1053 || distinguishes numericPairs b1053 || distinguishes (singletonReturnSignature [32]) b1053) = true := by
  rw [baseline1053, Bool.true_or]

def b1054 : Bucket := ([1741, 326, 837], [[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1054 : b1054.2.all (fun w => decide (numericShortKey w = b1054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1054 : (mixedCheck b1054 || distinguishes numericPairs b1054) = true := by
  rw [show mixedCheck b1054 = true from (numericMixedCheck_eq b1054).symm.trans (by decide +kernel : numericMixedCheck b1054 = true), Bool.true_or]

private theorem pass1054 : (mixedCheck b1054 || distinguishes numericPairs b1054 || distinguishes (singletonReturnSignature [32]) b1054) = true := by
  rw [baseline1054, Bool.true_or]

def b1055 : Bucket := ([1743, 341, 857], [[10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1055 : b1055.2.all (fun w => decide (numericShortKey w = b1055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1055 : (mixedCheck b1055 || distinguishes numericPairs b1055) = true := by
  rw [show mixedCheck b1055 = true from (numericMixedCheck_eq b1055).symm.trans (by decide +kernel : numericMixedCheck b1055 = true), Bool.true_or]

private theorem pass1055 : (mixedCheck b1055 || distinguishes numericPairs b1055 || distinguishes (singletonReturnSignature [32]) b1055) = true := by
  rw [baseline1055, Bool.true_or]

def b1056 : Bucket := ([1744, 322, 838], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1056 : b1056.2.all (fun w => decide (numericShortKey w = b1056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1056 : (mixedCheck b1056 || distinguishes numericPairs b1056) = true := by
  rw [show mixedCheck b1056 = true from (numericMixedCheck_eq b1056).symm.trans (by decide +kernel : numericMixedCheck b1056 = true), Bool.true_or]

private theorem pass1056 : (mixedCheck b1056 || distinguishes numericPairs b1056 || distinguishes (singletonReturnSignature [32]) b1056) = true := by
  rw [baseline1056, Bool.true_or]

def b1057 : Bucket := ([1745, 310, 804], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1057 : b1057.2.all (fun w => decide (numericShortKey w = b1057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1057 : (mixedCheck b1057 || distinguishes numericPairs b1057) = true := by
  rw [show mixedCheck b1057 = true from (numericMixedCheck_eq b1057).symm.trans (by decide +kernel : numericMixedCheck b1057 = true), Bool.true_or]

private theorem pass1057 : (mixedCheck b1057 || distinguishes numericPairs b1057 || distinguishes (singletonReturnSignature [32]) b1057) = true := by
  rw [baseline1057, Bool.true_or]

def b1058 : Bucket := ([1745, 315, 815], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1058 : b1058.2.all (fun w => decide (numericShortKey w = b1058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1058 : (mixedCheck b1058 || distinguishes numericPairs b1058) = true := by
  rw [show mixedCheck b1058 = true from (numericMixedCheck_eq b1058).symm.trans (by decide +kernel : numericMixedCheck b1058 = true), Bool.true_or]

private theorem pass1058 : (mixedCheck b1058 || distinguishes numericPairs b1058 || distinguishes (singletonReturnSignature [32]) b1058) = true := by
  rw [baseline1058, Bool.true_or]

def b1059 : Bucket := ([1745, 321, 826], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1059 : b1059.2.all (fun w => decide (numericShortKey w = b1059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1059 : (mixedCheck b1059 || distinguishes numericPairs b1059) = true := by
  rw [show mixedCheck b1059 = true from (numericMixedCheck_eq b1059).symm.trans (by decide +kernel : numericMixedCheck b1059 = true), Bool.true_or]

private theorem pass1059 : (mixedCheck b1059 || distinguishes numericPairs b1059 || distinguishes (singletonReturnSignature [32]) b1059) = true := by
  rw [baseline1059, Bool.true_or]

def b1060 : Bucket := ([1747, 329, 865], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1060 : b1060.2.all (fun w => decide (numericShortKey w = b1060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1060 : (mixedCheck b1060 || distinguishes numericPairs b1060) = true := by
  rw [show mixedCheck b1060 = true from (numericMixedCheck_eq b1060).symm.trans (by decide +kernel : numericMixedCheck b1060 = true), Bool.true_or]

private theorem pass1060 : (mixedCheck b1060 || distinguishes numericPairs b1060 || distinguishes (singletonReturnSignature [32]) b1060) = true := by
  rw [baseline1060, Bool.true_or]

def b1061 : Bucket := ([1750, 308, 800], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1061 : b1061.2.all (fun w => decide (numericShortKey w = b1061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1061 : (mixedCheck b1061 || distinguishes numericPairs b1061) = true := by
  rw [show mixedCheck b1061 = true from (numericMixedCheck_eq b1061).symm.trans (by decide +kernel : numericMixedCheck b1061 = true), Bool.true_or]

private theorem pass1061 : (mixedCheck b1061 || distinguishes numericPairs b1061 || distinguishes (singletonReturnSignature [32]) b1061) = true := by
  rw [baseline1061, Bool.true_or]

def b1062 : Bucket := ([1755, 318, 834], [[4, 4, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1062 : b1062.2.all (fun w => decide (numericShortKey w = b1062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1062 : (mixedCheck b1062 || distinguishes numericPairs b1062) = true := by
  rw [show mixedCheck b1062 = true from (numericMixedCheck_eq b1062).symm.trans (by decide +kernel : numericMixedCheck b1062 = true), Bool.true_or]

private theorem pass1062 : (mixedCheck b1062 || distinguishes numericPairs b1062 || distinguishes (singletonReturnSignature [32]) b1062) = true := by
  rw [baseline1062, Bool.true_or]

def b1063 : Bucket := ([1755, 327, 867], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1063 : b1063.2.all (fun w => decide (numericShortKey w = b1063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1063 : (mixedCheck b1063 || distinguishes numericPairs b1063) = true := by
  rw [show mixedCheck b1063 = true from (numericMixedCheck_eq b1063).symm.trans (by decide +kernel : numericMixedCheck b1063 = true), Bool.true_or]

private theorem pass1063 : (mixedCheck b1063 || distinguishes numericPairs b1063 || distinguishes (singletonReturnSignature [32]) b1063) = true := by
  rw [baseline1063, Bool.true_or]

def b1064 : Bucket := ([1755, 363, 895], [[10, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1064 : b1064.2.all (fun w => decide (numericShortKey w = b1064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1064 : (mixedCheck b1064 || distinguishes numericPairs b1064) = true := by
  rw [show mixedCheck b1064 = true from (numericMixedCheck_eq b1064).symm.trans (by decide +kernel : numericMixedCheck b1064 = true), Bool.true_or]

private theorem pass1064 : (mixedCheck b1064 || distinguishes numericPairs b1064 || distinguishes (singletonReturnSignature [32]) b1064) = true := by
  rw [baseline1064, Bool.true_or]

def b1065 : Bucket := ([1758, 320, 826], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1065 : b1065.2.all (fun w => decide (numericShortKey w = b1065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1065 : (mixedCheck b1065 || distinguishes numericPairs b1065) = true := by
  rw [show mixedCheck b1065 = true from (numericMixedCheck_eq b1065).symm.trans (by decide +kernel : numericMixedCheck b1065 = true), Bool.true_or]

private theorem pass1065 : (mixedCheck b1065 || distinguishes numericPairs b1065 || distinguishes (singletonReturnSignature [32]) b1065) = true := by
  rw [baseline1065, Bool.true_or]

def b1066 : Bucket := ([1759, 319, 839], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1066 : b1066.2.all (fun w => decide (numericShortKey w = b1066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1066 : (mixedCheck b1066 || distinguishes numericPairs b1066) = true := by
  rw [show mixedCheck b1066 = true from (numericMixedCheck_eq b1066).symm.trans (by decide +kernel : numericMixedCheck b1066 = true), Bool.true_or]

private theorem pass1066 : (mixedCheck b1066 || distinguishes numericPairs b1066 || distinguishes (singletonReturnSignature [32]) b1066) = true := by
  rw [baseline1066, Bool.true_or]

def b1067 : Bucket := ([1760, 315, 822], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1067 : b1067.2.all (fun w => decide (numericShortKey w = b1067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1067 : (mixedCheck b1067 || distinguishes numericPairs b1067) = true := by
  rw [show mixedCheck b1067 = true from (numericMixedCheck_eq b1067).symm.trans (by decide +kernel : numericMixedCheck b1067 = true), Bool.true_or]

private theorem pass1067 : (mixedCheck b1067 || distinguishes numericPairs b1067 || distinguishes (singletonReturnSignature [32]) b1067) = true := by
  rw [baseline1067, Bool.true_or]

def b1068 : Bucket := ([1760, 338, 838], [[8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1068 : b1068.2.all (fun w => decide (numericShortKey w = b1068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1068 : (mixedCheck b1068 || distinguishes numericPairs b1068) = true := by
  rw [show mixedCheck b1068 = true from (numericMixedCheck_eq b1068).symm.trans (by decide +kernel : numericMixedCheck b1068 = true), Bool.true_or]

private theorem pass1068 : (mixedCheck b1068 || distinguishes numericPairs b1068 || distinguishes (singletonReturnSignature [32]) b1068) = true := by
  rw [baseline1068, Bool.true_or]

def b1069 : Bucket := ([1760, 362, 964], [[11, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1069 : b1069.2.all (fun w => decide (numericShortKey w = b1069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1069 : (mixedCheck b1069 || distinguishes numericPairs b1069) = true := by
  rw [show mixedCheck b1069 = true from (numericMixedCheck_eq b1069).symm.trans (by decide +kernel : numericMixedCheck b1069 = true), Bool.true_or]

private theorem pass1069 : (mixedCheck b1069 || distinguishes numericPairs b1069 || distinguishes (singletonReturnSignature [32]) b1069) = true := by
  rw [baseline1069, Bool.true_or]

def b1070 : Bucket := ([1761, 313, 810], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1070 : b1070.2.all (fun w => decide (numericShortKey w = b1070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1070 : (mixedCheck b1070 || distinguishes numericPairs b1070) = true := by
  rw [show mixedCheck b1070 = true from (numericMixedCheck_eq b1070).symm.trans (by decide +kernel : numericMixedCheck b1070 = true), Bool.true_or]

private theorem pass1070 : (mixedCheck b1070 || distinguishes numericPairs b1070 || distinguishes (singletonReturnSignature [32]) b1070) = true := by
  rw [baseline1070, Bool.true_or]

def b1071 : Bucket := ([1761, 316, 802], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1071 : b1071.2.all (fun w => decide (numericShortKey w = b1071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1071 : (mixedCheck b1071 || distinguishes numericPairs b1071) = true := by
  rw [show mixedCheck b1071 = true from (numericMixedCheck_eq b1071).symm.trans (by decide +kernel : numericMixedCheck b1071 = true), Bool.true_or]

private theorem pass1071 : (mixedCheck b1071 || distinguishes numericPairs b1071 || distinguishes (singletonReturnSignature [32]) b1071) = true := by
  rw [baseline1071, Bool.true_or]

def b1072 : Bucket := ([1761, 324, 827], [[5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1072 : b1072.2.all (fun w => decide (numericShortKey w = b1072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1072 : (mixedCheck b1072 || distinguishes numericPairs b1072) = true := by
  rw [show mixedCheck b1072 = true from (numericMixedCheck_eq b1072).symm.trans (by decide +kernel : numericMixedCheck b1072 = true), Bool.true_or]

private theorem pass1072 : (mixedCheck b1072 || distinguishes numericPairs b1072 || distinguishes (singletonReturnSignature [32]) b1072) = true := by
  rw [baseline1072, Bool.true_or]

def b1073 : Bucket := ([1762, 300, 794], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1073 : b1073.2.all (fun w => decide (numericShortKey w = b1073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1073 : (mixedCheck b1073 || distinguishes numericPairs b1073) = true := by
  rw [show mixedCheck b1073 = true from (numericMixedCheck_eq b1073).symm.trans (by decide +kernel : numericMixedCheck b1073 = true), Bool.true_or]

private theorem pass1073 : (mixedCheck b1073 || distinguishes numericPairs b1073 || distinguishes (singletonReturnSignature [32]) b1073) = true := by
  rw [baseline1073, Bool.true_or]

def b1074 : Bucket := ([1763, 327, 837], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1074 : b1074.2.all (fun w => decide (numericShortKey w = b1074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1074 : (mixedCheck b1074 || distinguishes numericPairs b1074) = true := by
  rw [show mixedCheck b1074 = true from (numericMixedCheck_eq b1074).symm.trans (by decide +kernel : numericMixedCheck b1074 = true), Bool.true_or]

private theorem pass1074 : (mixedCheck b1074 || distinguishes numericPairs b1074 || distinguishes (singletonReturnSignature [32]) b1074) = true := by
  rw [baseline1074, Bool.true_or]

def b1075 : Bucket := ([1763, 331, 851], [[4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1075 : b1075.2.all (fun w => decide (numericShortKey w = b1075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1075 : (mixedCheck b1075 || distinguishes numericPairs b1075) = true := by
  rw [show mixedCheck b1075 = true from (numericMixedCheck_eq b1075).symm.trans (by decide +kernel : numericMixedCheck b1075 = true), Bool.true_or]

private theorem pass1075 : (mixedCheck b1075 || distinguishes numericPairs b1075 || distinguishes (singletonReturnSignature [32]) b1075) = true := by
  rw [baseline1075, Bool.true_or]

def b1076 : Bucket := ([1764, 295, 723], [[5, 5, 5, 5, 5, 5, 3, 2, 2]])

private theorem hs1076 : b1076.2.all (fun w => decide (numericShortKey w = b1076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1076 : (mixedCheck b1076 || distinguishes numericPairs b1076) = true := by
  rw [show mixedCheck b1076 = true from (numericMixedCheck_eq b1076).symm.trans (by decide +kernel : numericMixedCheck b1076 = true), Bool.true_or]

private theorem pass1076 : (mixedCheck b1076 || distinguishes numericPairs b1076 || distinguishes (singletonReturnSignature [32]) b1076) = true := by
  rw [baseline1076, Bool.true_or]

def b1077 : Bucket := ([1764, 319, 827], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1077 : b1077.2.all (fun w => decide (numericShortKey w = b1077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1077 : (mixedCheck b1077 || distinguishes numericPairs b1077) = true := by
  rw [show mixedCheck b1077 = true from (numericMixedCheck_eq b1077).symm.trans (by decide +kernel : numericMixedCheck b1077 = true), Bool.true_or]

private theorem pass1077 : (mixedCheck b1077 || distinguishes numericPairs b1077 || distinguishes (singletonReturnSignature [32]) b1077) = true := by
  rw [baseline1077, Bool.true_or]

def b1078 : Bucket := ([1764, 340, 820], [[5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1078 : b1078.2.all (fun w => decide (numericShortKey w = b1078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1078 : (mixedCheck b1078 || distinguishes numericPairs b1078) = true := by
  rw [show mixedCheck b1078 = true from (numericMixedCheck_eq b1078).symm.trans (by decide +kernel : numericMixedCheck b1078 = true), Bool.true_or]

private theorem pass1078 : (mixedCheck b1078 || distinguishes numericPairs b1078 || distinguishes (singletonReturnSignature [32]) b1078) = true := by
  rw [baseline1078, Bool.true_or]

def b1079 : Bucket := ([1765, 318, 859], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1079 : b1079.2.all (fun w => decide (numericShortKey w = b1079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1079 : (mixedCheck b1079 || distinguishes numericPairs b1079) = true := by
  rw [show mixedCheck b1079 = true from (numericMixedCheck_eq b1079).symm.trans (by decide +kernel : numericMixedCheck b1079 = true), Bool.true_or]

private theorem pass1079 : (mixedCheck b1079 || distinguishes numericPairs b1079 || distinguishes (singletonReturnSignature [32]) b1079) = true := by
  rw [baseline1079, Bool.true_or]

def b1080 : Bucket := ([1765, 330, 860], [[4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1080 : b1080.2.all (fun w => decide (numericShortKey w = b1080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1080 : (mixedCheck b1080 || distinguishes numericPairs b1080) = true := by
  rw [show mixedCheck b1080 = true from (numericMixedCheck_eq b1080).symm.trans (by decide +kernel : numericMixedCheck b1080 = true), Bool.true_or]

private theorem pass1080 : (mixedCheck b1080 || distinguishes numericPairs b1080 || distinguishes (singletonReturnSignature [32]) b1080) = true := by
  rw [baseline1080, Bool.true_or]

def b1081 : Bucket := ([1765, 353, 849], [[8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1081 : b1081.2.all (fun w => decide (numericShortKey w = b1081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1081 : (mixedCheck b1081 || distinguishes numericPairs b1081) = true := by
  rw [show mixedCheck b1081 = true from (numericMixedCheck_eq b1081).symm.trans (by decide +kernel : numericMixedCheck b1081 = true), Bool.true_or]

private theorem pass1081 : (mixedCheck b1081 || distinguishes numericPairs b1081 || distinguishes (singletonReturnSignature [32]) b1081) = true := by
  rw [baseline1081, Bool.true_or]

def b1082 : Bucket := ([1770, 313, 824], [[4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1082 : b1082.2.all (fun w => decide (numericShortKey w = b1082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1082 : (mixedCheck b1082 || distinguishes numericPairs b1082) = true := by
  rw [show mixedCheck b1082 = true from (numericMixedCheck_eq b1082).symm.trans (by decide +kernel : numericMixedCheck b1082 = true), Bool.true_or]

private theorem pass1082 : (mixedCheck b1082 || distinguishes numericPairs b1082 || distinguishes (singletonReturnSignature [32]) b1082) = true := by
  rw [baseline1082, Bool.true_or]

def b1083 : Bucket := ([1770, 328, 830], [[5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1083 : b1083.2.all (fun w => decide (numericShortKey w = b1083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1083 : (mixedCheck b1083 || distinguishes numericPairs b1083) = true := by
  rw [show mixedCheck b1083 = true from (numericMixedCheck_eq b1083).symm.trans (by decide +kernel : numericMixedCheck b1083 = true), Bool.true_or]

private theorem pass1083 : (mixedCheck b1083 || distinguishes numericPairs b1083 || distinguishes (singletonReturnSignature [32]) b1083) = true := by
  rw [baseline1083, Bool.true_or]

def b1084 : Bucket := ([1772, 366, 900], [[11, 11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1084 : b1084.2.all (fun w => decide (numericShortKey w = b1084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1084 : (mixedCheck b1084 || distinguishes numericPairs b1084) = true := by
  rw [show mixedCheck b1084 = true from (numericMixedCheck_eq b1084).symm.trans (by decide +kernel : numericMixedCheck b1084 = true), Bool.true_or]

private theorem pass1084 : (mixedCheck b1084 || distinguishes numericPairs b1084 || distinguishes (singletonReturnSignature [32]) b1084) = true := by
  rw [baseline1084, Bool.true_or]

def b1085 : Bucket := ([1773, 316, 836], [[4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1085 : b1085.2.all (fun w => decide (numericShortKey w = b1085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1085 : (mixedCheck b1085 || distinguishes numericPairs b1085) = true := by
  rw [show mixedCheck b1085 = true from (numericMixedCheck_eq b1085).symm.trans (by decide +kernel : numericMixedCheck b1085 = true), Bool.true_or]

private theorem pass1085 : (mixedCheck b1085 || distinguishes numericPairs b1085 || distinguishes (singletonReturnSignature [32]) b1085) = true := by
  rw [baseline1085, Bool.true_or]

def b1086 : Bucket := ([1773, 328, 845], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1086 : b1086.2.all (fun w => decide (numericShortKey w = b1086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1086 : (mixedCheck b1086 || distinguishes numericPairs b1086) = true := by
  rw [show mixedCheck b1086 = true from (numericMixedCheck_eq b1086).symm.trans (by decide +kernel : numericMixedCheck b1086 = true), Bool.true_or]

private theorem pass1086 : (mixedCheck b1086 || distinguishes numericPairs b1086 || distinguishes (singletonReturnSignature [32]) b1086) = true := by
  rw [baseline1086, Bool.true_or]

def b1087 : Bucket := ([1774, 310, 810], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1087 : b1087.2.all (fun w => decide (numericShortKey w = b1087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1087 : (mixedCheck b1087 || distinguishes numericPairs b1087) = true := by
  rw [show mixedCheck b1087 = true from (numericMixedCheck_eq b1087).symm.trans (by decide +kernel : numericMixedCheck b1087 = true), Bool.true_or]

private theorem pass1087 : (mixedCheck b1087 || distinguishes numericPairs b1087 || distinguishes (singletonReturnSignature [32]) b1087) = true := by
  rw [baseline1087, Bool.true_or]

def b1088 : Bucket := ([1774, 340, 806], [[6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1088 : b1088.2.all (fun w => decide (numericShortKey w = b1088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1088 : (mixedCheck b1088 || distinguishes numericPairs b1088) = true := by
  rw [show mixedCheck b1088 = true from (numericMixedCheck_eq b1088).symm.trans (by decide +kernel : numericMixedCheck b1088 = true), Bool.true_or]

private theorem pass1088 : (mixedCheck b1088 || distinguishes numericPairs b1088 || distinguishes (singletonReturnSignature [32]) b1088) = true := by
  rw [baseline1088, Bool.true_or]

def b1089 : Bucket := ([1775, 329, 913], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1089 : b1089.2.all (fun w => decide (numericShortKey w = b1089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1089 : (mixedCheck b1089 || distinguishes numericPairs b1089) = true := by
  rw [show mixedCheck b1089 = true from (numericMixedCheck_eq b1089).symm.trans (by decide +kernel : numericMixedCheck b1089 = true), Bool.true_or]

private theorem pass1089 : (mixedCheck b1089 || distinguishes numericPairs b1089 || distinguishes (singletonReturnSignature [32]) b1089) = true := by
  rw [baseline1089, Bool.true_or]

def b1090 : Bucket := ([1776, 314, 768], [[5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1090 : b1090.2.all (fun w => decide (numericShortKey w = b1090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1090 : (mixedCheck b1090 || distinguishes numericPairs b1090) = true := by
  rw [show mixedCheck b1090 = true from (numericMixedCheck_eq b1090).symm.trans (by decide +kernel : numericMixedCheck b1090 = true), Bool.true_or]

private theorem pass1090 : (mixedCheck b1090 || distinguishes numericPairs b1090 || distinguishes (singletonReturnSignature [32]) b1090) = true := by
  rw [baseline1090, Bool.true_or]

def b1091 : Bucket := ([1776, 326, 852], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1091 : b1091.2.all (fun w => decide (numericShortKey w = b1091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1091 : (mixedCheck b1091 || distinguishes numericPairs b1091) = true := by
  rw [show mixedCheck b1091 = true from (numericMixedCheck_eq b1091).symm.trans (by decide +kernel : numericMixedCheck b1091 = true), Bool.true_or]

private theorem pass1091 : (mixedCheck b1091 || distinguishes numericPairs b1091 || distinguishes (singletonReturnSignature [32]) b1091) = true := by
  rw [baseline1091, Bool.true_or]

def b1092 : Bucket := ([1777, 314, 825], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1092 : b1092.2.all (fun w => decide (numericShortKey w = b1092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1092 : (mixedCheck b1092 || distinguishes numericPairs b1092) = true := by
  rw [show mixedCheck b1092 = true from (numericMixedCheck_eq b1092).symm.trans (by decide +kernel : numericMixedCheck b1092 = true), Bool.true_or]

private theorem pass1092 : (mixedCheck b1092 || distinguishes numericPairs b1092 || distinguishes (singletonReturnSignature [32]) b1092) = true := by
  rw [baseline1092, Bool.true_or]

def b1093 : Bucket := ([1777, 329, 870], [[6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1093 : b1093.2.all (fun w => decide (numericShortKey w = b1093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1093 : (mixedCheck b1093 || distinguishes numericPairs b1093) = true := by
  rw [show mixedCheck b1093 = true from (numericMixedCheck_eq b1093).symm.trans (by decide +kernel : numericMixedCheck b1093 = true), Bool.true_or]

private theorem pass1093 : (mixedCheck b1093 || distinguishes numericPairs b1093 || distinguishes (singletonReturnSignature [32]) b1093) = true := by
  rw [baseline1093, Bool.true_or]

def b1094 : Bucket := ([1778, 291, 728], [[5, 5, 5, 5, 5, 5, 4, 1, 1, 1]])

private theorem hs1094 : b1094.2.all (fun w => decide (numericShortKey w = b1094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1094 : (mixedCheck b1094 || distinguishes numericPairs b1094) = true := by
  rw [show mixedCheck b1094 = true from (numericMixedCheck_eq b1094).symm.trans (by decide +kernel : numericMixedCheck b1094 = true), Bool.true_or]

private theorem pass1094 : (mixedCheck b1094 || distinguishes numericPairs b1094 || distinguishes (singletonReturnSignature [32]) b1094) = true := by
  rw [baseline1094, Bool.true_or]

def b1095 : Bucket := ([1780, 322, 850], [[6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1095 : b1095.2.all (fun w => decide (numericShortKey w = b1095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1095 : (mixedCheck b1095 || distinguishes numericPairs b1095) = true := by
  rw [show mixedCheck b1095 = true from (numericMixedCheck_eq b1095).symm.trans (by decide +kernel : numericMixedCheck b1095 = true), Bool.true_or]

private theorem pass1095 : (mixedCheck b1095 || distinguishes numericPairs b1095 || distinguishes (singletonReturnSignature [32]) b1095) = true := by
  rw [baseline1095, Bool.true_or]

def b1096 : Bucket := ([1784, 297, 737], [[5, 5, 5, 5, 5, 4, 4, 2, 2]])

private theorem hs1096 : b1096.2.all (fun w => decide (numericShortKey w = b1096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1096 : (mixedCheck b1096 || distinguishes numericPairs b1096) = true := by
  rw [show mixedCheck b1096 = true from (numericMixedCheck_eq b1096).symm.trans (by decide +kernel : numericMixedCheck b1096 = true), Bool.true_or]

private theorem pass1096 : (mixedCheck b1096 || distinguishes numericPairs b1096 || distinguishes (singletonReturnSignature [32]) b1096) = true := by
  rw [baseline1096, Bool.true_or]

def b1097 : Bucket := ([1784, 362, 934], [[12, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1097 : b1097.2.all (fun w => decide (numericShortKey w = b1097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1097 : (mixedCheck b1097 || distinguishes numericPairs b1097) = true := by
  rw [show mixedCheck b1097 = true from (numericMixedCheck_eq b1097).symm.trans (by decide +kernel : numericMixedCheck b1097 = true), Bool.true_or]

private theorem pass1097 : (mixedCheck b1097 || distinguishes numericPairs b1097 || distinguishes (singletonReturnSignature [32]) b1097) = true := by
  rw [baseline1097, Bool.true_or]

def b1098 : Bucket := ([1785, 307, 810], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1098 : b1098.2.all (fun w => decide (numericShortKey w = b1098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1098 : (mixedCheck b1098 || distinguishes numericPairs b1098) = true := by
  rw [show mixedCheck b1098 = true from (numericMixedCheck_eq b1098).symm.trans (by decide +kernel : numericMixedCheck b1098 = true), Bool.true_or]

private theorem pass1098 : (mixedCheck b1098 || distinguishes numericPairs b1098 || distinguishes (singletonReturnSignature [32]) b1098) = true := by
  rw [baseline1098, Bool.true_or]

def b1099 : Bucket := ([1785, 314, 827], [[4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1099 : b1099.2.all (fun w => decide (numericShortKey w = b1099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1099 : (mixedCheck b1099 || distinguishes numericPairs b1099) = true := by
  rw [show mixedCheck b1099 = true from (numericMixedCheck_eq b1099).symm.trans (by decide +kernel : numericMixedCheck b1099 = true), Bool.true_or]

private theorem pass1099 : (mixedCheck b1099 || distinguishes numericPairs b1099 || distinguishes (singletonReturnSignature [32]) b1099) = true := by
  rw [baseline1099, Bool.true_or]

def b1100 : Bucket := ([1788, 310, 840], [[8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs1100 : b1100.2.all (fun w => decide (numericShortKey w = b1100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1100 : (mixedCheck b1100 || distinguishes numericPairs b1100) = true := by
  rw [show mixedCheck b1100 = true from (numericMixedCheck_eq b1100).symm.trans (by decide +kernel : numericMixedCheck b1100 = true), Bool.true_or]

private theorem pass1100 : (mixedCheck b1100 || distinguishes numericPairs b1100 || distinguishes (singletonReturnSignature [32]) b1100) = true := by
  rw [baseline1100, Bool.true_or]

def b1101 : Bucket := ([1790, 324, 856], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1101 : b1101.2.all (fun w => decide (numericShortKey w = b1101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1101 : (mixedCheck b1101 || distinguishes numericPairs b1101) = true := by
  rw [show mixedCheck b1101 = true from (numericMixedCheck_eq b1101).symm.trans (by decide +kernel : numericMixedCheck b1101 = true), Bool.true_or]

private theorem pass1101 : (mixedCheck b1101 || distinguishes numericPairs b1101 || distinguishes (singletonReturnSignature [32]) b1101) = true := by
  rw [baseline1101, Bool.true_or]

def b1102 : Bucket := ([1790, 336, 871], [[4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1102 : b1102.2.all (fun w => decide (numericShortKey w = b1102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1102 : (mixedCheck b1102 || distinguishes numericPairs b1102) = true := by
  rw [show mixedCheck b1102 = true from (numericMixedCheck_eq b1102).symm.trans (by decide +kernel : numericMixedCheck b1102 = true), Bool.true_or]

private theorem pass1102 : (mixedCheck b1102 || distinguishes numericPairs b1102 || distinguishes (singletonReturnSignature [32]) b1102) = true := by
  rw [baseline1102, Bool.true_or]

def b1103 : Bucket := ([1792, 320, 839], [[4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1103 : b1103.2.all (fun w => decide (numericShortKey w = b1103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1103 : (mixedCheck b1103 || distinguishes numericPairs b1103) = true := by
  rw [show mixedCheck b1103 = true from (numericMixedCheck_eq b1103).symm.trans (by decide +kernel : numericMixedCheck b1103 = true), Bool.true_or]

private theorem pass1103 : (mixedCheck b1103 || distinguishes numericPairs b1103 || distinguishes (singletonReturnSignature [32]) b1103) = true := by
  rw [baseline1103, Bool.true_or]

def b1104 : Bucket := ([1792, 361, 925], [[11, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1104 : b1104.2.all (fun w => decide (numericShortKey w = b1104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1104 : (mixedCheck b1104 || distinguishes numericPairs b1104) = true := by
  rw [show mixedCheck b1104 = true from (numericMixedCheck_eq b1104).symm.trans (by decide +kernel : numericMixedCheck b1104 = true), Bool.true_or]

private theorem pass1104 : (mixedCheck b1104 || distinguishes numericPairs b1104 || distinguishes (singletonReturnSignature [32]) b1104) = true := by
  rw [baseline1104, Bool.true_or]

def b1105 : Bucket := ([1793, 345, 870], [[7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1105 : b1105.2.all (fun w => decide (numericShortKey w = b1105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1105 : (mixedCheck b1105 || distinguishes numericPairs b1105) = true := by
  rw [show mixedCheck b1105 = true from (numericMixedCheck_eq b1105).symm.trans (by decide +kernel : numericMixedCheck b1105 = true), Bool.true_or]

private theorem pass1105 : (mixedCheck b1105 || distinguishes numericPairs b1105 || distinguishes (singletonReturnSignature [32]) b1105) = true := by
  rw [baseline1105, Bool.true_or]

def b1106 : Bucket := ([1794, 269, 650], [[6, 5, 5, 5, 5, 5, 5, 1]])

private theorem hs1106 : b1106.2.all (fun w => decide (numericShortKey w = b1106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1106 : (mixedCheck b1106 || distinguishes numericPairs b1106) = true := by
  rw [show mixedCheck b1106 = true from (numericMixedCheck_eq b1106).symm.trans (by decide +kernel : numericMixedCheck b1106 = true), Bool.true_or]

private theorem pass1106 : (mixedCheck b1106 || distinguishes numericPairs b1106 || distinguishes (singletonReturnSignature [32]) b1106) = true := by
  rw [baseline1106, Bool.true_or]

def b1107 : Bucket := ([1795, 349, 913], [[12, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1107 : b1107.2.all (fun w => decide (numericShortKey w = b1107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1107 : (mixedCheck b1107 || distinguishes numericPairs b1107) = true := by
  rw [show mixedCheck b1107 = true from (numericMixedCheck_eq b1107).symm.trans (by decide +kernel : numericMixedCheck b1107 = true), Bool.true_or]

private theorem pass1107 : (mixedCheck b1107 || distinguishes numericPairs b1107 || distinguishes (singletonReturnSignature [32]) b1107) = true := by
  rw [baseline1107, Bool.true_or]

def b1108 : Bucket := ([1796, 318, 844], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1108 : b1108.2.all (fun w => decide (numericShortKey w = b1108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1108 : (mixedCheck b1108 || distinguishes numericPairs b1108) = true := by
  rw [show mixedCheck b1108 = true from (numericMixedCheck_eq b1108).symm.trans (by decide +kernel : numericMixedCheck b1108 = true), Bool.true_or]

private theorem pass1108 : (mixedCheck b1108 || distinguishes numericPairs b1108 || distinguishes (singletonReturnSignature [32]) b1108) = true := by
  rw [baseline1108, Bool.true_or]

def b1109 : Bucket := ([1797, 319, 845], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1109 : b1109.2.all (fun w => decide (numericShortKey w = b1109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1109 : (mixedCheck b1109 || distinguishes numericPairs b1109) = true := by
  rw [show mixedCheck b1109 = true from (numericMixedCheck_eq b1109).symm.trans (by decide +kernel : numericMixedCheck b1109 = true), Bool.true_or]

private theorem pass1109 : (mixedCheck b1109 || distinguishes numericPairs b1109 || distinguishes (singletonReturnSignature [32]) b1109) = true := by
  rw [baseline1109, Bool.true_or]

def b1110 : Bucket := ([1797, 328, 841], [[5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1110 : b1110.2.all (fun w => decide (numericShortKey w = b1110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1110 : (mixedCheck b1110 || distinguishes numericPairs b1110) = true := by
  rw [show mixedCheck b1110 = true from (numericMixedCheck_eq b1110).symm.trans (by decide +kernel : numericMixedCheck b1110 = true), Bool.true_or]

private theorem pass1110 : (mixedCheck b1110 || distinguishes numericPairs b1110 || distinguishes (singletonReturnSignature [32]) b1110) = true := by
  rw [baseline1110, Bool.true_or]

def b1111 : Bucket := ([1797, 347, 857], [[8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1111 : b1111.2.all (fun w => decide (numericShortKey w = b1111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1111 : (mixedCheck b1111 || distinguishes numericPairs b1111) = true := by
  rw [show mixedCheck b1111 = true from (numericMixedCheck_eq b1111).symm.trans (by decide +kernel : numericMixedCheck b1111 = true), Bool.true_or]

private theorem pass1111 : (mixedCheck b1111 || distinguishes numericPairs b1111 || distinguishes (singletonReturnSignature [32]) b1111) = true := by
  rw [baseline1111, Bool.true_or]

def b1112 : Bucket := ([1798, 340, 910], [[6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1112 : b1112.2.all (fun w => decide (numericShortKey w = b1112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1112 : (mixedCheck b1112 || distinguishes numericPairs b1112) = true := by
  rw [show mixedCheck b1112 = true from (numericMixedCheck_eq b1112).symm.trans (by decide +kernel : numericMixedCheck b1112 = true), Bool.true_or]

private theorem pass1112 : (mixedCheck b1112 || distinguishes numericPairs b1112 || distinguishes (singletonReturnSignature [32]) b1112) = true := by
  rw [baseline1112, Bool.true_or]

def b1113 : Bucket := ([1801, 299, 741], [[5, 5, 5, 5, 4, 4, 3, 3, 3]])

private theorem hs1113 : b1113.2.all (fun w => decide (numericShortKey w = b1113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1113 : (mixedCheck b1113 || distinguishes numericPairs b1113) = true := by
  rw [show mixedCheck b1113 = true from (numericMixedCheck_eq b1113).symm.trans (by decide +kernel : numericMixedCheck b1113 = true), Bool.true_or]

private theorem pass1113 : (mixedCheck b1113 || distinguishes numericPairs b1113 || distinguishes (singletonReturnSignature [32]) b1113) = true := by
  rw [baseline1113, Bool.true_or]

def b1114 : Bucket := ([1801, 323, 850], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1114 : b1114.2.all (fun w => decide (numericShortKey w = b1114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1114 : (mixedCheck b1114 || distinguishes numericPairs b1114) = true := by
  rw [show mixedCheck b1114 = true from (numericMixedCheck_eq b1114).symm.trans (by decide +kernel : numericMixedCheck b1114 = true), Bool.true_or]

private theorem pass1114 : (mixedCheck b1114 || distinguishes numericPairs b1114 || distinguishes (singletonReturnSignature [32]) b1114) = true := by
  rw [baseline1114, Bool.true_or]

def b1115 : Bucket := ([1801, 336, 838], [[5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1115 : b1115.2.all (fun w => decide (numericShortKey w = b1115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1115 : (mixedCheck b1115 || distinguishes numericPairs b1115) = true := by
  rw [show mixedCheck b1115 = true from (numericMixedCheck_eq b1115).symm.trans (by decide +kernel : numericMixedCheck b1115 = true), Bool.true_or]

private theorem pass1115 : (mixedCheck b1115 || distinguishes numericPairs b1115 || distinguishes (singletonReturnSignature [32]) b1115) = true := by
  rw [baseline1115, Bool.true_or]

def b1116 : Bucket := ([1802, 336, 858], [[7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1116 : b1116.2.all (fun w => decide (numericShortKey w = b1116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1116 : (mixedCheck b1116 || distinguishes numericPairs b1116) = true := by
  rw [show mixedCheck b1116 = true from (numericMixedCheck_eq b1116).symm.trans (by decide +kernel : numericMixedCheck b1116 = true), Bool.true_or]

private theorem pass1116 : (mixedCheck b1116 || distinguishes numericPairs b1116 || distinguishes (singletonReturnSignature [32]) b1116) = true := by
  rw [baseline1116, Bool.true_or]

def b1117 : Bucket := ([1802, 348, 884], [[8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1117 : b1117.2.all (fun w => decide (numericShortKey w = b1117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1117 : (mixedCheck b1117 || distinguishes numericPairs b1117) = true := by
  rw [show mixedCheck b1117 = true from (numericMixedCheck_eq b1117).symm.trans (by decide +kernel : numericMixedCheck b1117 = true), Bool.true_or]

private theorem pass1117 : (mixedCheck b1117 || distinguishes numericPairs b1117 || distinguishes (singletonReturnSignature [32]) b1117) = true := by
  rw [baseline1117, Bool.true_or]

def b1118 : Bucket := ([1806, 325, 855], [[4, 4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1118 : b1118.2.all (fun w => decide (numericShortKey w = b1118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1118 : (mixedCheck b1118 || distinguishes numericPairs b1118) = true := by
  rw [show mixedCheck b1118 = true from (numericMixedCheck_eq b1118).symm.trans (by decide +kernel : numericMixedCheck b1118 = true), Bool.true_or]

private theorem pass1118 : (mixedCheck b1118 || distinguishes numericPairs b1118 || distinguishes (singletonReturnSignature [32]) b1118) = true := by
  rw [baseline1118, Bool.true_or]

def b1119 : Bucket := ([1806, 326, 857], [[4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1119 : b1119.2.all (fun w => decide (numericShortKey w = b1119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1119 : (mixedCheck b1119 || distinguishes numericPairs b1119) = true := by
  rw [show mixedCheck b1119 = true from (numericMixedCheck_eq b1119).symm.trans (by decide +kernel : numericMixedCheck b1119 = true), Bool.true_or]

private theorem pass1119 : (mixedCheck b1119 || distinguishes numericPairs b1119 || distinguishes (singletonReturnSignature [32]) b1119) = true := by
  rw [baseline1119, Bool.true_or]

def b1120 : Bucket := ([1806, 330, 863], [[4, 4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1120 : b1120.2.all (fun w => decide (numericShortKey w = b1120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1120 : (mixedCheck b1120 || distinguishes numericPairs b1120) = true := by
  rw [show mixedCheck b1120 = true from (numericMixedCheck_eq b1120).symm.trans (by decide +kernel : numericMixedCheck b1120 = true), Bool.true_or]

private theorem pass1120 : (mixedCheck b1120 || distinguishes numericPairs b1120 || distinguishes (singletonReturnSignature [32]) b1120) = true := by
  rw [baseline1120, Bool.true_or]

def b1121 : Bucket := ([1806, 343, 814], [[5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1121 : b1121.2.all (fun w => decide (numericShortKey w = b1121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1121 : (mixedCheck b1121 || distinguishes numericPairs b1121) = true := by
  rw [show mixedCheck b1121 = true from (numericMixedCheck_eq b1121).symm.trans (by decide +kernel : numericMixedCheck b1121 = true), Bool.true_or]

private theorem pass1121 : (mixedCheck b1121 || distinguishes numericPairs b1121 || distinguishes (singletonReturnSignature [32]) b1121) = true := by
  rw [baseline1121, Bool.true_or]

def b1122 : Bucket := ([1806, 358, 900], [[8, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1122 : b1122.2.all (fun w => decide (numericShortKey w = b1122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1122 : (mixedCheck b1122 || distinguishes numericPairs b1122) = true := by
  rw [show mixedCheck b1122 = true from (numericMixedCheck_eq b1122).symm.trans (by decide +kernel : numericMixedCheck b1122 = true), Bool.true_or]

private theorem pass1122 : (mixedCheck b1122 || distinguishes numericPairs b1122 || distinguishes (singletonReturnSignature [32]) b1122) = true := by
  rw [baseline1122, Bool.true_or]

def b1123 : Bucket := ([1807, 320, 791], [[6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1123 : b1123.2.all (fun w => decide (numericShortKey w = b1123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1123 : (mixedCheck b1123 || distinguishes numericPairs b1123) = true := by
  rw [show mixedCheck b1123 = true from (numericMixedCheck_eq b1123).symm.trans (by decide +kernel : numericMixedCheck b1123 = true), Bool.true_or]

private theorem pass1123 : (mixedCheck b1123 || distinguishes numericPairs b1123 || distinguishes (singletonReturnSignature [32]) b1123) = true := by
  rw [baseline1123, Bool.true_or]

def b1124 : Bucket := ([1807, 331, 910], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1124 : b1124.2.all (fun w => decide (numericShortKey w = b1124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1124 : (mixedCheck b1124 || distinguishes numericPairs b1124) = true := by
  rw [show mixedCheck b1124 = true from (numericMixedCheck_eq b1124).symm.trans (by decide +kernel : numericMixedCheck b1124 = true), Bool.true_or]

private theorem pass1124 : (mixedCheck b1124 || distinguishes numericPairs b1124 || distinguishes (singletonReturnSignature [32]) b1124) = true := by
  rw [baseline1124, Bool.true_or]

def b1125 : Bucket := ([1807, 333, 865], [[4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1125 : b1125.2.all (fun w => decide (numericShortKey w = b1125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1125 : (mixedCheck b1125 || distinguishes numericPairs b1125) = true := by
  rw [show mixedCheck b1125 = true from (numericMixedCheck_eq b1125).symm.trans (by decide +kernel : numericMixedCheck b1125 = true), Bool.true_or]

private theorem pass1125 : (mixedCheck b1125 || distinguishes numericPairs b1125 || distinguishes (singletonReturnSignature [32]) b1125) = true := by
  rw [baseline1125, Bool.true_or]

def b1126 : Bucket := ([1807, 361, 949], [[12, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1126 : b1126.2.all (fun w => decide (numericShortKey w = b1126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1126 : (mixedCheck b1126 || distinguishes numericPairs b1126) = true := by
  rw [show mixedCheck b1126 = true from (numericMixedCheck_eq b1126).symm.trans (by decide +kernel : numericMixedCheck b1126 = true), Bool.true_or]

private theorem pass1126 : (mixedCheck b1126 || distinguishes numericPairs b1126 || distinguishes (singletonReturnSignature [32]) b1126) = true := by
  rw [baseline1126, Bool.true_or]

def b1127 : Bucket := ([1808, 306, 816], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs1127 : b1127.2.all (fun w => decide (numericShortKey w = b1127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1127 : (mixedCheck b1127 || distinguishes numericPairs b1127) = true := by
  rw [show mixedCheck b1127 = true from (numericMixedCheck_eq b1127).symm.trans (by decide +kernel : numericMixedCheck b1127 = true), Bool.true_or]

private theorem pass1127 : (mixedCheck b1127 || distinguishes numericPairs b1127 || distinguishes (singletonReturnSignature [32]) b1127) = true := by
  rw [baseline1127, Bool.true_or]

def b1128 : Bucket := ([1810, 362, 994], [[11, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1128 : b1128.2.all (fun w => decide (numericShortKey w = b1128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1128 : (mixedCheck b1128 || distinguishes numericPairs b1128) = true := by
  rw [show mixedCheck b1128 = true from (numericMixedCheck_eq b1128).symm.trans (by decide +kernel : numericMixedCheck b1128 = true), Bool.true_or]

private theorem pass1128 : (mixedCheck b1128 || distinguishes numericPairs b1128 || distinguishes (singletonReturnSignature [32]) b1128) = true := by
  rw [baseline1128, Bool.true_or]

def b1129 : Bucket := ([1813, 328, 887], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1129 : b1129.2.all (fun w => decide (numericShortKey w = b1129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1129 : (mixedCheck b1129 || distinguishes numericPairs b1129) = true := by
  rw [show mixedCheck b1129 = true from (numericMixedCheck_eq b1129).symm.trans (by decide +kernel : numericMixedCheck b1129 = true), Bool.true_or]

private theorem pass1129 : (mixedCheck b1129 || distinguishes numericPairs b1129 || distinguishes (singletonReturnSignature [32]) b1129) = true := by
  rw [baseline1129, Bool.true_or]

def b1130 : Bucket := ([1813, 330, 880], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1130 : b1130.2.all (fun w => decide (numericShortKey w = b1130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1130 : (mixedCheck b1130 || distinguishes numericPairs b1130) = true := by
  rw [show mixedCheck b1130 = true from (numericMixedCheck_eq b1130).symm.trans (by decide +kernel : numericMixedCheck b1130 = true), Bool.true_or]

private theorem pass1130 : (mixedCheck b1130 || distinguishes numericPairs b1130 || distinguishes (singletonReturnSignature [32]) b1130) = true := by
  rw [baseline1130, Bool.true_or]

def b1131 : Bucket := ([1815, 334, 878], [[4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1131 : b1131.2.all (fun w => decide (numericShortKey w = b1131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1131 : (mixedCheck b1131 || distinguishes numericPairs b1131) = true := by
  rw [show mixedCheck b1131 = true from (numericMixedCheck_eq b1131).symm.trans (by decide +kernel : numericMixedCheck b1131 = true), Bool.true_or]

private theorem pass1131 : (mixedCheck b1131 || distinguishes numericPairs b1131 || distinguishes (singletonReturnSignature [32]) b1131) = true := by
  rw [baseline1131, Bool.true_or]

def b1132 : Bucket := ([1815, 339, 943], [[8, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1132 : b1132.2.all (fun w => decide (numericShortKey w = b1132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1132 : (mixedCheck b1132 || distinguishes numericPairs b1132) = true := by
  rw [show mixedCheck b1132 = true from (numericMixedCheck_eq b1132).symm.trans (by decide +kernel : numericMixedCheck b1132 = true), Bool.true_or]

private theorem pass1132 : (mixedCheck b1132 || distinguishes numericPairs b1132 || distinguishes (singletonReturnSignature [32]) b1132) = true := by
  rw [baseline1132, Bool.true_or]

def b1133 : Bucket := ([1815, 369, 949], [[13, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1133 : b1133.2.all (fun w => decide (numericShortKey w = b1133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1133 : (mixedCheck b1133 || distinguishes numericPairs b1133) = true := by
  rw [show mixedCheck b1133 = true from (numericMixedCheck_eq b1133).symm.trans (by decide +kernel : numericMixedCheck b1133 = true), Bool.true_or]

private theorem pass1133 : (mixedCheck b1133 || distinguishes numericPairs b1133 || distinguishes (singletonReturnSignature [32]) b1133) = true := by
  rw [baseline1133, Bool.true_or]

def b1134 : Bucket := ([1818, 322, 856], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1134 : b1134.2.all (fun w => decide (numericShortKey w = b1134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1134 : (mixedCheck b1134 || distinguishes numericPairs b1134) = true := by
  rw [show mixedCheck b1134 = true from (numericMixedCheck_eq b1134).symm.trans (by decide +kernel : numericMixedCheck b1134 = true), Bool.true_or]

private theorem pass1134 : (mixedCheck b1134 || distinguishes numericPairs b1134 || distinguishes (singletonReturnSignature [32]) b1134) = true := by
  rw [baseline1134, Bool.true_or]

def b1135 : Bucket := ([1818, 328, 829], [[5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1135 : b1135.2.all (fun w => decide (numericShortKey w = b1135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1135 : (mixedCheck b1135 || distinguishes numericPairs b1135) = true := by
  rw [show mixedCheck b1135 = true from (numericMixedCheck_eq b1135).symm.trans (by decide +kernel : numericMixedCheck b1135 = true), Bool.true_or]

private theorem pass1135 : (mixedCheck b1135 || distinguishes numericPairs b1135 || distinguishes (singletonReturnSignature [32]) b1135) = true := by
  rw [baseline1135, Bool.true_or]

def b1136 : Bucket := ([1819, 361, 925], [[12, 12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1136 : b1136.2.all (fun w => decide (numericShortKey w = b1136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1136 : (mixedCheck b1136 || distinguishes numericPairs b1136) = true := by
  rw [show mixedCheck b1136 = true from (numericMixedCheck_eq b1136).symm.trans (by decide +kernel : numericMixedCheck b1136 = true), Bool.true_or]

private theorem pass1136 : (mixedCheck b1136 || distinguishes numericPairs b1136 || distinguishes (singletonReturnSignature [32]) b1136) = true := by
  rw [baseline1136, Bool.true_or]

def b1137 : Bucket := ([1820, 337, 890], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1137 : b1137.2.all (fun w => decide (numericShortKey w = b1137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1137 : (mixedCheck b1137 || distinguishes numericPairs b1137) = true := by
  rw [show mixedCheck b1137 = true from (numericMixedCheck_eq b1137).symm.trans (by decide +kernel : numericMixedCheck b1137 = true), Bool.true_or]

private theorem pass1137 : (mixedCheck b1137 || distinguishes numericPairs b1137 || distinguishes (singletonReturnSignature [32]) b1137) = true := by
  rw [baseline1137, Bool.true_or]

def b1138 : Bucket := ([1820, 362, 952], [[12, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1138 : b1138.2.all (fun w => decide (numericShortKey w = b1138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1138 : (mixedCheck b1138 || distinguishes numericPairs b1138) = true := by
  rw [show mixedCheck b1138 = true from (numericMixedCheck_eq b1138).symm.trans (by decide +kernel : numericMixedCheck b1138 = true), Bool.true_or]

private theorem pass1138 : (mixedCheck b1138 || distinguishes numericPairs b1138 || distinguishes (singletonReturnSignature [32]) b1138) = true := by
  rw [baseline1138, Bool.true_or]

def b1139 : Bucket := ([1821, 298, 750], [[5, 5, 5, 5, 4, 4, 4, 3, 2]])

private theorem hs1139 : b1139.2.all (fun w => decide (numericShortKey w = b1139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1139 : (mixedCheck b1139 || distinguishes numericPairs b1139) = true := by
  rw [show mixedCheck b1139 = true from (numericMixedCheck_eq b1139).symm.trans (by decide +kernel : numericMixedCheck b1139 = true), Bool.true_or]

private theorem pass1139 : (mixedCheck b1139 || distinguishes numericPairs b1139 || distinguishes (singletonReturnSignature [32]) b1139) = true := by
  rw [baseline1139, Bool.true_or]

def b1140 : Bucket := ([1824, 322, 854], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1140 : b1140.2.all (fun w => decide (numericShortKey w = b1140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1140 : (mixedCheck b1140 || distinguishes numericPairs b1140) = true := by
  rw [show mixedCheck b1140 = true from (numericMixedCheck_eq b1140).symm.trans (by decide +kernel : numericMixedCheck b1140 = true), Bool.true_or]

private theorem pass1140 : (mixedCheck b1140 || distinguishes numericPairs b1140 || distinguishes (singletonReturnSignature [32]) b1140) = true := by
  rw [baseline1140, Bool.true_or]

def b1141 : Bucket := ([1825, 325, 846], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1141 : b1141.2.all (fun w => decide (numericShortKey w = b1141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1141 : (mixedCheck b1141 || distinguishes numericPairs b1141) = true := by
  rw [show mixedCheck b1141 = true from (numericMixedCheck_eq b1141).symm.trans (by decide +kernel : numericMixedCheck b1141 = true), Bool.true_or]

private theorem pass1141 : (mixedCheck b1141 || distinguishes numericPairs b1141 || distinguishes (singletonReturnSignature [32]) b1141) = true := by
  rw [baseline1141, Bool.true_or]

def b1142 : Bucket := ([1825, 326, 859], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1142 : b1142.2.all (fun w => decide (numericShortKey w = b1142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1142 : (mixedCheck b1142 || distinguishes numericPairs b1142) = true := by
  rw [show mixedCheck b1142 = true from (numericMixedCheck_eq b1142).symm.trans (by decide +kernel : numericMixedCheck b1142 = true), Bool.true_or]

private theorem pass1142 : (mixedCheck b1142 || distinguishes numericPairs b1142 || distinguishes (singletonReturnSignature [32]) b1142) = true := by
  rw [baseline1142, Bool.true_or]

def b1143 : Bucket := ([1825, 334, 872], [[4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1143 : b1143.2.all (fun w => decide (numericShortKey w = b1143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1143 : (mixedCheck b1143 || distinguishes numericPairs b1143) = true := by
  rw [show mixedCheck b1143 = true from (numericMixedCheck_eq b1143).symm.trans (by decide +kernel : numericMixedCheck b1143 = true), Bool.true_or]

private theorem pass1143 : (mixedCheck b1143 || distinguishes numericPairs b1143 || distinguishes (singletonReturnSignature [32]) b1143) = true := by
  rw [baseline1143, Bool.true_or]

def b1144 : Bucket := ([1826, 305, 800], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1144 : b1144.2.all (fun w => decide (numericShortKey w = b1144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1144 : (mixedCheck b1144 || distinguishes numericPairs b1144) = true := by
  rw [show mixedCheck b1144 = true from (numericMixedCheck_eq b1144).symm.trans (by decide +kernel : numericMixedCheck b1144 = true), Bool.true_or]

private theorem pass1144 : (mixedCheck b1144 || distinguishes numericPairs b1144 || distinguishes (singletonReturnSignature [32]) b1144) = true := by
  rw [baseline1144, Bool.true_or]

def b1145 : Bucket := ([1826, 314, 842], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1145 : b1145.2.all (fun w => decide (numericShortKey w = b1145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1145 : (mixedCheck b1145 || distinguishes numericPairs b1145) = true := by
  rw [show mixedCheck b1145 = true from (numericMixedCheck_eq b1145).symm.trans (by decide +kernel : numericMixedCheck b1145 = true), Bool.true_or]

private theorem pass1145 : (mixedCheck b1145 || distinguishes numericPairs b1145 || distinguishes (singletonReturnSignature [32]) b1145) = true := by
  rw [baseline1145, Bool.true_or]

def b1146 : Bucket := ([1826, 324, 876], [[10, 3, 3, 3, 3, 3, 3, 3, 3, 3], [10, 10, 10, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1146 : b1146.2.all (fun w => decide (numericShortKey w = b1146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1146 : (mixedCheck b1146 || distinguishes numericPairs b1146) = true := by
  rw [show mixedCheck b1146 = true from (numericMixedCheck_eq b1146).symm.trans (by decide +kernel : numericMixedCheck b1146 = true), Bool.true_or]

private theorem pass1146 : (mixedCheck b1146 || distinguishes numericPairs b1146 || distinguishes (singletonReturnSignature [32]) b1146) = true := by
  rw [baseline1146, Bool.true_or]

def b1147 : Bucket := ([1826, 337, 881], [[4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1147 : b1147.2.all (fun w => decide (numericShortKey w = b1147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1147 : (mixedCheck b1147 || distinguishes numericPairs b1147) = true := by
  rw [show mixedCheck b1147 = true from (numericMixedCheck_eq b1147).symm.trans (by decide +kernel : numericMixedCheck b1147 = true), Bool.true_or]

private theorem pass1147 : (mixedCheck b1147 || distinguishes numericPairs b1147 || distinguishes (singletonReturnSignature [32]) b1147) = true := by
  rw [baseline1147, Bool.true_or]

def b1148 : Bucket := ([1827, 313, 836], [[5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1148 : b1148.2.all (fun w => decide (numericShortKey w = b1148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1148 : (mixedCheck b1148 || distinguishes numericPairs b1148) = true := by
  rw [show mixedCheck b1148 = true from (numericMixedCheck_eq b1148).symm.trans (by decide +kernel : numericMixedCheck b1148 = true), Bool.true_or]

private theorem pass1148 : (mixedCheck b1148 || distinguishes numericPairs b1148 || distinguishes (singletonReturnSignature [32]) b1148) = true := by
  rw [baseline1148, Bool.true_or]

def b1149 : Bucket := ([1827, 328, 805], [[5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1149 : b1149.2.all (fun w => decide (numericShortKey w = b1149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1149 : (mixedCheck b1149 || distinguishes numericPairs b1149) = true := by
  rw [show mixedCheck b1149 = true from (numericMixedCheck_eq b1149).symm.trans (by decide +kernel : numericMixedCheck b1149 = true), Bool.true_or]

private theorem pass1149 : (mixedCheck b1149 || distinguishes numericPairs b1149 || distinguishes (singletonReturnSignature [32]) b1149) = true := by
  rw [baseline1149, Bool.true_or]

def b1150 : Bucket := ([1829, 301, 753], [[5, 5, 5, 5, 5, 4, 3, 3, 2]])

private theorem hs1150 : b1150.2.all (fun w => decide (numericShortKey w = b1150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1150 : (mixedCheck b1150 || distinguishes numericPairs b1150) = true := by
  rw [show mixedCheck b1150 = true from (numericMixedCheck_eq b1150).symm.trans (by decide +kernel : numericMixedCheck b1150 = true), Bool.true_or]

private theorem pass1150 : (mixedCheck b1150 || distinguishes numericPairs b1150 || distinguishes (singletonReturnSignature [32]) b1150) = true := by
  rw [baseline1150, Bool.true_or]

def b1151 : Bucket := ([1830, 364, 938], [[8, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1151 : b1151.2.all (fun w => decide (numericShortKey w = b1151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1151 : (mixedCheck b1151 || distinguishes numericPairs b1151) = true := by
  rw [show mixedCheck b1151 = true from (numericMixedCheck_eq b1151).symm.trans (by decide +kernel : numericMixedCheck b1151 = true), Bool.true_or]

private theorem pass1151 : (mixedCheck b1151 || distinguishes numericPairs b1151 || distinguishes (singletonReturnSignature [32]) b1151) = true := by
  rw [baseline1151, Bool.true_or]

def chunk08 : List Bucket := [b1024, b1025, b1026, b1027, b1028, b1029, b1030, b1031, b1032, b1033, b1034, b1035, b1036, b1037, b1038, b1039, b1040, b1041, b1042, b1043, b1044, b1045, b1046, b1047, b1048, b1049, b1050, b1051, b1052, b1053, b1054, b1055, b1056, b1057, b1058, b1059, b1060, b1061, b1062, b1063, b1064, b1065, b1066, b1067, b1068, b1069, b1070, b1071, b1072, b1073, b1074, b1075, b1076, b1077, b1078, b1079, b1080, b1081, b1082, b1083, b1084, b1085, b1086, b1087, b1088, b1089, b1090, b1091, b1092, b1093, b1094, b1095, b1096, b1097, b1098, b1099, b1100, b1101, b1102, b1103, b1104, b1105, b1106, b1107, b1108, b1109, b1110, b1111, b1112, b1113, b1114, b1115, b1116, b1117, b1118, b1119, b1120, b1121, b1122, b1123, b1124, b1125, b1126, b1127, b1128, b1129, b1130, b1131, b1132, b1133, b1134, b1135, b1136, b1137, b1138, b1139, b1140, b1141, b1142, b1143, b1144, b1145, b1146, b1147, b1148, b1149, b1150, b1151]

theorem chunk08_checks : chunk08.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, pass1024, pass1025, pass1026, pass1027, pass1028, pass1029, pass1030, pass1031, pass1032, pass1033, pass1034, pass1035, pass1036, pass1037, pass1038, pass1039, pass1040, pass1041, pass1042, pass1043, pass1044, pass1045, pass1046, pass1047, pass1048, pass1049, pass1050, pass1051, pass1052, pass1053, pass1054, pass1055, pass1056, pass1057, pass1058, pass1059, pass1060, pass1061, pass1062, pass1063, pass1064, pass1065, pass1066, pass1067, pass1068, pass1069, pass1070, pass1071, pass1072, pass1073, pass1074, pass1075, pass1076, pass1077, pass1078, pass1079, pass1080, pass1081, pass1082, pass1083, pass1084, pass1085, pass1086, pass1087, pass1088, pass1089, pass1090, pass1091, pass1092, pass1093, pass1094, pass1095, pass1096, pass1097, pass1098, pass1099, pass1100, pass1101, pass1102, pass1103, pass1104, pass1105, pass1106, pass1107, pass1108, pass1109, pass1110, pass1111, pass1112, pass1113, pass1114, pass1115, pass1116, pass1117, pass1118, pass1119, pass1120, pass1121, pass1122, pass1123, pass1124, pass1125, pass1126, pass1127, pass1128, pass1129, pass1130, pass1131, pass1132, pass1133, pass1134, pass1135, pass1136, pass1137, pass1138, pass1139, pass1140, pass1141, pass1142, pass1143, pass1144, pass1145, pass1146, pass1147, pass1148, pass1149, pass1150, pass1151]

theorem chunk08_keys : chunk08.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, hs1024, hs1025, hs1026, hs1027, hs1028, hs1029, hs1030, hs1031, hs1032, hs1033, hs1034, hs1035, hs1036, hs1037, hs1038, hs1039, hs1040, hs1041, hs1042, hs1043, hs1044, hs1045, hs1046, hs1047, hs1048, hs1049, hs1050, hs1051, hs1052, hs1053, hs1054, hs1055, hs1056, hs1057, hs1058, hs1059, hs1060, hs1061, hs1062, hs1063, hs1064, hs1065, hs1066, hs1067, hs1068, hs1069, hs1070, hs1071, hs1072, hs1073, hs1074, hs1075, hs1076, hs1077, hs1078, hs1079, hs1080, hs1081, hs1082, hs1083, hs1084, hs1085, hs1086, hs1087, hs1088, hs1089, hs1090, hs1091, hs1092, hs1093, hs1094, hs1095, hs1096, hs1097, hs1098, hs1099, hs1100, hs1101, hs1102, hs1103, hs1104, hs1105, hs1106, hs1107, hs1108, hs1109, hs1110, hs1111, hs1112, hs1113, hs1114, hs1115, hs1116, hs1117, hs1118, hs1119, hs1120, hs1121, hs1122, hs1123, hs1124, hs1125, hs1126, hs1127, hs1128, hs1129, hs1130, hs1131, hs1132, hs1133, hs1134, hs1135, hs1136, hs1137, hs1138, hs1139, hs1140, hs1141, hs1142, hs1143, hs1144, hs1145, hs1146, hs1147, hs1148, hs1149, hs1150, hs1151]

end AllDiagrams.NumericCompact37
