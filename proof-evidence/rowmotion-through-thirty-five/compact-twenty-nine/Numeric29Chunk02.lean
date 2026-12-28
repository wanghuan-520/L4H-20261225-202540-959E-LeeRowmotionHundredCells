import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b128 : Bucket := ([430, 174, 226], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by decide +kernel

private theorem baseline128 : (mixedCheck b128 || distinguishes numericPairs b128) = true := by
  rw [show mixedCheck b128 = true from (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true), Bool.true_or]

private theorem pass128 : (mixedCheck b128 || distinguishes numericPairs b128 || distinguishes (singletonReturnKey 10) b128) = true := by
  rw [baseline128, Bool.true_or]

def b129 : Bucket := ([434, 171, 233], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by decide +kernel

private theorem baseline129 : (mixedCheck b129 || distinguishes numericPairs b129) = true := by
  rw [show mixedCheck b129 = true from (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true), Bool.true_or]

private theorem pass129 : (mixedCheck b129 || distinguishes numericPairs b129 || distinguishes (singletonReturnKey 10) b129) = true := by
  rw [baseline129, Bool.true_or]

def b130 : Bucket := ([434, 180, 224], [[3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by decide +kernel

private theorem baseline130 : (mixedCheck b130 || distinguishes numericPairs b130) = true := by
  rw [show mixedCheck b130 = true from (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true), Bool.true_or]

private theorem pass130 : (mixedCheck b130 || distinguishes numericPairs b130 || distinguishes (singletonReturnKey 10) b130) = true := by
  rw [baseline130, Bool.true_or]

def b131 : Bucket := ([436, 165, 205], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by decide +kernel

private theorem baseline131 : (mixedCheck b131 || distinguishes numericPairs b131) = true := by
  rw [show mixedCheck b131 = true from (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true), Bool.true_or]

private theorem pass131 : (mixedCheck b131 || distinguishes numericPairs b131 || distinguishes (singletonReturnKey 10) b131) = true := by
  rw [baseline131, Bool.true_or]

def b132 : Bucket := ([436, 174, 232], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by decide +kernel

private theorem baseline132 : (mixedCheck b132 || distinguishes numericPairs b132) = true := by
  rw [show mixedCheck b132 = true from (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true), Bool.true_or]

private theorem pass132 : (mixedCheck b132 || distinguishes numericPairs b132 || distinguishes (singletonReturnKey 10) b132) = true := by
  rw [baseline132, Bool.true_or]

def b133 : Bucket := ([440, 178, 232], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by decide +kernel

private theorem baseline133 : (mixedCheck b133 || distinguishes numericPairs b133) = true := by
  rw [show mixedCheck b133 = true from (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true), Bool.true_or]

private theorem pass133 : (mixedCheck b133 || distinguishes numericPairs b133 || distinguishes (singletonReturnKey 10) b133) = true := by
  rw [baseline133, Bool.true_or]

def b134 : Bucket := ([441, 171, 240], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by decide +kernel

private theorem baseline134 : (mixedCheck b134 || distinguishes numericPairs b134) = true := by
  rw [show mixedCheck b134 = true from (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true), Bool.true_or]

private theorem pass134 : (mixedCheck b134 || distinguishes numericPairs b134 || distinguishes (singletonReturnKey 10) b134) = true := by
  rw [baseline134, Bool.true_or]

def b135 : Bucket := ([442, 191, 221], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by decide +kernel

private theorem baseline135 : (mixedCheck b135 || distinguishes numericPairs b135) = true := by
  rw [show mixedCheck b135 = true from (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true), Bool.true_or]

private theorem pass135 : (mixedCheck b135 || distinguishes numericPairs b135 || distinguishes (singletonReturnKey 10) b135) = true := by
  rw [baseline135, Bool.true_or]

def b136 : Bucket := ([443, 149, 209], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by decide +kernel

private theorem baseline136 : (mixedCheck b136 || distinguishes numericPairs b136) = true := by
  rw [show mixedCheck b136 = true from (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true), Bool.true_or]

private theorem pass136 : (mixedCheck b136 || distinguishes numericPairs b136 || distinguishes (singletonReturnKey 10) b136) = true := by
  rw [baseline136, Bool.true_or]

def b137 : Bucket := ([444, 162, 200], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by decide +kernel

private theorem baseline137 : (mixedCheck b137 || distinguishes numericPairs b137) = true := by
  rw [show mixedCheck b137 = true from (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true), Bool.true_or]

private theorem pass137 : (mixedCheck b137 || distinguishes numericPairs b137 || distinguishes (singletonReturnKey 10) b137) = true := by
  rw [baseline137, Bool.true_or]

def b138 : Bucket := ([446, 181, 235], [[3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by decide +kernel

private theorem baseline138 : (mixedCheck b138 || distinguishes numericPairs b138) = true := by
  rw [show mixedCheck b138 = true from (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true), Bool.true_or]

private theorem pass138 : (mixedCheck b138 || distinguishes numericPairs b138 || distinguishes (singletonReturnKey 10) b138) = true := by
  rw [baseline138, Bool.true_or]

def b139 : Bucket := ([450, 147, 203], [[4, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by decide +kernel

private theorem baseline139 : (mixedCheck b139 || distinguishes numericPairs b139) = true := by
  rw [show mixedCheck b139 = true from (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true), Bool.true_or]

private theorem pass139 : (mixedCheck b139 || distinguishes numericPairs b139 || distinguishes (singletonReturnKey 10) b139) = true := by
  rw [baseline139, Bool.true_or]

def b140 : Bucket := ([452, 191, 231], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by decide +kernel

private theorem baseline140 : (mixedCheck b140 || distinguishes numericPairs b140) = true := by
  rw [show mixedCheck b140 = true from (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true), Bool.true_or]

private theorem pass140 : (mixedCheck b140 || distinguishes numericPairs b140 || distinguishes (singletonReturnKey 10) b140) = true := by
  rw [baseline140, Bool.true_or]

def b141 : Bucket := ([455, 161, 213], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by decide +kernel

private theorem baseline141 : (mixedCheck b141 || distinguishes numericPairs b141) = true := by
  rw [show mixedCheck b141 = true from (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true), Bool.true_or]

private theorem pass141 : (mixedCheck b141 || distinguishes numericPairs b141 || distinguishes (singletonReturnKey 10) b141) = true := by
  rw [baseline141, Bool.true_or]

def b142 : Bucket := ([455, 171, 205], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by decide +kernel

private theorem baseline142 : (mixedCheck b142 || distinguishes numericPairs b142) = true := by
  rw [show mixedCheck b142 = true from (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true), Bool.true_or]

private theorem pass142 : (mixedCheck b142 || distinguishes numericPairs b142 || distinguishes (singletonReturnKey 10) b142) = true := by
  rw [baseline142, Bool.true_or]

def b143 : Bucket := ([455, 175, 250], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by decide +kernel

private theorem baseline143 : (mixedCheck b143 || distinguishes numericPairs b143) = true := by
  have hleft := numericEmptyOnes_eq_prefix [3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericEmptyOnes_eq_prefix [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1] 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericEmptyOnes [3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] ≠ numericEmptyOnes [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : numericMixedCheck b143 = true :=
    numericMixedCheck_singletons_of_doubleton (a := [3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]) (b := [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]) rfl different
  rw [← numericMixedCheck_eq b143, pass, Bool.true_or]

private theorem pass143 : (mixedCheck b143 || distinguishes numericPairs b143 || distinguishes (singletonReturnKey 10) b143) = true := by
  rw [baseline143, Bool.true_or]

def b144 : Bucket := ([455, 177, 248], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by decide +kernel

private theorem baseline144 : (mixedCheck b144 || distinguishes numericPairs b144) = true := by
  rw [show mixedCheck b144 = true from (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true), Bool.true_or]

private theorem pass144 : (mixedCheck b144 || distinguishes numericPairs b144 || distinguishes (singletonReturnKey 10) b144) = true := by
  rw [baseline144, Bool.true_or]

def b145 : Bucket := ([455, 180, 245], [[3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by decide +kernel

private theorem baseline145 : (mixedCheck b145 || distinguishes numericPairs b145) = true := by
  rw [show mixedCheck b145 = true from (numericMixedCheck_eq b145).symm.trans (by decide +kernel : numericMixedCheck b145 = true), Bool.true_or]

private theorem pass145 : (mixedCheck b145 || distinguishes numericPairs b145 || distinguishes (singletonReturnKey 10) b145) = true := by
  rw [baseline145, Bool.true_or]

def b146 : Bucket := ([456, 171, 255], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by decide +kernel

private theorem baseline146 : (mixedCheck b146 || distinguishes numericPairs b146) = true := by
  rw [show mixedCheck b146 = true from (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true), Bool.true_or]

private theorem pass146 : (mixedCheck b146 || distinguishes numericPairs b146 || distinguishes (singletonReturnKey 10) b146) = true := by
  rw [baseline146, Bool.true_or]

def b147 : Bucket := ([456, 201, 225], [[7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by decide +kernel

private theorem baseline147 : (mixedCheck b147 || distinguishes numericPairs b147) = true := by
  rw [show mixedCheck b147 = true from (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true), Bool.true_or]

private theorem pass147 : (mixedCheck b147 || distinguishes numericPairs b147 || distinguishes (singletonReturnKey 10) b147) = true := by
  rw [baseline147, Bool.true_or]

def b148 : Bucket := ([457, 166, 207], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by decide +kernel

private theorem baseline148 : (mixedCheck b148 || distinguishes numericPairs b148) = true := by
  rw [show mixedCheck b148 = true from (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true), Bool.true_or]

private theorem pass148 : (mixedCheck b148 || distinguishes numericPairs b148 || distinguishes (singletonReturnKey 10) b148) = true := by
  rw [baseline148, Bool.true_or]

def b149 : Bucket := ([458, 190, 238], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by decide +kernel

private theorem baseline149 : (mixedCheck b149 || distinguishes numericPairs b149) = true := by
  rw [show mixedCheck b149 = true from (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true), Bool.true_or]

private theorem pass149 : (mixedCheck b149 || distinguishes numericPairs b149 || distinguishes (singletonReturnKey 10) b149) = true := by
  rw [baseline149, Bool.true_or]

def b150 : Bucket := ([460, 180, 250], [[3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by decide +kernel

private theorem baseline150 : (mixedCheck b150 || distinguishes numericPairs b150) = true := by
  rw [show mixedCheck b150 = true from (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true), Bool.true_or]

private theorem pass150 : (mixedCheck b150 || distinguishes numericPairs b150 || distinguishes (singletonReturnKey 10) b150) = true := by
  rw [baseline150, Bool.true_or]

def b151 : Bucket := ([461, 150, 200], [[5, 5, 5, 5, 5, 4]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by decide +kernel

private theorem baseline151 : (mixedCheck b151 || distinguishes numericPairs b151) = true := by
  rw [show mixedCheck b151 = true from (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true), Bool.true_or]

private theorem pass151 : (mixedCheck b151 || distinguishes numericPairs b151 || distinguishes (singletonReturnKey 10) b151) = true := by
  rw [baseline151, Bool.true_or]

def b152 : Bucket := ([464, 170, 264], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by decide +kernel

private theorem baseline152 : (mixedCheck b152 || distinguishes numericPairs b152) = true := by
  rw [show mixedCheck b152 = true from (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true), Bool.true_or]

private theorem pass152 : (mixedCheck b152 || distinguishes numericPairs b152 || distinguishes (singletonReturnKey 10) b152) = true := by
  rw [baseline152, Bool.true_or]

def b153 : Bucket := ([465, 179, 256], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by decide +kernel

private theorem baseline153 : (mixedCheck b153 || distinguishes numericPairs b153) = true := by
  rw [show mixedCheck b153 = true from (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true), Bool.true_or]

private theorem pass153 : (mixedCheck b153 || distinguishes numericPairs b153 || distinguishes (singletonReturnKey 10) b153) = true := by
  rw [baseline153, Bool.true_or]

def b154 : Bucket := ([465, 180, 255], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by decide +kernel

private theorem baseline154 : (mixedCheck b154 || distinguishes numericPairs b154) = true := by
  rw [show mixedCheck b154 = true from (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true), Bool.true_or]

private theorem pass154 : (mixedCheck b154 || distinguishes numericPairs b154 || distinguishes (singletonReturnKey 10) b154) = true := by
  rw [baseline154, Bool.true_or]

def b155 : Bucket := ([467, 182, 255], [[3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by decide +kernel

private theorem baseline155 : (mixedCheck b155 || distinguishes numericPairs b155) = true := by
  rw [show mixedCheck b155 = true from (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true), Bool.true_or]

private theorem pass155 : (mixedCheck b155 || distinguishes numericPairs b155 || distinguishes (singletonReturnKey 10) b155) = true := by
  rw [baseline155, Bool.true_or]

def b156 : Bucket := ([467, 197, 240], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by decide +kernel

private theorem baseline156 : (mixedCheck b156 || distinguishes numericPairs b156) = true := by
  rw [show mixedCheck b156 = true from (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true), Bool.true_or]

private theorem pass156 : (mixedCheck b156 || distinguishes numericPairs b156 || distinguishes (singletonReturnKey 10) b156) = true := by
  rw [baseline156, Bool.true_or]

def b157 : Bucket := ([468, 177, 261], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by decide +kernel

private theorem baseline157 : (mixedCheck b157 || distinguishes numericPairs b157) = true := by
  rw [show mixedCheck b157 = true from (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true), Bool.true_or]

private theorem pass157 : (mixedCheck b157 || distinguishes numericPairs b157 || distinguishes (singletonReturnKey 10) b157) = true := by
  rw [baseline157, Bool.true_or]

def b158 : Bucket := ([470, 180, 260], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by decide +kernel

private theorem baseline158 : (mixedCheck b158 || distinguishes numericPairs b158) = true := by
  rw [show mixedCheck b158 = true from (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true), Bool.true_or]

private theorem pass158 : (mixedCheck b158 || distinguishes numericPairs b158 || distinguishes (singletonReturnKey 10) b158) = true := by
  rw [baseline158, Bool.true_or]

def b159 : Bucket := ([470, 200, 240], [[10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by decide +kernel

private theorem baseline159 : (mixedCheck b159 || distinguishes numericPairs b159) = true := by
  rw [show mixedCheck b159 = true from (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true), Bool.true_or]

private theorem pass159 : (mixedCheck b159 || distinguishes numericPairs b159 || distinguishes (singletonReturnKey 10) b159) = true := by
  rw [baseline159, Bool.true_or]

def b160 : Bucket := ([471, 177, 213], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by decide +kernel

private theorem baseline160 : (mixedCheck b160 || distinguishes numericPairs b160) = true := by
  rw [show mixedCheck b160 = true from (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true), Bool.true_or]

private theorem pass160 : (mixedCheck b160 || distinguishes numericPairs b160 || distinguishes (singletonReturnKey 10) b160) = true := by
  rw [baseline160, Bool.true_or]

def b161 : Bucket := ([471, 177, 264], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by decide +kernel

private theorem baseline161 : (mixedCheck b161 || distinguishes numericPairs b161) = true := by
  rw [show mixedCheck b161 = true from (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true), Bool.true_or]

private theorem pass161 : (mixedCheck b161 || distinguishes numericPairs b161 || distinguishes (singletonReturnKey 10) b161) = true := by
  rw [baseline161, Bool.true_or]

def b162 : Bucket := ([477, 177, 270], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by decide +kernel

private theorem baseline162 : (mixedCheck b162 || distinguishes numericPairs b162) = true := by
  rw [show mixedCheck b162 = true from (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true), Bool.true_or]

private theorem pass162 : (mixedCheck b162 || distinguishes numericPairs b162 || distinguishes (singletonReturnKey 10) b162) = true := by
  rw [baseline162, Bool.true_or]

def b163 : Bucket := ([477, 192, 255], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by decide +kernel

private theorem baseline163 : (mixedCheck b163 || distinguishes numericPairs b163) = true := by
  rw [show mixedCheck b163 = true from (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true), Bool.true_or]

private theorem pass163 : (mixedCheck b163 || distinguishes numericPairs b163 || distinguishes (singletonReturnKey 10) b163) = true := by
  rw [baseline163, Bool.true_or]

def b164 : Bucket := ([478, 168, 226], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by decide +kernel

private theorem baseline164 : (mixedCheck b164 || distinguishes numericPairs b164) = true := by
  rw [show mixedCheck b164 = true from (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true), Bool.true_or]

private theorem pass164 : (mixedCheck b164 || distinguishes numericPairs b164 || distinguishes (singletonReturnKey 10) b164) = true := by
  rw [baseline164, Bool.true_or]

def b165 : Bucket := ([478, 200, 248], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by decide +kernel

private theorem baseline165 : (mixedCheck b165 || distinguishes numericPairs b165) = true := by
  rw [show mixedCheck b165 = true from (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true), Bool.true_or]

private theorem pass165 : (mixedCheck b165 || distinguishes numericPairs b165 || distinguishes (singletonReturnKey 10) b165) = true := by
  rw [baseline165, Bool.true_or]

def b166 : Bucket := ([480, 159, 221], [[4, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by decide +kernel

private theorem baseline166 : (mixedCheck b166 || distinguishes numericPairs b166) = true := by
  rw [show mixedCheck b166 = true from (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true), Bool.true_or]

private theorem pass166 : (mixedCheck b166 || distinguishes numericPairs b166 || distinguishes (singletonReturnKey 10) b166) = true := by
  rw [baseline166, Bool.true_or]

def b167 : Bucket := ([481, 176, 275], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by decide +kernel

private theorem baseline167 : (mixedCheck b167 || distinguishes numericPairs b167) = true := by
  rw [show mixedCheck b167 = true from (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true), Bool.true_or]

private theorem pass167 : (mixedCheck b167 || distinguishes numericPairs b167 || distinguishes (singletonReturnKey 10) b167) = true := by
  rw [baseline167, Bool.true_or]

def b168 : Bucket := ([483, 159, 224], [[4, 4, 4, 4, 4, 4, 3, 2]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by decide +kernel

private theorem baseline168 : (mixedCheck b168 || distinguishes numericPairs b168) = true := by
  rw [show mixedCheck b168 = true from (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true), Bool.true_or]

private theorem pass168 : (mixedCheck b168 || distinguishes numericPairs b168 || distinguishes (singletonReturnKey 10) b168) = true := by
  rw [baseline168, Bool.true_or]

def b169 : Bucket := ([483, 180, 273], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by decide +kernel

private theorem baseline169 : (mixedCheck b169 || distinguishes numericPairs b169) = true := by
  rw [show mixedCheck b169 = true from (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true), Bool.true_or]

private theorem pass169 : (mixedCheck b169 || distinguishes numericPairs b169 || distinguishes (singletonReturnKey 10) b169) = true := by
  rw [baseline169, Bool.true_or]

def b170 : Bucket := ([485, 151, 220], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by decide +kernel

private theorem baseline170 : (mixedCheck b170 || distinguishes numericPairs b170) = true := by
  rw [show mixedCheck b170 = true from (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true), Bool.true_or]

private theorem pass170 : (mixedCheck b170 || distinguishes numericPairs b170 || distinguishes (singletonReturnKey 10) b170) = true := by
  rw [baseline170, Bool.true_or]

def b171 : Bucket := ([486, 180, 276], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by decide +kernel

private theorem baseline171 : (mixedCheck b171 || distinguishes numericPairs b171) = true := by
  rw [show mixedCheck b171 = true from (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true), Bool.true_or]

private theorem pass171 : (mixedCheck b171 || distinguishes numericPairs b171 || distinguishes (singletonReturnKey 10) b171) = true := by
  rw [baseline171, Bool.true_or]

def b172 : Bucket := ([492, 207, 255], [[11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by decide +kernel

private theorem baseline172 : (mixedCheck b172 || distinguishes numericPairs b172) = true := by
  rw [show mixedCheck b172 = true from (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true), Bool.true_or]

private theorem pass172 : (mixedCheck b172 || distinguishes numericPairs b172 || distinguishes (singletonReturnKey 10) b172) = true := by
  rw [baseline172, Bool.true_or]

def b173 : Bucket := ([497, 161, 241], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by decide +kernel

private theorem baseline173 : (mixedCheck b173 || distinguishes numericPairs b173) = true := by
  rw [show mixedCheck b173 = true from (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true), Bool.true_or]

private theorem pass173 : (mixedCheck b173 || distinguishes numericPairs b173 || distinguishes (singletonReturnKey 10) b173) = true := by
  rw [baseline173, Bool.true_or]

def b174 : Bucket := ([498, 158, 226], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by decide +kernel

private theorem baseline174 : (mixedCheck b174 || distinguishes numericPairs b174) = true := by
  rw [show mixedCheck b174 = true from (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true), Bool.true_or]

private theorem pass174 : (mixedCheck b174 || distinguishes numericPairs b174 || distinguishes (singletonReturnKey 10) b174) = true := by
  rw [baseline174, Bool.true_or]

def b175 : Bucket := ([498, 207, 261], [[11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by decide +kernel

private theorem baseline175 : (mixedCheck b175 || distinguishes numericPairs b175) = true := by
  rw [show mixedCheck b175 = true from (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true), Bool.true_or]

private theorem pass175 : (mixedCheck b175 || distinguishes numericPairs b175 || distinguishes (singletonReturnKey 10) b175) = true := by
  rw [baseline175, Bool.true_or]

def b176 : Bucket := ([501, 174, 249], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by decide +kernel

private theorem baseline176 : (mixedCheck b176 || distinguishes numericPairs b176) = true := by
  rw [show mixedCheck b176 = true from (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true), Bool.true_or]

private theorem pass176 : (mixedCheck b176 || distinguishes numericPairs b176 || distinguishes (singletonReturnKey 10) b176) = true := by
  rw [baseline176, Bool.true_or]

def b177 : Bucket := ([505, 153, 231], [[4, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by decide +kernel

private theorem baseline177 : (mixedCheck b177 || distinguishes numericPairs b177) = true := by
  rw [show mixedCheck b177 = true from (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true), Bool.true_or]

private theorem pass177 : (mixedCheck b177 || distinguishes numericPairs b177 || distinguishes (singletonReturnKey 10) b177) = true := by
  rw [baseline177, Bool.true_or]

def b178 : Bucket := ([505, 166, 239], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by decide +kernel

private theorem baseline178 : (mixedCheck b178 || distinguishes numericPairs b178) = true := by
  rw [show mixedCheck b178 = true from (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true), Bool.true_or]

private theorem pass178 : (mixedCheck b178 || distinguishes numericPairs b178 || distinguishes (singletonReturnKey 10) b178) = true := by
  rw [baseline178, Bool.true_or]

def b179 : Bucket := ([506, 170, 244], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by decide +kernel

private theorem baseline179 : (mixedCheck b179 || distinguishes numericPairs b179) = true := by
  rw [show mixedCheck b179 = true from (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true), Bool.true_or]

private theorem pass179 : (mixedCheck b179 || distinguishes numericPairs b179 || distinguishes (singletonReturnKey 10) b179) = true := by
  rw [baseline179, Bool.true_or]

def b180 : Bucket := ([508, 212, 266], [[12, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by decide +kernel

private theorem baseline180 : (mixedCheck b180 || distinguishes numericPairs b180) = true := by
  rw [show mixedCheck b180 = true from (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true), Bool.true_or]

private theorem pass180 : (mixedCheck b180 || distinguishes numericPairs b180 || distinguishes (singletonReturnKey 10) b180) = true := by
  rw [baseline180, Bool.true_or]

def b181 : Bucket := ([510, 175, 240], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by decide +kernel

private theorem baseline181 : (mixedCheck b181 || distinguishes numericPairs b181) = true := by
  rw [show mixedCheck b181 = true from (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true), Bool.true_or]

private theorem pass181 : (mixedCheck b181 || distinguishes numericPairs b181 || distinguishes (singletonReturnKey 10) b181) = true := by
  rw [baseline181, Bool.true_or]

def b182 : Bucket := ([510, 180, 300], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by decide +kernel

private theorem baseline182 : (mixedCheck b182 || distinguishes numericPairs b182) = true := by
  rw [show mixedCheck b182 = true from (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true), Bool.true_or]

private theorem pass182 : (mixedCheck b182 || distinguishes numericPairs b182 || distinguishes (singletonReturnKey 10) b182) = true := by
  rw [baseline182, Bool.true_or]

def b183 : Bucket := ([510, 192, 288], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by decide +kernel

private theorem baseline183 : (mixedCheck b183 || distinguishes numericPairs b183) = true := by
  rw [show mixedCheck b183 = true from (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true), Bool.true_or]

private theorem pass183 : (mixedCheck b183 || distinguishes numericPairs b183 || distinguishes (singletonReturnKey 10) b183) = true := by
  rw [baseline183, Bool.true_or]

def b184 : Bucket := ([512, 212, 270], [[12, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by decide +kernel

private theorem baseline184 : (mixedCheck b184 || distinguishes numericPairs b184) = true := by
  rw [show mixedCheck b184 = true from (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true), Bool.true_or]

private theorem pass184 : (mixedCheck b184 || distinguishes numericPairs b184 || distinguishes (singletonReturnKey 10) b184) = true := by
  rw [baseline184, Bool.true_or]

def b185 : Bucket := ([513, 210, 273], [[8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by decide +kernel

private theorem baseline185 : (mixedCheck b185 || distinguishes numericPairs b185) = true := by
  rw [show mixedCheck b185 = true from (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true), Bool.true_or]

private theorem pass185 : (mixedCheck b185 || distinguishes numericPairs b185 || distinguishes (singletonReturnKey 10) b185) = true := by
  rw [baseline185, Bool.true_or]

def b186 : Bucket := ([515, 167, 263], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by decide +kernel

private theorem baseline186 : (mixedCheck b186 || distinguishes numericPairs b186) = true := by
  rw [show mixedCheck b186 = true from (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true), Bool.true_or]

private theorem pass186 : (mixedCheck b186 || distinguishes numericPairs b186 || distinguishes (singletonReturnKey 10) b186) = true := by
  rw [baseline186, Bool.true_or]

def b187 : Bucket := ([515, 183, 241], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by decide +kernel

private theorem baseline187 : (mixedCheck b187 || distinguishes numericPairs b187) = true := by
  rw [show mixedCheck b187 = true from (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true), Bool.true_or]

private theorem pass187 : (mixedCheck b187 || distinguishes numericPairs b187 || distinguishes (singletonReturnKey 10) b187) = true := by
  rw [baseline187, Bool.true_or]

def b188 : Bucket := ([515, 185, 300], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by decide +kernel

private theorem baseline188 : (mixedCheck b188 || distinguishes numericPairs b188) = true := by
  rw [show mixedCheck b188 = true from (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true), Bool.true_or]

private theorem pass188 : (mixedCheck b188 || distinguishes numericPairs b188 || distinguishes (singletonReturnKey 10) b188) = true := by
  rw [baseline188, Bool.true_or]

def b189 : Bucket := ([518, 215, 273], [[13, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by decide +kernel

private theorem baseline189 : (mixedCheck b189 || distinguishes numericPairs b189) = true := by
  rw [show mixedCheck b189 = true from (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true), Bool.true_or]

private theorem pass189 : (mixedCheck b189 || distinguishes numericPairs b189 || distinguishes (singletonReturnKey 10) b189) = true := by
  rw [baseline189, Bool.true_or]

def b190 : Bucket := ([519, 201, 288], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by decide +kernel

private theorem baseline190 : (mixedCheck b190 || distinguishes numericPairs b190) = true := by
  rw [show mixedCheck b190 = true from (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true), Bool.true_or]

private theorem pass190 : (mixedCheck b190 || distinguishes numericPairs b190 || distinguishes (singletonReturnKey 10) b190) = true := by
  rw [baseline190, Bool.true_or]

def b191 : Bucket := ([520, 202, 288], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by decide +kernel

private theorem baseline191 : (mixedCheck b191 || distinguishes numericPairs b191) = true := by
  rw [show mixedCheck b191 = true from (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true), Bool.true_or]

private theorem pass191 : (mixedCheck b191 || distinguishes numericPairs b191 || distinguishes (singletonReturnKey 10) b191) = true := by
  rw [baseline191, Bool.true_or]

def chunk02 : List Bucket := [b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191]

theorem chunk02_checks : chunk02.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk02, List.all_cons, List.all_nil, Bool.true_and, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191]

theorem chunk02_keys : chunk02.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk02, List.all_cons, List.all_nil, Bool.true_and, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191]

end AllDiagrams.NumericCompact29
