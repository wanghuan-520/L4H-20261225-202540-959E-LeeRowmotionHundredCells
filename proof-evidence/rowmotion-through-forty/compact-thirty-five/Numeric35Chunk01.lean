import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b128 : Bucket := ([579, 303, 240], [[17, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline128 : (mixedCheck b128 || distinguishes numericPairs b128) = true := by
  rw [show mixedCheck b128 = true from (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true), Bool.true_or]

private theorem pass128 : (mixedCheck b128 || distinguishes numericPairs b128 || distinguishes (singletonReturnSignature [10,15]) b128) = true := by
  rw [baseline128, Bool.true_or]

def b129 : Bucket := ([580, 236, 308], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline129 : (mixedCheck b129 || distinguishes numericPairs b129) = true := by
  rw [show mixedCheck b129 = true from (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true), Bool.true_or]

private theorem pass129 : (mixedCheck b129 || distinguishes numericPairs b129 || distinguishes (singletonReturnSignature [10,15]) b129) = true := by
  rw [baseline129, Bool.true_or]

def b130 : Bucket := ([582, 210, 266], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline130 : (mixedCheck b130 || distinguishes numericPairs b130) = true := by
  rw [show mixedCheck b130 = true from (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true), Bool.true_or]

private theorem pass130 : (mixedCheck b130 || distinguishes numericPairs b130 || distinguishes (singletonReturnSignature [10,15]) b130) = true := by
  rw [baseline130, Bool.true_or]

def b131 : Bucket := ([584, 238, 310], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline131 : (mixedCheck b131 || distinguishes numericPairs b131) = true := by
  rw [show mixedCheck b131 = true from (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true), Bool.true_or]

private theorem pass131 : (mixedCheck b131 || distinguishes numericPairs b131 || distinguishes (singletonReturnSignature [10,15]) b131) = true := by
  rw [baseline131, Bool.true_or]

def b132 : Bucket := ([586, 251, 299], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline132 : (mixedCheck b132 || distinguishes numericPairs b132) = true := by
  rw [show mixedCheck b132 = true from (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true), Bool.true_or]

private theorem pass132 : (mixedCheck b132 || distinguishes numericPairs b132 || distinguishes (singletonReturnSignature [10,15]) b132) = true := by
  rw [baseline132, Bool.true_or]

def b133 : Bucket := ([591, 225, 330], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline133 : (mixedCheck b133 || distinguishes numericPairs b133) = true := by
  rw [show mixedCheck b133 = true from (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true), Bool.true_or]

private theorem pass133 : (mixedCheck b133 || distinguishes numericPairs b133 || distinguishes (singletonReturnSignature [10,15]) b133) = true := by
  rw [baseline133, Bool.true_or]

def b134 : Bucket := ([594, 228, 330], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline134 : (mixedCheck b134 || distinguishes numericPairs b134) = true := by
  rw [show mixedCheck b134 = true from (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true), Bool.true_or]

private theorem pass134 : (mixedCheck b134 || distinguishes numericPairs b134 || distinguishes (singletonReturnSignature [10,15]) b134) = true := by
  rw [baseline134, Bool.true_or]

def b135 : Bucket := ([595, 214, 273], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline135 : (mixedCheck b135 || distinguishes numericPairs b135) = true := by
  rw [show mixedCheck b135 = true from (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true), Bool.true_or]

private theorem pass135 : (mixedCheck b135 || distinguishes numericPairs b135 || distinguishes (singletonReturnSignature [10,15]) b135) = true := by
  rw [baseline135, Bool.true_or]

def b136 : Bucket := ([596, 225, 335], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline136 : (mixedCheck b136 || distinguishes numericPairs b136) = true := by
  rw [show mixedCheck b136 = true from (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true), Bool.true_or]

private theorem pass136 : (mixedCheck b136 || distinguishes numericPairs b136 || distinguishes (singletonReturnSignature [10,15]) b136) = true := by
  rw [baseline136, Bool.true_or]

def b137 : Bucket := ([596, 231, 329], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline137 : (mixedCheck b137 || distinguishes numericPairs b137) = true := by
  rw [show mixedCheck b137 = true from (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true), Bool.true_or]

private theorem pass137 : (mixedCheck b137 || distinguishes numericPairs b137 || distinguishes (singletonReturnSignature [10,15]) b137) = true := by
  rw [baseline137, Bool.true_or]

def b138 : Bucket := ([599, 209, 285], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline138 : (mixedCheck b138 || distinguishes numericPairs b138) = true := by
  rw [show mixedCheck b138 = true from (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true), Bool.true_or]

private theorem pass138 : (mixedCheck b138 || distinguishes numericPairs b138 || distinguishes (singletonReturnSignature [10,15]) b138) = true := by
  rw [baseline138, Bool.true_or]

def b139 : Bucket := ([600, 224, 340], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline139 : (mixedCheck b139 || distinguishes numericPairs b139) = true := by
  rw [show mixedCheck b139 = true from (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true), Bool.true_or]

private theorem pass139 : (mixedCheck b139 || distinguishes numericPairs b139 || distinguishes (singletonReturnSignature [10,15]) b139) = true := by
  rw [baseline139, Bool.true_or]

def b140 : Bucket := ([602, 251, 315], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline140 : (mixedCheck b140 || distinguishes numericPairs b140) = true := by
  rw [show mixedCheck b140 = true from (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true), Bool.true_or]

private theorem pass140 : (mixedCheck b140 || distinguishes numericPairs b140 || distinguishes (singletonReturnSignature [10,15]) b140) = true := by
  rw [baseline140, Bool.true_or]

def b141 : Bucket := ([605, 225, 277], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline141 : (mixedCheck b141 || distinguishes numericPairs b141) = true := by
  rw [show mixedCheck b141 = true from (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true), Bool.true_or]

private theorem pass141 : (mixedCheck b141 || distinguishes numericPairs b141 || distinguishes (singletonReturnSignature [10,15]) b141) = true := by
  rw [baseline141, Bool.true_or]

def b142 : Bucket := ([608, 250, 322], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline142 : (mixedCheck b142 || distinguishes numericPairs b142) = true := by
  rw [show mixedCheck b142 = true from (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true), Bool.true_or]

private theorem pass142 : (mixedCheck b142 || distinguishes numericPairs b142 || distinguishes (singletonReturnSignature [10,15]) b142) = true := by
  rw [baseline142, Bool.true_or]

def b143 : Bucket := ([610, 231, 343], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline143 : (mixedCheck b143 || distinguishes numericPairs b143) = true := by
  rw [show mixedCheck b143 = true from (numericMixedCheck_eq b143).symm.trans (by decide +kernel : numericMixedCheck b143 = true), Bool.true_or]

private theorem pass143 : (mixedCheck b143 || distinguishes numericPairs b143 || distinguishes (singletonReturnSignature [10,15]) b143) = true := by
  rw [baseline143, Bool.true_or]

def b144 : Bucket := ([610, 240, 334], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline144 : (mixedCheck b144 || distinguishes numericPairs b144) = true := by
  rw [show mixedCheck b144 = true from (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true), Bool.true_or]

private theorem pass144 : (mixedCheck b144 || distinguishes numericPairs b144 || distinguishes (singletonReturnSignature [10,15]) b144) = true := by
  rw [baseline144, Bool.true_or]

def b145 : Bucket := ([615, 234, 345], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1], [7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline145 : (mixedCheck b145 || distinguishes numericPairs b145) = true := by
  have pass : numericMixedCheck b145 = true :=
    numericMixedCheck_of_doubleton (a := [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]) (b := [7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1] 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b145, pass, Bool.true_or]

private theorem pass145 : (mixedCheck b145 || distinguishes numericPairs b145 || distinguishes (singletonReturnSignature [10,15]) b145) = true := by
  rw [baseline145, Bool.true_or]

def b146 : Bucket := ([615, 235, 344], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline146 : (mixedCheck b146 || distinguishes numericPairs b146) = true := by
  rw [show mixedCheck b146 = true from (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true), Bool.true_or]

private theorem pass146 : (mixedCheck b146 || distinguishes numericPairs b146 || distinguishes (singletonReturnSignature [10,15]) b146) = true := by
  rw [baseline146, Bool.true_or]

def b147 : Bucket := ([616, 235, 345], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline147 : (mixedCheck b147 || distinguishes numericPairs b147) = true := by
  rw [show mixedCheck b147 = true from (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true), Bool.true_or]

private theorem pass147 : (mixedCheck b147 || distinguishes numericPairs b147 || distinguishes (singletonReturnSignature [10,15]) b147) = true := by
  rw [baseline147, Bool.true_or]

def b148 : Bucket := ([618, 225, 357], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline148 : (mixedCheck b148 || distinguishes numericPairs b148) = true := by
  rw [show mixedCheck b148 = true from (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true), Bool.true_or]

private theorem pass148 : (mixedCheck b148 || distinguishes numericPairs b148 || distinguishes (singletonReturnSignature [10,15]) b148) = true := by
  rw [baseline148, Bool.true_or]

def b149 : Bucket := ([620, 244, 340], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline149 : (mixedCheck b149 || distinguishes numericPairs b149) = true := by
  rw [show mixedCheck b149 = true from (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true), Bool.true_or]

private theorem pass149 : (mixedCheck b149 || distinguishes numericPairs b149 || distinguishes (singletonReturnSignature [10,15]) b149) = true := by
  rw [baseline149, Bool.true_or]

def b150 : Bucket := ([621, 231, 285], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline150 : (mixedCheck b150 || distinguishes numericPairs b150) = true := by
  rw [show mixedCheck b150 = true from (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true), Bool.true_or]

private theorem pass150 : (mixedCheck b150 || distinguishes numericPairs b150 || distinguishes (singletonReturnSignature [10,15]) b150) = true := by
  rw [baseline150, Bool.true_or]

def b151 : Bucket := ([622, 216, 298], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline151 : (mixedCheck b151 || distinguishes numericPairs b151) = true := by
  rw [show mixedCheck b151 = true from (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true), Bool.true_or]

private theorem pass151 : (mixedCheck b151 || distinguishes numericPairs b151 || distinguishes (singletonReturnSignature [10,15]) b151) = true := by
  rw [baseline151, Bool.true_or]

def b152 : Bucket := ([624, 259, 329], [[3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline152 : (mixedCheck b152 || distinguishes numericPairs b152) = true := by
  rw [show mixedCheck b152 = true from (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true), Bool.true_or]

private theorem pass152 : (mixedCheck b152 || distinguishes numericPairs b152 || distinguishes (singletonReturnSignature [10,15]) b152) = true := by
  rw [baseline152, Bool.true_or]

def b153 : Bucket := ([624, 273, 315], [[7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline153 : (mixedCheck b153 || distinguishes numericPairs b153) = true := by
  rw [show mixedCheck b153 = true from (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true), Bool.true_or]

private theorem pass153 : (mixedCheck b153 || distinguishes numericPairs b153 || distinguishes (singletonReturnSignature [10,15]) b153) = true := by
  rw [baseline153, Bool.true_or]

def b154 : Bucket := ([627, 231, 360], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline154 : (mixedCheck b154 || distinguishes numericPairs b154) = true := by
  rw [show mixedCheck b154 = true from (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true), Bool.true_or]

private theorem pass154 : (mixedCheck b154 || distinguishes numericPairs b154 || distinguishes (singletonReturnSignature [10,15]) b154) = true := by
  rw [baseline154, Bool.true_or]

def b155 : Bucket := ([629, 263, 330], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline155 : (mixedCheck b155 || distinguishes numericPairs b155) = true := by
  rw [show mixedCheck b155 = true from (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true), Bool.true_or]

private theorem pass155 : (mixedCheck b155 || distinguishes numericPairs b155 || distinguishes (singletonReturnSignature [10,15]) b155) = true := by
  rw [baseline155, Bool.true_or]

def b156 : Bucket := ([632, 266, 330], [[10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline156 : (mixedCheck b156 || distinguishes numericPairs b156) = true := by
  rw [show mixedCheck b156 = true from (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true), Bool.true_or]

private theorem pass156 : (mixedCheck b156 || distinguishes numericPairs b156 || distinguishes (singletonReturnSignature [10,15]) b156) = true := by
  rw [baseline156, Bool.true_or]

def b157 : Bucket := ([633, 252, 345], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline157 : (mixedCheck b157 || distinguishes numericPairs b157) = true := by
  rw [show mixedCheck b157 = true from (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true), Bool.true_or]

private theorem pass157 : (mixedCheck b157 || distinguishes numericPairs b157 || distinguishes (singletonReturnSignature [10,15]) b157) = true := by
  rw [baseline157, Bool.true_or]

def b158 : Bucket := ([640, 240, 364], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline158 : (mixedCheck b158 || distinguishes numericPairs b158) = true := by
  rw [show mixedCheck b158 = true from (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true), Bool.true_or]

private theorem pass158 : (mixedCheck b158 || distinguishes numericPairs b158 || distinguishes (singletonReturnSignature [10,15]) b158) = true := by
  rw [baseline158, Bool.true_or]

def b159 : Bucket := ([640, 246, 358], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline159 : (mixedCheck b159 || distinguishes numericPairs b159) = true := by
  rw [show mixedCheck b159 = true from (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true), Bool.true_or]

private theorem pass159 : (mixedCheck b159 || distinguishes numericPairs b159 || distinguishes (singletonReturnSignature [10,15]) b159) = true := by
  rw [baseline159, Bool.true_or]

def b160 : Bucket := ([642, 237, 369], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline160 : (mixedCheck b160 || distinguishes numericPairs b160) = true := by
  rw [show mixedCheck b160 = true from (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true), Bool.true_or]

private theorem pass160 : (mixedCheck b160 || distinguishes numericPairs b160 || distinguishes (singletonReturnSignature [10,15]) b160) = true := by
  rw [baseline160, Bool.true_or]

def b161 : Bucket := ([644, 237, 371], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline161 : (mixedCheck b161 || distinguishes numericPairs b161) = true := by
  rw [show mixedCheck b161 = true from (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true), Bool.true_or]

private theorem pass161 : (mixedCheck b161 || distinguishes numericPairs b161 || distinguishes (singletonReturnSignature [10,15]) b161) = true := by
  rw [baseline161, Bool.true_or]

def b162 : Bucket := ([644, 253, 355], [[3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline162 : (mixedCheck b162 || distinguishes numericPairs b162) = true := by
  rw [show mixedCheck b162 = true from (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true), Bool.true_or]

private theorem pass162 : (mixedCheck b162 || distinguishes numericPairs b162 || distinguishes (singletonReturnSignature [10,15]) b162) = true := by
  rw [baseline162, Bool.true_or]

def b163 : Bucket := ([644, 258, 350], [[3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline163 : (mixedCheck b163 || distinguishes numericPairs b163) = true := by
  rw [show mixedCheck b163 = true from (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true), Bool.true_or]

private theorem pass163 : (mixedCheck b163 || distinguishes numericPairs b163 || distinguishes (singletonReturnSignature [10,15]) b163) = true := by
  rw [baseline163, Bool.true_or]

def b164 : Bucket := ([646, 266, 344], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline164 : (mixedCheck b164 || distinguishes numericPairs b164) = true := by
  rw [show mixedCheck b164 = true from (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true), Bool.true_or]

private theorem pass164 : (mixedCheck b164 || distinguishes numericPairs b164 || distinguishes (singletonReturnSignature [10,15]) b164) = true := by
  rw [baseline164, Bool.true_or]

def b165 : Bucket := ([655, 237, 382], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline165 : (mixedCheck b165 || distinguishes numericPairs b165) = true := by
  rw [show mixedCheck b165 = true from (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true), Bool.true_or]

private theorem pass165 : (mixedCheck b165 || distinguishes numericPairs b165 || distinguishes (singletonReturnSignature [10,15]) b165) = true := by
  rw [baseline165, Bool.true_or]

def b166 : Bucket := ([658, 246, 376], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline166 : (mixedCheck b166 || distinguishes numericPairs b166) = true := by
  rw [show mixedCheck b166 = true from (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true), Bool.true_or]

private theorem pass166 : (mixedCheck b166 || distinguishes numericPairs b166 || distinguishes (singletonReturnSignature [10,15]) b166) = true := by
  rw [baseline166, Bool.true_or]

def b167 : Bucket := ([658, 249, 373], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline167 : (mixedCheck b167 || distinguishes numericPairs b167) = true := by
  rw [show mixedCheck b167 = true from (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true), Bool.true_or]

private theorem pass167 : (mixedCheck b167 || distinguishes numericPairs b167 || distinguishes (singletonReturnSignature [10,15]) b167) = true := by
  rw [baseline167, Bool.true_or]

def b168 : Bucket := ([660, 243, 381], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline168 : (mixedCheck b168 || distinguishes numericPairs b168) = true := by
  rw [show mixedCheck b168 = true from (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true), Bool.true_or]

private theorem pass168 : (mixedCheck b168 || distinguishes numericPairs b168 || distinguishes (singletonReturnSignature [10,15]) b168) = true := by
  rw [baseline168, Bool.true_or]

def b169 : Bucket := ([660, 252, 372], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline169 : (mixedCheck b169 || distinguishes numericPairs b169) = true := by
  rw [show mixedCheck b169 = true from (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true), Bool.true_or]

private theorem pass169 : (mixedCheck b169 || distinguishes numericPairs b169 || distinguishes (singletonReturnSignature [10,15]) b169) = true := by
  rw [baseline169, Bool.true_or]

def b170 : Bucket := ([660, 260, 364], [[3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline170 : (mixedCheck b170 || distinguishes numericPairs b170) = true := by
  rw [show mixedCheck b170 = true from (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true), Bool.true_or]

private theorem pass170 : (mixedCheck b170 || distinguishes numericPairs b170 || distinguishes (singletonReturnSignature [10,15]) b170) = true := by
  rw [baseline170, Bool.true_or]

def b171 : Bucket := ([661, 214, 317], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline171 : (mixedCheck b171 || distinguishes numericPairs b171) = true := by
  rw [show mixedCheck b171 = true from (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true), Bool.true_or]

private theorem pass171 : (mixedCheck b171 || distinguishes numericPairs b171 || distinguishes (singletonReturnSignature [10,15]) b171) = true := by
  rw [baseline171, Bool.true_or]

def b172 : Bucket := ([663, 237, 390], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline172 : (mixedCheck b172 || distinguishes numericPairs b172) = true := by
  rw [show mixedCheck b172 = true from (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true), Bool.true_or]

private theorem pass172 : (mixedCheck b172 || distinguishes numericPairs b172 || distinguishes (singletonReturnSignature [10,15]) b172) = true := by
  rw [baseline172, Bool.true_or]

def b173 : Bucket := ([664, 249, 379], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline173 : (mixedCheck b173 || distinguishes numericPairs b173) = true := by
  rw [show mixedCheck b173 = true from (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true), Bool.true_or]

private theorem pass173 : (mixedCheck b173 || distinguishes numericPairs b173 || distinguishes (singletonReturnSignature [10,15]) b173) = true := by
  rw [baseline173, Bool.true_or]

def b174 : Bucket := ([665, 209, 329], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline174 : (mixedCheck b174 || distinguishes numericPairs b174) = true := by
  rw [show mixedCheck b174 = true from (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true), Bool.true_or]

private theorem pass174 : (mixedCheck b174 || distinguishes numericPairs b174 || distinguishes (singletonReturnSignature [10,15]) b174) = true := by
  rw [baseline174, Bool.true_or]

def b175 : Bucket := ([665, 239, 390], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline175 : (mixedCheck b175 || distinguishes numericPairs b175) = true := by
  rw [show mixedCheck b175 = true from (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true), Bool.true_or]

private theorem pass175 : (mixedCheck b175 || distinguishes numericPairs b175 || distinguishes (singletonReturnSignature [10,15]) b175) = true := by
  rw [baseline175, Bool.true_or]

def b176 : Bucket := ([669, 228, 339], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline176 : (mixedCheck b176 || distinguishes numericPairs b176) = true := by
  rw [show mixedCheck b176 = true from (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true), Bool.true_or]

private theorem pass176 : (mixedCheck b176 || distinguishes numericPairs b176 || distinguishes (singletonReturnSignature [10,15]) b176) = true := by
  rw [baseline176, Bool.true_or]

def b177 : Bucket := ([670, 252, 382], [[3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline177 : (mixedCheck b177 || distinguishes numericPairs b177) = true := by
  rw [show mixedCheck b177 = true from (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true), Bool.true_or]

private theorem pass177 : (mixedCheck b177 || distinguishes numericPairs b177 || distinguishes (singletonReturnSignature [10,15]) b177) = true := by
  rw [baseline177, Bool.true_or]

def b178 : Bucket := ([672, 244, 392], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline178 : (mixedCheck b178 || distinguishes numericPairs b178) = true := by
  rw [show mixedCheck b178 = true from (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true), Bool.true_or]

private theorem pass178 : (mixedCheck b178 || distinguishes numericPairs b178 || distinguishes (singletonReturnSignature [10,15]) b178) = true := by
  rw [baseline178, Bool.true_or]

def b179 : Bucket := ([672, 279, 357], [[11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline179 : (mixedCheck b179 || distinguishes numericPairs b179) = true := by
  rw [show mixedCheck b179 = true from (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true), Bool.true_or]

private theorem pass179 : (mixedCheck b179 || distinguishes numericPairs b179 || distinguishes (singletonReturnSignature [10,15]) b179) = true := by
  rw [baseline179, Bool.true_or]

def b180 : Bucket := ([675, 249, 390], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline180 : (mixedCheck b180 || distinguishes numericPairs b180) = true := by
  rw [show mixedCheck b180 = true from (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true), Bool.true_or]

private theorem pass180 : (mixedCheck b180 || distinguishes numericPairs b180 || distinguishes (singletonReturnSignature [10,15]) b180) = true := by
  rw [baseline180, Bool.true_or]

def b181 : Bucket := ([678, 229, 324], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline181 : (mixedCheck b181 || distinguishes numericPairs b181) = true := by
  rw [show mixedCheck b181 = true from (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true), Bool.true_or]

private theorem pass181 : (mixedCheck b181 || distinguishes numericPairs b181 || distinguishes (singletonReturnSignature [10,15]) b181) = true := by
  rw [baseline181, Bool.true_or]

def b182 : Bucket := ([678, 246, 396], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline182 : (mixedCheck b182 || distinguishes numericPairs b182) = true := by
  rw [show mixedCheck b182 = true from (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true), Bool.true_or]

private theorem pass182 : (mixedCheck b182 || distinguishes numericPairs b182 || distinguishes (singletonReturnSignature [10,15]) b182) = true := by
  rw [baseline182, Bool.true_or]

def b183 : Bucket := ([680, 224, 334], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline183 : (mixedCheck b183 || distinguishes numericPairs b183) = true := by
  rw [show mixedCheck b183 = true from (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true), Bool.true_or]

private theorem pass183 : (mixedCheck b183 || distinguishes numericPairs b183 || distinguishes (singletonReturnSignature [10,15]) b183) = true := by
  rw [baseline183, Bool.true_or]

def b184 : Bucket := ([681, 246, 399], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline184 : (mixedCheck b184 || distinguishes numericPairs b184) = true := by
  rw [show mixedCheck b184 = true from (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true), Bool.true_or]

private theorem pass184 : (mixedCheck b184 || distinguishes numericPairs b184 || distinguishes (singletonReturnSignature [10,15]) b184) = true := by
  rw [baseline184, Bool.true_or]

def b185 : Bucket := ([684, 252, 396], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline185 : (mixedCheck b185 || distinguishes numericPairs b185) = true := by
  rw [show mixedCheck b185 = true from (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true), Bool.true_or]

private theorem pass185 : (mixedCheck b185 || distinguishes numericPairs b185 || distinguishes (singletonReturnSignature [10,15]) b185) = true := by
  rw [baseline185, Bool.true_or]

def b186 : Bucket := ([684, 279, 369], [[11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline186 : (mixedCheck b186 || distinguishes numericPairs b186) = true := by
  rw [show mixedCheck b186 = true from (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true), Bool.true_or]

private theorem pass186 : (mixedCheck b186 || distinguishes numericPairs b186 || distinguishes (singletonReturnSignature [10,15]) b186) = true := by
  rw [baseline186, Bool.true_or]

def b187 : Bucket := ([692, 232, 332], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline187 : (mixedCheck b187 || distinguishes numericPairs b187) = true := by
  rw [show mixedCheck b187 = true from (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true), Bool.true_or]

private theorem pass187 : (mixedCheck b187 || distinguishes numericPairs b187 || distinguishes (singletonReturnSignature [10,15]) b187) = true := by
  rw [baseline187, Bool.true_or]

def b188 : Bucket := ([692, 236, 420], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline188 : (mixedCheck b188 || distinguishes numericPairs b188) = true := by
  rw [show mixedCheck b188 = true from (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true), Bool.true_or]

private theorem pass188 : (mixedCheck b188 || distinguishes numericPairs b188 || distinguishes (singletonReturnSignature [10,15]) b188) = true := by
  rw [baseline188, Bool.true_or]

def b189 : Bucket := ([692, 264, 392], [[3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline189 : (mixedCheck b189 || distinguishes numericPairs b189) = true := by
  rw [show mixedCheck b189 = true from (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true), Bool.true_or]

private theorem pass189 : (mixedCheck b189 || distinguishes numericPairs b189 || distinguishes (singletonReturnSignature [10,15]) b189) = true := by
  rw [baseline189, Bool.true_or]

def b190 : Bucket := ([694, 234, 355], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline190 : (mixedCheck b190 || distinguishes numericPairs b190) = true := by
  rw [show mixedCheck b190 = true from (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true), Bool.true_or]

private theorem pass190 : (mixedCheck b190 || distinguishes numericPairs b190 || distinguishes (singletonReturnSignature [10,15]) b190) = true := by
  rw [baseline190, Bool.true_or]

def b191 : Bucket := ([695, 243, 331], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline191 : (mixedCheck b191 || distinguishes numericPairs b191) = true := by
  rw [show mixedCheck b191 = true from (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true), Bool.true_or]

private theorem pass191 : (mixedCheck b191 || distinguishes numericPairs b191 || distinguishes (singletonReturnSignature [10,15]) b191) = true := by
  rw [baseline191, Bool.true_or]

def b192 : Bucket := ([695, 247, 412], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline192 : (mixedCheck b192 || distinguishes numericPairs b192) = true := by
  rw [show mixedCheck b192 = true from (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true), Bool.true_or]

private theorem pass192 : (mixedCheck b192 || distinguishes numericPairs b192 || distinguishes (singletonReturnSignature [10,15]) b192) = true := by
  rw [baseline192, Bool.true_or]

def b193 : Bucket := ([696, 246, 414], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline193 : (mixedCheck b193 || distinguishes numericPairs b193) = true := by
  rw [show mixedCheck b193 = true from (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true), Bool.true_or]

private theorem pass193 : (mixedCheck b193 || distinguishes numericPairs b193 || distinguishes (singletonReturnSignature [10,15]) b193) = true := by
  rw [baseline193, Bool.true_or]

def b194 : Bucket := ([699, 267, 396], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline194 : (mixedCheck b194 || distinguishes numericPairs b194) = true := by
  rw [show mixedCheck b194 = true from (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true), Bool.true_or]

private theorem pass194 : (mixedCheck b194 || distinguishes numericPairs b194 || distinguishes (singletonReturnSignature [10,15]) b194) = true := by
  rw [baseline194, Bool.true_or]

def b195 : Bucket := ([700, 268, 396], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline195 : (mixedCheck b195 || distinguishes numericPairs b195) = true := by
  rw [show mixedCheck b195 = true from (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true), Bool.true_or]

private theorem pass195 : (mixedCheck b195 || distinguishes numericPairs b195 || distinguishes (singletonReturnSignature [10,15]) b195) = true := by
  rw [baseline195, Bool.true_or]

def b196 : Bucket := ([701, 245, 420], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline196 : (mixedCheck b196 || distinguishes numericPairs b196) = true := by
  rw [show mixedCheck b196 = true from (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true), Bool.true_or]

private theorem pass196 : (mixedCheck b196 || distinguishes numericPairs b196 || distinguishes (singletonReturnSignature [10,15]) b196) = true := by
  rw [baseline196, Bool.true_or]

def b197 : Bucket := ([701, 260, 405], [[3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline197 : (mixedCheck b197 || distinguishes numericPairs b197) = true := by
  rw [show mixedCheck b197 = true from (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true), Bool.true_or]

private theorem pass197 : (mixedCheck b197 || distinguishes numericPairs b197 || distinguishes (singletonReturnSignature [10,15]) b197) = true := by
  rw [baseline197, Bool.true_or]

def b198 : Bucket := ([705, 257, 412], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline198 : (mixedCheck b198 || distinguishes numericPairs b198) = true := by
  rw [show mixedCheck b198 = true from (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true), Bool.true_or]

private theorem pass198 : (mixedCheck b198 || distinguishes numericPairs b198 || distinguishes (singletonReturnSignature [10,15]) b198) = true := by
  rw [baseline198, Bool.true_or]

def b199 : Bucket := ([705, 261, 408], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline199 : (mixedCheck b199 || distinguishes numericPairs b199) = true := by
  rw [show mixedCheck b199 = true from (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true), Bool.true_or]

private theorem pass199 : (mixedCheck b199 || distinguishes numericPairs b199 || distinguishes (singletonReturnSignature [10,15]) b199) = true := by
  rw [baseline199, Bool.true_or]

def b200 : Bucket := ([706, 290, 380], [[12, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline200 : (mixedCheck b200 || distinguishes numericPairs b200) = true := by
  rw [show mixedCheck b200 = true from (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true), Bool.true_or]

private theorem pass200 : (mixedCheck b200 || distinguishes numericPairs b200 || distinguishes (singletonReturnSignature [10,15]) b200) = true := by
  rw [baseline200, Bool.true_or]

def b201 : Bucket := ([707, 249, 422], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline201 : (mixedCheck b201 || distinguishes numericPairs b201) = true := by
  rw [show mixedCheck b201 = true from (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true), Bool.true_or]

private theorem pass201 : (mixedCheck b201 || distinguishes numericPairs b201 || distinguishes (singletonReturnSignature [10,15]) b201) = true := by
  rw [baseline201, Bool.true_or]

def b202 : Bucket := ([707, 264, 407], [[3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline202 : (mixedCheck b202 || distinguishes numericPairs b202) = true := by
  rw [show mixedCheck b202 = true from (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true), Bool.true_or]

private theorem pass202 : (mixedCheck b202 || distinguishes numericPairs b202 || distinguishes (singletonReturnSignature [10,15]) b202) = true := by
  rw [baseline202, Bool.true_or]

def b203 : Bucket := ([708, 252, 420], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline203 : (mixedCheck b203 || distinguishes numericPairs b203) = true := by
  rw [show mixedCheck b203 = true from (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true), Bool.true_or]

private theorem pass203 : (mixedCheck b203 || distinguishes numericPairs b203 || distinguishes (singletonReturnSignature [10,15]) b203) = true := by
  rw [baseline203, Bool.true_or]

def b204 : Bucket := ([710, 246, 340], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline204 : (mixedCheck b204 || distinguishes numericPairs b204) = true := by
  rw [show mixedCheck b204 = true from (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true), Bool.true_or]

private theorem pass204 : (mixedCheck b204 || distinguishes numericPairs b204 || distinguishes (singletonReturnSignature [10,15]) b204) = true := by
  rw [baseline204, Bool.true_or]

def b205 : Bucket := ([713, 227, 341], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline205 : (mixedCheck b205 || distinguishes numericPairs b205) = true := by
  rw [show mixedCheck b205 = true from (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true), Bool.true_or]

private theorem pass205 : (mixedCheck b205 || distinguishes numericPairs b205 || distinguishes (singletonReturnSignature [10,15]) b205) = true := by
  rw [baseline205, Bool.true_or]

def b206 : Bucket := ([714, 216, 336], [[4, 4, 4, 4, 4, 4, 4, 4, 3]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline206 : (mixedCheck b206 || distinguishes numericPairs b206) = true := by
  rw [show mixedCheck b206 = true from (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true), Bool.true_or]

private theorem pass206 : (mixedCheck b206 || distinguishes numericPairs b206 || distinguishes (singletonReturnSignature [10,15]) b206) = true := by
  rw [baseline206, Bool.true_or]

def b207 : Bucket := ([714, 254, 424], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline207 : (mixedCheck b207 || distinguishes numericPairs b207) = true := by
  rw [show mixedCheck b207 = true from (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true), Bool.true_or]

private theorem pass207 : (mixedCheck b207 || distinguishes numericPairs b207 || distinguishes (singletonReturnSignature [10,15]) b207) = true := by
  rw [baseline207, Bool.true_or]

def b208 : Bucket := ([716, 243, 352], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline208 : (mixedCheck b208 || distinguishes numericPairs b208) = true := by
  rw [show mixedCheck b208 = true from (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true), Bool.true_or]

private theorem pass208 : (mixedCheck b208 || distinguishes numericPairs b208 || distinguishes (singletonReturnSignature [10,15]) b208) = true := by
  rw [baseline208, Bool.true_or]

def b209 : Bucket := ([716, 250, 430], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline209 : (mixedCheck b209 || distinguishes numericPairs b209) = true := by
  have pass : numericMixedCheck b209 = true :=
    numericMixedCheck_of_doubleton (a := [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]) (b := [7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] 224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b209, pass, Bool.true_or]

private theorem pass209 : (mixedCheck b209 || distinguishes numericPairs b209 || distinguishes (singletonReturnSignature [10,15]) b209) = true := by
  rw [baseline209, Bool.true_or]

def b210 : Bucket := ([716, 290, 390], [[12, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline210 : (mixedCheck b210 || distinguishes numericPairs b210) = true := by
  rw [show mixedCheck b210 = true from (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true), Bool.true_or]

private theorem pass210 : (mixedCheck b210 || distinguishes numericPairs b210 || distinguishes (singletonReturnSignature [10,15]) b210) = true := by
  rw [baseline210, Bool.true_or]

def b211 : Bucket := ([717, 252, 429], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline211 : (mixedCheck b211 || distinguishes numericPairs b211) = true := by
  rw [show mixedCheck b211 = true from (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true), Bool.true_or]

private theorem pass211 : (mixedCheck b211 || distinguishes numericPairs b211 || distinguishes (singletonReturnSignature [10,15]) b211) = true := by
  rw [baseline211, Bool.true_or]

def b212 : Bucket := ([720, 254, 430], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline212 : (mixedCheck b212 || distinguishes numericPairs b212) = true := by
  rw [show mixedCheck b212 = true from (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true), Bool.true_or]

private theorem pass212 : (mixedCheck b212 || distinguishes numericPairs b212 || distinguishes (singletonReturnSignature [10,15]) b212) = true := by
  rw [baseline212, Bool.true_or]

def b213 : Bucket := ([722, 236, 358], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline213 : (mixedCheck b213 || distinguishes numericPairs b213) = true := by
  rw [show mixedCheck b213 = true from (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true), Bool.true_or]

private theorem pass213 : (mixedCheck b213 || distinguishes numericPairs b213 || distinguishes (singletonReturnSignature [10,15]) b213) = true := by
  rw [baseline213, Bool.true_or]

def b214 : Bucket := ([723, 255, 432], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline214 : (mixedCheck b214 || distinguishes numericPairs b214) = true := by
  rw [show mixedCheck b214 = true from (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true), Bool.true_or]

private theorem pass214 : (mixedCheck b214 || distinguishes numericPairs b214 || distinguishes (singletonReturnSignature [10,15]) b214) = true := by
  rw [baseline214, Bool.true_or]

def b215 : Bucket := ([723, 259, 428], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline215 : (mixedCheck b215 || distinguishes numericPairs b215) = true := by
  rw [show mixedCheck b215 = true from (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true), Bool.true_or]

private theorem pass215 : (mixedCheck b215 || distinguishes numericPairs b215 || distinguishes (singletonReturnSignature [10,15]) b215) = true := by
  rw [baseline215, Bool.true_or]

def b216 : Bucket := ([724, 254, 434], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline216 : (mixedCheck b216 || distinguishes numericPairs b216) = true := by
  rw [show mixedCheck b216 = true from (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true), Bool.true_or]

private theorem pass216 : (mixedCheck b216 || distinguishes numericPairs b216 || distinguishes (singletonReturnSignature [10,15]) b216) = true := by
  rw [baseline216, Bool.true_or]

def b217 : Bucket := ([725, 259, 430], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline217 : (mixedCheck b217 || distinguishes numericPairs b217) = true := by
  rw [show mixedCheck b217 = true from (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true), Bool.true_or]

private theorem pass217 : (mixedCheck b217 || distinguishes numericPairs b217 || distinguishes (singletonReturnSignature [10,15]) b217) = true := by
  rw [baseline217, Bool.true_or]

def b218 : Bucket := ([726, 255, 435], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline218 : (mixedCheck b218 || distinguishes numericPairs b218) = true := by
  rw [show mixedCheck b218 = true from (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true), Bool.true_or]

private theorem pass218 : (mixedCheck b218 || distinguishes numericPairs b218 || distinguishes (singletonReturnSignature [10,15]) b218) = true := by
  rw [baseline218, Bool.true_or]

def b219 : Bucket := ([729, 294, 399], [[8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline219 : (mixedCheck b219 || distinguishes numericPairs b219) = true := by
  rw [show mixedCheck b219 = true from (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true), Bool.true_or]

private theorem pass219 : (mixedCheck b219 || distinguishes numericPairs b219 || distinguishes (singletonReturnSignature [10,15]) b219) = true := by
  rw [baseline219, Bool.true_or]

def b220 : Bucket := ([730, 258, 436], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline220 : (mixedCheck b220 || distinguishes numericPairs b220) = true := by
  rw [show mixedCheck b220 = true from (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true), Bool.true_or]

private theorem pass220 : (mixedCheck b220 || distinguishes numericPairs b220 || distinguishes (singletonReturnSignature [10,15]) b220) = true := by
  rw [baseline220, Bool.true_or]

def b221 : Bucket := ([734, 224, 370], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline221 : (mixedCheck b221 || distinguishes numericPairs b221) = true := by
  rw [show mixedCheck b221 = true from (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true), Bool.true_or]

private theorem pass221 : (mixedCheck b221 || distinguishes numericPairs b221 || distinguishes (singletonReturnSignature [10,15]) b221) = true := by
  rw [baseline221, Bool.true_or]

def b222 : Bucket := ([734, 248, 362], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline222 : (mixedCheck b222 || distinguishes numericPairs b222) = true := by
  rw [show mixedCheck b222 = true from (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true), Bool.true_or]

private theorem pass222 : (mixedCheck b222 || distinguishes numericPairs b222 || distinguishes (singletonReturnSignature [10,15]) b222) = true := by
  rw [baseline222, Bool.true_or]

def b223 : Bucket := ([734, 299, 399], [[13, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline223 : (mixedCheck b223 || distinguishes numericPairs b223) = true := by
  rw [show mixedCheck b223 = true from (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true), Bool.true_or]

private theorem pass223 : (mixedCheck b223 || distinguishes numericPairs b223 || distinguishes (singletonReturnSignature [10,15]) b223) = true := by
  rw [baseline223, Bool.true_or]

def b224 : Bucket := ([735, 264, 358], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline224 : (mixedCheck b224 || distinguishes numericPairs b224) = true := by
  rw [show mixedCheck b224 = true from (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true), Bool.true_or]

private theorem pass224 : (mixedCheck b224 || distinguishes numericPairs b224 || distinguishes (singletonReturnSignature [10,15]) b224) = true := by
  rw [baseline224, Bool.true_or]

def b225 : Bucket := ([735, 279, 420], [[8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline225 : (mixedCheck b225 || distinguishes numericPairs b225) = true := by
  rw [show mixedCheck b225 = true from (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true), Bool.true_or]

private theorem pass225 : (mixedCheck b225 || distinguishes numericPairs b225 || distinguishes (singletonReturnSignature [10,15]) b225) = true := by
  rw [baseline225, Bool.true_or]

def b226 : Bucket := ([736, 245, 455], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline226 : (mixedCheck b226 || distinguishes numericPairs b226) = true := by
  rw [show mixedCheck b226 = true from (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true), Bool.true_or]

private theorem pass226 : (mixedCheck b226 || distinguishes numericPairs b226 || distinguishes (singletonReturnSignature [10,15]) b226) = true := by
  rw [baseline226, Bool.true_or]

def b227 : Bucket := ([736, 266, 434], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline227 : (mixedCheck b227 || distinguishes numericPairs b227) = true := by
  rw [show mixedCheck b227 = true from (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true), Bool.true_or]

private theorem pass227 : (mixedCheck b227 || distinguishes numericPairs b227 || distinguishes (singletonReturnSignature [10,15]) b227) = true := by
  rw [baseline227, Bool.true_or]

def b228 : Bucket := ([740, 264, 440], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline228 : (mixedCheck b228 || distinguishes numericPairs b228) = true := by
  rw [show mixedCheck b228 = true from (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true), Bool.true_or]

private theorem pass228 : (mixedCheck b228 || distinguishes numericPairs b228 || distinguishes (singletonReturnSignature [10,15]) b228) = true := by
  rw [baseline228, Bool.true_or]

def b229 : Bucket := ([742, 299, 407], [[13, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline229 : (mixedCheck b229 || distinguishes numericPairs b229) = true := by
  rw [show mixedCheck b229 = true from (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true), Bool.true_or]

private theorem pass229 : (mixedCheck b229 || distinguishes numericPairs b229 || distinguishes (singletonReturnSignature [10,15]) b229) = true := by
  rw [baseline229, Bool.true_or]

def b230 : Bucket := ([744, 288, 420], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline230 : (mixedCheck b230 || distinguishes numericPairs b230) = true := by
  rw [show mixedCheck b230 = true from (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true), Bool.true_or]

private theorem pass230 : (mixedCheck b230 || distinguishes numericPairs b230 || distinguishes (singletonReturnSignature [10,15]) b230) = true := by
  rw [baseline230, Bool.true_or]

def b231 : Bucket := ([745, 235, 359], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline231 : (mixedCheck b231 || distinguishes numericPairs b231) = true := by
  rw [show mixedCheck b231 = true from (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true), Bool.true_or]

private theorem pass231 : (mixedCheck b231 || distinguishes numericPairs b231 || distinguishes (singletonReturnSignature [10,15]) b231) = true := by
  rw [baseline231, Bool.true_or]

def b232 : Bucket := ([745, 268, 441], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline232 : (mixedCheck b232 || distinguishes numericPairs b232) = true := by
  rw [show mixedCheck b232 = true from (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true), Bool.true_or]

private theorem pass232 : (mixedCheck b232 || distinguishes numericPairs b232 || distinguishes (singletonReturnSignature [10,15]) b232) = true := by
  rw [baseline232, Bool.true_or]

def b233 : Bucket := ([746, 236, 374], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline233 : (mixedCheck b233 || distinguishes numericPairs b233) = true := by
  rw [show mixedCheck b233 = true from (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true), Bool.true_or]

private theorem pass233 : (mixedCheck b233 || distinguishes numericPairs b233 || distinguishes (singletonReturnSignature [10,15]) b233) = true := by
  rw [baseline233, Bool.true_or]

def b234 : Bucket := ([749, 256, 376], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline234 : (mixedCheck b234 || distinguishes numericPairs b234) = true := by
  rw [show mixedCheck b234 = true from (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true), Bool.true_or]

private theorem pass234 : (mixedCheck b234 || distinguishes numericPairs b234 || distinguishes (singletonReturnSignature [10,15]) b234) = true := by
  rw [baseline234, Bool.true_or]

def b235 : Bucket := ([749, 258, 455], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline235 : (mixedCheck b235 || distinguishes numericPairs b235) = true := by
  have hleft := numericEmptyOnes_eq_prefix [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] 168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericEmptyOnes_eq_prefix [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] 168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericEmptyOnes [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] ≠ numericEmptyOnes [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : numericMixedCheck b235 = true :=
    numericMixedCheck_singletons_of_doubleton (a := [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]) (b := [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]) rfl different
  rw [← numericMixedCheck_eq b235, pass, Bool.true_or]

private theorem pass235 : (mixedCheck b235 || distinguishes numericPairs b235 || distinguishes (singletonReturnSignature [10,15]) b235) = true := by
  rw [baseline235, Bool.true_or]

def b236 : Bucket := ([749, 267, 446], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline236 : (mixedCheck b236 || distinguishes numericPairs b236) = true := by
  rw [show mixedCheck b236 = true from (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true), Bool.true_or]

private theorem pass236 : (mixedCheck b236 || distinguishes numericPairs b236 || distinguishes (singletonReturnSignature [10,15]) b236) = true := by
  rw [baseline236, Bool.true_or]

def b237 : Bucket := ([752, 261, 455], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline237 : (mixedCheck b237 || distinguishes numericPairs b237) = true := by
  rw [show mixedCheck b237 = true from (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true), Bool.true_or]

private theorem pass237 : (mixedCheck b237 || distinguishes numericPairs b237 || distinguishes (singletonReturnSignature [10,15]) b237) = true := by
  rw [baseline237, Bool.true_or]

def b238 : Bucket := ([753, 249, 468], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline238 : (mixedCheck b238 || distinguishes numericPairs b238) = true := by
  rw [show mixedCheck b238 = true from (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true), Bool.true_or]

private theorem pass238 : (mixedCheck b238 || distinguishes numericPairs b238 || distinguishes (singletonReturnSignature [10,15]) b238) = true := by
  rw [baseline238, Bool.true_or]

def b239 : Bucket := ([756, 265, 455], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline239 : (mixedCheck b239 || distinguishes numericPairs b239) = true := by
  rw [show mixedCheck b239 = true from (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true), Bool.true_or]

private theorem pass239 : (mixedCheck b239 || distinguishes numericPairs b239 || distinguishes (singletonReturnSignature [10,15]) b239) = true := by
  rw [baseline239, Bool.true_or]

def b240 : Bucket := ([756, 270, 370], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline240 : (mixedCheck b240 || distinguishes numericPairs b240) = true := by
  rw [show mixedCheck b240 = true from (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true), Bool.true_or]

private theorem pass240 : (mixedCheck b240 || distinguishes numericPairs b240 || distinguishes (singletonReturnSignature [10,15]) b240) = true := by
  rw [baseline240, Bool.true_or]

def b241 : Bucket := ([756, 306, 414], [[14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline241 : (mixedCheck b241 || distinguishes numericPairs b241) = true := by
  rw [show mixedCheck b241 = true from (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true), Bool.true_or]

private theorem pass241 : (mixedCheck b241 || distinguishes numericPairs b241 || distinguishes (singletonReturnSignature [10,15]) b241) = true := by
  rw [baseline241, Bool.true_or]

def b242 : Bucket := ([759, 282, 441], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline242 : (mixedCheck b242 || distinguishes numericPairs b242) = true := by
  rw [show mixedCheck b242 = true from (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true), Bool.true_or]

private theorem pass242 : (mixedCheck b242 || distinguishes numericPairs b242 || distinguishes (singletonReturnSignature [10,15]) b242) = true := by
  rw [baseline242, Bool.true_or]

def b243 : Bucket := ([760, 256, 468], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline243 : (mixedCheck b243 || distinguishes numericPairs b243) = true := by
  rw [show mixedCheck b243 = true from (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true), Bool.true_or]

private theorem pass243 : (mixedCheck b243 || distinguishes numericPairs b243 || distinguishes (singletonReturnSignature [10,15]) b243) = true := by
  rw [baseline243, Bool.true_or]

def b244 : Bucket := ([761, 242, 401], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline244 : (mixedCheck b244 || distinguishes numericPairs b244) = true := by
  rw [show mixedCheck b244 = true from (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true), Bool.true_or]

private theorem pass244 : (mixedCheck b244 || distinguishes numericPairs b244 || distinguishes (singletonReturnSignature [10,15]) b244) = true := by
  rw [baseline244, Bool.true_or]

def b245 : Bucket := ([761, 265, 460], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline245 : (mixedCheck b245 || distinguishes numericPairs b245) = true := by
  rw [show mixedCheck b245 = true from (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true), Bool.true_or]

private theorem pass245 : (mixedCheck b245 || distinguishes numericPairs b245 || distinguishes (singletonReturnSignature [10,15]) b245) = true := by
  rw [baseline245, Bool.true_or]

def b246 : Bucket := ([762, 306, 420], [[14, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline246 : (mixedCheck b246 || distinguishes numericPairs b246) = true := by
  rw [show mixedCheck b246 = true from (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true), Bool.true_or]

private theorem pass246 : (mixedCheck b246 || distinguishes numericPairs b246 || distinguishes (singletonReturnSignature [10,15]) b246) = true := by
  rw [baseline246, Bool.true_or]

def b247 : Bucket := ([764, 263, 465], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline247 : (mixedCheck b247 || distinguishes numericPairs b247) = true := by
  rw [show mixedCheck b247 = true from (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true), Bool.true_or]

private theorem pass247 : (mixedCheck b247 || distinguishes numericPairs b247 || distinguishes (singletonReturnSignature [10,15]) b247) = true := by
  rw [baseline247, Bool.true_or]

def b248 : Bucket := ([769, 241, 368], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline248 : (mixedCheck b248 || distinguishes numericPairs b248) = true := by
  rw [show mixedCheck b248 = true from (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true), Bool.true_or]

private theorem pass248 : (mixedCheck b248 || distinguishes numericPairs b248 || distinguishes (singletonReturnSignature [10,15]) b248) = true := by
  rw [baseline248, Bool.true_or]

def b249 : Bucket := ([769, 261, 388], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline249 : (mixedCheck b249 || distinguishes numericPairs b249) = true := by
  rw [show mixedCheck b249 = true from (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true), Bool.true_or]

private theorem pass249 : (mixedCheck b249 || distinguishes numericPairs b249 || distinguishes (singletonReturnSignature [10,15]) b249) = true := by
  rw [baseline249, Bool.true_or]

def b250 : Bucket := ([770, 264, 470], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline250 : (mixedCheck b250 || distinguishes numericPairs b250) = true := by
  rw [show mixedCheck b250 = true from (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true), Bool.true_or]

private theorem pass250 : (mixedCheck b250 || distinguishes numericPairs b250 || distinguishes (singletonReturnSignature [10,15]) b250) = true := by
  rw [baseline250, Bool.true_or]

def b251 : Bucket := ([770, 267, 467], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline251 : (mixedCheck b251 || distinguishes numericPairs b251) = true := by
  rw [show mixedCheck b251 = true from (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true), Bool.true_or]

private theorem pass251 : (mixedCheck b251 || distinguishes numericPairs b251 || distinguishes (singletonReturnSignature [10,15]) b251) = true := by
  rw [baseline251, Bool.true_or]

def b252 : Bucket := ([772, 311, 425], [[15, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline252 : (mixedCheck b252 || distinguishes numericPairs b252) = true := by
  rw [show mixedCheck b252 = true from (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true), Bool.true_or]

private theorem pass252 : (mixedCheck b252 || distinguishes numericPairs b252 || distinguishes (singletonReturnSignature [10,15]) b252) = true := by
  rw [baseline252, Bool.true_or]

def b253 : Bucket := ([775, 251, 370], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline253 : (mixedCheck b253 || distinguishes numericPairs b253) = true := by
  rw [show mixedCheck b253 = true from (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true), Bool.true_or]

private theorem pass253 : (mixedCheck b253 || distinguishes numericPairs b253 || distinguishes (singletonReturnSignature [10,15]) b253) = true := by
  rw [baseline253, Bool.true_or]

def b254 : Bucket := ([776, 232, 374], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline254 : (mixedCheck b254 || distinguishes numericPairs b254) = true := by
  rw [show mixedCheck b254 = true from (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true), Bool.true_or]

private theorem pass254 : (mixedCheck b254 || distinguishes numericPairs b254 || distinguishes (singletonReturnSignature [10,15]) b254) = true := by
  rw [baseline254, Bool.true_or]

def b255 : Bucket := ([776, 311, 429], [[15, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline255 : (mixedCheck b255 || distinguishes numericPairs b255) = true := by
  rw [show mixedCheck b255 = true from (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true), Bool.true_or]

private theorem pass255 : (mixedCheck b255 || distinguishes numericPairs b255 || distinguishes (singletonReturnSignature [10,15]) b255) = true := by
  rw [baseline255, Bool.true_or]

def chunk01 : List Bucket := [b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255]

theorem chunk01_checks : chunk01.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255]

theorem chunk01_keys : chunk01.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255]

end AllDiagrams.NumericCompact35
