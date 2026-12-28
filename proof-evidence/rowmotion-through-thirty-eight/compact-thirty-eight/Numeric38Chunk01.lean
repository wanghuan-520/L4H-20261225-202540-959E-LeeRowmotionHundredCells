import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b128 : Bucket := ([658, 281, 338], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline128 : (mixedCheck b128 || distinguishes numericPairs b128) = true := by
  rw [show mixedCheck b128 = true from (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true), Bool.true_or]

private theorem pass128 : (mixedCheck b128 || distinguishes numericPairs b128 || distinguishes area38Feature b128) = true := by
  rw [baseline128, Bool.true_or]

def b129 : Bucket := ([660, 261, 360], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline129 : (mixedCheck b129 || distinguishes numericPairs b129) = true := by
  rw [show mixedCheck b129 = true from (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true), Bool.true_or]

private theorem pass129 : (mixedCheck b129 || distinguishes numericPairs b129 || distinguishes area38Feature b129) = true := by
  rw [baseline129, Bool.true_or]

def b130 : Bucket := ([661, 275, 347], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline130 : (mixedCheck b130 || distinguishes numericPairs b130) = true := by
  rw [show mixedCheck b130 = true from (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true), Bool.true_or]

private theorem pass130 : (mixedCheck b130 || distinguishes numericPairs b130 || distinguishes area38Feature b130) = true := by
  rw [baseline130, Bool.true_or]

def b131 : Bucket := ([664, 238, 306], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline131 : (mixedCheck b131 || distinguishes numericPairs b131) = true := by
  rw [show mixedCheck b131 = true from (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true), Bool.true_or]

private theorem pass131 : (mixedCheck b131 || distinguishes numericPairs b131 || distinguishes area38Feature b131) = true := by
  rw [baseline131, Bool.true_or]

def b132 : Bucket := ([664, 274, 351], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline132 : (mixedCheck b132 || distinguishes numericPairs b132) = true := by
  rw [show mixedCheck b132 = true from (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true), Bool.true_or]

private theorem pass132 : (mixedCheck b132 || distinguishes numericPairs b132 || distinguishes area38Feature b132) = true := by
  rw [baseline132, Bool.true_or]

def b133 : Bucket := ([666, 252, 375], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline133 : (mixedCheck b133 || distinguishes numericPairs b133) = true := by
  rw [show mixedCheck b133 = true from (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true), Bool.true_or]

private theorem pass133 : (mixedCheck b133 || distinguishes numericPairs b133 || distinguishes area38Feature b133) = true := by
  rw [baseline133, Bool.true_or]

def b134 : Bucket := ([667, 276, 352], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline134 : (mixedCheck b134 || distinguishes numericPairs b134) = true := by
  rw [show mixedCheck b134 = true from (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true), Bool.true_or]

private theorem pass134 : (mixedCheck b134 || distinguishes numericPairs b134 || distinguishes area38Feature b134) = true := by
  rw [baseline134, Bool.true_or]

def b135 : Bucket := ([668, 349, 280], [[16, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline135 : (mixedCheck b135 || distinguishes numericPairs b135) = true := by
  rw [show mixedCheck b135 = true from (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true), Bool.true_or]

private theorem pass135 : (mixedCheck b135 || distinguishes numericPairs b135 || distinguishes area38Feature b135) = true := by
  rw [baseline135, Bool.true_or]

def b136 : Bucket := ([671, 233, 321], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline136 : (mixedCheck b136 || distinguishes numericPairs b136) = true := by
  rw [show mixedCheck b136 = true from (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true), Bool.true_or]

private theorem pass136 : (mixedCheck b136 || distinguishes numericPairs b136 || distinguishes area38Feature b136) = true := by
  rw [baseline136, Bool.true_or]

def b137 : Bucket := ([672, 273, 360], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline137 : (mixedCheck b137 || distinguishes numericPairs b137) = true := by
  rw [show mixedCheck b137 = true from (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true), Bool.true_or]

private theorem pass137 : (mixedCheck b137 || distinguishes numericPairs b137 || distinguishes area38Feature b137) = true := by
  rw [baseline137, Bool.true_or]

def b138 : Bucket := ([674, 271, 364], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline138 : (mixedCheck b138 || distinguishes numericPairs b138) = true := by
  rw [show mixedCheck b138 = true from (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true), Bool.true_or]

private theorem pass138 : (mixedCheck b138 || distinguishes numericPairs b138 || distinguishes area38Feature b138) = true := by
  rw [baseline138, Bool.true_or]

def b139 : Bucket := ([677, 281, 357], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline139 : (mixedCheck b139 || distinguishes numericPairs b139) = true := by
  rw [show mixedCheck b139 = true from (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true), Bool.true_or]

private theorem pass139 : (mixedCheck b139 || distinguishes numericPairs b139 || distinguishes area38Feature b139) = true := by
  rw [baseline139, Bool.true_or]

def b140 : Bucket := ([678, 354, 285], [[17, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline140 : (mixedCheck b140 || distinguishes numericPairs b140) = true := by
  rw [show mixedCheck b140 = true from (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true), Bool.true_or]

private theorem pass140 : (mixedCheck b140 || distinguishes numericPairs b140 || distinguishes area38Feature b140) = true := by
  rw [baseline140, Bool.true_or]

def b141 : Bucket := ([680, 252, 313], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline141 : (mixedCheck b141 || distinguishes numericPairs b141) = true := by
  rw [show mixedCheck b141 = true from (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true), Bool.true_or]

private theorem pass141 : (mixedCheck b141 || distinguishes numericPairs b141 || distinguishes area38Feature b141) = true := by
  rw [baseline141, Bool.true_or]

def b142 : Bucket := ([683, 280, 364], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline142 : (mixedCheck b142 || distinguishes numericPairs b142) = true := by
  rw [show mixedCheck b142 = true from (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true), Bool.true_or]

private theorem pass142 : (mixedCheck b142 || distinguishes numericPairs b142 || distinguishes area38Feature b142) = true := by
  rw [baseline142, Bool.true_or]

def b143 : Bucket := ([684, 357, 288], [[18, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline143 : (mixedCheck b143 || distinguishes numericPairs b143) = true := by
  rw [show mixedCheck b143 = true from (numericMixedCheck_eq b143).symm.trans (by decide +kernel : numericMixedCheck b143 = true), Bool.true_or]

private theorem pass143 : (mixedCheck b143 || distinguishes numericPairs b143 || distinguishes area38Feature b143) = true := by
  rw [baseline143, Bool.true_or]

def b144 : Bucket := ([685, 252, 394], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline144 : (mixedCheck b144 || distinguishes numericPairs b144) = true := by
  rw [show mixedCheck b144 = true from (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true), Bool.true_or]

private theorem pass144 : (mixedCheck b144 || distinguishes numericPairs b144 || distinguishes area38Feature b144) = true := by
  rw [baseline144, Bool.true_or]

def b145 : Bucket := ([686, 277, 370], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline145 : (mixedCheck b145 || distinguishes numericPairs b145) = true := by
  rw [show mixedCheck b145 = true from (numericMixedCheck_eq b145).symm.trans (by decide +kernel : numericMixedCheck b145 = true), Bool.true_or]

private theorem pass145 : (mixedCheck b145 || distinguishes numericPairs b145 || distinguishes area38Feature b145) = true := by
  rw [baseline145, Bool.true_or]

def b146 : Bucket := ([686, 358, 289], [[19, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline146 : (mixedCheck b146 || distinguishes numericPairs b146) = true := by
  rw [show mixedCheck b146 = true from (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true), Bool.true_or]

private theorem pass146 : (mixedCheck b146 || distinguishes numericPairs b146 || distinguishes area38Feature b146) = true := by
  rw [baseline146, Bool.true_or]

def b147 : Bucket := ([687, 276, 372], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline147 : (mixedCheck b147 || distinguishes numericPairs b147) = true := by
  rw [show mixedCheck b147 = true from (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true), Bool.true_or]

private theorem pass147 : (mixedCheck b147 || distinguishes numericPairs b147 || distinguishes area38Feature b147) = true := by
  rw [baseline147, Bool.true_or]

def b148 : Bucket := ([690, 261, 390], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline148 : (mixedCheck b148 || distinguishes numericPairs b148) = true := by
  rw [show mixedCheck b148 = true from (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true), Bool.true_or]

private theorem pass148 : (mixedCheck b148 || distinguishes numericPairs b148 || distinguishes area38Feature b148) = true := by
  rw [baseline148, Bool.true_or]

def b149 : Bucket := ([691, 278, 374], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline149 : (mixedCheck b149 || distinguishes numericPairs b149) = true := by
  rw [show mixedCheck b149 = true from (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true), Bool.true_or]

private theorem pass149 : (mixedCheck b149 || distinguishes numericPairs b149 || distinguishes area38Feature b149) = true := by
  rw [baseline149, Bool.true_or]

def b150 : Bucket := ([694, 240, 334], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline150 : (mixedCheck b150 || distinguishes numericPairs b150) = true := by
  rw [show mixedCheck b150 = true from (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true), Bool.true_or]

private theorem pass150 : (mixedCheck b150 || distinguishes numericPairs b150 || distinguishes area38Feature b150) = true := by
  rw [baseline150, Bool.true_or]

def b151 : Bucket := ([696, 258, 321], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline151 : (mixedCheck b151 || distinguishes numericPairs b151) = true := by
  rw [show mixedCheck b151 = true from (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true), Bool.true_or]

private theorem pass151 : (mixedCheck b151 || distinguishes numericPairs b151 || distinguishes area38Feature b151) = true := by
  rw [baseline151, Bool.true_or]

def b152 : Bucket := ([699, 252, 408], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline152 : (mixedCheck b152 || distinguishes numericPairs b152) = true := by
  rw [show mixedCheck b152 = true from (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true), Bool.true_or]

private theorem pass152 : (mixedCheck b152 || distinguishes numericPairs b152 || distinguishes area38Feature b152) = true := by
  rw [baseline152, Bool.true_or]

def b153 : Bucket := ([700, 261, 400], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline153 : (mixedCheck b153 || distinguishes numericPairs b153) = true := by
  rw [show mixedCheck b153 = true from (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true), Bool.true_or]

private theorem pass153 : (mixedCheck b153 || distinguishes numericPairs b153 || distinguishes area38Feature b153) = true := by
  rw [baseline153, Bool.true_or]

def b154 : Bucket := ([700, 273, 388], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline154 : (mixedCheck b154 || distinguishes numericPairs b154) = true := by
  rw [show mixedCheck b154 = true from (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true), Bool.true_or]

private theorem pass154 : (mixedCheck b154 || distinguishes numericPairs b154 || distinguishes area38Feature b154) = true := by
  rw [baseline154, Bool.true_or]

def b155 : Bucket := ([705, 258, 408], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline155 : (mixedCheck b155 || distinguishes numericPairs b155) = true := by
  rw [show mixedCheck b155 = true from (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true), Bool.true_or]

private theorem pass155 : (mixedCheck b155 || distinguishes numericPairs b155 || distinguishes area38Feature b155) = true := by
  rw [baseline155, Bool.true_or]

def b156 : Bucket := ([708, 309, 360], [[7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline156 : (mixedCheck b156 || distinguishes numericPairs b156) = true := by
  rw [show mixedCheck b156 = true from (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true), Bool.true_or]

private theorem pass156 : (mixedCheck b156 || distinguishes numericPairs b156 || distinguishes area38Feature b156) = true := by
  rw [baseline156, Bool.true_or]

def b157 : Bucket := ([710, 277, 394], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline157 : (mixedCheck b157 || distinguishes numericPairs b157) = true := by
  rw [show mixedCheck b157 = true from (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true), Bool.true_or]

private theorem pass157 : (mixedCheck b157 || distinguishes numericPairs b157 || distinguishes area38Feature b157) = true := by
  rw [baseline157, Bool.true_or]

def b158 : Bucket := ([710, 296, 375], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline158 : (mixedCheck b158 || distinguishes numericPairs b158) = true := by
  rw [show mixedCheck b158 = true from (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true), Bool.true_or]

private theorem pass158 : (mixedCheck b158 || distinguishes numericPairs b158 || distinguishes area38Feature b158) = true := by
  rw [baseline158, Bool.true_or]

def b159 : Bucket := ([711, 282, 390], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline159 : (mixedCheck b159 || distinguishes numericPairs b159) = true := by
  rw [show mixedCheck b159 = true from (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true), Bool.true_or]

private theorem pass159 : (mixedCheck b159 || distinguishes numericPairs b159 || distinguishes area38Feature b159) = true := by
  rw [baseline159, Bool.true_or]

def b160 : Bucket := ([713, 299, 375], [[10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline160 : (mixedCheck b160 || distinguishes numericPairs b160) = true := by
  rw [show mixedCheck b160 = true from (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true), Bool.true_or]

private theorem pass160 : (mixedCheck b160 || distinguishes numericPairs b160 || distinguishes area38Feature b160) = true := by
  rw [baseline160, Bool.true_or]

def b161 : Bucket := ([724, 267, 418], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline161 : (mixedCheck b161 || distinguishes numericPairs b161) = true := by
  rw [show mixedCheck b161 = true from (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true), Bool.true_or]

private theorem pass161 : (mixedCheck b161 || distinguishes numericPairs b161 || distinguishes area38Feature b161) = true := by
  rw [baseline161, Bool.true_or]

def b162 : Bucket := ([729, 267, 423], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline162 : (mixedCheck b162 || distinguishes numericPairs b162) = true := by
  rw [show mixedCheck b162 = true from (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true), Bool.true_or]

private theorem pass162 : (mixedCheck b162 || distinguishes numericPairs b162 || distinguishes area38Feature b162) = true := by
  rw [baseline162, Bool.true_or]

def b163 : Bucket := ([730, 299, 392], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline163 : (mixedCheck b163 || distinguishes numericPairs b163) = true := by
  rw [show mixedCheck b163 = true from (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true), Bool.true_or]

private theorem pass163 : (mixedCheck b163 || distinguishes numericPairs b163 || distinguishes area38Feature b163) = true := by
  rw [baseline163, Bool.true_or]

def b164 : Bucket := ([732, 273, 420], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline164 : (mixedCheck b164 || distinguishes numericPairs b164) = true := by
  rw [show mixedCheck b164 = true from (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true), Bool.true_or]

private theorem pass164 : (mixedCheck b164 || distinguishes numericPairs b164 || distinguishes area38Feature b164) = true := by
  rw [baseline164, Bool.true_or]

def b165 : Bucket := ([732, 301, 392], [[3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline165 : (mixedCheck b165 || distinguishes numericPairs b165) = true := by
  rw [show mixedCheck b165 = true from (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true), Bool.true_or]

private theorem pass165 : (mixedCheck b165 || distinguishes numericPairs b165 || distinguishes area38Feature b165) = true := by
  rw [baseline165, Bool.true_or]

def b166 : Bucket := ([739, 238, 356], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline166 : (mixedCheck b166 || distinguishes numericPairs b166) = true := by
  rw [show mixedCheck b166 = true from (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true), Bool.true_or]

private theorem pass166 : (mixedCheck b166 || distinguishes numericPairs b166 || distinguishes area38Feature b166) = true := by
  rw [baseline166, Bool.true_or]

def b167 : Bucket := ([742, 273, 430], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline167 : (mixedCheck b167 || distinguishes numericPairs b167) = true := by
  rw [show mixedCheck b167 = true from (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true), Bool.true_or]

private theorem pass167 : (mixedCheck b167 || distinguishes numericPairs b167 || distinguishes area38Feature b167) = true := by
  rw [baseline167, Bool.true_or]

def b168 : Bucket := ([742, 282, 421], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline168 : (mixedCheck b168 || distinguishes numericPairs b168) = true := by
  rw [show mixedCheck b168 = true from (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true), Bool.true_or]

private theorem pass168 : (mixedCheck b168 || distinguishes numericPairs b168 || distinguishes area38Feature b168) = true := by
  rw [baseline168, Bool.true_or]

def b169 : Bucket := ([743, 289, 415], [[3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline169 : (mixedCheck b169 || distinguishes numericPairs b169) = true := by
  rw [show mixedCheck b169 = true from (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true), Bool.true_or]

private theorem pass169 : (mixedCheck b169 || distinguishes numericPairs b169 || distinguishes area38Feature b169) = true := by
  rw [baseline169, Bool.true_or]

def b170 : Bucket := ([748, 274, 435], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline170 : (mixedCheck b170 || distinguishes numericPairs b170) = true := by
  rw [show mixedCheck b170 = true from (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true), Bool.true_or]

private theorem pass170 : (mixedCheck b170 || distinguishes numericPairs b170 || distinguishes area38Feature b170) = true := by
  rw [baseline170, Bool.true_or]

def b171 : Bucket := ([749, 270, 440], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline171 : (mixedCheck b171 || distinguishes numericPairs b171) = true := by
  rw [show mixedCheck b171 = true from (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true), Bool.true_or]

private theorem pass171 : (mixedCheck b171 || distinguishes numericPairs b171 || distinguishes area38Feature b171) = true := by
  rw [baseline171, Bool.true_or]

def b172 : Bucket := ([749, 297, 413], [[3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline172 : (mixedCheck b172 || distinguishes numericPairs b172) = true := by
  rw [show mixedCheck b172 = true from (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true), Bool.true_or]

private theorem pass172 : (mixedCheck b172 || distinguishes numericPairs b172 || distinguishes area38Feature b172) = true := by
  rw [baseline172, Bool.true_or]

def b173 : Bucket := ([750, 276, 435], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline173 : (mixedCheck b173 || distinguishes numericPairs b173) = true := by
  rw [show mixedCheck b173 = true from (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true), Bool.true_or]

private theorem pass173 : (mixedCheck b173 || distinguishes numericPairs b173 || distinguishes area38Feature b173) = true := by
  rw [baseline173, Bool.true_or]

def b174 : Bucket := ([753, 255, 384], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline174 : (mixedCheck b174 || distinguishes numericPairs b174) = true := by
  rw [show mixedCheck b174 = true from (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true), Bool.true_or]

private theorem pass174 : (mixedCheck b174 || distinguishes numericPairs b174 || distinguishes area38Feature b174) = true := by
  rw [baseline174, Bool.true_or]

def b175 : Bucket := ([754, 275, 440], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline175 : (mixedCheck b175 || distinguishes numericPairs b175) = true := by
  rw [show mixedCheck b175 = true from (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true), Bool.true_or]

private theorem pass175 : (mixedCheck b175 || distinguishes numericPairs b175 || distinguishes area38Feature b175) = true := by
  rw [baseline175, Bool.true_or]

def b176 : Bucket := ([755, 268, 448], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline176 : (mixedCheck b176 || distinguishes numericPairs b176) = true := by
  rw [show mixedCheck b176 = true from (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true), Bool.true_or]

private theorem pass176 : (mixedCheck b176 || distinguishes numericPairs b176 || distinguishes area38Feature b176) = true := by
  rw [baseline176, Bool.true_or]

def b177 : Bucket := ([756, 267, 450], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline177 : (mixedCheck b177 || distinguishes numericPairs b177) = true := by
  rw [show mixedCheck b177 = true from (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true), Bool.true_or]

private theorem pass177 : (mixedCheck b177 || distinguishes numericPairs b177 || distinguishes area38Feature b177) = true := by
  rw [baseline177, Bool.true_or]

def b178 : Bucket := ([762, 256, 366], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline178 : (mixedCheck b178 || distinguishes numericPairs b178) = true := by
  rw [show mixedCheck b178 = true from (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true), Bool.true_or]

private theorem pass178 : (mixedCheck b178 || distinguishes numericPairs b178 || distinguishes area38Feature b178) = true := by
  rw [baseline178, Bool.true_or]

def b179 : Bucket := ([762, 315, 408], [[11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline179 : (mixedCheck b179 || distinguishes numericPairs b179) = true := by
  rw [show mixedCheck b179 = true from (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true), Bool.true_or]

private theorem pass179 : (mixedCheck b179 || distinguishes numericPairs b179 || distinguishes area38Feature b179) = true := by
  rw [baseline179, Bool.true_or]

def b180 : Bucket := ([767, 251, 379], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline180 : (mixedCheck b180 || distinguishes numericPairs b180) = true := by
  rw [show mixedCheck b180 = true from (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true), Bool.true_or]

private theorem pass180 : (mixedCheck b180 || distinguishes numericPairs b180 || distinguishes area38Feature b180) = true := by
  rw [baseline180, Bool.true_or]

def b181 : Bucket := ([770, 271, 460], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline181 : (mixedCheck b181 || distinguishes numericPairs b181) = true := by
  rw [show mixedCheck b181 = true from (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true), Bool.true_or]

private theorem pass181 : (mixedCheck b181 || distinguishes numericPairs b181 || distinguishes area38Feature b181) = true := by
  rw [baseline181, Bool.true_or]

def b182 : Bucket := ([771, 282, 450], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline182 : (mixedCheck b182 || distinguishes numericPairs b182) = true := by
  rw [show mixedCheck b182 = true from (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true), Bool.true_or]

private theorem pass182 : (mixedCheck b182 || distinguishes numericPairs b182 || distinguishes area38Feature b182) = true := by
  rw [baseline182, Bool.true_or]

def b183 : Bucket := ([772, 282, 451], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline183 : (mixedCheck b183 || distinguishes numericPairs b183) = true := by
  rw [show mixedCheck b183 = true from (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true), Bool.true_or]

private theorem pass183 : (mixedCheck b183 || distinguishes numericPairs b183 || distinguishes area38Feature b183) = true := by
  rw [baseline183, Bool.true_or]

def b184 : Bucket := ([772, 288, 445], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline184 : (mixedCheck b184 || distinguishes numericPairs b184) = true := by
  rw [show mixedCheck b184 = true from (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true), Bool.true_or]

private theorem pass184 : (mixedCheck b184 || distinguishes numericPairs b184 || distinguishes area38Feature b184) = true := by
  rw [baseline184, Bool.true_or]

def b185 : Bucket := ([775, 288, 448], [[3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline185 : (mixedCheck b185 || distinguishes numericPairs b185) = true := by
  rw [show mixedCheck b185 = true from (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true), Bool.true_or]

private theorem pass185 : (mixedCheck b185 || distinguishes numericPairs b185 || distinguishes area38Feature b185) = true := by
  rw [baseline185, Bool.true_or]

def b186 : Bucket := ([776, 259, 374], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline186 : (mixedCheck b186 || distinguishes numericPairs b186) = true := by
  rw [show mixedCheck b186 = true from (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true), Bool.true_or]

private theorem pass186 : (mixedCheck b186 || distinguishes numericPairs b186 || distinguishes area38Feature b186) = true := by
  rw [baseline186, Bool.true_or]

def b187 : Bucket := ([777, 315, 423], [[11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline187 : (mixedCheck b187 || distinguishes numericPairs b187) = true := by
  rw [show mixedCheck b187 = true from (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true), Bool.true_or]

private theorem pass187 : (mixedCheck b187 || distinguishes numericPairs b187 || distinguishes area38Feature b187) = true := by
  rw [baseline187, Bool.true_or]

def b188 : Bucket := ([778, 261, 400], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline188 : (mixedCheck b188 || distinguishes numericPairs b188) = true := by
  rw [show mixedCheck b188 = true from (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true), Bool.true_or]

private theorem pass188 : (mixedCheck b188 || distinguishes numericPairs b188 || distinguishes area38Feature b188) = true := by
  rw [baseline188, Bool.true_or]

def b189 : Bucket := ([780, 279, 462], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline189 : (mixedCheck b189 || distinguishes numericPairs b189) = true := by
  rw [show mixedCheck b189 = true from (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true), Bool.true_or]

private theorem pass189 : (mixedCheck b189 || distinguishes numericPairs b189 || distinguishes area38Feature b189) = true := by
  rw [baseline189, Bool.true_or]

def b190 : Bucket := ([783, 264, 480], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline190 : (mixedCheck b190 || distinguishes numericPairs b190) = true := by
  rw [show mixedCheck b190 = true from (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true), Bool.true_or]

private theorem pass190 : (mixedCheck b190 || distinguishes numericPairs b190 || distinguishes area38Feature b190) = true := by
  rw [baseline190, Bool.true_or]

def b191 : Bucket := ([785, 273, 376], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline191 : (mixedCheck b191 || distinguishes numericPairs b191) = true := by
  rw [show mixedCheck b191 = true from (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true), Bool.true_or]

private theorem pass191 : (mixedCheck b191 || distinguishes numericPairs b191 || distinguishes area38Feature b191) = true := by
  rw [baseline191, Bool.true_or]

def b192 : Bucket := ([789, 300, 450], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline192 : (mixedCheck b192 || distinguishes numericPairs b192) = true := by
  rw [show mixedCheck b192 = true from (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true), Bool.true_or]

private theorem pass192 : (mixedCheck b192 || distinguishes numericPairs b192 || distinguishes area38Feature b192) = true := by
  rw [baseline192, Bool.true_or]

def b193 : Bucket := ([790, 288, 463], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline193 : (mixedCheck b193 || distinguishes numericPairs b193) = true := by
  rw [show mixedCheck b193 = true from (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true), Bool.true_or]

private theorem pass193 : (mixedCheck b193 || distinguishes numericPairs b193 || distinguishes area38Feature b193) = true := by
  rw [baseline193, Bool.true_or]

def b194 : Bucket := ([790, 291, 460], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline194 : (mixedCheck b194 || distinguishes numericPairs b194) = true := by
  rw [show mixedCheck b194 = true from (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true), Bool.true_or]

private theorem pass194 : (mixedCheck b194 || distinguishes numericPairs b194 || distinguishes area38Feature b194) = true := by
  rw [baseline194, Bool.true_or]

def b195 : Bucket := ([790, 301, 450], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline195 : (mixedCheck b195 || distinguishes numericPairs b195) = true := by
  rw [show mixedCheck b195 = true from (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true), Bool.true_or]

private theorem pass195 : (mixedCheck b195 || distinguishes numericPairs b195 || distinguishes area38Feature b195) = true := by
  rw [baseline195, Bool.true_or]

def b196 : Bucket := ([794, 275, 480], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline196 : (mixedCheck b196 || distinguishes numericPairs b196) = true := by
  rw [show mixedCheck b196 = true from (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true), Bool.true_or]

private theorem pass196 : (mixedCheck b196 || distinguishes numericPairs b196 || distinguishes area38Feature b196) = true := by
  rw [baseline196, Bool.true_or]

def b197 : Bucket := ([795, 308, 448], [[3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline197 : (mixedCheck b197 || distinguishes numericPairs b197) = true := by
  rw [show mixedCheck b197 = true from (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true), Bool.true_or]

private theorem pass197 : (mixedCheck b197 || distinguishes numericPairs b197 || distinguishes area38Feature b197) = true := by
  rw [baseline197, Bool.true_or]

def b198 : Bucket := ([796, 281, 476], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline198 : (mixedCheck b198 || distinguishes numericPairs b198) = true := by
  rw [show mixedCheck b198 = true from (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true), Bool.true_or]

private theorem pass198 : (mixedCheck b198 || distinguishes numericPairs b198 || distinguishes area38Feature b198) = true := by
  rw [baseline198, Bool.true_or]

def b199 : Bucket := ([796, 291, 466], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline199 : (mixedCheck b199 || distinguishes numericPairs b199) = true := by
  rw [show mixedCheck b199 = true from (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true), Bool.true_or]

private theorem pass199 : (mixedCheck b199 || distinguishes numericPairs b199 || distinguishes area38Feature b199) = true := by
  rw [baseline199, Bool.true_or]

def b200 : Bucket := ([800, 276, 385], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline200 : (mixedCheck b200 || distinguishes numericPairs b200) = true := by
  rw [show mixedCheck b200 = true from (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true), Bool.true_or]

private theorem pass200 : (mixedCheck b200 || distinguishes numericPairs b200 || distinguishes area38Feature b200) = true := by
  rw [baseline200, Bool.true_or]

def b201 : Bucket := ([801, 279, 483], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline201 : (mixedCheck b201 || distinguishes numericPairs b201) = true := by
  rw [show mixedCheck b201 = true from (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true), Bool.true_or]

private theorem pass201 : (mixedCheck b201 || distinguishes numericPairs b201 || distinguishes area38Feature b201) = true := by
  rw [baseline201, Bool.true_or]

def b202 : Bucket := ([803, 254, 386], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline202 : (mixedCheck b202 || distinguishes numericPairs b202) = true := by
  rw [show mixedCheck b202 = true from (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true), Bool.true_or]

private theorem pass202 : (mixedCheck b202 || distinguishes numericPairs b202 || distinguishes area38Feature b202) = true := by
  rw [baseline202, Bool.true_or]

def b203 : Bucket := ([803, 284, 480], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline203 : (mixedCheck b203 || distinguishes numericPairs b203) = true := by
  rw [show mixedCheck b203 = true from (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true), Bool.true_or]

private theorem pass203 : (mixedCheck b203 || distinguishes numericPairs b203 || distinguishes area38Feature b203) = true := by
  rw [baseline203, Bool.true_or]

def b204 : Bucket := ([805, 329, 437], [[12, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline204 : (mixedCheck b204 || distinguishes numericPairs b204) = true := by
  rw [show mixedCheck b204 = true from (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true), Bool.true_or]

private theorem pass204 : (mixedCheck b204 || distinguishes numericPairs b204 || distinguishes area38Feature b204) = true := by
  rw [baseline204, Bool.true_or]

def b205 : Bucket := ([809, 263, 403], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline205 : (mixedCheck b205 || distinguishes numericPairs b205) = true := by
  rw [show mixedCheck b205 = true from (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true), Bool.true_or]

private theorem pass205 : (mixedCheck b205 || distinguishes numericPairs b205 || distinguishes area38Feature b205) = true := by
  rw [baseline205, Bool.true_or]

def b206 : Bucket := ([809, 273, 400], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline206 : (mixedCheck b206 || distinguishes numericPairs b206) = true := by
  rw [show mixedCheck b206 = true from (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true), Bool.true_or]

private theorem pass206 : (mixedCheck b206 || distinguishes numericPairs b206 || distinguishes area38Feature b206) = true := by
  rw [baseline206, Bool.true_or]

def b207 : Bucket := ([809, 280, 490], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline207 : (mixedCheck b207 || distinguishes numericPairs b207) = true := by
  rw [show mixedCheck b207 = true from (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true), Bool.true_or]

private theorem pass207 : (mixedCheck b207 || distinguishes numericPairs b207 || distinguishes area38Feature b207) = true := by
  rw [baseline207, Bool.true_or]

def b208 : Bucket := ([810, 281, 490], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline208 : (mixedCheck b208 || distinguishes numericPairs b208) = true := by
  rw [show mixedCheck b208 = true from (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true), Bool.true_or]

private theorem pass208 : (mixedCheck b208 || distinguishes numericPairs b208 || distinguishes area38Feature b208) = true := by
  rw [baseline208, Bool.true_or]

def b209 : Bucket := ([814, 295, 480], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline209 : (mixedCheck b209 || distinguishes numericPairs b209) = true := by
  rw [show mixedCheck b209 = true from (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true), Bool.true_or]

private theorem pass209 : (mixedCheck b209 || distinguishes numericPairs b209 || distinguishes area38Feature b209) = true := by
  rw [baseline209, Bool.true_or]

def b210 : Bucket := ([818, 299, 480], [[3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline210 : (mixedCheck b210 || distinguishes numericPairs b210) = true := by
  rw [show mixedCheck b210 = true from (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true), Bool.true_or]

private theorem pass210 : (mixedCheck b210 || distinguishes numericPairs b210 || distinguishes area38Feature b210) = true := by
  rw [baseline210, Bool.true_or]

def b211 : Bucket := ([818, 329, 450], [[12, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline211 : (mixedCheck b211 || distinguishes numericPairs b211) = true := by
  rw [show mixedCheck b211 = true from (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true), Bool.true_or]

private theorem pass211 : (mixedCheck b211 || distinguishes numericPairs b211 || distinguishes area38Feature b211) = true := by
  rw [baseline211, Bool.true_or]

def b212 : Bucket := ([819, 288, 492], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline212 : (mixedCheck b212 || distinguishes numericPairs b212) = true := by
  rw [show mixedCheck b212 = true from (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true), Bool.true_or]

private theorem pass212 : (mixedCheck b212 || distinguishes numericPairs b212 || distinguishes area38Feature b212) = true := by
  rw [baseline212, Bool.true_or]

def b213 : Bucket := ([822, 287, 496], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline213 : (mixedCheck b213 || distinguishes numericPairs b213) = true := by
  rw [show mixedCheck b213 = true from (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true), Bool.true_or]

private theorem pass213 : (mixedCheck b213 || distinguishes numericPairs b213 || distinguishes area38Feature b213) = true := by
  rw [baseline213, Bool.true_or]

def b214 : Bucket := ([824, 309, 476], [[3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline214 : (mixedCheck b214 || distinguishes numericPairs b214) = true := by
  rw [show mixedCheck b214 = true from (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true), Bool.true_or]

private theorem pass214 : (mixedCheck b214 || distinguishes numericPairs b214 || distinguishes area38Feature b214) = true := by
  rw [baseline214, Bool.true_or]

def b215 : Bucket := ([825, 288, 498], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline215 : (mixedCheck b215 || distinguishes numericPairs b215) = true := by
  rw [show mixedCheck b215 = true from (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true), Bool.true_or]

private theorem pass215 : (mixedCheck b215 || distinguishes numericPairs b215 || distinguishes area38Feature b215) = true := by
  rw [baseline215, Bool.true_or]

def b216 : Bucket := ([825, 291, 495], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline216 : (mixedCheck b216 || distinguishes numericPairs b216) = true := by
  rw [show mixedCheck b216 = true from (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true), Bool.true_or]

private theorem pass216 : (mixedCheck b216 || distinguishes numericPairs b216 || distinguishes area38Feature b216) = true := by
  rw [baseline216, Bool.true_or]

def b217 : Bucket := ([825, 296, 490], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline217 : (mixedCheck b217 || distinguishes numericPairs b217) = true := by
  rw [show mixedCheck b217 = true from (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true), Bool.true_or]

private theorem pass217 : (mixedCheck b217 || distinguishes numericPairs b217 || distinguishes area38Feature b217) = true := by
  rw [baseline217, Bool.true_or]

def b218 : Bucket := ([825, 306, 480], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline218 : (mixedCheck b218 || distinguishes numericPairs b218) = true := by
  rw [show mixedCheck b218 = true from (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true), Bool.true_or]

private theorem pass218 : (mixedCheck b218 || distinguishes numericPairs b218 || distinguishes area38Feature b218) = true := by
  rw [baseline218, Bool.true_or]

def b219 : Bucket := ([827, 278, 410], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline219 : (mixedCheck b219 || distinguishes numericPairs b219) = true := by
  rw [show mixedCheck b219 = true from (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true), Bool.true_or]

private theorem pass219 : (mixedCheck b219 || distinguishes numericPairs b219 || distinguishes area38Feature b219) = true := by
  rw [baseline219, Bool.true_or]

def b220 : Bucket := ([833, 251, 423], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline220 : (mixedCheck b220 || distinguishes numericPairs b220) = true := by
  rw [show mixedCheck b220 = true from (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true), Bool.true_or]

private theorem pass220 : (mixedCheck b220 || distinguishes numericPairs b220 || distinguishes area38Feature b220) = true := by
  rw [baseline220, Bool.true_or]

def b221 : Bucket := ([833, 285, 509], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline221 : (mixedCheck b221 || distinguishes numericPairs b221) = true := by
  rw [show mixedCheck b221 = true from (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true), Bool.true_or]

private theorem pass221 : (mixedCheck b221 || distinguishes numericPairs b221 || distinguishes area38Feature b221) = true := by
  rw [baseline221, Bool.true_or]

def b222 : Bucket := ([833, 306, 488], [[3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline222 : (mixedCheck b222 || distinguishes numericPairs b222) = true := by
  rw [show mixedCheck b222 = true from (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true), Bool.true_or]

private theorem pass222 : (mixedCheck b222 || distinguishes numericPairs b222 || distinguishes area38Feature b222) = true := by
  rw [baseline222, Bool.true_or]

def b223 : Bucket := ([834, 288, 507], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline223 : (mixedCheck b223 || distinguishes numericPairs b223) = true := by
  rw [show mixedCheck b223 = true from (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true), Bool.true_or]

private theorem pass223 : (mixedCheck b223 || distinguishes numericPairs b223 || distinguishes area38Feature b223) = true := by
  rw [baseline223, Bool.true_or]

def b224 : Bucket := ([834, 315, 480], [[8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline224 : (mixedCheck b224 || distinguishes numericPairs b224) = true := by
  rw [show mixedCheck b224 = true from (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true), Bool.true_or]

private theorem pass224 : (mixedCheck b224 || distinguishes numericPairs b224 || distinguishes area38Feature b224) = true := by
  rw [baseline224, Bool.true_or]

def b225 : Bucket := ([835, 262, 404], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline225 : (mixedCheck b225 || distinguishes numericPairs b225) = true := by
  rw [show mixedCheck b225 = true from (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true), Bool.true_or]

private theorem pass225 : (mixedCheck b225 || distinguishes numericPairs b225 || distinguishes area38Feature b225) = true := by
  rw [baseline225, Bool.true_or]

def b226 : Bucket := ([837, 336, 462], [[8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline226 : (mixedCheck b226 || distinguishes numericPairs b226) = true := by
  rw [show mixedCheck b226 = true from (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true), Bool.true_or]

private theorem pass226 : (mixedCheck b226 || distinguishes numericPairs b226 || distinguishes area38Feature b226) = true := by
  rw [baseline226, Bool.true_or]

def b227 : Bucket := ([839, 285, 515], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline227 : (mixedCheck b227 || distinguishes numericPairs b227) = true := by
  rw [show mixedCheck b227 = true from (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true), Bool.true_or]

private theorem pass227 : (mixedCheck b227 || distinguishes numericPairs b227 || distinguishes area38Feature b227) = true := by
  rw [baseline227, Bool.true_or]

def b228 : Bucket := ([840, 300, 412], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline228 : (mixedCheck b228 || distinguishes numericPairs b228) = true := by
  rw [show mixedCheck b228 = true from (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true), Bool.true_or]

private theorem pass228 : (mixedCheck b228 || distinguishes numericPairs b228 || distinguishes area38Feature b228) = true := by
  rw [baseline228, Bool.true_or]

def b229 : Bucket := ([842, 341, 462], [[13, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline229 : (mixedCheck b229 || distinguishes numericPairs b229) = true := by
  rw [show mixedCheck b229 = true from (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true), Bool.true_or]

private theorem pass229 : (mixedCheck b229 || distinguishes numericPairs b229 || distinguishes area38Feature b229) = true := by
  rw [baseline229, Bool.true_or]

def b230 : Bucket := ([844, 301, 504], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline230 : (mixedCheck b230 || distinguishes numericPairs b230) = true := by
  rw [show mixedCheck b230 = true from (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true), Bool.true_or]

private theorem pass230 : (mixedCheck b230 || distinguishes numericPairs b230 || distinguishes area38Feature b230) = true := by
  rw [baseline230, Bool.true_or]

def b231 : Bucket := ([846, 294, 513], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline231 : (mixedCheck b231 || distinguishes numericPairs b231) = true := by
  rw [show mixedCheck b231 = true from (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true), Bool.true_or]

private theorem pass231 : (mixedCheck b231 || distinguishes numericPairs b231 || distinguishes area38Feature b231) = true := by
  rw [baseline231, Bool.true_or]

def b232 : Bucket := ([848, 266, 428], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline232 : (mixedCheck b232 || distinguishes numericPairs b232) = true := by
  rw [show mixedCheck b232 = true from (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true), Bool.true_or]

private theorem pass232 : (mixedCheck b232 || distinguishes numericPairs b232 || distinguishes area38Feature b232) = true := by
  rw [baseline232, Bool.true_or]

def b233 : Bucket := ([849, 327, 483], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline233 : (mixedCheck b233 || distinguishes numericPairs b233) = true := by
  rw [show mixedCheck b233 = true from (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true), Bool.true_or]

private theorem pass233 : (mixedCheck b233 || distinguishes numericPairs b233 || distinguishes area38Feature b233) = true := by
  rw [baseline233, Bool.true_or]

def b234 : Bucket := ([850, 291, 520], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline234 : (mixedCheck b234 || distinguishes numericPairs b234) = true := by
  rw [show mixedCheck b234 = true from (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true), Bool.true_or]

private theorem pass234 : (mixedCheck b234 || distinguishes numericPairs b234 || distinguishes area38Feature b234) = true := by
  rw [baseline234, Bool.true_or]

def b235 : Bucket := ([851, 289, 430], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline235 : (mixedCheck b235 || distinguishes numericPairs b235) = true := by
  rw [show mixedCheck b235 = true from (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true), Bool.true_or]

private theorem pass235 : (mixedCheck b235 || distinguishes numericPairs b235 || distinguishes area38Feature b235) = true := by
  rw [baseline235, Bool.true_or]

def b236 : Bucket := ([853, 341, 473], [[13, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline236 : (mixedCheck b236 || distinguishes numericPairs b236) = true := by
  rw [show mixedCheck b236 = true from (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true), Bool.true_or]

private theorem pass236 : (mixedCheck b236 || distinguishes numericPairs b236 || distinguishes area38Feature b236) = true := by
  rw [baseline236, Bool.true_or]

def b237 : Bucket := ([855, 294, 522], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline237 : (mixedCheck b237 || distinguishes numericPairs b237) = true := by
  rw [show mixedCheck b237 = true from (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true), Bool.true_or]

private theorem pass237 : (mixedCheck b237 || distinguishes numericPairs b237 || distinguishes area38Feature b237) = true := by
  rw [baseline237, Bool.true_or]

def b238 : Bucket := ([859, 280, 540], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline238 : (mixedCheck b238 || distinguishes numericPairs b238) = true := by
  rw [show mixedCheck b238 = true from (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true), Bool.true_or]

private theorem pass238 : (mixedCheck b238 || distinguishes numericPairs b238 || distinguishes area38Feature b238) = true := by
  rw [baseline238, Bool.true_or]

def b239 : Bucket := ([860, 301, 520], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline239 : (mixedCheck b239 || distinguishes numericPairs b239) = true := by
  rw [show mixedCheck b239 = true from (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true), Bool.true_or]

private theorem pass239 : (mixedCheck b239 || distinguishes numericPairs b239 || distinguishes area38Feature b239) = true := by
  rw [baseline239, Bool.true_or]

def b240 : Bucket := ([861, 297, 525], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline240 : (mixedCheck b240 || distinguishes numericPairs b240) = true := by
  rw [show mixedCheck b240 = true from (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true), Bool.true_or]

private theorem pass240 : (mixedCheck b240 || distinguishes numericPairs b240 || distinguishes area38Feature b240) = true := by
  rw [baseline240, Bool.true_or]

def b241 : Bucket := ([861, 306, 424], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline241 : (mixedCheck b241 || distinguishes numericPairs b241) = true := by
  rw [show mixedCheck b241 = true from (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true), Bool.true_or]

private theorem pass241 : (mixedCheck b241 || distinguishes numericPairs b241 || distinguishes area38Feature b241) = true := by
  rw [baseline241, Bool.true_or]

def b242 : Bucket := ([861, 318, 504], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline242 : (mixedCheck b242 || distinguishes numericPairs b242) = true := by
  rw [show mixedCheck b242 = true from (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true), Bool.true_or]

private theorem pass242 : (mixedCheck b242 || distinguishes numericPairs b242 || distinguishes area38Feature b242) = true := by
  rw [baseline242, Bool.true_or]

def b243 : Bucket := ([863, 272, 458], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline243 : (mixedCheck b243 || distinguishes numericPairs b243) = true := by
  rw [show mixedCheck b243 = true from (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true), Bool.true_or]

private theorem pass243 : (mixedCheck b243 || distinguishes numericPairs b243 || distinguishes area38Feature b243) = true := by
  rw [baseline243, Bool.true_or]

def b244 : Bucket := ([864, 297, 528], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline244 : (mixedCheck b244 || distinguishes numericPairs b244) = true := by
  rw [show mixedCheck b244 = true from (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true), Bool.true_or]

private theorem pass244 : (mixedCheck b244 || distinguishes numericPairs b244 || distinguishes area38Feature b244) = true := by
  rw [baseline244, Bool.true_or]

def b245 : Bucket := ([867, 312, 516], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline245 : (mixedCheck b245 || distinguishes numericPairs b245) = true := by
  rw [show mixedCheck b245 = true from (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true), Bool.true_or]

private theorem pass245 : (mixedCheck b245 || distinguishes numericPairs b245 || distinguishes area38Feature b245) = true := by
  rw [baseline245, Bool.true_or]

def b246 : Bucket := ([868, 289, 540], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline246 : (mixedCheck b246 || distinguishes numericPairs b246) = true := by
  rw [show mixedCheck b246 = true from (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true), Bool.true_or]

private theorem pass246 : (mixedCheck b246 || distinguishes numericPairs b246 || distinguishes area38Feature b246) = true := by
  rw [baseline246, Bool.true_or]

def b247 : Bucket := ([870, 297, 534], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline247 : (mixedCheck b247 || distinguishes numericPairs b247) = true := by
  rw [show mixedCheck b247 = true from (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true), Bool.true_or]

private theorem pass247 : (mixedCheck b247 || distinguishes numericPairs b247 || distinguishes area38Feature b247) = true := by
  rw [baseline247, Bool.true_or]

def b248 : Bucket := ([870, 306, 525], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline248 : (mixedCheck b248 || distinguishes numericPairs b248) = true := by
  rw [show mixedCheck b248 = true from (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true), Bool.true_or]

private theorem pass248 : (mixedCheck b248 || distinguishes numericPairs b248 || distinguishes area38Feature b248) = true := by
  rw [baseline248, Bool.true_or]

def b249 : Bucket := ([871, 271, 419], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline249 : (mixedCheck b249 || distinguishes numericPairs b249) = true := by
  rw [show mixedCheck b249 = true from (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true), Bool.true_or]

private theorem pass249 : (mixedCheck b249 || distinguishes numericPairs b249 || distinguishes area38Feature b249) = true := by
  rw [baseline249, Bool.true_or]

def b250 : Bucket := ([871, 294, 442], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline250 : (mixedCheck b250 || distinguishes numericPairs b250) = true := by
  rw [show mixedCheck b250 = true from (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true), Bool.true_or]

private theorem pass250 : (mixedCheck b250 || distinguishes numericPairs b250 || distinguishes area38Feature b250) = true := by
  rw [baseline250, Bool.true_or]

def b251 : Bucket := ([872, 259, 422], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline251 : (mixedCheck b251 || distinguishes numericPairs b251) = true := by
  rw [show mixedCheck b251 = true from (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true), Bool.true_or]

private theorem pass251 : (mixedCheck b251 || distinguishes numericPairs b251 || distinguishes area38Feature b251) = true := by
  rw [baseline251, Bool.true_or]

def b252 : Bucket := ([872, 294, 539], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline252 : (mixedCheck b252 || distinguishes numericPairs b252) = true := by
  rw [show mixedCheck b252 = true from (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true), Bool.true_or]

private theorem pass252 : (mixedCheck b252 || distinguishes numericPairs b252 || distinguishes area38Feature b252) = true := by
  rw [baseline252, Bool.true_or]

def b253 : Bucket := ([873, 351, 483], [[14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline253 : (mixedCheck b253 || distinguishes numericPairs b253) = true := by
  rw [show mixedCheck b253 = true from (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true), Bool.true_or]

private theorem pass253 : (mixedCheck b253 || distinguishes numericPairs b253 || distinguishes area38Feature b253) = true := by
  rw [baseline253, Bool.true_or]

def b254 : Bucket := ([875, 260, 423], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline254 : (mixedCheck b254 || distinguishes numericPairs b254) = true := by
  rw [show mixedCheck b254 = true from (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true), Bool.true_or]

private theorem pass254 : (mixedCheck b254 || distinguishes numericPairs b254 || distinguishes area38Feature b254) = true := by
  rw [baseline254, Bool.true_or]

def b255 : Bucket := ([875, 298, 538], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline255 : (mixedCheck b255 || distinguishes numericPairs b255) = true := by
  rw [show mixedCheck b255 = true from (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true), Bool.true_or]

private theorem pass255 : (mixedCheck b255 || distinguishes numericPairs b255 || distinguishes area38Feature b255) = true := by
  rw [baseline255, Bool.true_or]

def chunk01 : List Bucket := [b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255]

theorem chunk01_checks : chunk01.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255]

theorem chunk01_keys : chunk01.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255]

end AllDiagrams.NumericCompact38
