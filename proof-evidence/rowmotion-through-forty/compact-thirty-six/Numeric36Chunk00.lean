import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b0 : Bucket := ([37, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass0 : (mixedCheck b0 || distinguishes numericPairs b0) = true := by
  rw [show mixedCheck b0 = true from (numericMixedCheck_eq b0).symm.trans (by decide +kernel : numericMixedCheck b0 = true), Bool.true_or]

def b1 : Bucket := ([71, 34, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass1 : (mixedCheck b1 || distinguishes numericPairs b1) = true := by
  rw [show mixedCheck b1 = true from (numericMixedCheck_eq b1).symm.trans (by decide +kernel : numericMixedCheck b1 = true), Bool.true_or]

def b2 : Bucket := ([102, 65, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2 : (mixedCheck b2 || distinguishes numericPairs b2) = true := by
  rw [show mixedCheck b2 = true from (numericMixedCheck_eq b2).symm.trans (by decide +kernel : numericMixedCheck b2 = true), Bool.true_or]

def b3 : Bucket := ([103, 66, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass3 : (mixedCheck b3 || distinguishes numericPairs b3) = true := by
  rw [show mixedCheck b3 = true from (numericMixedCheck_eq b3).symm.trans (by decide +kernel : numericMixedCheck b3 = true), Bool.true_or]

def b4 : Bucket := ([130, 93, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass4 : (mixedCheck b4 || distinguishes numericPairs b4) = true := by
  rw [show mixedCheck b4 = true from (numericMixedCheck_eq b4).symm.trans (by decide +kernel : numericMixedCheck b4 = true), Bool.true_or]

def b5 : Bucket := ([133, 96, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5 : (mixedCheck b5 || distinguishes numericPairs b5) = true := by
  rw [show mixedCheck b5 = true from (numericMixedCheck_eq b5).symm.trans (by decide +kernel : numericMixedCheck b5 = true), Bool.true_or]

def b6 : Bucket := ([155, 118, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass6 : (mixedCheck b6 || distinguishes numericPairs b6) = true := by
  rw [show mixedCheck b6 = true from (numericMixedCheck_eq b6).symm.trans (by decide +kernel : numericMixedCheck b6 = true), Bool.true_or]

def b7 : Bucket := ([161, 124, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7 : (mixedCheck b7 || distinguishes numericPairs b7) = true := by
  rw [show mixedCheck b7 = true from (numericMixedCheck_eq b7).symm.trans (by decide +kernel : numericMixedCheck b7 = true), Bool.true_or]

def b8 : Bucket := ([164, 96, 31], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8 : (mixedCheck b8 || distinguishes numericPairs b8) = true := by
  rw [show mixedCheck b8 = true from (numericMixedCheck_eq b8).symm.trans (by decide +kernel : numericMixedCheck b8 = true), Bool.true_or]

def b9 : Bucket := ([177, 140, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass9 : (mixedCheck b9 || distinguishes numericPairs b9) = true := by
  rw [show mixedCheck b9 = true from (numericMixedCheck_eq b9).symm.trans (by decide +kernel : numericMixedCheck b9 = true), Bool.true_or]

def b10 : Bucket := ([187, 150, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass10 : (mixedCheck b10 || distinguishes numericPairs b10) = true := by
  rw [show mixedCheck b10 = true from (numericMixedCheck_eq b10).symm.trans (by decide +kernel : numericMixedCheck b10 = true), Bool.true_or]

def b11 : Bucket := ([190, 123, 30], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass11 : (mixedCheck b11 || distinguishes numericPairs b11) = true := by
  rw [show mixedCheck b11 = true from (numericMixedCheck_eq b11).symm.trans (by decide +kernel : numericMixedCheck b11 = true), Bool.true_or]

def b12 : Bucket := ([190, 153, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass12 : (mixedCheck b12 || distinguishes numericPairs b12) = true := by
  rw [show mixedCheck b12 = true from (numericMixedCheck_eq b12).symm.trans (by decide +kernel : numericMixedCheck b12 = true), Bool.true_or]

def b13 : Bucket := ([196, 159, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass13 : (mixedCheck b13 || distinguishes numericPairs b13) = true := by
  rw [show mixedCheck b13 = true from (numericMixedCheck_eq b13).symm.trans (by decide +kernel : numericMixedCheck b13 = true), Bool.true_or]

def b14 : Bucket := ([207, 170, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass14 : (mixedCheck b14 || distinguishes numericPairs b14) = true := by
  rw [show mixedCheck b14 = true from (numericMixedCheck_eq b14).symm.trans (by decide +kernel : numericMixedCheck b14 = true), Bool.true_or]

def b15 : Bucket := ([211, 174, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass15 : (mixedCheck b15 || distinguishes numericPairs b15) = true := by
  rw [show mixedCheck b15 = true from (numericMixedCheck_eq b15).symm.trans (by decide +kernel : numericMixedCheck b15 = true), Bool.true_or]

def b16 : Bucket := ([212, 175, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass16 : (mixedCheck b16 || distinguishes numericPairs b16) = true := by
  rw [show mixedCheck b16 = true from (numericMixedCheck_eq b16).symm.trans (by decide +kernel : numericMixedCheck b16 = true), Bool.true_or]

def b17 : Bucket := ([219, 123, 59], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass17 : (mixedCheck b17 || distinguishes numericPairs b17) = true := by
  rw [show mixedCheck b17 = true from (numericMixedCheck_eq b17).symm.trans (by decide +kernel : numericMixedCheck b17 = true), Bool.true_or]

def b18 : Bucket := ([221, 184, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass18 : (mixedCheck b18 || distinguishes numericPairs b18) = true := by
  rw [show mixedCheck b18 = true from (numericMixedCheck_eq b18).symm.trans (by decide +kernel : numericMixedCheck b18 = true), Bool.true_or]

def b19 : Bucket := ([222, 125, 60], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass19 : (mixedCheck b19 || distinguishes numericPairs b19) = true := by
  rw [show mixedCheck b19 = true from (numericMixedCheck_eq b19).symm.trans (by decide +kernel : numericMixedCheck b19 = true), Bool.true_or]

def b20 : Bucket := ([225, 188, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass20 : (mixedCheck b20 || distinguishes numericPairs b20) = true := by
  rw [show mixedCheck b20 = true from (numericMixedCheck_eq b20).symm.trans (by decide +kernel : numericMixedCheck b20 = true), Bool.true_or]

def b21 : Bucket := ([232, 195, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass21 : (mixedCheck b21 || distinguishes numericPairs b21) = true := by
  rw [show mixedCheck b21 = true from (numericMixedCheck_eq b21).symm.trans (by decide +kernel : numericMixedCheck b21 = true), Bool.true_or]

def b22 : Bucket := ([233, 196, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass22 : (mixedCheck b22 || distinguishes numericPairs b22) = true := by
  rw [show mixedCheck b22 = true from (numericMixedCheck_eq b22).symm.trans (by decide +kernel : numericMixedCheck b22 = true), Bool.true_or]

def b23 : Bucket := ([235, 198, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass23 : (mixedCheck b23 || distinguishes numericPairs b23) = true := by
  rw [show mixedCheck b23 = true from (numericMixedCheck_eq b23).symm.trans (by decide +kernel : numericMixedCheck b23 = true), Bool.true_or]

def b24 : Bucket := ([240, 203, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass24 : (mixedCheck b24 || distinguishes numericPairs b24) = true := by
  rw [show mixedCheck b24 = true from (numericMixedCheck_eq b24).symm.trans (by decide +kernel : numericMixedCheck b24 = true), Bool.true_or]

def b25 : Bucket := ([242, 205, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass25 : (mixedCheck b25 || distinguishes numericPairs b25) = true := by
  rw [show mixedCheck b25 = true from (numericMixedCheck_eq b25).symm.trans (by decide +kernel : numericMixedCheck b25 = true), Bool.true_or]

def b26 : Bucket := ([245, 208, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass26 : (mixedCheck b26 || distinguishes numericPairs b26) = true := by
  rw [show mixedCheck b26 = true from (numericMixedCheck_eq b26).symm.trans (by decide +kernel : numericMixedCheck b26 = true), Bool.true_or]

def b27 : Bucket := ([246, 209, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass27 : (mixedCheck b27 || distinguishes numericPairs b27) = true := by
  rw [show mixedCheck b27 = true from (numericMixedCheck_eq b27).symm.trans (by decide +kernel : numericMixedCheck b27 = true), Bool.true_or]

def b28 : Bucket := ([247, 210, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass28 : (mixedCheck b28 || distinguishes numericPairs b28) = true := by
  rw [show mixedCheck b28 = true from (numericMixedCheck_eq b28).symm.trans (by decide +kernel : numericMixedCheck b28 = true), Bool.true_or]

def b29 : Bucket := ([253, 216, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass29 : (mixedCheck b29 || distinguishes numericPairs b29) = true := by
  rw [show mixedCheck b29 = true from (numericMixedCheck_eq b29).symm.trans (by decide +kernel : numericMixedCheck b29 = true), Bool.true_or]

def b30 : Bucket := ([268, 147, 84], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass30 : (mixedCheck b30 || distinguishes numericPairs b30) = true := by
  rw [show mixedCheck b30 = true from (numericMixedCheck_eq b30).symm.trans (by decide +kernel : numericMixedCheck b30 = true), Bool.true_or]

def b31 : Bucket := ([271, 149, 85], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass31 : (mixedCheck b31 || distinguishes numericPairs b31) = true := by
  rw [show mixedCheck b31 = true from (numericMixedCheck_eq b31).symm.trans (by decide +kernel : numericMixedCheck b31 = true), Bool.true_or]

def b32 : Bucket := ([271, 234, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass32 : (mixedCheck b32 || distinguishes numericPairs b32) = true := by
  rw [show mixedCheck b32 = true from (numericMixedCheck_eq b32).symm.trans (by decide +kernel : numericMixedCheck b32 = true), Bool.true_or]

def b33 : Bucket := ([275, 151, 87], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass33 : (mixedCheck b33 || distinguishes numericPairs b33) = true := by
  rw [show mixedCheck b33 = true from (numericMixedCheck_eq b33).symm.trans (by decide +kernel : numericMixedCheck b33 = true), Bool.true_or]

def b34 : Bucket := ([276, 152, 87], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass34 : (mixedCheck b34 || distinguishes numericPairs b34) = true := by
  rw [show mixedCheck b34 = true from (numericMixedCheck_eq b34).symm.trans (by decide +kernel : numericMixedCheck b34 = true), Bool.true_or]

def b35 : Bucket := ([287, 250, 0], [[11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass35 : (mixedCheck b35 || distinguishes numericPairs b35) = true := by
  rw [show mixedCheck b35 = true from (numericMixedCheck_eq b35).symm.trans (by decide +kernel : numericMixedCheck b35 = true), Bool.true_or]

def b36 : Bucket := ([290, 171, 82], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass36 : (mixedCheck b36 || distinguishes numericPairs b36) = true := by
  rw [show mixedCheck b36 = true from (numericMixedCheck_eq b36).symm.trans (by decide +kernel : numericMixedCheck b36 = true), Bool.true_or]

def b37 : Bucket := ([295, 174, 84], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass37 : (mixedCheck b37 || distinguishes numericPairs b37) = true := by
  rw [show mixedCheck b37 = true from (numericMixedCheck_eq b37).symm.trans (by decide +kernel : numericMixedCheck b37 = true), Bool.true_or]

def b38 : Bucket := ([301, 264, 0], [[12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass38 : (mixedCheck b38 || distinguishes numericPairs b38) = true := by
  rw [show mixedCheck b38 = true from (numericMixedCheck_eq b38).symm.trans (by decide +kernel : numericMixedCheck b38 = true), Bool.true_or]

def b39 : Bucket := ([302, 151, 114], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass39 : (mixedCheck b39 || distinguishes numericPairs b39) = true := by
  rw [show mixedCheck b39 = true from (numericMixedCheck_eq b39).symm.trans (by decide +kernel : numericMixedCheck b39 = true), Bool.true_or]

def b40 : Bucket := ([311, 168, 106], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass40 : (mixedCheck b40 || distinguishes numericPairs b40) = true := by
  rw [show mixedCheck b40 = true from (numericMixedCheck_eq b40).symm.trans (by decide +kernel : numericMixedCheck b40 = true), Bool.true_or]

def b41 : Bucket := ([313, 276, 0], [[13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass41 : (mixedCheck b41 || distinguishes numericPairs b41) = true := by
  rw [show mixedCheck b41 = true from (numericMixedCheck_eq b41).symm.trans (by decide +kernel : numericMixedCheck b41 = true), Bool.true_or]

def b42 : Bucket := ([323, 286, 0], [[14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass42 : (mixedCheck b42 || distinguishes numericPairs b42) = true := by
  rw [show mixedCheck b42 = true from (numericMixedCheck_eq b42).symm.trans (by decide +kernel : numericMixedCheck b42 = true), Bool.true_or]

def b43 : Bucket := ([326, 177, 112], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass43 : (mixedCheck b43 || distinguishes numericPairs b43) = true := by
  rw [show mixedCheck b43 = true from (numericMixedCheck_eq b43).symm.trans (by decide +kernel : numericMixedCheck b43 = true), Bool.true_or]

def b44 : Bucket := ([331, 294, 0], [[15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass44 : (mixedCheck b44 || distinguishes numericPairs b44) = true := by
  rw [show mixedCheck b44 = true from (numericMixedCheck_eq b44).symm.trans (by decide +kernel : numericMixedCheck b44 = true), Bool.true_or]

def b45 : Bucket := ([337, 300, 0], [[16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass45 : (mixedCheck b45 || distinguishes numericPairs b45) = true := by
  rw [show mixedCheck b45 = true from (numericMixedCheck_eq b45).symm.trans (by decide +kernel : numericMixedCheck b45 = true), Bool.true_or]

def b46 : Bucket := ([341, 304, 0], [[17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass46 : (mixedCheck b46 || distinguishes numericPairs b46) = true := by
  rw [show mixedCheck b46 = true from (numericMixedCheck_eq b46).symm.trans (by decide +kernel : numericMixedCheck b46 = true), Bool.true_or]

def b47 : Bucket := ([343, 172, 134], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass47 : (mixedCheck b47 || distinguishes numericPairs b47) = true := by
  rw [show mixedCheck b47 = true from (numericMixedCheck_eq b47).symm.trans (by decide +kernel : numericMixedCheck b47 = true), Bool.true_or]

def b48 : Bucket := ([343, 306, 0], [[18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass48 : (mixedCheck b48 || distinguishes numericPairs b48) = true := by
  rw [show mixedCheck b48 = true from (numericMixedCheck_eq b48).symm.trans (by decide +kernel : numericMixedCheck b48 = true), Bool.true_or]

def b49 : Bucket := ([348, 186, 125], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass49 : (mixedCheck b49 || distinguishes numericPairs b49) = true := by
  rw [show mixedCheck b49 = true from (numericMixedCheck_eq b49).symm.trans (by decide +kernel : numericMixedCheck b49 = true), Bool.true_or]

def b50 : Bucket := ([354, 177, 140], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass50 : (mixedCheck b50 || distinguishes numericPairs b50) = true := by
  rw [show mixedCheck b50 = true from (numericMixedCheck_eq b50).symm.trans (by decide +kernel : numericMixedCheck b50 = true), Bool.true_or]

def b51 : Bucket := ([359, 186, 136], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass51 : (mixedCheck b51 || distinguishes numericPairs b51) = true := by
  rw [show mixedCheck b51 = true from (numericMixedCheck_eq b51).symm.trans (by decide +kernel : numericMixedCheck b51 = true), Bool.true_or]

def b52 : Bucket := ([372, 200, 135], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass52 : (mixedCheck b52 || distinguishes numericPairs b52) = true := by
  rw [show mixedCheck b52 = true from (numericMixedCheck_eq b52).symm.trans (by decide +kernel : numericMixedCheck b52 = true), Bool.true_or]

def b53 : Bucket := ([373, 174, 162], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass53 : (mixedCheck b53 || distinguishes numericPairs b53) = true := by
  rw [show mixedCheck b53 = true from (numericMixedCheck_eq b53).symm.trans (by decide +kernel : numericMixedCheck b53 = true), Bool.true_or]

def b54 : Bucket := ([379, 177, 165], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass54 : (mixedCheck b54 || distinguishes numericPairs b54) = true := by
  rw [show mixedCheck b54 = true from (numericMixedCheck_eq b54).symm.trans (by decide +kernel : numericMixedCheck b54 = true), Bool.true_or]

def b55 : Bucket := ([379, 201, 141], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass55 : (mixedCheck b55 || distinguishes numericPairs b55) = true := by
  rw [show mixedCheck b55 = true from (numericMixedCheck_eq b55).symm.trans (by decide +kernel : numericMixedCheck b55 = true), Bool.true_or]

def b56 : Bucket := ([384, 193, 154], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass56 : (mixedCheck b56 || distinguishes numericPairs b56) = true := by
  rw [show mixedCheck b56 = true from (numericMixedCheck_eq b56).symm.trans (by decide +kernel : numericMixedCheck b56 = true), Bool.true_or]

def b57 : Bucket := ([388, 201, 150], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass57 : (mixedCheck b57 || distinguishes numericPairs b57) = true := by
  rw [show mixedCheck b57 = true from (numericMixedCheck_eq b57).symm.trans (by decide +kernel : numericMixedCheck b57 = true), Bool.true_or]

def b58 : Bucket := ([395, 210, 148], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass58 : (mixedCheck b58 || distinguishes numericPairs b58) = true := by
  rw [show mixedCheck b58 = true from (numericMixedCheck_eq b58).symm.trans (by decide +kernel : numericMixedCheck b58 = true), Bool.true_or]

def b59 : Bucket := ([398, 199, 162], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass59 : (mixedCheck b59 || distinguishes numericPairs b59) = true := by
  rw [show mixedCheck b59 = true from (numericMixedCheck_eq b59).symm.trans (by decide +kernel : numericMixedCheck b59 = true), Bool.true_or]

def b60 : Bucket := ([404, 213, 154], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass60 : (mixedCheck b60 || distinguishes numericPairs b60) = true := by
  rw [show mixedCheck b60 = true from (numericMixedCheck_eq b60).symm.trans (by decide +kernel : numericMixedCheck b60 = true), Bool.true_or]

def b61 : Bucket := ([406, 176, 166], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass61 : (mixedCheck b61 || distinguishes numericPairs b61) = true := by
  rw [show mixedCheck b61 = true from (numericMixedCheck_eq b61).symm.trans (by decide +kernel : numericMixedCheck b61 = true), Bool.true_or]

def b62 : Bucket := ([406, 192, 177], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass62 : (mixedCheck b62 || distinguishes numericPairs b62) = true := by
  rw [show mixedCheck b62 = true from (numericMixedCheck_eq b62).symm.trans (by decide +kernel : numericMixedCheck b62 = true), Bool.true_or]

def b63 : Bucket := ([411, 213, 161], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass63 : (mixedCheck b63 || distinguishes numericPairs b63) = true := by
  rw [show mixedCheck b63 = true from (numericMixedCheck_eq b63).symm.trans (by decide +kernel : numericMixedCheck b63 = true), Bool.true_or]

def b64 : Bucket := ([411, 218, 156], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass64 : (mixedCheck b64 || distinguishes numericPairs b64) = true := by
  rw [show mixedCheck b64 = true from (numericMixedCheck_eq b64).symm.trans (by decide +kernel : numericMixedCheck b64 = true), Bool.true_or]

def b65 : Bucket := ([414, 221, 156], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass65 : (mixedCheck b65 || distinguishes numericPairs b65) = true := by
  rw [show mixedCheck b65 = true from (numericMixedCheck_eq b65).symm.trans (by decide +kernel : numericMixedCheck b65 = true), Bool.true_or]

def b66 : Bucket := ([423, 222, 164], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass66 : (mixedCheck b66 || distinguishes numericPairs b66) = true := by
  rw [show mixedCheck b66 = true from (numericMixedCheck_eq b66).symm.trans (by decide +kernel : numericMixedCheck b66 = true), Bool.true_or]

def b67 : Bucket := ([427, 201, 189], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass67 : (mixedCheck b67 || distinguishes numericPairs b67) = true := by
  rw [show mixedCheck b67 = true from (numericMixedCheck_eq b67).symm.trans (by decide +kernel : numericMixedCheck b67 = true), Bool.true_or]

def b68 : Bucket := ([428, 222, 169], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass68 : (mixedCheck b68 || distinguishes numericPairs b68) = true := by
  rw [show mixedCheck b68 = true from (numericMixedCheck_eq b68).symm.trans (by decide +kernel : numericMixedCheck b68 = true), Bool.true_or]

def b69 : Bucket := ([435, 194, 204], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass69 : (mixedCheck b69 || distinguishes numericPairs b69) = true := by
  rw [show mixedCheck b69 = true from (numericMixedCheck_eq b69).symm.trans (by decide +kernel : numericMixedCheck b69 = true), Bool.true_or]

def b70 : Bucket := ([436, 228, 171], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass70 : (mixedCheck b70 || distinguishes numericPairs b70) = true := by
  rw [show mixedCheck b70 = true from (numericMixedCheck_eq b70).symm.trans (by decide +kernel : numericMixedCheck b70 = true), Bool.true_or]

def b71 : Bucket := ([439, 228, 174], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass71 : (mixedCheck b71 || distinguishes numericPairs b71) = true := by
  rw [show mixedCheck b71 = true from (numericMixedCheck_eq b71).symm.trans (by decide +kernel : numericMixedCheck b71 = true), Bool.true_or]

def b72 : Bucket := ([443, 231, 175], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass72 : (mixedCheck b72 || distinguishes numericPairs b72) = true := by
  rw [show mixedCheck b72 = true from (numericMixedCheck_eq b72).symm.trans (by decide +kernel : numericMixedCheck b72 = true), Bool.true_or]

def b73 : Bucket := ([444, 231, 176], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass73 : (mixedCheck b73 || distinguishes numericPairs b73) = true := by
  rw [show mixedCheck b73 = true from (numericMixedCheck_eq b73).symm.trans (by decide +kernel : numericMixedCheck b73 = true), Bool.true_or]

def b74 : Bucket := ([446, 197, 186], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass74 : (mixedCheck b74 || distinguishes numericPairs b74) = true := by
  rw [show mixedCheck b74 = true from (numericMixedCheck_eq b74).symm.trans (by decide +kernel : numericMixedCheck b74 = true), Bool.true_or]

def b75 : Bucket := ([447, 198, 186], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass75 : (mixedCheck b75 || distinguishes numericPairs b75) = true := by
  rw [show mixedCheck b75 = true from (numericMixedCheck_eq b75).symm.trans (by decide +kernel : numericMixedCheck b75 = true), Bool.true_or]

def b76 : Bucket := ([450, 201, 212], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass76 : (mixedCheck b76 || distinguishes numericPairs b76) = true := by
  rw [show mixedCheck b76 = true from (numericMixedCheck_eq b76).symm.trans (by decide +kernel : numericMixedCheck b76 = true), Bool.true_or]

def b77 : Bucket := ([452, 240, 175], [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass77 : (mixedCheck b77 || distinguishes numericPairs b77) = true := by
  rw [show mixedCheck b77 = true from (numericMixedCheck_eq b77).symm.trans (by decide +kernel : numericMixedCheck b77 = true), Bool.true_or]

def b78 : Bucket := ([455, 198, 220], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass78 : (mixedCheck b78 || distinguishes numericPairs b78) = true := by
  rw [show mixedCheck b78 = true from (numericMixedCheck_eq b78).symm.trans (by decide +kernel : numericMixedCheck b78 = true), Bool.true_or]

def b79 : Bucket := ([460, 198, 225], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass79 : (mixedCheck b79 || distinguishes numericPairs b79) = true := by
  rw [show mixedCheck b79 = true from (numericMixedCheck_eq b79).symm.trans (by decide +kernel : numericMixedCheck b79 = true), Bool.true_or]

def b80 : Bucket := ([460, 209, 214], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass80 : (mixedCheck b80 || distinguishes numericPairs b80) = true := by
  rw [show mixedCheck b80 = true from (numericMixedCheck_eq b80).symm.trans (by decide +kernel : numericMixedCheck b80 = true), Bool.true_or]

def b81 : Bucket := ([466, 212, 217], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass81 : (mixedCheck b81 || distinguishes numericPairs b81) = true := by
  rw [show mixedCheck b81 = true from (numericMixedCheck_eq b81).symm.trans (by decide +kernel : numericMixedCheck b81 = true), Bool.true_or]

def b82 : Bucket := ([470, 199, 234], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass82 : (mixedCheck b82 || distinguishes numericPairs b82) = true := by
  rw [show mixedCheck b82 = true from (numericMixedCheck_eq b82).symm.trans (by decide +kernel : numericMixedCheck b82 = true), Bool.true_or]

def b83 : Bucket := ([477, 200, 240], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass83 : (mixedCheck b83 || distinguishes numericPairs b83) = true := by
  rw [show mixedCheck b83 = true from (numericMixedCheck_eq b83).symm.trans (by decide +kernel : numericMixedCheck b83 = true), Bool.true_or]

def b84 : Bucket := ([486, 257, 192], [[10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass84 : (mixedCheck b84 || distinguishes numericPairs b84) = true := by
  rw [show mixedCheck b84 = true from (numericMixedCheck_eq b84).symm.trans (by decide +kernel : numericMixedCheck b84 = true), Bool.true_or]

def b85 : Bucket := ([488, 211, 240], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass85 : (mixedCheck b85 || distinguishes numericPairs b85) = true := by
  rw [show mixedCheck b85 = true from (numericMixedCheck_eq b85).symm.trans (by decide +kernel : numericMixedCheck b85 = true), Bool.true_or]

def b86 : Bucket := ([493, 222, 234], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass86 : (mixedCheck b86 || distinguishes numericPairs b86) = true := by
  rw [show mixedCheck b86 = true from (numericMixedCheck_eq b86).symm.trans (by decide +kernel : numericMixedCheck b86 = true), Bool.true_or]

def b87 : Bucket := ([494, 223, 234], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass87 : (mixedCheck b87 || distinguishes numericPairs b87) = true := by
  rw [show mixedCheck b87 = true from (numericMixedCheck_eq b87).symm.trans (by decide +kernel : numericMixedCheck b87 = true), Bool.true_or]

def b88 : Bucket := ([495, 228, 230], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass88 : (mixedCheck b88 || distinguishes numericPairs b88) = true := by
  rw [show mixedCheck b88 = true from (numericMixedCheck_eq b88).symm.trans (by decide +kernel : numericMixedCheck b88 = true), Bool.true_or]

def b89 : Bucket := ([497, 240, 220], [[3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass89 : (mixedCheck b89 || distinguishes numericPairs b89) = true := by
  rw [show mixedCheck b89 = true from (numericMixedCheck_eq b89).symm.trans (by decide +kernel : numericMixedCheck b89 = true), Bool.true_or]

def b90 : Bucket := ([505, 214, 254], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass90 : (mixedCheck b90 || distinguishes numericPairs b90) = true := by
  rw [show mixedCheck b90 = true from (numericMixedCheck_eq b90).symm.trans (by decide +kernel : numericMixedCheck b90 = true), Bool.true_or]

def b91 : Bucket := ([505, 223, 245], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass91 : (mixedCheck b91 || distinguishes numericPairs b91) = true := by
  rw [show mixedCheck b91 = true from (numericMixedCheck_eq b91).symm.trans (by decide +kernel : numericMixedCheck b91 = true), Bool.true_or]

def b92 : Bucket := ([509, 218, 229], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass92 : (mixedCheck b92 || distinguishes numericPairs b92) = true := by
  rw [show mixedCheck b92 = true from (numericMixedCheck_eq b92).symm.trans (by decide +kernel : numericMixedCheck b92 = true), Bool.true_or]

def b93 : Bucket := ([515, 223, 255], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass93 : (mixedCheck b93 || distinguishes numericPairs b93) = true := by
  rw [show mixedCheck b93 = true from (numericMixedCheck_eq b93).symm.trans (by decide +kernel : numericMixedCheck b93 = true), Bool.true_or]

def b94 : Bucket := ([515, 234, 220], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass94 : (mixedCheck b94 || distinguishes numericPairs b94) = true := by
  rw [show mixedCheck b94 = true from (numericMixedCheck_eq b94).symm.trans (by decide +kernel : numericMixedCheck b94 = true), Bool.true_or]

def b95 : Bucket := ([516, 272, 207], [[11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass95 : (mixedCheck b95 || distinguishes numericPairs b95) = true := by
  rw [show mixedCheck b95 = true from (numericMixedCheck_eq b95).symm.trans (by decide +kernel : numericMixedCheck b95 = true), Bool.true_or]

def b96 : Bucket := ([522, 198, 236], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass96 : (mixedCheck b96 || distinguishes numericPairs b96) = true := by
  rw [show mixedCheck b96 = true from (numericMixedCheck_eq b96).symm.trans (by decide +kernel : numericMixedCheck b96 = true), Bool.true_or]

def b97 : Bucket := ([523, 216, 270], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass97 : (mixedCheck b97 || distinguishes numericPairs b97) = true := by
  rw [show mixedCheck b97 = true from (numericMixedCheck_eq b97).symm.trans (by decide +kernel : numericMixedCheck b97 = true), Bool.true_or]

def b98 : Bucket := ([527, 240, 250], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass98 : (mixedCheck b98 || distinguishes numericPairs b98) = true := by
  rw [show mixedCheck b98 = true from (numericMixedCheck_eq b98).symm.trans (by decide +kernel : numericMixedCheck b98 = true), Bool.true_or]

def b99 : Bucket := ([531, 201, 241], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass99 : (mixedCheck b99 || distinguishes numericPairs b99) = true := by
  rw [show mixedCheck b99 = true from (numericMixedCheck_eq b99).symm.trans (by decide +kernel : numericMixedCheck b99 = true), Bool.true_or]

def b100 : Bucket := ([532, 225, 270], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass100 : (mixedCheck b100 || distinguishes numericPairs b100) = true := by
  rw [show mixedCheck b100 = true from (numericMixedCheck_eq b100).symm.trans (by decide +kernel : numericMixedCheck b100 = true), Bool.true_or]

def b101 : Bucket := ([532, 255, 240], [[6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass101 : (mixedCheck b101 || distinguishes numericPairs b101) = true := by
  rw [show mixedCheck b101 = true from (numericMixedCheck_eq b101).symm.trans (by decide +kernel : numericMixedCheck b101 = true), Bool.true_or]

def b102 : Bucket := ([536, 228, 271], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass102 : (mixedCheck b102 || distinguishes numericPairs b102) = true := by
  rw [show mixedCheck b102 = true from (numericMixedCheck_eq b102).symm.trans (by decide +kernel : numericMixedCheck b102 = true), Bool.true_or]

def b103 : Bucket := ([541, 227, 277], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass103 : (mixedCheck b103 || distinguishes numericPairs b103) = true := by
  rw [show mixedCheck b103 = true from (numericMixedCheck_eq b103).symm.trans (by decide +kernel : numericMixedCheck b103 = true), Bool.true_or]

def b104 : Bucket := ([541, 234, 270], [[3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass104 : (mixedCheck b104 || distinguishes numericPairs b104) = true := by
  rw [show mixedCheck b104 = true from (numericMixedCheck_eq b104).symm.trans (by decide +kernel : numericMixedCheck b104 = true), Bool.true_or]

def b105 : Bucket := ([542, 285, 220], [[12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass105 : (mixedCheck b105 || distinguishes numericPairs b105) = true := by
  rw [show mixedCheck b105 = true from (numericMixedCheck_eq b105).symm.trans (by decide +kernel : numericMixedCheck b105 = true), Bool.true_or]

def b106 : Bucket := ([544, 221, 286], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass106 : (mixedCheck b106 || distinguishes numericPairs b106) = true := by
  rw [show mixedCheck b106 = true from (numericMixedCheck_eq b106).symm.trans (by decide +kernel : numericMixedCheck b106 = true), Bool.true_or]

def b107 : Bucket := ([549, 218, 294], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass107 : (mixedCheck b107 || distinguishes numericPairs b107) = true := by
  rw [show mixedCheck b107 = true from (numericMixedCheck_eq b107).symm.trans (by decide +kernel : numericMixedCheck b107 = true), Bool.true_or]

def b108 : Bucket := ([550, 228, 285], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass108 : (mixedCheck b108 || distinguishes numericPairs b108) = true := by
  rw [show mixedCheck b108 = true from (numericMixedCheck_eq b108).symm.trans (by decide +kernel : numericMixedCheck b108 = true), Bool.true_or]

def b109 : Bucket := ([555, 243, 275], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass109 : (mixedCheck b109 || distinguishes numericPairs b109) = true := by
  rw [show mixedCheck b109 = true from (numericMixedCheck_eq b109).symm.trans (by decide +kernel : numericMixedCheck b109 = true), Bool.true_or]

def b110 : Bucket := ([559, 222, 300], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass110 : (mixedCheck b110 || distinguishes numericPairs b110) = true := by
  rw [show mixedCheck b110 = true from (numericMixedCheck_eq b110).symm.trans (by decide +kernel : numericMixedCheck b110 = true), Bool.true_or]

def b111 : Bucket := ([560, 229, 294], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass111 : (mixedCheck b111 || distinguishes numericPairs b111) = true := by
  rw [show mixedCheck b111 = true from (numericMixedCheck_eq b111).symm.trans (by decide +kernel : numericMixedCheck b111 = true), Bool.true_or]

def b112 : Bucket := ([564, 296, 231], [[13, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass112 : (mixedCheck b112 || distinguishes numericPairs b112) = true := by
  rw [show mixedCheck b112 = true from (numericMixedCheck_eq b112).symm.trans (by decide +kernel : numericMixedCheck b112 = true), Bool.true_or]

def b113 : Bucket := ([567, 236, 294], [[4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass113 : (mixedCheck b113 || distinguishes numericPairs b113) = true := by
  rw [show mixedCheck b113 = true from (numericMixedCheck_eq b113).symm.trans (by decide +kernel : numericMixedCheck b113 = true), Bool.true_or]

def b114 : Bucket := ([568, 237, 294], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass114 : (mixedCheck b114 || distinguishes numericPairs b114) = true := by
  rw [show mixedCheck b114 = true from (numericMixedCheck_eq b114).symm.trans (by decide +kernel : numericMixedCheck b114 = true), Bool.true_or]

def b115 : Bucket := ([568, 242, 289], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass115 : (mixedCheck b115 || distinguishes numericPairs b115) = true := by
  rw [show mixedCheck b115 = true from (numericMixedCheck_eq b115).symm.trans (by decide +kernel : numericMixedCheck b115 = true), Bool.true_or]

def b116 : Bucket := ([574, 243, 294], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass116 : (mixedCheck b116 || distinguishes numericPairs b116) = true := by
  rw [show mixedCheck b116 = true from (numericMixedCheck_eq b116).symm.trans (by decide +kernel : numericMixedCheck b116 = true), Bool.true_or]

def b117 : Bucket := ([576, 223, 316], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass117 : (mixedCheck b117 || distinguishes numericPairs b117) = true := by
  rw [show mixedCheck b117 = true from (numericMixedCheck_eq b117).symm.trans (by decide +kernel : numericMixedCheck b117 = true), Bool.true_or]

def b118 : Bucket := ([580, 243, 300], [[3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass118 : (mixedCheck b118 || distinguishes numericPairs b118) = true := by
  have pass : numericMixedCheck b118 = true :=
    numericMixedCheck_of_doubleton (a := [3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_list_corner_return [3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b118, pass, Bool.true_or]

def b119 : Bucket := ([581, 219, 276], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass119 : (mixedCheck b119 || distinguishes numericPairs b119) = true := by
  rw [show mixedCheck b119 = true from (numericMixedCheck_eq b119).symm.trans (by decide +kernel : numericMixedCheck b119 = true), Bool.true_or]

def b120 : Bucket := ([582, 305, 240], [[14, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass120 : (mixedCheck b120 || distinguishes numericPairs b120) = true := by
  rw [show mixedCheck b120 = true from (numericMixedCheck_eq b120).symm.trans (by decide +kernel : numericMixedCheck b120 = true), Bool.true_or]

def b121 : Bucket := ([586, 244, 305], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass121 : (mixedCheck b121 || distinguishes numericPairs b121) = true := by
  rw [show mixedCheck b121 = true from (numericMixedCheck_eq b121).symm.trans (by decide +kernel : numericMixedCheck b121 = true), Bool.true_or]

def b122 : Bucket := ([586, 247, 302], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass122 : (mixedCheck b122 || distinguishes numericPairs b122) = true := by
  rw [show mixedCheck b122 = true from (numericMixedCheck_eq b122).symm.trans (by decide +kernel : numericMixedCheck b122 = true), Bool.true_or]

def b123 : Bucket := ([588, 239, 312], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass123 : (mixedCheck b123 || distinguishes numericPairs b123) = true := by
  rw [show mixedCheck b123 = true from (numericMixedCheck_eq b123).symm.trans (by decide +kernel : numericMixedCheck b123 = true), Bool.true_or]

def b124 : Bucket := ([588, 261, 290], [[3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass124 : (mixedCheck b124 || distinguishes numericPairs b124) = true := by
  rw [show mixedCheck b124 = true from (numericMixedCheck_eq b124).symm.trans (by decide +kernel : numericMixedCheck b124 = true), Bool.true_or]

def b125 : Bucket := ([590, 221, 282], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass125 : (mixedCheck b125 || distinguishes numericPairs b125) = true := by
  rw [show mixedCheck b125 = true from (numericMixedCheck_eq b125).symm.trans (by decide +kernel : numericMixedCheck b125 = true), Bool.true_or]

def b126 : Bucket := ([593, 244, 312], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass126 : (mixedCheck b126 || distinguishes numericPairs b126) = true := by
  rw [show mixedCheck b126 = true from (numericMixedCheck_eq b126).symm.trans (by decide +kernel : numericMixedCheck b126 = true), Bool.true_or]

def b127 : Bucket := ([594, 241, 316], [[3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass127 : (mixedCheck b127 || distinguishes numericPairs b127) = true := by
  rw [show mixedCheck b127 = true from (numericMixedCheck_eq b127).symm.trans (by decide +kernel : numericMixedCheck b127 = true), Bool.true_or]

def chunk00 : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127]

theorem chunk00_checks : chunk00.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk00, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127]

theorem chunk00_keys : chunk00.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk00, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127]

end AllDiagrams.NumericCompact36
