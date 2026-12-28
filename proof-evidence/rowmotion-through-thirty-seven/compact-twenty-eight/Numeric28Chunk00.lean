import PeriodPrefix

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b0 : Bucket := ([29, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by decide +kernel

private theorem pass0 : (mixedCheck b0 || distinguishes numericPairs b0) = true := by
  rw [show mixedCheck b0 = true from (numericMixedCheck_eq b0).symm.trans (by decide +kernel : numericMixedCheck b0 = true), Bool.true_or]

def b1 : Bucket := ([55, 26, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by decide +kernel

private theorem pass1 : (mixedCheck b1 || distinguishes numericPairs b1) = true := by
  rw [show mixedCheck b1 = true from (numericMixedCheck_eq b1).symm.trans (by decide +kernel : numericMixedCheck b1 = true), Bool.true_or]

def b2 : Bucket := ([78, 49, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by decide +kernel

private theorem pass2 : (mixedCheck b2 || distinguishes numericPairs b2) = true := by
  rw [show mixedCheck b2 = true from (numericMixedCheck_eq b2).symm.trans (by decide +kernel : numericMixedCheck b2 = true), Bool.true_or]

def b3 : Bucket := ([79, 50, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by decide +kernel

private theorem pass3 : (mixedCheck b3 || distinguishes numericPairs b3) = true := by
  rw [show mixedCheck b3 = true from (numericMixedCheck_eq b3).symm.trans (by decide +kernel : numericMixedCheck b3 = true), Bool.true_or]

def b4 : Bucket := ([98, 69, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by decide +kernel

private theorem pass4 : (mixedCheck b4 || distinguishes numericPairs b4) = true := by
  rw [show mixedCheck b4 = true from (numericMixedCheck_eq b4).symm.trans (by decide +kernel : numericMixedCheck b4 = true), Bool.true_or]

def b5 : Bucket := ([101, 72, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by decide +kernel

private theorem pass5 : (mixedCheck b5 || distinguishes numericPairs b5) = true := by
  rw [show mixedCheck b5 = true from (numericMixedCheck_eq b5).symm.trans (by decide +kernel : numericMixedCheck b5 = true), Bool.true_or]

def b6 : Bucket := ([115, 86, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by decide +kernel

private theorem pass6 : (mixedCheck b6 || distinguishes numericPairs b6) = true := by
  rw [show mixedCheck b6 = true from (numericMixedCheck_eq b6).symm.trans (by decide +kernel : numericMixedCheck b6 = true), Bool.true_or]

def b7 : Bucket := ([120, 91, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by decide +kernel

private theorem pass7 : (mixedCheck b7 || distinguishes numericPairs b7) = true := by
  rw [show mixedCheck b7 = true from (numericMixedCheck_eq b7).symm.trans (by decide +kernel : numericMixedCheck b7 = true), Bool.true_or]

def b8 : Bucket := ([121, 92, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by decide +kernel

private theorem pass8 : (mixedCheck b8 || distinguishes numericPairs b8) = true := by
  rw [show mixedCheck b8 = true from (numericMixedCheck_eq b8).symm.trans (by decide +kernel : numericMixedCheck b8 = true), Bool.true_or]

def b9 : Bucket := ([124, 72, 23], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by decide +kernel

private theorem pass9 : (mixedCheck b9 || distinguishes numericPairs b9) = true := by
  rw [show mixedCheck b9 = true from (numericMixedCheck_eq b9).symm.trans (by decide +kernel : numericMixedCheck b9 = true), Bool.true_or]

def b10 : Bucket := ([129, 100, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by decide +kernel

private theorem pass10 : (mixedCheck b10 || distinguishes numericPairs b10) = true := by
  rw [show mixedCheck b10 = true from (numericMixedCheck_eq b10).symm.trans (by decide +kernel : numericMixedCheck b10 = true), Bool.true_or]

def b11 : Bucket := ([133, 104, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by decide +kernel

private theorem pass11 : (mixedCheck b11 || distinguishes numericPairs b11) = true := by
  rw [show mixedCheck b11 = true from (numericMixedCheck_eq b11).symm.trans (by decide +kernel : numericMixedCheck b11 = true), Bool.true_or]

def b12 : Bucket := ([139, 110, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by decide +kernel

private theorem pass12 : (mixedCheck b12 || distinguishes numericPairs b12) = true := by
  rw [show mixedCheck b12 = true from (numericMixedCheck_eq b12).symm.trans (by decide +kernel : numericMixedCheck b12 = true), Bool.true_or]

def b13 : Bucket := ([140, 111, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by decide +kernel

private theorem pass13 : (mixedCheck b13 || distinguishes numericPairs b13) = true := by
  rw [show mixedCheck b13 = true from (numericMixedCheck_eq b13).symm.trans (by decide +kernel : numericMixedCheck b13 = true), Bool.true_or]

def b14 : Bucket := ([142, 91, 22], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by decide +kernel

private theorem pass14 : (mixedCheck b14 || distinguishes numericPairs b14) = true := by
  rw [show mixedCheck b14 = true from (numericMixedCheck_eq b14).symm.trans (by decide +kernel : numericMixedCheck b14 = true), Bool.true_or]

def b15 : Bucket := ([143, 114, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by decide +kernel

private theorem pass15 : (mixedCheck b15 || distinguishes numericPairs b15) = true := by
  rw [show mixedCheck b15 = true from (numericMixedCheck_eq b15).symm.trans (by decide +kernel : numericMixedCheck b15 = true), Bool.true_or]

def b16 : Bucket := ([148, 119, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by decide +kernel

private theorem pass16 : (mixedCheck b16 || distinguishes numericPairs b16) = true := by
  rw [show mixedCheck b16 = true from (numericMixedCheck_eq b16).symm.trans (by decide +kernel : numericMixedCheck b16 = true), Bool.true_or]

def b17 : Bucket := ([150, 121, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by decide +kernel

private theorem pass17 : (mixedCheck b17 || distinguishes numericPairs b17) = true := by
  rw [show mixedCheck b17 = true from (numericMixedCheck_eq b17).symm.trans (by decide +kernel : numericMixedCheck b17 = true), Bool.true_or]

def b18 : Bucket := ([153, 124, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by decide +kernel

private theorem pass18 : (mixedCheck b18 || distinguishes numericPairs b18) = true := by
  rw [show mixedCheck b18 = true from (numericMixedCheck_eq b18).symm.trans (by decide +kernel : numericMixedCheck b18 = true), Bool.true_or]

def b19 : Bucket := ([154, 125, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by decide +kernel

private theorem pass19 : (mixedCheck b19 || distinguishes numericPairs b19) = true := by
  rw [show mixedCheck b19 = true from (numericMixedCheck_eq b19).symm.trans (by decide +kernel : numericMixedCheck b19 = true), Bool.true_or]

def b20 : Bucket := ([155, 126, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by decide +kernel

private theorem pass20 : (mixedCheck b20 || distinguishes numericPairs b20) = true := by
  have pass : numericMixedCheck b20 = true :=
    numericMixedCheck_of_doubleton (a := [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b20, pass, Bool.true_or]

def b21 : Bucket := ([163, 91, 43], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by decide +kernel

private theorem pass21 : (mixedCheck b21 || distinguishes numericPairs b21) = true := by
  rw [show mixedCheck b21 = true from (numericMixedCheck_eq b21).symm.trans (by decide +kernel : numericMixedCheck b21 = true), Bool.true_or]

def b22 : Bucket := ([166, 93, 44], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by decide +kernel

private theorem pass22 : (mixedCheck b22 || distinguishes numericPairs b22) = true := by
  rw [show mixedCheck b22 = true from (numericMixedCheck_eq b22).symm.trans (by decide +kernel : numericMixedCheck b22 = true), Bool.true_or]

def b23 : Bucket := ([169, 140, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by decide +kernel

private theorem pass23 : (mixedCheck b23 || distinguishes numericPairs b23) = true := by
  rw [show mixedCheck b23 = true from (numericMixedCheck_eq b23).symm.trans (by decide +kernel : numericMixedCheck b23 = true), Bool.true_or]

def b24 : Bucket := ([181, 152, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by decide +kernel

private theorem pass24 : (mixedCheck b24 || distinguishes numericPairs b24) = true := by
  rw [show mixedCheck b24 = true from (numericMixedCheck_eq b24).symm.trans (by decide +kernel : numericMixedCheck b24 = true), Bool.true_or]

def b25 : Bucket := ([191, 162, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by decide +kernel

private theorem pass25 : (mixedCheck b25 || distinguishes numericPairs b25) = true := by
  rw [show mixedCheck b25 = true from (numericMixedCheck_eq b25).symm.trans (by decide +kernel : numericMixedCheck b25 = true), Bool.true_or]

def b26 : Bucket := ([196, 107, 60], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by decide +kernel

private theorem pass26 : (mixedCheck b26 || distinguishes numericPairs b26) = true := by
  rw [show mixedCheck b26 = true from (numericMixedCheck_eq b26).symm.trans (by decide +kernel : numericMixedCheck b26 = true), Bool.true_or]

def b27 : Bucket := ([199, 109, 61], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by decide +kernel

private theorem pass27 : (mixedCheck b27 || distinguishes numericPairs b27) = true := by
  rw [show mixedCheck b27 = true from (numericMixedCheck_eq b27).symm.trans (by decide +kernel : numericMixedCheck b27 = true), Bool.true_or]

def b28 : Bucket := ([199, 170, 0], [[11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by decide +kernel

private theorem pass28 : (mixedCheck b28 || distinguishes numericPairs b28) = true := by
  rw [show mixedCheck b28 = true from (numericMixedCheck_eq b28).symm.trans (by decide +kernel : numericMixedCheck b28 = true), Bool.true_or]

def b29 : Bucket := ([203, 111, 63], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by decide +kernel

private theorem pass29 : (mixedCheck b29 || distinguishes numericPairs b29) = true := by
  rw [show mixedCheck b29 = true from (numericMixedCheck_eq b29).symm.trans (by decide +kernel : numericMixedCheck b29 = true), Bool.true_or]

def b30 : Bucket := ([204, 112, 63], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by decide +kernel

private theorem pass30 : (mixedCheck b30 || distinguishes numericPairs b30) = true := by
  rw [show mixedCheck b30 = true from (numericMixedCheck_eq b30).symm.trans (by decide +kernel : numericMixedCheck b30 = true), Bool.true_or]

def b31 : Bucket := ([205, 176, 0], [[12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by decide +kernel

private theorem pass31 : (mixedCheck b31 || distinguishes numericPairs b31) = true := by
  rw [show mixedCheck b31 = true from (numericMixedCheck_eq b31).symm.trans (by decide +kernel : numericMixedCheck b31 = true), Bool.true_or]

def b32 : Bucket := ([209, 180, 0], [[13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by decide +kernel

private theorem pass32 : (mixedCheck b32 || distinguishes numericPairs b32) = true := by
  rw [show mixedCheck b32 = true from (numericMixedCheck_eq b32).symm.trans (by decide +kernel : numericMixedCheck b32 = true), Bool.true_or]

def b33 : Bucket := ([210, 123, 58], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by decide +kernel

private theorem pass33 : (mixedCheck b33 || distinguishes numericPairs b33) = true := by
  rw [show mixedCheck b33 = true from (numericMixedCheck_eq b33).symm.trans (by decide +kernel : numericMixedCheck b33 = true), Bool.true_or]

def b34 : Bucket := ([211, 182, 0], [[14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by decide +kernel

private theorem pass34 : (mixedCheck b34 || distinguishes numericPairs b34) = true := by
  rw [show mixedCheck b34 = true from (numericMixedCheck_eq b34).symm.trans (by decide +kernel : numericMixedCheck b34 = true), Bool.true_or]

def b35 : Bucket := ([215, 126, 60], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by decide +kernel

private theorem pass35 : (mixedCheck b35 || distinguishes numericPairs b35) = true := by
  rw [show mixedCheck b35 = true from (numericMixedCheck_eq b35).symm.trans (by decide +kernel : numericMixedCheck b35 = true), Bool.true_or]

def b36 : Bucket := ([222, 111, 82], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by decide +kernel

private theorem pass36 : (mixedCheck b36 || distinguishes numericPairs b36) = true := by
  rw [show mixedCheck b36 = true from (numericMixedCheck_eq b36).symm.trans (by decide +kernel : numericMixedCheck b36 = true), Bool.true_or]

def b37 : Bucket := ([223, 116, 78], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by decide +kernel

private theorem pass37 : (mixedCheck b37 || distinguishes numericPairs b37) = true := by
  rw [show mixedCheck b37 = true from (numericMixedCheck_eq b37).symm.trans (by decide +kernel : numericMixedCheck b37 = true), Bool.true_or]

def b38 : Bucket := ([223, 120, 74], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by decide +kernel

private theorem pass38 : (mixedCheck b38 || distinguishes numericPairs b38) = true := by
  rw [show mixedCheck b38 = true from (numericMixedCheck_eq b38).symm.trans (by decide +kernel : numericMixedCheck b38 = true), Bool.true_or]

def b39 : Bucket := ([238, 129, 80], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by decide +kernel

private theorem pass39 : (mixedCheck b39 || distinguishes numericPairs b39) = true := by
  rw [show mixedCheck b39 = true from (numericMixedCheck_eq b39).symm.trans (by decide +kernel : numericMixedCheck b39 = true), Bool.true_or]

def b40 : Bucket := ([244, 127, 88], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by decide +kernel

private theorem pass40 : (mixedCheck b40 || distinguishes numericPairs b40) = true := by
  rw [show mixedCheck b40 = true from (numericMixedCheck_eq b40).symm.trans (by decide +kernel : numericMixedCheck b40 = true), Bool.true_or]

def b41 : Bucket := ([244, 130, 85], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by decide +kernel

private theorem pass41 : (mixedCheck b41 || distinguishes numericPairs b41) = true := by
  rw [show mixedCheck b41 = true from (numericMixedCheck_eq b41).symm.trans (by decide +kernel : numericMixedCheck b41 = true), Bool.true_or]

def b42 : Bucket := ([247, 124, 94], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by decide +kernel

private theorem pass42 : (mixedCheck b42 || distinguishes numericPairs b42) = true := by
  rw [show mixedCheck b42 = true from (numericMixedCheck_eq b42).symm.trans (by decide +kernel : numericMixedCheck b42 = true), Bool.true_or]

def b43 : Bucket := ([258, 129, 100], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by decide +kernel

private theorem pass43 : (mixedCheck b43 || distinguishes numericPairs b43) = true := by
  rw [show mixedCheck b43 = true from (numericMixedCheck_eq b43).symm.trans (by decide +kernel : numericMixedCheck b43 = true), Bool.true_or]

def b44 : Bucket := ([259, 135, 95], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by decide +kernel

private theorem pass44 : (mixedCheck b44 || distinguishes numericPairs b44) = true := by
  rw [show mixedCheck b44 = true from (numericMixedCheck_eq b44).symm.trans (by decide +kernel : numericMixedCheck b44 = true), Bool.true_or]

def b45 : Bucket := ([259, 137, 93], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by decide +kernel

private theorem pass45 : (mixedCheck b45 || distinguishes numericPairs b45) = true := by
  rw [show mixedCheck b45 = true from (numericMixedCheck_eq b45).symm.trans (by decide +kernel : numericMixedCheck b45 = true), Bool.true_or]

def b46 : Bucket := ([268, 140, 99], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by decide +kernel

private theorem pass46 : (mixedCheck b46 || distinguishes numericPairs b46) = true := by
  rw [show mixedCheck b46 = true from (numericMixedCheck_eq b46).symm.trans (by decide +kernel : numericMixedCheck b46 = true), Bool.true_or]

def b47 : Bucket := ([268, 141, 98], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by decide +kernel

private theorem pass47 : (mixedCheck b47 || distinguishes numericPairs b47) = true := by
  rw [show mixedCheck b47 = true from (numericMixedCheck_eq b47).symm.trans (by decide +kernel : numericMixedCheck b47 = true), Bool.true_or]

def b48 : Bucket := ([268, 144, 95], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by decide +kernel

private theorem pass48 : (mixedCheck b48 || distinguishes numericPairs b48) = true := by
  rw [show mixedCheck b48 = true from (numericMixedCheck_eq b48).symm.trans (by decide +kernel : numericMixedCheck b48 = true), Bool.true_or]

def b49 : Bucket := ([269, 126, 114], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by decide +kernel

private theorem pass49 : (mixedCheck b49 || distinguishes numericPairs b49) = true := by
  rw [show mixedCheck b49 = true from (numericMixedCheck_eq b49).symm.trans (by decide +kernel : numericMixedCheck b49 = true), Bool.true_or]

def b50 : Bucket := ([271, 142, 100], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by decide +kernel

private theorem pass50 : (mixedCheck b50 || distinguishes numericPairs b50) = true := by
  rw [show mixedCheck b50 = true from (numericMixedCheck_eq b50).symm.trans (by decide +kernel : numericMixedCheck b50 = true), Bool.true_or]

def b51 : Bucket := ([272, 137, 106], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by decide +kernel

private theorem pass51 : (mixedCheck b51 || distinguishes numericPairs b51) = true := by
  rw [show mixedCheck b51 = true from (numericMixedCheck_eq b51).symm.trans (by decide +kernel : numericMixedCheck b51 = true), Bool.true_or]

def b52 : Bucket := ([274, 124, 121], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by decide +kernel

private theorem pass52 : (mixedCheck b52 || distinguishes numericPairs b52) = true := by
  rw [show mixedCheck b52 = true from (numericMixedCheck_eq b52).symm.trans (by decide +kernel : numericMixedCheck b52 = true), Bool.true_or]

def b53 : Bucket := ([275, 126, 120], [[3, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by decide +kernel

private theorem pass53 : (mixedCheck b53 || distinguishes numericPairs b53) = true := by
  rw [show mixedCheck b53 = true from (numericMixedCheck_eq b53).symm.trans (by decide +kernel : numericMixedCheck b53 = true), Bool.true_or]

def b54 : Bucket := ([275, 129, 117], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by decide +kernel

private theorem pass54 : (mixedCheck b54 || distinguishes numericPairs b54) = true := by
  rw [show mixedCheck b54 = true from (numericMixedCheck_eq b54).symm.trans (by decide +kernel : numericMixedCheck b54 = true), Bool.true_or]

def b55 : Bucket := ([275, 146, 100], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by decide +kernel

private theorem pass55 : (mixedCheck b55 || distinguishes numericPairs b55) = true := by
  rw [show mixedCheck b55 = true from (numericMixedCheck_eq b55).symm.trans (by decide +kernel : numericMixedCheck b55 = true), Bool.true_or]

def b56 : Bucket := ([282, 133, 120], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by decide +kernel

private theorem pass56 : (mixedCheck b56 || distinguishes numericPairs b56) = true := by
  rw [show mixedCheck b56 = true from (numericMixedCheck_eq b56).symm.trans (by decide +kernel : numericMixedCheck b56 = true), Bool.true_or]

def b57 : Bucket := ([286, 136, 121], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by decide +kernel

private theorem pass57 : (mixedCheck b57 || distinguishes numericPairs b57) = true := by
  rw [show mixedCheck b57 = true from (numericMixedCheck_eq b57).symm.trans (by decide +kernel : numericMixedCheck b57 = true), Bool.true_or]

def b58 : Bucket := ([286, 143, 114], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by decide +kernel

private theorem pass58 : (mixedCheck b58 || distinguishes numericPairs b58) = true := by
  rw [show mixedCheck b58 = true from (numericMixedCheck_eq b58).symm.trans (by decide +kernel : numericMixedCheck b58 = true), Bool.true_or]

def b59 : Bucket := ([287, 126, 132], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by decide +kernel

private theorem pass59 : (mixedCheck b59 || distinguishes numericPairs b59) = true := by
  rw [show mixedCheck b59 = true from (numericMixedCheck_eq b59).symm.trans (by decide +kernel : numericMixedCheck b59 = true), Bool.true_or]

def b60 : Bucket := ([291, 154, 108], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by decide +kernel

private theorem pass60 : (mixedCheck b60 || distinguishes numericPairs b60) = true := by
  rw [show mixedCheck b60 = true from (numericMixedCheck_eq b60).symm.trans (by decide +kernel : numericMixedCheck b60 = true), Bool.true_or]

def b61 : Bucket := ([294, 128, 118], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by decide +kernel

private theorem pass61 : (mixedCheck b61 || distinguishes numericPairs b61) = true := by
  rw [show mixedCheck b61 = true from (numericMixedCheck_eq b61).symm.trans (by decide +kernel : numericMixedCheck b61 = true), Bool.true_or]

def b62 : Bucket := ([294, 157, 108], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by decide +kernel

private theorem pass62 : (mixedCheck b62 || distinguishes numericPairs b62) = true := by
  rw [show mixedCheck b62 = true from (numericMixedCheck_eq b62).symm.trans (by decide +kernel : numericMixedCheck b62 = true), Bool.true_or]

def b63 : Bucket := ([307, 136, 142], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by decide +kernel

private theorem pass63 : (mixedCheck b63 || distinguishes numericPairs b63) = true := by
  rw [show mixedCheck b63 = true from (numericMixedCheck_eq b63).symm.trans (by decide +kernel : numericMixedCheck b63 = true), Bool.true_or]

def chunk00 : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]

theorem chunk00_checks : chunk00.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk00, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63]

theorem chunk00_keys : chunk00.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk00, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63]

end AllDiagrams.NumericCompact28
