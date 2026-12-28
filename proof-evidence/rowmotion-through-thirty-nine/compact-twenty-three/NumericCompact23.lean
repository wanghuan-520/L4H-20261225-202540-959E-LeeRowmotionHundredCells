import FourthCount

namespace AllDiagrams.NumericCompact23

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([24, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by decide +kernel

private theorem pass0 : (mixedCheck b0 || distinguishes numericFour b0) = true :=
  by rw [show mixedCheck b0 = true from (numericMixedCheck_eq b0).symm.trans (by decide +kernel : numericMixedCheck b0 = true), Bool.true_or]

def b1 : Bucket := ([45, 21, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by decide +kernel

private theorem pass1 : (mixedCheck b1 || distinguishes numericFour b1) = true :=
  by rw [show mixedCheck b1 = true from (numericMixedCheck_eq b1).symm.trans (by decide +kernel : numericMixedCheck b1 = true), Bool.true_or]

def b2 : Bucket := ([63, 39, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by decide +kernel

private theorem pass2 : (mixedCheck b2 || distinguishes numericFour b2) = true :=
  by rw [show mixedCheck b2 = true from (numericMixedCheck_eq b2).symm.trans (by decide +kernel : numericMixedCheck b2 = true), Bool.true_or]

def b3 : Bucket := ([64, 40, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by decide +kernel

private theorem pass3 : (mixedCheck b3 || distinguishes numericFour b3) = true :=
  by rw [show mixedCheck b3 = true from (numericMixedCheck_eq b3).symm.trans (by decide +kernel : numericMixedCheck b3 = true), Bool.true_or]

def b4 : Bucket := ([78, 54, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by decide +kernel

private theorem pass4 : (mixedCheck b4 || distinguishes numericFour b4) = true :=
  by rw [show mixedCheck b4 = true from (numericMixedCheck_eq b4).symm.trans (by decide +kernel : numericMixedCheck b4 = true), Bool.true_or]

def b5 : Bucket := ([81, 57, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by decide +kernel

private theorem pass5 : (mixedCheck b5 || distinguishes numericFour b5) = true :=
  by rw [show mixedCheck b5 = true from (numericMixedCheck_eq b5).symm.trans (by decide +kernel : numericMixedCheck b5 = true), Bool.true_or]

def b6 : Bucket := ([90, 66, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by decide +kernel

private theorem pass6 : (mixedCheck b6 || distinguishes numericFour b6) = true :=
  by rw [show mixedCheck b6 = true from (numericMixedCheck_eq b6).symm.trans (by decide +kernel : numericMixedCheck b6 = true), Bool.true_or]

def b7 : Bucket := ([96, 72, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by decide +kernel

private theorem pass7 : (mixedCheck b7 || distinguishes numericFour b7) = true :=
  by rw [show mixedCheck b7 = true from (numericMixedCheck_eq b7).symm.trans (by decide +kernel : numericMixedCheck b7 = true), Bool.true_or]

def b8 : Bucket := ([99, 57, 18], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by decide +kernel

private theorem pass8 : (mixedCheck b8 || distinguishes numericFour b8) = true :=
  by rw [show mixedCheck b8 = true from (numericMixedCheck_eq b8).symm.trans (by decide +kernel : numericMixedCheck b8 = true), Bool.true_or]

def b9 : Bucket := ([99, 75, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by decide +kernel

private theorem pass9 : (mixedCheck b9 || distinguishes numericFour b9) = true :=
  by rw [show mixedCheck b9 = true from (numericMixedCheck_eq b9).symm.trans (by decide +kernel : numericMixedCheck b9 = true), Bool.true_or]

def b10 : Bucket := ([105, 81, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by decide +kernel

private theorem pass10 : (mixedCheck b10 || distinguishes numericFour b10) = true :=
  by rw [show mixedCheck b10 = true from (numericMixedCheck_eq b10).symm.trans (by decide +kernel : numericMixedCheck b10 = true), Bool.true_or]

def b11 : Bucket := ([108, 84, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by decide +kernel

private theorem pass11 : (mixedCheck b11 || distinguishes numericFour b11) = true :=
  by rw [show mixedCheck b11 = true from (numericMixedCheck_eq b11).symm.trans (by decide +kernel : numericMixedCheck b11 = true), Bool.true_or]

def b12 : Bucket := ([109, 85, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by decide +kernel

private theorem pass12 : (mixedCheck b12 || distinguishes numericFour b12) = true :=
  by rw [show mixedCheck b12 = true from (numericMixedCheck_eq b12).symm.trans (by decide +kernel : numericMixedCheck b12 = true), Bool.true_or]

def b13 : Bucket := ([112, 71, 17], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by decide +kernel

private theorem pass13 : (mixedCheck b13 || distinguishes numericFour b13) = true :=
  by rw [show mixedCheck b13 = true from (numericMixedCheck_eq b13).symm.trans (by decide +kernel : numericMixedCheck b13 = true), Bool.true_or]

def b14 : Bucket := ([120, 96, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by decide +kernel

private theorem pass14 : (mixedCheck b14 || distinguishes numericFour b14) = true :=
  by rw [show mixedCheck b14 = true from (numericMixedCheck_eq b14).symm.trans (by decide +kernel : numericMixedCheck b14 = true), Bool.true_or]

def b15 : Bucket := ([128, 71, 33], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by decide +kernel

private theorem pass15 : (mixedCheck b15 || distinguishes numericFour b15) = true :=
  by rw [show mixedCheck b15 = true from (numericMixedCheck_eq b15).symm.trans (by decide +kernel : numericMixedCheck b15 = true), Bool.true_or]

def b16 : Bucket := ([129, 105, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by decide +kernel

private theorem pass16 : (mixedCheck b16 || distinguishes numericFour b16) = true :=
  by rw [show mixedCheck b16 = true from (numericMixedCheck_eq b16).symm.trans (by decide +kernel : numericMixedCheck b16 = true), Bool.true_or]

def b17 : Bucket := ([131, 73, 34], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by decide +kernel

private theorem pass17 : (mixedCheck b17 || distinguishes numericFour b17) = true :=
  by rw [show mixedCheck b17 = true from (numericMixedCheck_eq b17).symm.trans (by decide +kernel : numericMixedCheck b17 = true), Bool.true_or]

def b18 : Bucket := ([136, 112, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by decide +kernel

private theorem pass18 : (mixedCheck b18 || distinguishes numericFour b18) = true :=
  by rw [show mixedCheck b18 = true from (numericMixedCheck_eq b18).symm.trans (by decide +kernel : numericMixedCheck b18 = true), Bool.true_or]

def b19 : Bucket := ([141, 117, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by decide +kernel

private theorem pass19 : (mixedCheck b19 || distinguishes numericFour b19) = true :=
  by rw [show mixedCheck b19 = true from (numericMixedCheck_eq b19).symm.trans (by decide +kernel : numericMixedCheck b19 = true), Bool.true_or]

def b20 : Bucket := ([144, 75, 45], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by decide +kernel

private theorem pass20 : (mixedCheck b20 || distinguishes numericFour b20) = true :=
  by rw [show mixedCheck b20 = true from (numericMixedCheck_eq b20).symm.trans (by decide +kernel : numericMixedCheck b20 = true), Bool.true_or]

def b21 : Bucket := ([144, 120, 0], [[11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by decide +kernel

private theorem pass21 : (mixedCheck b21 || distinguishes numericFour b21) = true :=
  by rw [show mixedCheck b21 = true from (numericMixedCheck_eq b21).symm.trans (by decide +kernel : numericMixedCheck b21 = true), Bool.true_or]

def b22 : Bucket := ([145, 121, 0], [[12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by decide +kernel

private theorem pass22 : (mixedCheck b22 || distinguishes numericFour b22) = true :=
  by rw [show mixedCheck b22 = true from (numericMixedCheck_eq b22).symm.trans (by decide +kernel : numericMixedCheck b22 = true), Bool.true_or]

def b23 : Bucket := ([151, 82, 45], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by decide +kernel

private theorem pass23 : (mixedCheck b23 || distinguishes numericFour b23) = true :=
  by rw [show mixedCheck b23 = true from (numericMixedCheck_eq b23).symm.trans (by decide +kernel : numericMixedCheck b23 = true), Bool.true_or]

def b24 : Bucket := ([154, 84, 46], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by decide +kernel

private theorem pass24 : (mixedCheck b24 || distinguishes numericFour b24) = true :=
  by rw [show mixedCheck b24 = true from (numericMixedCheck_eq b24).symm.trans (by decide +kernel : numericMixedCheck b24 = true), Bool.true_or]

def b25 : Bucket := ([158, 86, 48], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by decide +kernel

private theorem pass25 : (mixedCheck b25 || distinguishes numericFour b25) = true :=
  by rw [show mixedCheck b25 = true from (numericMixedCheck_eq b25).symm.trans (by decide +kernel : numericMixedCheck b25 = true), Bool.true_or]

def b26 : Bucket := ([159, 87, 48], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by decide +kernel

private theorem pass26 : (mixedCheck b26 || distinguishes numericFour b26) = true :=
  by rw [show mixedCheck b26 = true from (numericMixedCheck_eq b26).symm.trans (by decide +kernel : numericMixedCheck b26 = true), Bool.true_or]

def b27 : Bucket := ([160, 93, 43], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by decide +kernel

private theorem pass27 : (mixedCheck b27 || distinguishes numericFour b27) = true :=
  by rw [show mixedCheck b27 = true from (numericMixedCheck_eq b27).symm.trans (by decide +kernel : numericMixedCheck b27 = true), Bool.true_or]

def b28 : Bucket := ([163, 85, 54], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by decide +kernel

private theorem pass28 : (mixedCheck b28 || distinguishes numericFour b28) = true :=
  by rw [show mixedCheck b28 = true from (numericMixedCheck_eq b28).symm.trans (by decide +kernel : numericMixedCheck b28 = true), Bool.true_or]

def b29 : Bucket := ([164, 84, 56], [[3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by decide +kernel

private theorem pass29 : (mixedCheck b29 || distinguishes numericFour b29) = true :=
  by rw [show mixedCheck b29 = true from (numericMixedCheck_eq b29).symm.trans (by decide +kernel : numericMixedCheck b29 = true), Bool.true_or]

def b30 : Bucket := ([165, 96, 45], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by decide +kernel

private theorem pass30 : (mixedCheck b30 || distinguishes numericFour b30) = true :=
  by rw [show mixedCheck b30 = true from (numericMixedCheck_eq b30).symm.trans (by decide +kernel : numericMixedCheck b30 = true), Bool.true_or]

def b31 : Bucket := ([168, 90, 54], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by decide +kernel

private theorem pass31 : (mixedCheck b31 || distinguishes numericFour b31) = true :=
  by rw [show mixedCheck b31 = true from (numericMixedCheck_eq b31).symm.trans (by decide +kernel : numericMixedCheck b31 = true), Bool.true_or]

def b32 : Bucket := ([172, 86, 62], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by decide +kernel

private theorem pass32 : (mixedCheck b32 || distinguishes numericFour b32) = true :=
  by rw [show mixedCheck b32 = true from (numericMixedCheck_eq b32).symm.trans (by decide +kernel : numericMixedCheck b32 = true), Bool.true_or]

def b33 : Bucket := ([176, 92, 60], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by decide +kernel

private theorem pass33 : (mixedCheck b33 || distinguishes numericFour b33) = true :=
  by rw [show mixedCheck b33 = true from (numericMixedCheck_eq b33).symm.trans (by decide +kernel : numericMixedCheck b33 = true), Bool.true_or]

def b34 : Bucket := ([179, 95, 60], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by decide +kernel

private theorem pass34 : (mixedCheck b34 || distinguishes numericFour b34) = true :=
  by rw [show mixedCheck b34 = true from (numericMixedCheck_eq b34).symm.trans (by decide +kernel : numericMixedCheck b34 = true), Bool.true_or]

def b35 : Bucket := ([183, 96, 63], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by decide +kernel

private theorem pass35 : (mixedCheck b35 || distinguishes numericFour b35) = true :=
  by rw [show mixedCheck b35 = true from (numericMixedCheck_eq b35).symm.trans (by decide +kernel : numericMixedCheck b35 = true), Bool.true_or]

def b36 : Bucket := ([183, 99, 60], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by decide +kernel

private theorem pass36 : (mixedCheck b36 || distinguishes numericFour b36) = true :=
  by rw [show mixedCheck b36 = true from (numericMixedCheck_eq b36).symm.trans (by decide +kernel : numericMixedCheck b36 = true), Bool.true_or]

def b37 : Bucket := ([184, 97, 63], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by decide +kernel

private theorem pass37 : (mixedCheck b37 || distinguishes numericFour b37) = true :=
  by rw [show mixedCheck b37 = true from (numericMixedCheck_eq b37).symm.trans (by decide +kernel : numericMixedCheck b37 = true), Bool.true_or]

def b38 : Bucket := ([187, 94, 69], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by decide +kernel

private theorem pass38 : (mixedCheck b38 || distinguishes numericFour b38) = true :=
  by rw [show mixedCheck b38 = true from (numericMixedCheck_eq b38).symm.trans (by decide +kernel : numericMixedCheck b38 = true), Bool.true_or]

def b39 : Bucket := ([192, 91, 77], [[3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by decide +kernel

private theorem pass39 : (mixedCheck b39 || distinguishes numericFour b39) = true :=
  by rw [show mixedCheck b39 = true from (numericMixedCheck_eq b39).symm.trans (by decide +kernel : numericMixedCheck b39 = true), Bool.true_or]

def b40 : Bucket := ([196, 91, 81], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by decide +kernel

private theorem pass40 : (mixedCheck b40 || distinguishes numericFour b40) = true :=
  by rw [show mixedCheck b40 = true from (numericMixedCheck_eq b40).symm.trans (by decide +kernel : numericMixedCheck b40 = true), Bool.true_or]

def b41 : Bucket := ([198, 99, 75], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by decide +kernel

private theorem pass41 : (mixedCheck b41 || distinguishes numericFour b41) = true :=
  by rw [show mixedCheck b41 = true from (numericMixedCheck_eq b41).symm.trans (by decide +kernel : numericMixedCheck b41 = true), Bool.true_or]

def b42 : Bucket := ([200, 96, 80], [[3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by decide +kernel

private theorem pass42 : (mixedCheck b42 || distinguishes numericFour b42) = true :=
  by rw [show mixedCheck b42 = true from (numericMixedCheck_eq b42).symm.trans (by decide +kernel : numericMixedCheck b42 = true), Bool.true_or]

def b43 : Bucket := ([200, 106, 70], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by decide +kernel

private theorem pass43 : (mixedCheck b43 || distinguishes numericFour b43) = true :=
  by rw [show mixedCheck b43 = true from (numericMixedCheck_eq b43).symm.trans (by decide +kernel : numericMixedCheck b43 = true), Bool.true_or]

def b44 : Bucket := ([202, 93, 85], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by decide +kernel

private theorem pass44 : (mixedCheck b44 || distinguishes numericFour b44) = true :=
  by rw [show mixedCheck b44 = true from (numericMixedCheck_eq b44).symm.trans (by decide +kernel : numericMixedCheck b44 = true), Bool.true_or]

def b45 : Bucket := ([202, 102, 76], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by decide +kernel

private theorem pass45 : (mixedCheck b45 || distinguishes numericFour b45) = true :=
  by rw [show mixedCheck b45 = true from (numericMixedCheck_eq b45).symm.trans (by decide +kernel : numericMixedCheck b45 = true), Bool.true_or]

def b46 : Bucket := ([203, 96, 83], [[3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by decide +kernel

private theorem pass46 : (mixedCheck b46 || distinguishes numericFour b46) = true :=
  by rw [show mixedCheck b46 = true from (numericMixedCheck_eq b46).symm.trans (by decide +kernel : numericMixedCheck b46 = true), Bool.true_or]

def b47 : Bucket := ([203, 109, 70], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by decide +kernel

private theorem pass47 : (mixedCheck b47 || distinguishes numericFour b47) = true :=
  by rw [show mixedCheck b47 = true from (numericMixedCheck_eq b47).symm.trans (by decide +kernel : numericMixedCheck b47 = true), Bool.true_or]

def b48 : Bucket := ([204, 96, 84], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by decide +kernel

private theorem pass48 : (mixedCheck b48 || distinguishes numericFour b48) = true :=
  by rw [show mixedCheck b48 = true from (numericMixedCheck_eq b48).symm.trans (by decide +kernel : numericMixedCheck b48 = true), Bool.true_or]

def b49 : Bucket := ([207, 93, 90], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by decide +kernel

private theorem pass49 : (mixedCheck b49 || distinguishes numericFour b49) = true :=
  by rw [show mixedCheck b49 = true from (numericMixedCheck_eq b49).symm.trans (by decide +kernel : numericMixedCheck b49 = true), Bool.true_or]

def b50 : Bucket := ([209, 90, 80], [[4, 4, 4, 4, 4, 3]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by decide +kernel

private theorem pass50 : (mixedCheck b50 || distinguishes numericFour b50) = true :=
  by rw [show mixedCheck b50 = true from (numericMixedCheck_eq b50).symm.trans (by decide +kernel : numericMixedCheck b50 = true), Bool.true_or]

def b51 : Bucket := ([210, 99, 87], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by decide +kernel

private theorem pass51 : (mixedCheck b51 || distinguishes numericFour b51) = true :=
  by rw [show mixedCheck b51 = true from (numericMixedCheck_eq b51).symm.trans (by decide +kernel : numericMixedCheck b51 = true), Bool.true_or]

def b52 : Bucket := ([211, 101, 86], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by decide +kernel

private theorem pass52 : (mixedCheck b52 || distinguishes numericFour b52) = true :=
  by rw [show mixedCheck b52 = true from (numericMixedCheck_eq b52).symm.trans (by decide +kernel : numericMixedCheck b52 = true), Bool.true_or]

def b53 : Bucket := ([216, 108, 84], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by decide +kernel

private theorem pass53 : (mixedCheck b53 || distinguishes numericFour b53) = true :=
  by rw [show mixedCheck b53 = true from (numericMixedCheck_eq b53).symm.trans (by decide +kernel : numericMixedCheck b53 = true), Bool.true_or]

def b54 : Bucket := ([216, 114, 78], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by decide +kernel

private theorem pass54 : (mixedCheck b54 || distinguishes numericFour b54) = true :=
  by rw [show mixedCheck b54 = true from (numericMixedCheck_eq b54).symm.trans (by decide +kernel : numericMixedCheck b54 = true), Bool.true_or]

def b55 : Bucket := ([217, 99, 94], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by decide +kernel

private theorem pass55 : (mixedCheck b55 || distinguishes numericFour b55) = true :=
  by rw [show mixedCheck b55 = true from (numericMixedCheck_eq b55).symm.trans (by decide +kernel : numericMixedCheck b55 = true), Bool.true_or]

def b56 : Bucket := ([219, 117, 78], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by decide +kernel

private theorem pass56 : (mixedCheck b56 || distinguishes numericFour b56) = true :=
  by rw [show mixedCheck b56 = true from (numericMixedCheck_eq b56).symm.trans (by decide +kernel : numericMixedCheck b56 = true), Bool.true_or]

def b57 : Bucket := ([224, 98, 88], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by decide +kernel

private theorem pass57 : (mixedCheck b57 || distinguishes numericFour b57) = true :=
  by rw [show mixedCheck b57 = true from (numericMixedCheck_eq b57).symm.trans (by decide +kernel : numericMixedCheck b57 = true), Bool.true_or]

def b58 : Bucket := ([224, 102, 98], [[3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by decide +kernel

private theorem pass58 : (mixedCheck b58 || distinguishes numericFour b58) = true :=
  by rw [show mixedCheck b58 = true from (numericMixedCheck_eq b58).symm.trans (by decide +kernel : numericMixedCheck b58 = true), Bool.true_or]

def b59 : Bucket := ([224, 105, 95], [[3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by decide +kernel

private theorem pass59 : (mixedCheck b59 || distinguishes numericFour b59) = true :=
  by rw [show mixedCheck b59 = true from (numericMixedCheck_eq b59).symm.trans (by decide +kernel : numericMixedCheck b59 = true), Bool.true_or]

def b60 : Bucket := ([224, 110, 90], [[3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by decide +kernel

private theorem pass60 : (mixedCheck b60 || distinguishes numericFour b60) = true :=
  by rw [show mixedCheck b60 = true from (numericMixedCheck_eq b60).symm.trans (by decide +kernel : numericMixedCheck b60 = true), Bool.true_or]

def b61 : Bucket := ([225, 101, 100], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by decide +kernel

private theorem pass61 : (mixedCheck b61 || distinguishes numericFour b61) = true :=
  by rw [show mixedCheck b61 = true from (numericMixedCheck_eq b61).symm.trans (by decide +kernel : numericMixedCheck b61 = true), Bool.true_or]

def b62 : Bucket := ([226, 105, 97], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by decide +kernel

private theorem pass62 : (mixedCheck b62 || distinguishes numericFour b62) = true :=
  by rw [show mixedCheck b62 = true from (numericMixedCheck_eq b62).symm.trans (by decide +kernel : numericMixedCheck b62 = true), Bool.true_or]

def b63 : Bucket := ([227, 103, 100], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by decide +kernel

private theorem pass63 : (mixedCheck b63 || distinguishes numericFour b63) = true :=
  by rw [show mixedCheck b63 = true from (numericMixedCheck_eq b63).symm.trans (by decide +kernel : numericMixedCheck b63 = true), Bool.true_or]

def b64 : Bucket := ([229, 101, 104], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by decide +kernel

private theorem pass64 : (mixedCheck b64 || distinguishes numericFour b64) = true :=
  by rw [show mixedCheck b64 = true from (numericMixedCheck_eq b64).symm.trans (by decide +kernel : numericMixedCheck b64 = true), Bool.true_or]

def b65 : Bucket := ([229, 104, 101], [[3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by decide +kernel

private theorem pass65 : (mixedCheck b65 || distinguishes numericFour b65) = true :=
  by rw [show mixedCheck b65 = true from (numericMixedCheck_eq b65).symm.trans (by decide +kernel : numericMixedCheck b65 = true), Bool.true_or]

def b66 : Bucket := ([231, 99, 108], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by decide +kernel

private theorem pass66 : (mixedCheck b66 || distinguishes numericFour b66) = true :=
  by rw [show mixedCheck b66 = true from (numericMixedCheck_eq b66).symm.trans (by decide +kernel : numericMixedCheck b66 = true), Bool.true_or]

def b67 : Bucket := ([231, 123, 84], [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by decide +kernel

private theorem pass67 : (mixedCheck b67 || distinguishes numericFour b67) = true :=
  by rw [show mixedCheck b67 = true from (numericMixedCheck_eq b67).symm.trans (by decide +kernel : numericMixedCheck b67 = true), Bool.true_or]

def b68 : Bucket := ([232, 102, 106], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by decide +kernel

private theorem pass68 : (mixedCheck b68 || distinguishes numericFour b68) = true :=
  by rw [show mixedCheck b68 = true from (numericMixedCheck_eq b68).symm.trans (by decide +kernel : numericMixedCheck b68 = true), Bool.true_or]

def b69 : Bucket := ([232, 106, 102], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by decide +kernel

private theorem pass69 : (mixedCheck b69 || distinguishes numericFour b69) = true :=
  by rw [show mixedCheck b69 = true from (numericMixedCheck_eq b69).symm.trans (by decide +kernel : numericMixedCheck b69 = true), Bool.true_or]

def b70 : Bucket := ([232, 108, 100], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by decide +kernel

private theorem pass70 : (mixedCheck b70 || distinguishes numericFour b70) = true :=
  by rw [show mixedCheck b70 = true from (numericMixedCheck_eq b70).symm.trans (by decide +kernel : numericMixedCheck b70 = true), Bool.true_or]

def b71 : Bucket := ([232, 110, 98], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by decide +kernel

private theorem pass71 : (mixedCheck b71 || distinguishes numericFour b71) = true :=
  by rw [show mixedCheck b71 = true from (numericMixedCheck_eq b71).symm.trans (by decide +kernel : numericMixedCheck b71 = true), Bool.true_or]

def b72 : Bucket := ([233, 104, 105], [[3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by decide +kernel

private theorem pass72 : (mixedCheck b72 || distinguishes numericFour b72) = true :=
  by rw [show mixedCheck b72 = true from (numericMixedCheck_eq b72).symm.trans (by decide +kernel : numericMixedCheck b72 = true), Bool.true_or]

def b73 : Bucket := ([235, 111, 100], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by decide +kernel

private theorem pass73 : (mixedCheck b73 || distinguishes numericFour b73) = true :=
  by rw [show mixedCheck b73 = true from (numericMixedCheck_eq b73).symm.trans (by decide +kernel : numericMixedCheck b73 = true), Bool.true_or]

def b74 : Bucket := ([238, 106, 95], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by decide +kernel

private theorem pass74 : (mixedCheck b74 || distinguishes numericFour b74) = true :=
  by rw [show mixedCheck b74 = true from (numericMixedCheck_eq b74).symm.trans (by decide +kernel : numericMixedCheck b74 = true), Bool.true_or]

def b75 : Bucket := ([239, 107, 95], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by decide +kernel

private theorem pass75 : (mixedCheck b75 || distinguishes numericFour b75) = true :=
  by rw [show mixedCheck b75 = true from (numericMixedCheck_eq b75).symm.trans (by decide +kernel : numericMixedCheck b75 = true), Bool.true_or]

def b76 : Bucket := ([239, 127, 88], [[10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by decide +kernel

private theorem pass76 : (mixedCheck b76 || distinguishes numericFour b76) = true :=
  by rw [show mixedCheck b76 = true from (numericMixedCheck_eq b76).symm.trans (by decide +kernel : numericMixedCheck b76 = true), Bool.true_or]

def b77 : Bucket := ([241, 107, 110], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by decide +kernel

private theorem pass77 : (mixedCheck b77 || distinguishes numericFour b77) = true :=
  by rw [show mixedCheck b77 = true from (numericMixedCheck_eq b77).symm.trans (by decide +kernel : numericMixedCheck b77 = true), Bool.true_or]

def b78 : Bucket := ([242, 106, 112], [[4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by decide +kernel

private theorem pass78 : (mixedCheck b78 || distinguishes numericFour b78) = true :=
  by rw [show mixedCheck b78 = true from (numericMixedCheck_eq b78).symm.trans (by decide +kernel : numericMixedCheck b78 = true), Bool.true_or]

def b79 : Bucket := ([242, 110, 108], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by decide +kernel

private theorem pass79 : (mixedCheck b79 || distinguishes numericFour b79) = true :=
  by rw [show mixedCheck b79 = true from (numericMixedCheck_eq b79).symm.trans (by decide +kernel : numericMixedCheck b79 = true), Bool.true_or]

def b80 : Bucket := ([243, 129, 90], [[11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by decide +kernel

private theorem pass80 : (mixedCheck b80 || distinguishes numericFour b80) = true :=
  by rw [show mixedCheck b80 = true from (numericMixedCheck_eq b80).symm.trans (by decide +kernel : numericMixedCheck b80 = true), Bool.true_or]

def b81 : Bucket := ([245, 111, 110], [[3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by decide +kernel

private theorem pass81 : (mixedCheck b81 || distinguishes numericFour b81) = true :=
  by rw [show mixedCheck b81 = true from (numericMixedCheck_eq b81).symm.trans (by decide +kernel : numericMixedCheck b81 = true), Bool.true_or]

def b82 : Bucket := ([246, 96, 100], [[5, 5, 5, 4, 4], [5, 5, 5, 5, 3]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by decide +kernel

private theorem pass82 : (mixedCheck b82 || distinguishes numericFour b82) = true :=
  by rw [show mixedCheck b82 = true from (numericMixedCheck_eq b82).symm.trans (by decide +kernel : numericMixedCheck b82 = true), Bool.true_or]

def b83 : Bucket := ([246, 108, 114], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by decide +kernel

private theorem pass83 : (mixedCheck b83 || distinguishes numericFour b83) = true :=
  by rw [show mixedCheck b83 = true from (numericMixedCheck_eq b83).symm.trans (by decide +kernel : numericMixedCheck b83 = true), Bool.true_or]

def b84 : Bucket := ([248, 109, 115], [[3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by decide +kernel

private theorem pass84 : (mixedCheck b84 || distinguishes numericFour b84) = true :=
  by rw [show mixedCheck b84 = true from (numericMixedCheck_eq b84).symm.trans (by decide +kernel : numericMixedCheck b84 = true), Bool.true_or]

def b85 : Bucket := ([249, 108, 117], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by decide +kernel

private theorem pass85 : (mixedCheck b85 || distinguishes numericFour b85) = true :=
  by rw [show mixedCheck b85 = true from (numericMixedCheck_eq b85).symm.trans (by decide +kernel : numericMixedCheck b85 = true), Bool.true_or]

def b86 : Bucket := ([250, 108, 118], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], [3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by decide +kernel

private theorem pass86 : (mixedCheck b86 || distinguishes numericFour b86) = true :=
  by rw [show mixedCheck b86 = true from (numericMixedCheck_eq b86).symm.trans (by decide +kernel : numericMixedCheck b86 = true), Bool.true_or]

def b87 : Bucket := ([250, 111, 115], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by decide +kernel

private theorem pass87 : (mixedCheck b87 || distinguishes numericFour b87) = true :=
  by rw [show mixedCheck b87 = true from (numericMixedCheck_eq b87).symm.trans (by decide +kernel : numericMixedCheck b87 = true), Bool.true_or]

def b88 : Bucket := ([255, 113, 118], [[3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by decide +kernel

private theorem pass88 : (mixedCheck b88 || distinguishes numericFour b88) = true :=
  by rw [show mixedCheck b88 = true from (numericMixedCheck_eq b88).symm.trans (by decide +kernel : numericMixedCheck b88 = true), Bool.true_or]

def b89 : Bucket := ([255, 117, 103], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by decide +kernel

private theorem pass89 : (mixedCheck b89 || distinguishes numericFour b89) = true :=
  by rw [show mixedCheck b89 = true from (numericMixedCheck_eq b89).symm.trans (by decide +kernel : numericMixedCheck b89 = true), Bool.true_or]

def b90 : Bucket := ([256, 111, 121], [[3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by decide +kernel

private theorem pass90 : (mixedCheck b90 || distinguishes numericFour b90) = true :=
  by rw [show mixedCheck b90 = true from (numericMixedCheck_eq b90).symm.trans (by decide +kernel : numericMixedCheck b90 = true), Bool.true_or]

def b91 : Bucket := ([259, 118, 117], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by decide +kernel

private theorem pass91 : (mixedCheck b91 || distinguishes numericFour b91) = true :=
  by rw [show mixedCheck b91 = true from (numericMixedCheck_eq b91).symm.trans (by decide +kernel : numericMixedCheck b91 = true), Bool.true_or]

def b92 : Bucket := ([259, 125, 110], [[6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by decide +kernel

private theorem pass92 : (mixedCheck b92 || distinguishes numericFour b92) = true :=
  by rw [show mixedCheck b92 = true from (numericMixedCheck_eq b92).symm.trans (by decide +kernel : numericMixedCheck b92 = true), Bool.true_or]

def b93 : Bucket := ([260, 96, 110], [[4, 4, 3, 3, 3, 3, 3]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by decide +kernel

private theorem pass93 : (mixedCheck b93 || distinguishes numericFour b93) = true :=
  by rw [show mixedCheck b93 = true from (numericMixedCheck_eq b93).symm.trans (by decide +kernel : numericMixedCheck b93 = true), Bool.true_or]

def b94 : Bucket := ([260, 112, 124], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by decide +kernel

private theorem pass94 : (mixedCheck b94 || distinguishes numericFour b94) = true :=
  by rw [show mixedCheck b94 = true from (numericMixedCheck_eq b94).symm.trans (by decide +kernel : numericMixedCheck b94 = true), Bool.true_or]

def b95 : Bucket := ([260, 119, 117], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by decide +kernel

private theorem pass95 : (mixedCheck b95 || distinguishes numericFour b95) = true :=
  by rw [show mixedCheck b95 = true from (numericMixedCheck_eq b95).symm.trans (by decide +kernel : numericMixedCheck b95 = true), Bool.true_or]

def b96 : Bucket := ([262, 114, 112], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by decide +kernel

private theorem pass96 : (mixedCheck b96 || distinguishes numericFour b96) = true :=
  by rw [show mixedCheck b96 = true from (numericMixedCheck_eq b96).symm.trans (by decide +kernel : numericMixedCheck b96 = true), Bool.true_or]

def b97 : Bucket := ([264, 108, 132], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by decide +kernel

private theorem pass97 : (mixedCheck b97 || distinguishes numericFour b97) = true :=
  by rw [show mixedCheck b97 = true from (numericMixedCheck_eq b97).symm.trans (by decide +kernel : numericMixedCheck b97 = true), Bool.true_or]

def b98 : Bucket := ([266, 98, 116], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by decide +kernel

private theorem pass98 : (mixedCheck b98 || distinguishes numericFour b98) = true :=
  by rw [show mixedCheck b98 = true from (numericMixedCheck_eq b98).symm.trans (by decide +kernel : numericMixedCheck b98 = true), Bool.true_or]

def b99 : Bucket := ([267, 123, 120], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by decide +kernel

private theorem pass99 : (mixedCheck b99 || distinguishes numericFour b99) = true :=
  by rw [show mixedCheck b99 = true from (numericMixedCheck_eq b99).symm.trans (by decide +kernel : numericMixedCheck b99 = true), Bool.true_or]

def b100 : Bucket := ([268, 96, 113], [[4, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by decide +kernel

private theorem pass100 : (mixedCheck b100 || distinguishes numericFour b100) = true :=
  by rw [show mixedCheck b100 = true from (numericMixedCheck_eq b100).symm.trans (by decide +kernel : numericMixedCheck b100 = true), Bool.true_or]

def b101 : Bucket := ([268, 119, 125], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by decide +kernel

private theorem pass101 : (mixedCheck b101 || distinguishes numericFour b101) = true :=
  by rw [show mixedCheck b101 = true from (numericMixedCheck_eq b101).symm.trans (by decide +kernel : numericMixedCheck b101 = true), Bool.true_or]

def b102 : Bucket := ([275, 107, 119], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by decide +kernel

private theorem pass102 : (mixedCheck b102 || distinguishes numericFour b102) = true :=
  by rw [show mixedCheck b102 = true from (numericMixedCheck_eq b102).symm.trans (by decide +kernel : numericMixedCheck b102 = true), Bool.true_or]

def b103 : Bucket := ([276, 114, 138], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by decide +kernel

private theorem pass103 : (mixedCheck b103 || distinguishes numericFour b103) = true :=
  by rw [show mixedCheck b103 = true from (numericMixedCheck_eq b103).symm.trans (by decide +kernel : numericMixedCheck b103 = true), Bool.true_or]

def b104 : Bucket := ([277, 101, 117], [[4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by decide +kernel

private theorem pass104 : (mixedCheck b104 || distinguishes numericFour b104) = true :=
  by rw [show mixedCheck b104 = true from (numericMixedCheck_eq b104).symm.trans (by decide +kernel : numericMixedCheck b104 = true), Bool.true_or]

def b105 : Bucket := ([280, 101, 120], [[4, 4, 4, 4, 4, 2, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by decide +kernel

private theorem pass105 : (mixedCheck b105 || distinguishes numericFour b105) = true :=
  by rw [show mixedCheck b105 = true from (numericMixedCheck_eq b105).symm.trans (by decide +kernel : numericMixedCheck b105 = true), Bool.true_or]

def b106 : Bucket := ([280, 116, 140], [[7, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by decide +kernel

private theorem pass106 : (mixedCheck b106 || distinguishes numericFour b106) = true :=
  by rw [show mixedCheck b106 = true from (numericMixedCheck_eq b106).symm.trans (by decide +kernel : numericMixedCheck b106 = true), Bool.true_or]

def b107 : Bucket := ([281, 113, 144], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by decide +kernel

private theorem pass107 : (mixedCheck b107 || distinguishes numericFour b107) = true :=
  by rw [show mixedCheck b107 = true from (numericMixedCheck_eq b107).symm.trans (by decide +kernel : numericMixedCheck b107 = true), Bool.true_or]

def b108 : Bucket := ([282, 126, 132], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by decide +kernel

private theorem pass108 : (mixedCheck b108 || distinguishes numericFour b108) = true :=
  by rw [show mixedCheck b108 = true from (numericMixedCheck_eq b108).symm.trans (by decide +kernel : numericMixedCheck b108 = true), Bool.true_or]

def b109 : Bucket := ([284, 110, 124], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by decide +kernel

private theorem pass109 : (mixedCheck b109 || distinguishes numericFour b109) = true :=
  by rw [show mixedCheck b109 = true from (numericMixedCheck_eq b109).symm.trans (by decide +kernel : numericMixedCheck b109 = true), Bool.true_or]

def b110 : Bucket := ([285, 103, 123], [[4, 4, 4, 4, 3, 3, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by decide +kernel

private theorem pass110 : (mixedCheck b110 || distinguishes numericFour b110) = true :=
  by rw [show mixedCheck b110 = true from (numericMixedCheck_eq b110).symm.trans (by decide +kernel : numericMixedCheck b110 = true), Bool.true_or]

def b111 : Bucket := ([285, 114, 147], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by decide +kernel

private theorem pass111 : (mixedCheck b111 || distinguishes numericFour b111) = true :=
  by rw [show mixedCheck b111 = true from (numericMixedCheck_eq b111).symm.trans (by decide +kernel : numericMixedCheck b111 = true), Bool.true_or]

def b112 : Bucket := ([286, 118, 144], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by decide +kernel

private theorem pass112 : (mixedCheck b112 || distinguishes numericFour b112) = true :=
  by rw [show mixedCheck b112 = true from (numericMixedCheck_eq b112).symm.trans (by decide +kernel : numericMixedCheck b112 = true), Bool.true_or]

def b113 : Bucket := ([288, 99, 125], [[5, 3, 3, 3, 3, 3, 3]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by decide +kernel

private theorem pass113 : (mixedCheck b113 || distinguishes numericFour b113) = true :=
  by rw [show mixedCheck b113 = true from (numericMixedCheck_eq b113).symm.trans (by decide +kernel : numericMixedCheck b113 = true), Bool.true_or]

def b114 : Bucket := ([288, 126, 138], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by decide +kernel

private theorem pass114 : (mixedCheck b114 || distinguishes numericFour b114) = true :=
  by rw [show mixedCheck b114 = true from (numericMixedCheck_eq b114).symm.trans (by decide +kernel : numericMixedCheck b114 = true), Bool.true_or]

def b115 : Bucket := ([288, 129, 135], [[7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by decide +kernel

private theorem pass115 : (mixedCheck b115 || distinguishes numericFour b115) = true :=
  by rw [show mixedCheck b115 = true from (numericMixedCheck_eq b115).symm.trans (by decide +kernel : numericMixedCheck b115 = true), Bool.true_or]

def b116 : Bucket := ([291, 105, 128], [[4, 4, 4, 3, 3, 3, 2]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by decide +kernel

private theorem pass116 : (mixedCheck b116 || distinguishes numericFour b116) = true :=
  by rw [show mixedCheck b116 = true from (numericMixedCheck_eq b116).symm.trans (by decide +kernel : numericMixedCheck b116 = true), Bool.true_or]

def b117 : Bucket := ([291, 117, 150], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by decide +kernel

private theorem pass117 : (mixedCheck b117 || distinguishes numericFour b117) = true :=
  by rw [show mixedCheck b117 = true from (numericMixedCheck_eq b117).symm.trans (by decide +kernel : numericMixedCheck b117 = true), Bool.true_or]

def b118 : Bucket := ([294, 105, 130], [[4, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by decide +kernel

private theorem pass118 : (mixedCheck b118 || distinguishes numericFour b118) = true :=
  by rw [show mixedCheck b118 = true from (numericMixedCheck_eq b118).symm.trans (by decide +kernel : numericMixedCheck b118 = true), Bool.true_or]

def b119 : Bucket := ([294, 117, 153], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by decide +kernel

private theorem pass119 : (mixedCheck b119 || distinguishes numericFour b119) = true :=
  by rw [show mixedCheck b119 = true from (numericMixedCheck_eq b119).symm.trans (by decide +kernel : numericMixedCheck b119 = true), Bool.true_or]

def b120 : Bucket := ([294, 126, 144], [[7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by decide +kernel

private theorem pass120 : (mixedCheck b120 || distinguishes numericFour b120) = true :=
  by rw [show mixedCheck b120 = true from (numericMixedCheck_eq b120).symm.trans (by decide +kernel : numericMixedCheck b120 = true), Bool.true_or]

def b121 : Bucket := ([295, 107, 129], [[4, 4, 4, 4, 3, 2, 2]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by decide +kernel

private theorem pass121 : (mixedCheck b121 || distinguishes numericFour b121) = true :=
  by rw [show mixedCheck b121 = true from (numericMixedCheck_eq b121).symm.trans (by decide +kernel : numericMixedCheck b121 = true), Bool.true_or]

def b122 : Bucket := ([295, 115, 133], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by decide +kernel

private theorem pass122 : (mixedCheck b122 || distinguishes numericFour b122) = true :=
  by rw [show mixedCheck b122 = true from (numericMixedCheck_eq b122).symm.trans (by decide +kernel : numericMixedCheck b122 = true), Bool.true_or]

def b123 : Bucket := ([297, 126, 147], [[8, 8, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by decide +kernel

private theorem pass123 : (mixedCheck b123 || distinguishes numericFour b123) = true :=
  by rw [show mixedCheck b123 = true from (numericMixedCheck_eq b123).symm.trans (by decide +kernel : numericMixedCheck b123 = true), Bool.true_or]

def b124 : Bucket := ([298, 131, 143], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by decide +kernel

private theorem pass124 : (mixedCheck b124 || distinguishes numericFour b124) = true :=
  by rw [show mixedCheck b124 = true from (numericMixedCheck_eq b124).symm.trans (by decide +kernel : numericMixedCheck b124 = true), Bool.true_or]

def b125 : Bucket := ([302, 131, 147], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by decide +kernel

private theorem pass125 : (mixedCheck b125 || distinguishes numericFour b125) = true :=
  by rw [show mixedCheck b125 = true from (numericMixedCheck_eq b125).symm.trans (by decide +kernel : numericMixedCheck b125 = true), Bool.true_or]

def b126 : Bucket := ([304, 117, 139], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by decide +kernel

private theorem pass126 : (mixedCheck b126 || distinguishes numericFour b126) = true :=
  by rw [show mixedCheck b126 = true from (numericMixedCheck_eq b126).symm.trans (by decide +kernel : numericMixedCheck b126 = true), Bool.true_or]

def b127 : Bucket := ([305, 107, 139], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by decide +kernel

private theorem pass127 : (mixedCheck b127 || distinguishes numericFour b127) = true :=
  by rw [show mixedCheck b127 = true from (numericMixedCheck_eq b127).symm.trans (by decide +kernel : numericMixedCheck b127 = true), Bool.true_or]

def b128 : Bucket := ([305, 110, 143], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by decide +kernel

private theorem pass128 : (mixedCheck b128 || distinguishes numericFour b128) = true :=
  by rw [show mixedCheck b128 = true from (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true), Bool.true_or]

def b129 : Bucket := ([305, 117, 133], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by decide +kernel

private theorem pass129 : (mixedCheck b129 || distinguishes numericFour b129) = true :=
  by rw [show mixedCheck b129 = true from (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true), Bool.true_or]

def b130 : Bucket := ([305, 131, 150], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by decide +kernel

private theorem pass130 : (mixedCheck b130 || distinguishes numericFour b130) = true :=
  by rw [show mixedCheck b130 = true from (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true), Bool.true_or]

def b131 : Bucket := ([306, 114, 134], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by decide +kernel

private theorem pass131 : (mixedCheck b131 || distinguishes numericFour b131) = true :=
  by rw [show mixedCheck b131 = true from (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true), Bool.true_or]

def b132 : Bucket := ([308, 130, 154], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by decide +kernel

private theorem pass132 : (mixedCheck b132 || distinguishes numericFour b132) = true :=
  by rw [show mixedCheck b132 = true from (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true), Bool.true_or]

def b133 : Bucket := ([308, 134, 150], [[10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by decide +kernel

private theorem pass133 : (mixedCheck b133 || distinguishes numericFour b133) = true :=
  by rw [show mixedCheck b133 = true from (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true), Bool.true_or]

def b134 : Bucket := ([310, 134, 152], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by decide +kernel

private theorem pass134 : (mixedCheck b134 || distinguishes numericFour b134) = true :=
  by rw [show mixedCheck b134 = true from (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true), Bool.true_or]

def b135 : Bucket := ([311, 113, 141], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by decide +kernel

private theorem pass135 : (mixedCheck b135 || distinguishes numericFour b135) = true :=
  by rw [show mixedCheck b135 = true from (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true), Bool.true_or]

def b136 : Bucket := ([312, 120, 168], [[6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by decide +kernel

private theorem pass136 : (mixedCheck b136 || distinguishes numericFour b136) = true :=
  by rw [show mixedCheck b136 = true from (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true), Bool.true_or]

def b137 : Bucket := ([312, 135, 153], [[11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by decide +kernel

private theorem pass137 : (mixedCheck b137 || distinguishes numericFour b137) = true :=
  by rw [show mixedCheck b137 = true from (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true), Bool.true_or]

def b138 : Bucket := ([315, 107, 138], [[4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by decide +kernel

private theorem pass138 : (mixedCheck b138 || distinguishes numericFour b138) = true :=
  by rw [show mixedCheck b138 = true from (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true), Bool.true_or]

def b139 : Bucket := ([315, 120, 142], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by decide +kernel

private theorem pass139 : (mixedCheck b139 || distinguishes numericFour b139) = true :=
  by rw [show mixedCheck b139 = true from (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true), Bool.true_or]

def b140 : Bucket := ([315, 123, 168], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by decide +kernel

private theorem pass140 : (mixedCheck b140 || distinguishes numericFour b140) = true :=
  by rw [show mixedCheck b140 = true from (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true), Bool.true_or]

def b141 : Bucket := ([315, 126, 165], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by decide +kernel

private theorem pass141 : (mixedCheck b141 || distinguishes numericFour b141) = true :=
  by rw [show mixedCheck b141 = true from (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true), Bool.true_or]

def b142 : Bucket := ([318, 126, 168], [[8, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by decide +kernel

private theorem pass142 : (mixedCheck b142 || distinguishes numericFour b142) = true :=
  by rw [show mixedCheck b142 = true from (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true), Bool.true_or]

def b143 : Bucket := ([319, 118, 141], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by decide +kernel

private theorem pass143 : (mixedCheck b143 || distinguishes numericFour b143) = true :=
  by rw [show mixedCheck b143 = true from (numericMixedCheck_eq b143).symm.trans (by decide +kernel : numericMixedCheck b143 = true), Bool.true_or]

def b144 : Bucket := ([321, 123, 141], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by decide +kernel

private theorem pass144 : (mixedCheck b144 || distinguishes numericFour b144) = true :=
  by rw [show mixedCheck b144 = true from (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true), Bool.true_or]

def b145 : Bucket := ([321, 132, 165], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by decide +kernel

private theorem pass145 : (mixedCheck b145 || distinguishes numericFour b145) = true :=
  by rw [show mixedCheck b145 = true from (numericMixedCheck_eq b145).symm.trans (by decide +kernel : numericMixedCheck b145 = true), Bool.true_or]

def b146 : Bucket := ([323, 103, 136], [[5, 4, 4, 4, 4, 2]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by decide +kernel

private theorem pass146 : (mixedCheck b146 || distinguishes numericFour b146) = true :=
  by rw [show mixedCheck b146 = true from (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true), Bool.true_or]

def b147 : Bucket := ([323, 124, 175], [[7, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by decide +kernel

private theorem pass147 : (mixedCheck b147 || distinguishes numericFour b147) = true :=
  by rw [show mixedCheck b147 = true from (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true), Bool.true_or]

def b148 : Bucket := ([324, 132, 168], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by decide +kernel

private theorem pass148 : (mixedCheck b148 || distinguishes numericFour b148) = true :=
  by rw [show mixedCheck b148 = true from (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true), Bool.true_or]

def b149 : Bucket := ([326, 105, 137], [[5, 4, 4, 4, 3, 3]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by decide +kernel

private theorem pass149 : (mixedCheck b149 || distinguishes numericFour b149) = true :=
  by rw [show mixedCheck b149 = true from (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true), Bool.true_or]

def b150 : Bucket := ([326, 108, 144], [[4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by decide +kernel

private theorem pass150 : (mixedCheck b150 || distinguishes numericFour b150) = true :=
  by rw [show mixedCheck b150 = true from (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true), Bool.true_or]

def b151 : Bucket := ([328, 124, 180], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by decide +kernel

private theorem pass151 : (mixedCheck b151 || distinguishes numericFour b151) = true :=
  by rw [show mixedCheck b151 = true from (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true), Bool.true_or]

def b152 : Bucket := ([329, 113, 153], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by decide +kernel

private theorem pass152 : (mixedCheck b152 || distinguishes numericFour b152) = true :=
  by rw [show mixedCheck b152 = true from (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true), Bool.true_or]

def b153 : Bucket := ([329, 125, 180], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by decide +kernel

private theorem pass153 : (mixedCheck b153 || distinguishes numericFour b153) = true :=
  by rw [show mixedCheck b153 = true from (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true), Bool.true_or]

def b154 : Bucket := ([331, 109, 149], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by decide +kernel

private theorem pass154 : (mixedCheck b154 || distinguishes numericFour b154) = true :=
  by rw [show mixedCheck b154 = true from (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true), Bool.true_or]

def b155 : Bucket := ([332, 116, 154], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by decide +kernel

private theorem pass155 : (mixedCheck b155 || distinguishes numericFour b155) = true :=
  by rw [show mixedCheck b155 = true from (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true), Bool.true_or]

def b156 : Bucket := ([333, 120, 159], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by decide +kernel

private theorem pass156 : (mixedCheck b156 || distinguishes numericFour b156) = true :=
  by rw [show mixedCheck b156 = true from (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true), Bool.true_or]

def b157 : Bucket := ([334, 110, 148], [[4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by decide +kernel

private theorem pass157 : (mixedCheck b157 || distinguishes numericFour b157) = true :=
  by rw [show mixedCheck b157 = true from (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true), Bool.true_or]

def b158 : Bucket := ([334, 120, 154], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by decide +kernel

private theorem pass158 : (mixedCheck b158 || distinguishes numericFour b158) = true :=
  by rw [show mixedCheck b158 = true from (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true), Bool.true_or]

def b159 : Bucket := ([335, 123, 151], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by decide +kernel

private theorem pass159 : (mixedCheck b159 || distinguishes numericFour b159) = true :=
  by rw [show mixedCheck b159 = true from (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true), Bool.true_or]

def b160 : Bucket := ([336, 105, 142], [[5, 5, 5, 5, 2, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by decide +kernel

private theorem pass160 : (mixedCheck b160 || distinguishes numericFour b160) = true :=
  by rw [show mixedCheck b160 = true from (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true), Bool.true_or]

def b161 : Bucket := ([336, 108, 148], [[5, 5, 5, 5, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by decide +kernel

private theorem pass161 : (mixedCheck b161 || distinguishes numericFour b161) = true :=
  by rw [show mixedCheck b161 = true from (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true), Bool.true_or]

def b162 : Bucket := ([336, 112, 150], [[4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by decide +kernel

private theorem pass162 : (mixedCheck b162 || distinguishes numericFour b162) = true :=
  by rw [show mixedCheck b162 = true from (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true), Bool.true_or]

def b163 : Bucket := ([336, 126, 154], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by decide +kernel

private theorem pass163 : (mixedCheck b163 || distinguishes numericFour b163) = true :=
  by rw [show mixedCheck b163 = true from (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true), Bool.true_or]

def b164 : Bucket := ([336, 132, 180], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by decide +kernel

private theorem pass164 : (mixedCheck b164 || distinguishes numericFour b164) = true :=
  by rw [show mixedCheck b164 = true from (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true), Bool.true_or]

def b165 : Bucket := ([337, 111, 151], [[4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by decide +kernel

private theorem pass165 : (mixedCheck b165 || distinguishes numericFour b165) = true :=
  by rw [show mixedCheck b165 = true from (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true), Bool.true_or]

def b166 : Bucket := ([338, 116, 158], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by decide +kernel

private theorem pass166 : (mixedCheck b166 || distinguishes numericFour b166) = true :=
  by rw [show mixedCheck b166 = true from (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true), Bool.true_or]

def b167 : Bucket := ([339, 109, 151], [[4, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by decide +kernel

private theorem pass167 : (mixedCheck b167 || distinguishes numericFour b167) = true :=
  by rw [show mixedCheck b167 = true from (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true), Bool.true_or]

def b168 : Bucket := ([339, 111, 151], [[4, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by decide +kernel

private theorem pass168 : (mixedCheck b168 || distinguishes numericFour b168) = true :=
  by rw [show mixedCheck b168 = true from (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true), Bool.true_or]

def b169 : Bucket := ([339, 117, 165], [[4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by decide +kernel

private theorem pass169 : (mixedCheck b169 || distinguishes numericFour b169) = true :=
  by rw [show mixedCheck b169 = true from (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true), Bool.true_or]

def b170 : Bucket := ([339, 135, 180], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by decide +kernel

private theorem pass170 : (mixedCheck b170 || distinguishes numericFour b170) = true :=
  by rw [show mixedCheck b170 = true from (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true), Bool.true_or]

def b171 : Bucket := ([340, 136, 180], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by decide +kernel

private theorem pass171 : (mixedCheck b171 || distinguishes numericFour b171) = true :=
  by rw [show mixedCheck b171 = true from (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true), Bool.true_or]

def b172 : Bucket := ([341, 124, 160], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by decide +kernel

private theorem pass172 : (mixedCheck b172 || distinguishes numericFour b172) = true :=
  by rw [show mixedCheck b172 = true from (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true), Bool.true_or]

def b173 : Bucket := ([342, 105, 145], [[5, 5, 4, 4, 4, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by decide +kernel

private theorem pass173 : (mixedCheck b173 || distinguishes numericFour b173) = true :=
  by rw [show mixedCheck b173 = true from (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true), Bool.true_or]

def b174 : Bucket := ([342, 121, 156], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by decide +kernel

private theorem pass174 : (mixedCheck b174 || distinguishes numericFour b174) = true :=
  by rw [show mixedCheck b174 = true from (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true), Bool.true_or]

def b175 : Bucket := ([343, 111, 155], [[4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by decide +kernel

private theorem pass175 : (mixedCheck b175 || distinguishes numericFour b175) = true :=
  by rw [show mixedCheck b175 = true from (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true), Bool.true_or]

def b176 : Bucket := ([343, 119, 154], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by decide +kernel

private theorem pass176 : (mixedCheck b176 || distinguishes numericFour b176) = true :=
  by rw [show mixedCheck b176 = true from (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true), Bool.true_or]

def b177 : Bucket := ([344, 123, 160], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by decide +kernel

private theorem pass177 : (mixedCheck b177 || distinguishes numericFour b177) = true :=
  by rw [show mixedCheck b177 = true from (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true), Bool.true_or]

def b178 : Bucket := ([344, 130, 190], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by decide +kernel

private theorem pass178 : (mixedCheck b178 || distinguishes numericFour b178) = true :=
  by rw [show mixedCheck b178 = true from (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true), Bool.true_or]

def b179 : Bucket := ([345, 114, 154], [[4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by decide +kernel

private theorem pass179 : (mixedCheck b179 || distinguishes numericFour b179) = true :=
  by rw [show mixedCheck b179 = true from (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true), Bool.true_or]

def b180 : Bucket := ([345, 116, 160], [[4, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by decide +kernel

private theorem pass180 : (mixedCheck b180 || distinguishes numericFour b180) = true :=
  by rw [show mixedCheck b180 = true from (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true), Bool.true_or]

def b181 : Bucket := ([346, 133, 189], [[9, 2, 2, 2, 2, 2, 2, 1, 1], [9, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by decide +kernel

private theorem pass181 : (mixedCheck b181 || distinguishes numericFour b181) = true :=
  by rw [show mixedCheck b181 = true from (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true), Bool.true_or]

def b182 : Bucket := ([348, 129, 195], [[7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by decide +kernel

private theorem pass182 : (mixedCheck b182 || distinguishes numericFour b182) = true :=
  by rw [show mixedCheck b182 = true from (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true), Bool.true_or]

def b183 : Bucket := ([349, 118, 161], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by decide +kernel

private theorem pass183 : (mixedCheck b183 || distinguishes numericFour b183) = true :=
  by rw [show mixedCheck b183 = true from (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true), Bool.true_or]

def b184 : Bucket := ([349, 136, 189], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by decide +kernel

private theorem pass184 : (mixedCheck b184 || distinguishes numericFour b184) = true :=
  by rw [show mixedCheck b184 = true from (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true), Bool.true_or]

def b185 : Bucket := ([350, 113, 158], [[4, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by decide +kernel

private theorem pass185 : (mixedCheck b185 || distinguishes numericFour b185) = true :=
  by rw [show mixedCheck b185 = true from (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true), Bool.true_or]

def b186 : Bucket := ([350, 126, 160], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by decide +kernel

private theorem pass186 : (mixedCheck b186 || distinguishes numericFour b186) = true :=
  by rw [show mixedCheck b186 = true from (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true), Bool.true_or]

def b187 : Bucket := ([351, 138, 189], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by decide +kernel

private theorem pass187 : (mixedCheck b187 || distinguishes numericFour b187) = true :=
  by rw [show mixedCheck b187 = true from (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true), Bool.true_or]

def b188 : Bucket := ([353, 119, 161], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by decide +kernel

private theorem pass188 : (mixedCheck b188 || distinguishes numericFour b188) = true :=
  by rw [show mixedCheck b188 = true from (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true), Bool.true_or]

def b189 : Bucket := ([353, 122, 173], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by decide +kernel

private theorem pass189 : (mixedCheck b189 || distinguishes numericFour b189) = true :=
  by rw [show mixedCheck b189 = true from (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true), Bool.true_or]

def b190 : Bucket := ([354, 132, 198], [[8, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by decide +kernel

private theorem pass190 : (mixedCheck b190 || distinguishes numericFour b190) = true :=
  by rw [show mixedCheck b190 = true from (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true), Bool.true_or]

def b191 : Bucket := ([354, 138, 192], [[10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by decide +kernel

private theorem pass191 : (mixedCheck b191 || distinguishes numericFour b191) = true :=
  by rw [show mixedCheck b191 = true from (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true), Bool.true_or]

def b192 : Bucket := ([355, 117, 163], [[4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem pass192 : (mixedCheck b192 || distinguishes numericFour b192) = true :=
  by rw [show mixedCheck b192 = true from (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true), Bool.true_or]

def b193 : Bucket := ([355, 121, 175], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem pass193 : (mixedCheck b193 || distinguishes numericFour b193) = true :=
  by rw [show mixedCheck b193 = true from (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true), Bool.true_or]

def b194 : Bucket := ([355, 131, 200], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem pass194 : (mixedCheck b194 || distinguishes numericFour b194) = true :=
  by rw [show mixedCheck b194 = true from (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true), Bool.true_or]

def b195 : Bucket := ([356, 124, 164], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem pass195 : (mixedCheck b195 || distinguishes numericFour b195) = true :=
  by rw [show mixedCheck b195 = true from (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true), Bool.true_or]

def b196 : Bucket := ([358, 126, 175], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem pass196 : (mixedCheck b196 || distinguishes numericFour b196) = true :=
  by rw [show mixedCheck b196 = true from (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true), Bool.true_or]

def b197 : Bucket := ([359, 110, 154], [[5, 5, 5, 4, 3, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem pass197 : (mixedCheck b197 || distinguishes numericFour b197) = true :=
  by rw [show mixedCheck b197 = true from (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true), Bool.true_or]

def b198 : Bucket := ([359, 113, 166], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem pass198 : (mixedCheck b198 || distinguishes numericFour b198) = true :=
  by rw [show mixedCheck b198 = true from (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true), Bool.true_or]

def b199 : Bucket := ([360, 138, 198], [[9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem pass199 : (mixedCheck b199 || distinguishes numericFour b199) = true :=
  by rw [show mixedCheck b199 = true from (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true), Bool.true_or]

def b200 : Bucket := ([361, 111, 155], [[5, 5, 4, 3, 3, 3]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem pass200 : (mixedCheck b200 || distinguishes numericFour b200) = true :=
  by rw [show mixedCheck b200 = true from (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true), Bool.true_or]

def b201 : Bucket := ([361, 121, 164], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem pass201 : (mixedCheck b201 || distinguishes numericFour b201) = true :=
  by rw [show mixedCheck b201 = true from (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true), Bool.true_or]

def b202 : Bucket := ([361, 129, 172], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem pass202 : (mixedCheck b202 || distinguishes numericFour b202) = true :=
  by rw [show mixedCheck b202 = true from (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true), Bool.true_or]

def b203 : Bucket := ([361, 137, 200], [[9, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem pass203 : (mixedCheck b203 || distinguishes numericFour b203) = true :=
  by rw [show mixedCheck b203 = true from (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true), Bool.true_or]

def b204 : Bucket := ([362, 128, 170], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem pass204 : (mixedCheck b204 || distinguishes numericFour b204) = true :=
  by rw [show mixedCheck b204 = true from (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true), Bool.true_or]

def b205 : Bucket := ([363, 135, 204], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem pass205 : (mixedCheck b205 || distinguishes numericFour b205) = true :=
  by rw [show mixedCheck b205 = true from (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true), Bool.true_or]

def b206 : Bucket := ([364, 120, 170], [[6, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem pass206 : (mixedCheck b206 || distinguishes numericFour b206) = true :=
  by rw [show mixedCheck b206 = true from (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true), Bool.true_or]

def b207 : Bucket := ([365, 113, 159], [[5, 5, 5, 4, 2, 2]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem pass207 : (mixedCheck b207 || distinguishes numericFour b207) = true :=
  by rw [show mixedCheck b207 = true from (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true), Bool.true_or]

def b208 : Bucket := ([367, 114, 167], [[4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem pass208 : (mixedCheck b208 || distinguishes numericFour b208) = true :=
  by rw [show mixedCheck b208 = true from (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true), Bool.true_or]

def b209 : Bucket := ([367, 115, 166], [[4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem pass209 : (mixedCheck b209 || distinguishes numericFour b209) = true :=
  by rw [show mixedCheck b209 = true from (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true), Bool.true_or]

def b210 : Bucket := ([367, 115, 167], [[4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem pass210 : (mixedCheck b210 || distinguishes numericFour b210) = true :=
  by rw [show mixedCheck b210 = true from (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true), Bool.true_or]

def b211 : Bucket := ([368, 114, 170], [[6, 3, 3, 3, 3, 3, 2]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem pass211 : (mixedCheck b211 || distinguishes numericFour b211) = true :=
  by rw [show mixedCheck b211 = true from (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true), Bool.true_or]

def b212 : Bucket := ([368, 116, 170], [[4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem pass212 : (mixedCheck b212 || distinguishes numericFour b212) = true :=
  by rw [show mixedCheck b212 = true from (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true), Bool.true_or]

def b213 : Bucket := ([369, 135, 210], [[8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem pass213 : (mixedCheck b213 || distinguishes numericFour b213) = true :=
  by rw [show mixedCheck b213 = true from (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true), Bool.true_or]

def b214 : Bucket := ([370, 115, 168], [[5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem pass214 : (mixedCheck b214 || distinguishes numericFour b214) = true :=
  by rw [show mixedCheck b214 = true from (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true), Bool.true_or]

def b215 : Bucket := ([370, 116, 168], [[4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem pass215 : (mixedCheck b215 || distinguishes numericFour b215) = true :=
  by rw [show mixedCheck b215 = true from (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true), Bool.true_or]

def b216 : Bucket := ([370, 121, 170], [[4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem pass216 : (mixedCheck b216 || distinguishes numericFour b216) = true :=
  by rw [show mixedCheck b216 = true from (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true), Bool.true_or]

def b217 : Bucket := ([371, 114, 161], [[5, 5, 5, 3, 3, 2]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem pass217 : (mixedCheck b217 || distinguishes numericFour b217) = true :=
  by rw [show mixedCheck b217 = true from (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true), Bool.true_or]

def b218 : Bucket := ([371, 137, 210], [[9, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem pass218 : (mixedCheck b218 || distinguishes numericFour b218) = true :=
  by rw [show mixedCheck b218 = true from (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true), Bool.true_or]

def b219 : Bucket := ([371, 139, 208], [[10, 2, 2, 2, 2, 1, 1, 1, 1, 1], [10, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem pass219 : (mixedCheck b219 || distinguishes numericFour b219) = true :=
  by rw [show mixedCheck b219 = true from (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true), Bool.true_or]

def b220 : Bucket := ([372, 138, 210], [[9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem pass220 : (mixedCheck b220 || distinguishes numericFour b220) = true :=
  by rw [show mixedCheck b220 = true from (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true), Bool.true_or]

def b221 : Bucket := ([373, 119, 170], [[4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem pass221 : (mixedCheck b221 || distinguishes numericFour b221) = true :=
  by rw [show mixedCheck b221 = true from (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true), Bool.true_or]

def b222 : Bucket := ([374, 112, 168], [[5, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem pass222 : (mixedCheck b222 || distinguishes numericFour b222) = true :=
  by rw [show mixedCheck b222 = true from (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true), Bool.true_or]

def b223 : Bucket := ([374, 128, 178], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem pass223 : (mixedCheck b223 || distinguishes numericFour b223) = true :=
  by rw [show mixedCheck b223 = true from (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true), Bool.true_or]

def b224 : Bucket := ([375, 114, 169], [[5, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem pass224 : (mixedCheck b224 || distinguishes numericFour b224) = true :=
  by rw [show mixedCheck b224 = true from (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true), Bool.true_or]

def b225 : Bucket := ([378, 108, 160], [[5, 4, 4, 4, 4, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem pass225 : (mixedCheck b225 || distinguishes numericFour b225) = true :=
  by rw [show mixedCheck b225 = true from (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true), Bool.true_or]

def b226 : Bucket := ([379, 113, 165], [[5, 5, 4, 4, 3, 2]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem pass226 : (mixedCheck b226 || distinguishes numericFour b226) = true :=
  by rw [show mixedCheck b226 = true from (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true), Bool.true_or]

def b227 : Bucket := ([379, 117, 175], [[6, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem pass227 : (mixedCheck b227 || distinguishes numericFour b227) = true :=
  by rw [show mixedCheck b227 = true from (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true), Bool.true_or]

def b228 : Bucket := ([379, 121, 176], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem pass228 : (mixedCheck b228 || distinguishes numericFour b228) = true :=
  by rw [show mixedCheck b228 = true from (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true), Bool.true_or]

def b229 : Bucket := ([380, 119, 174], [[4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem pass229 : (mixedCheck b229 || distinguishes numericFour b229) = true :=
  by rw [show mixedCheck b229 = true from (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true), Bool.true_or]

def b230 : Bucket := ([381, 122, 180], [[4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem pass230 : (mixedCheck b230 || distinguishes numericFour b230) = true :=
  by rw [show mixedCheck b230 = true from (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true), Bool.true_or]

def b231 : Bucket := ([382, 114, 172], [[5, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem pass231 : (mixedCheck b231 || distinguishes numericFour b231) = true :=
  by rw [show mixedCheck b231 = true from (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true), Bool.true_or]

def b232 : Bucket := ([384, 120, 179], [[4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem pass232 : (mixedCheck b232 || distinguishes numericFour b232) = true :=
  by rw [show mixedCheck b232 = true from (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true), Bool.true_or]

def b233 : Bucket := ([385, 126, 181], [[4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem pass233 : (mixedCheck b233 || distinguishes numericFour b233) = true :=
  by rw [show mixedCheck b233 = true from (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true), Bool.true_or]

def b234 : Bucket := ([385, 127, 179], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem pass234 : (mixedCheck b234 || distinguishes numericFour b234) = true :=
  by rw [show mixedCheck b234 = true from (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true), Bool.true_or]

def b235 : Bucket := ([387, 123, 181], [[4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem pass235 : (mixedCheck b235 || distinguishes numericFour b235) = true :=
  by rw [show mixedCheck b235 = true from (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true), Bool.true_or]

def b236 : Bucket := ([388, 117, 176], [[4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem pass236 : (mixedCheck b236 || distinguishes numericFour b236) = true :=
  by rw [show mixedCheck b236 = true from (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true), Bool.true_or]

def b237 : Bucket := ([388, 132, 178], [[6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem pass237 : (mixedCheck b237 || distinguishes numericFour b237) = true :=
  by rw [show mixedCheck b237 = true from (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true), Bool.true_or]

def b238 : Bucket := ([390, 122, 180], [[4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem pass238 : (mixedCheck b238 || distinguishes numericFour b238) = true :=
  by rw [show mixedCheck b238 = true from (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true), Bool.true_or]

def b239 : Bucket := ([390, 126, 184], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem pass239 : (mixedCheck b239 || distinguishes numericFour b239) = true :=
  by rw [show mixedCheck b239 = true from (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true), Bool.true_or]

def b240 : Bucket := ([392, 109, 166], [[6, 4, 4, 4, 4, 1], [6, 5, 5, 5, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem pass240 : (mixedCheck b240 || distinguishes numericFour b240) = true :=
  by rw [show mixedCheck b240 = true from (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true), Bool.true_or]

def b241 : Bucket := ([392, 119, 182], [[4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem pass241 : (mixedCheck b241 || distinguishes numericFour b241) = true :=
  by rw [show mixedCheck b241 = true from (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true), Bool.true_or]

def b242 : Bucket := ([392, 120, 181], [[4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem pass242 : (mixedCheck b242 || distinguishes numericFour b242) = true :=
  by rw [show mixedCheck b242 = true from (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true), Bool.true_or]

def b243 : Bucket := ([392, 124, 182], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by decide +kernel

private theorem pass243 : (mixedCheck b243 || distinguishes numericFour b243) = true :=
  by rw [show mixedCheck b243 = true from (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true), Bool.true_or]

def b244 : Bucket := ([393, 123, 186], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by decide +kernel

private theorem pass244 : (mixedCheck b244 || distinguishes numericFour b244) = true :=
  by rw [show mixedCheck b244 = true from (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true), Bool.true_or]

def b245 : Bucket := ([395, 112, 169], [[5, 4, 3, 3, 3, 3, 2]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by decide +kernel

private theorem pass245 : (mixedCheck b245 || distinguishes numericFour b245) = true :=
  by rw [show mixedCheck b245 = true from (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true), Bool.true_or]

def b246 : Bucket := ([395, 123, 187], [[4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by decide +kernel

private theorem pass246 : (mixedCheck b246 || distinguishes numericFour b246) = true :=
  by rw [show mixedCheck b246 = true from (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true), Bool.true_or]

def b247 : Bucket := ([395, 125, 183], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by decide +kernel

private theorem pass247 : (mixedCheck b247 || distinguishes numericFour b247) = true :=
  by rw [show mixedCheck b247 = true from (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true), Bool.true_or]

def b248 : Bucket := ([395, 125, 185], [[4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by decide +kernel

private theorem pass248 : (mixedCheck b248 || distinguishes numericFour b248) = true :=
  by rw [show mixedCheck b248 = true from (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true), Bool.true_or]

def b249 : Bucket := ([396, 120, 172], [[5, 5, 5, 2, 2, 2, 2]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by decide +kernel

private theorem pass249 : (mixedCheck b249 || distinguishes numericFour b249) = true :=
  by rw [show mixedCheck b249 = true from (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true), Bool.true_or]

def b250 : Bucket := ([396, 123, 186], [[5, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by decide +kernel

private theorem pass250 : (mixedCheck b250 || distinguishes numericFour b250) = true :=
  by rw [show mixedCheck b250 = true from (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true), Bool.true_or]

def b251 : Bucket := ([396, 129, 186], [[5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by decide +kernel

private theorem pass251 : (mixedCheck b251 || distinguishes numericFour b251) = true :=
  by rw [show mixedCheck b251 = true from (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true), Bool.true_or]

def b252 : Bucket := ([399, 120, 189], [[5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by decide +kernel

private theorem pass252 : (mixedCheck b252 || distinguishes numericFour b252) = true :=
  by rw [show mixedCheck b252 = true from (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true), Bool.true_or]

def b253 : Bucket := ([400, 118, 182], [[4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by decide +kernel

private theorem pass253 : (mixedCheck b253 || distinguishes numericFour b253) = true :=
  by rw [show mixedCheck b253 = true from (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true), Bool.true_or]

def b254 : Bucket := ([400, 133, 203], [[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by decide +kernel

private theorem pass254 : (mixedCheck b254 || distinguishes numericFour b254) = true :=
  by rw [show mixedCheck b254 = true from (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true), Bool.true_or]

def b255 : Bucket := ([401, 120, 184], [[5, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by decide +kernel

private theorem pass255 : (mixedCheck b255 || distinguishes numericFour b255) = true :=
  by rw [show mixedCheck b255 = true from (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true), Bool.true_or]

def b256 : Bucket := ([401, 120, 185], [[4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (numericShortKey w = b256.1)) = true := by decide +kernel

private theorem pass256 : (mixedCheck b256 || distinguishes numericFour b256) = true :=
  by rw [show mixedCheck b256 = true from (numericMixedCheck_eq b256).symm.trans (by decide +kernel : numericMixedCheck b256 = true), Bool.true_or]

def b257 : Bucket := ([401, 131, 186], [[6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs257 : b257.2.all (fun w => decide (numericShortKey w = b257.1)) = true := by decide +kernel

private theorem pass257 : (mixedCheck b257 || distinguishes numericFour b257) = true :=
  by rw [show mixedCheck b257 = true from (numericMixedCheck_eq b257).symm.trans (by decide +kernel : numericMixedCheck b257 = true), Bool.true_or]

def b258 : Bucket := ([404, 134, 196], [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs258 : b258.2.all (fun w => decide (numericShortKey w = b258.1)) = true := by decide +kernel

private theorem pass258 : (mixedCheck b258 || distinguishes numericFour b258) = true :=
  by rw [show mixedCheck b258 = true from (numericMixedCheck_eq b258).symm.trans (by decide +kernel : numericMixedCheck b258 = true), Bool.true_or]

def b259 : Bucket := ([405, 126, 190], [[4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs259 : b259.2.all (fun w => decide (numericShortKey w = b259.1)) = true := by decide +kernel

private theorem pass259 : (mixedCheck b259 || distinguishes numericFour b259) = true :=
  by rw [show mixedCheck b259 = true from (numericMixedCheck_eq b259).symm.trans (by decide +kernel : numericMixedCheck b259 = true), Bool.true_or]

def b260 : Bucket := ([405, 126, 193], [[4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs260 : b260.2.all (fun w => decide (numericShortKey w = b260.1)) = true := by decide +kernel

private theorem pass260 : (mixedCheck b260 || distinguishes numericFour b260) = true :=
  by rw [show mixedCheck b260 = true from (numericMixedCheck_eq b260).symm.trans (by decide +kernel : numericMixedCheck b260 = true), Bool.true_or]

def b261 : Bucket := ([406, 117, 185], [[5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs261 : b261.2.all (fun w => decide (numericShortKey w = b261.1)) = true := by decide +kernel

private theorem pass261 : (mixedCheck b261 || distinguishes numericFour b261) = true :=
  by rw [show mixedCheck b261 = true from (numericMixedCheck_eq b261).symm.trans (by decide +kernel : numericMixedCheck b261 = true), Bool.true_or]

def b262 : Bucket := ([407, 121, 187], [[4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs262 : b262.2.all (fun w => decide (numericShortKey w = b262.1)) = true := by decide +kernel

private theorem pass262 : (mixedCheck b262 || distinguishes numericFour b262) = true :=
  by rw [show mixedCheck b262 = true from (numericMixedCheck_eq b262).symm.trans (by decide +kernel : numericMixedCheck b262 = true), Bool.true_or]

def b263 : Bucket := ([409, 126, 191], [[4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs263 : b263.2.all (fun w => decide (numericShortKey w = b263.1)) = true := by decide +kernel

private theorem pass263 : (mixedCheck b263 || distinguishes numericFour b263) = true :=
  by rw [show mixedCheck b263 = true from (numericMixedCheck_eq b263).symm.trans (by decide +kernel : numericMixedCheck b263 = true), Bool.true_or]

def b264 : Bucket := ([409, 127, 195], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (numericShortKey w = b264.1)) = true := by decide +kernel

private theorem pass264 : (mixedCheck b264 || distinguishes numericFour b264) = true :=
  by rw [show mixedCheck b264 = true from (numericMixedCheck_eq b264).symm.trans (by decide +kernel : numericMixedCheck b264 = true), Bool.true_or]

def b265 : Bucket := ([413, 129, 200], [[6, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs265 : b265.2.all (fun w => decide (numericShortKey w = b265.1)) = true := by decide +kernel

private theorem pass265 : (mixedCheck b265 || distinguishes numericFour b265) = true :=
  by rw [show mixedCheck b265 = true from (numericMixedCheck_eq b265).symm.trans (by decide +kernel : numericMixedCheck b265 = true), Bool.true_or]

def b266 : Bucket := ([416, 116, 180], [[5, 5, 3, 3, 3, 3, 1]])

private theorem hs266 : b266.2.all (fun w => decide (numericShortKey w = b266.1)) = true := by decide +kernel

private theorem pass266 : (mixedCheck b266 || distinguishes numericFour b266) = true :=
  by rw [show mixedCheck b266 = true from (numericMixedCheck_eq b266).symm.trans (by decide +kernel : numericMixedCheck b266 = true), Bool.true_or]

def b267 : Bucket := ([416, 122, 192], [[4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs267 : b267.2.all (fun w => decide (numericShortKey w = b267.1)) = true := by decide +kernel

private theorem pass267 : (mixedCheck b267 || distinguishes numericFour b267) = true :=
  by rw [show mixedCheck b267 = true from (numericMixedCheck_eq b267).symm.trans (by decide +kernel : numericMixedCheck b267 = true), Bool.true_or]

def b268 : Bucket := ([416, 125, 199], [[5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs268 : b268.2.all (fun w => decide (numericShortKey w = b268.1)) = true := by decide +kernel

private theorem pass268 : (mixedCheck b268 || distinguishes numericFour b268) = true :=
  by rw [show mixedCheck b268 = true from (numericMixedCheck_eq b268).symm.trans (by decide +kernel : numericMixedCheck b268 = true), Bool.true_or]

def b269 : Bucket := ([417, 115, 179], [[6, 4, 4, 3, 3, 3], [6, 6, 6, 3, 1, 1]])

private theorem hs269 : b269.2.all (fun w => decide (numericShortKey w = b269.1)) = true := by decide +kernel

private theorem pass269 : (mixedCheck b269 || distinguishes numericFour b269) = true :=
  by rw [show mixedCheck b269 = true from (numericMixedCheck_eq b269).symm.trans (by decide +kernel : numericMixedCheck b269 = true), Bool.true_or]

def b270 : Bucket := ([418, 124, 200], [[5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs270 : b270.2.all (fun w => decide (numericShortKey w = b270.1)) = true := by decide +kernel

private theorem pass270 : (mixedCheck b270 || distinguishes numericFour b270) = true :=
  by rw [show mixedCheck b270 = true from (numericMixedCheck_eq b270).symm.trans (by decide +kernel : numericMixedCheck b270 = true), Bool.true_or]

def b271 : Bucket := ([420, 117, 178], [[5, 4, 4, 4, 2, 2, 2]])

private theorem hs271 : b271.2.all (fun w => decide (numericShortKey w = b271.1)) = true := by decide +kernel

private theorem pass271 : (mixedCheck b271 || distinguishes numericFour b271) = true :=
  by rw [show mixedCheck b271 = true from (numericMixedCheck_eq b271).symm.trans (by decide +kernel : numericMixedCheck b271 = true), Bool.true_or]

def b272 : Bucket := ([420, 121, 195], [[7, 3, 3, 3, 3, 3, 1], [7, 6, 6, 1, 1, 1, 1]])

private theorem hs272 : b272.2.all (fun w => decide (numericShortKey w = b272.1)) = true := by decide +kernel

private theorem pass272 : (mixedCheck b272 || distinguishes numericFour b272) = true :=
  by rw [show mixedCheck b272 = true from (numericMixedCheck_eq b272).symm.trans (by decide +kernel : numericMixedCheck b272 = true), Bool.true_or]

def b273 : Bucket := ([420, 124, 198], [[4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs273 : b273.2.all (fun w => decide (numericShortKey w = b273.1)) = true := by decide +kernel

private theorem pass273 : (mixedCheck b273 || distinguishes numericFour b273) = true :=
  by rw [show mixedCheck b273 = true from (numericMixedCheck_eq b273).symm.trans (by decide +kernel : numericMixedCheck b273 = true), Bool.true_or]

def b274 : Bucket := ([421, 126, 199], [[4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs274 : b274.2.all (fun w => decide (numericShortKey w = b274.1)) = true := by decide +kernel

private theorem pass274 : (mixedCheck b274 || distinguishes numericFour b274) = true :=
  by rw [show mixedCheck b274 = true from (numericMixedCheck_eq b274).symm.trans (by decide +kernel : numericMixedCheck b274 = true), Bool.true_or]

def b275 : Bucket := ([424, 138, 208], [[9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs275 : b275.2.all (fun w => decide (numericShortKey w = b275.1)) = true := by decide +kernel

private theorem pass275 : (mixedCheck b275 || distinguishes numericFour b275) = true :=
  by rw [show mixedCheck b275 = true from (numericMixedCheck_eq b275).symm.trans (by decide +kernel : numericMixedCheck b275 = true), Bool.true_or]

def b276 : Bucket := ([425, 133, 205], [[6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs276 : b276.2.all (fun w => decide (numericShortKey w = b276.1)) = true := by decide +kernel

private theorem pass276 : (mixedCheck b276 || distinguishes numericFour b276) = true :=
  by rw [show mixedCheck b276 = true from (numericMixedCheck_eq b276).symm.trans (by decide +kernel : numericMixedCheck b276 = true), Bool.true_or]

def b277 : Bucket := ([426, 114, 179], [[5, 4, 4, 3, 3, 3, 1]])

private theorem hs277 : b277.2.all (fun w => decide (numericShortKey w = b277.1)) = true := by decide +kernel

private theorem pass277 : (mixedCheck b277 || distinguishes numericFour b277) = true :=
  by rw [show mixedCheck b277 = true from (numericMixedCheck_eq b277).symm.trans (by decide +kernel : numericMixedCheck b277 = true), Bool.true_or]

def b278 : Bucket := ([427, 117, 182], [[6, 5, 3, 3, 3, 3], [6, 6, 6, 2, 2, 1]])

private theorem hs278 : b278.2.all (fun w => decide (numericShortKey w = b278.1)) = true := by decide +kernel

private theorem pass278 : (mixedCheck b278 || distinguishes numericFour b278) = true :=
  by rw [show mixedCheck b278 = true from (numericMixedCheck_eq b278).symm.trans (by decide +kernel : numericMixedCheck b278 = true), Bool.true_or]

def b279 : Bucket := ([427, 125, 199], [[4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs279 : b279.2.all (fun w => decide (numericShortKey w = b279.1)) = true := by decide +kernel

private theorem pass279 : (mixedCheck b279 || distinguishes numericFour b279) = true :=
  by rw [show mixedCheck b279 = true from (numericMixedCheck_eq b279).symm.trans (by decide +kernel : numericMixedCheck b279 = true), Bool.true_or]

def b280 : Bucket := ([427, 131, 202], [[6, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs280 : b280.2.all (fun w => decide (numericShortKey w = b280.1)) = true := by decide +kernel

private theorem pass280 : (mixedCheck b280 || distinguishes numericFour b280) = true :=
  by rw [show mixedCheck b280 = true from (numericMixedCheck_eq b280).symm.trans (by decide +kernel : numericMixedCheck b280 = true), Bool.true_or]

def b281 : Bucket := ([428, 134, 200], [[7, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs281 : b281.2.all (fun w => decide (numericShortKey w = b281.1)) = true := by decide +kernel

private theorem pass281 : (mixedCheck b281 || distinguishes numericFour b281) = true :=
  by rw [show mixedCheck b281 = true from (numericMixedCheck_eq b281).symm.trans (by decide +kernel : numericMixedCheck b281 = true), Bool.true_or]

def b282 : Bucket := ([429, 123, 201], [[5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs282 : b282.2.all (fun w => decide (numericShortKey w = b282.1)) = true := by decide +kernel

private theorem pass282 : (mixedCheck b282 || distinguishes numericFour b282) = true :=
  by rw [show mixedCheck b282 = true from (numericMixedCheck_eq b282).symm.trans (by decide +kernel : numericMixedCheck b282 = true), Bool.true_or]

def b283 : Bucket := ([429, 129, 201], [[8, 3, 2, 2, 2, 2, 2, 2], [8, 8, 2, 1, 1, 1, 1, 1]])

private theorem hs283 : b283.2.all (fun w => decide (numericShortKey w = b283.1)) = true := by decide +kernel

private theorem pass283 : (mixedCheck b283 || distinguishes numericFour b283) = true :=
  by rw [show mixedCheck b283 = true from (numericMixedCheck_eq b283).symm.trans (by decide +kernel : numericMixedCheck b283 = true), Bool.true_or]

def b284 : Bucket := ([430, 138, 223], [[8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs284 : b284.2.all (fun w => decide (numericShortKey w = b284.1)) = true := by decide +kernel

private theorem pass284 : (mixedCheck b284 || distinguishes numericFour b284) = true :=
  by rw [show mixedCheck b284 = true from (numericMixedCheck_eq b284).symm.trans (by decide +kernel : numericMixedCheck b284 = true), Bool.true_or]

def b285 : Bucket := ([431, 123, 199], [[4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs285 : b285.2.all (fun w => decide (numericShortKey w = b285.1)) = true := by decide +kernel

private theorem pass285 : (mixedCheck b285 || distinguishes numericFour b285) = true :=
  by rw [show mixedCheck b285 = true from (numericMixedCheck_eq b285).symm.trans (by decide +kernel : numericMixedCheck b285 = true), Bool.true_or]

def b286 : Bucket := ([432, 120, 190], [[5, 5, 3, 3, 3, 2, 2]])

private theorem hs286 : b286.2.all (fun w => decide (numericShortKey w = b286.1)) = true := by decide +kernel

private theorem pass286 : (mixedCheck b286 || distinguishes numericFour b286) = true :=
  by rw [show mixedCheck b286 = true from (numericMixedCheck_eq b286).symm.trans (by decide +kernel : numericMixedCheck b286 = true), Bool.true_or]

def b287 : Bucket := ([432, 120, 196], [[5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs287 : b287.2.all (fun w => decide (numericShortKey w = b287.1)) = true := by decide +kernel

private theorem pass287 : (mixedCheck b287 || distinguishes numericFour b287) = true :=
  by rw [show mixedCheck b287 = true from (numericMixedCheck_eq b287).symm.trans (by decide +kernel : numericMixedCheck b287 = true), Bool.true_or]

def b288 : Bucket := ([432, 126, 202], [[5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs288 : b288.2.all (fun w => decide (numericShortKey w = b288.1)) = true := by decide +kernel

private theorem pass288 : (mixedCheck b288 || distinguishes numericFour b288) = true :=
  by rw [show mixedCheck b288 = true from (numericMixedCheck_eq b288).symm.trans (by decide +kernel : numericMixedCheck b288 = true), Bool.true_or]

def b289 : Bucket := ([432, 132, 206], [[6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs289 : b289.2.all (fun w => decide (numericShortKey w = b289.1)) = true := by decide +kernel

private theorem pass289 : (mixedCheck b289 || distinguishes numericFour b289) = true :=
  by rw [show mixedCheck b289 = true from (numericMixedCheck_eq b289).symm.trans (by decide +kernel : numericMixedCheck b289 = true), Bool.true_or]

def b290 : Bucket := ([434, 117, 188], [[6, 4, 4, 4, 3, 2], [6, 6, 5, 4, 1, 1]])

private theorem hs290 : b290.2.all (fun w => decide (numericShortKey w = b290.1)) = true := by decide +kernel

private theorem pass290 : (mixedCheck b290 || distinguishes numericFour b290) = true :=
  by rw [show mixedCheck b290 = true from (numericMixedCheck_eq b290).symm.trans (by decide +kernel : numericMixedCheck b290 = true), Bool.true_or]

def b291 : Bucket := ([434, 118, 188], [[5, 5, 5, 4, 2, 1, 1]])

private theorem hs291 : b291.2.all (fun w => decide (numericShortKey w = b291.1)) = true := by decide +kernel

private theorem pass291 : (mixedCheck b291 || distinguishes numericFour b291) = true :=
  by rw [show mixedCheck b291 = true from (numericMixedCheck_eq b291).symm.trans (by decide +kernel : numericMixedCheck b291 = true), Bool.true_or]

def b292 : Bucket := ([434, 120, 200], [[6, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs292 : b292.2.all (fun w => decide (numericShortKey w = b292.1)) = true := by decide +kernel

private theorem pass292 : (mixedCheck b292 || distinguishes numericFour b292) = true :=
  by rw [show mixedCheck b292 = true from (numericMixedCheck_eq b292).symm.trans (by decide +kernel : numericMixedCheck b292 = true), Bool.true_or]

def b293 : Bucket := ([434, 140, 214], [[10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs293 : b293.2.all (fun w => decide (numericShortKey w = b293.1)) = true := by decide +kernel

private theorem pass293 : (mixedCheck b293 || distinguishes numericFour b293) = true :=
  by rw [show mixedCheck b293 = true from (numericMixedCheck_eq b293).symm.trans (by decide +kernel : numericMixedCheck b293 = true), Bool.true_or]

def b294 : Bucket := ([435, 126, 196], [[5, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs294 : b294.2.all (fun w => decide (numericShortKey w = b294.1)) = true := by decide +kernel

private theorem pass294 : (mixedCheck b294 || distinguishes numericFour b294) = true :=
  by rw [show mixedCheck b294 = true from (numericMixedCheck_eq b294).symm.trans (by decide +kernel : numericMixedCheck b294 = true), Bool.true_or]

def b295 : Bucket := ([436, 119, 189], [[5, 5, 5, 3, 3, 1, 1]])

private theorem hs295 : b295.2.all (fun w => decide (numericShortKey w = b295.1)) = true := by decide +kernel

private theorem pass295 : (mixedCheck b295 || distinguishes numericFour b295) = true :=
  by rw [show mixedCheck b295 = true from (numericMixedCheck_eq b295).symm.trans (by decide +kernel : numericMixedCheck b295 = true), Bool.true_or]

def b296 : Bucket := ([436, 125, 207], [[7, 3, 3, 3, 3, 2, 2], [7, 7, 5, 1, 1, 1, 1]])

private theorem hs296 : b296.2.all (fun w => decide (numericShortKey w = b296.1)) = true := by decide +kernel

private theorem pass296 : (mixedCheck b296 || distinguishes numericFour b296) = true :=
  by rw [show mixedCheck b296 = true from (numericMixedCheck_eq b296).symm.trans (by decide +kernel : numericMixedCheck b296 = true), Bool.true_or]

def b297 : Bucket := ([437, 134, 209], [[7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs297 : b297.2.all (fun w => decide (numericShortKey w = b297.1)) = true := by decide +kernel

private theorem pass297 : (mixedCheck b297 || distinguishes numericFour b297) = true :=
  by rw [show mixedCheck b297 = true from (numericMixedCheck_eq b297).symm.trans (by decide +kernel : numericMixedCheck b297 = true), Bool.true_or]

def b298 : Bucket := ([438, 126, 204], [[4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs298 : b298.2.all (fun w => decide (numericShortKey w = b298.1)) = true := by decide +kernel

private theorem pass298 : (mixedCheck b298 || distinguishes numericFour b298) = true :=
  by rw [show mixedCheck b298 = true from (numericMixedCheck_eq b298).symm.trans (by decide +kernel : numericMixedCheck b298 = true), Bool.true_or]

def b299 : Bucket := ([439, 125, 209], [[6, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs299 : b299.2.all (fun w => decide (numericShortKey w = b299.1)) = true := by decide +kernel

private theorem pass299 : (mixedCheck b299 || distinguishes numericFour b299) = true :=
  by rw [show mixedCheck b299 = true from (numericMixedCheck_eq b299).symm.trans (by decide +kernel : numericMixedCheck b299 = true), Bool.true_or]

def b300 : Bucket := ([440, 116, 185], [[5, 4, 4, 4, 3, 2, 1]])

private theorem hs300 : b300.2.all (fun w => decide (numericShortKey w = b300.1)) = true := by decide +kernel

private theorem pass300 : (mixedCheck b300 || distinguishes numericFour b300) = true :=
  by rw [show mixedCheck b300 = true from (numericMixedCheck_eq b300).symm.trans (by decide +kernel : numericMixedCheck b300 = true), Bool.true_or]

def b301 : Bucket := ([440, 121, 190], [[5, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs301 : b301.2.all (fun w => decide (numericShortKey w = b301.1)) = true := by decide +kernel

private theorem pass301 : (mixedCheck b301 || distinguishes numericFour b301) = true :=
  by rw [show mixedCheck b301 = true from (numericMixedCheck_eq b301).symm.trans (by decide +kernel : numericMixedCheck b301 = true), Bool.true_or]

def b302 : Bucket := ([441, 126, 201], [[6, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs302 : b302.2.all (fun w => decide (numericShortKey w = b302.1)) = true := by decide +kernel

private theorem pass302 : (mixedCheck b302 || distinguishes numericFour b302) = true :=
  by rw [show mixedCheck b302 = true from (numericMixedCheck_eq b302).symm.trans (by decide +kernel : numericMixedCheck b302 = true), Bool.true_or]

def b303 : Bucket := ([441, 129, 199], [[5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs303 : b303.2.all (fun w => decide (numericShortKey w = b303.1)) = true := by decide +kernel

private theorem pass303 : (mixedCheck b303 || distinguishes numericFour b303) = true :=
  by rw [show mixedCheck b303 = true from (numericMixedCheck_eq b303).symm.trans (by decide +kernel : numericMixedCheck b303 = true), Bool.true_or]

def b304 : Bucket := ([441, 129, 213], [[5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs304 : b304.2.all (fun w => decide (numericShortKey w = b304.1)) = true := by decide +kernel

private theorem pass304 : (mixedCheck b304 || distinguishes numericFour b304) = true :=
  by rw [show mixedCheck b304 = true from (numericMixedCheck_eq b304).symm.trans (by decide +kernel : numericMixedCheck b304 = true), Bool.true_or]

def b305 : Bucket := ([441, 132, 213], [[5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs305 : b305.2.all (fun w => decide (numericShortKey w = b305.1)) = true := by decide +kernel

private theorem pass305 : (mixedCheck b305 || distinguishes numericFour b305) = true :=
  by rw [show mixedCheck b305 = true from (numericMixedCheck_eq b305).symm.trans (by decide +kernel : numericMixedCheck b305 = true), Bool.true_or]

def b306 : Bucket := ([442, 118, 188], [[5, 4, 4, 3, 3, 2, 2]])

private theorem hs306 : b306.2.all (fun w => decide (numericShortKey w = b306.1)) = true := by decide +kernel

private theorem pass306 : (mixedCheck b306 || distinguishes numericFour b306) = true :=
  by rw [show mixedCheck b306 = true from (numericMixedCheck_eq b306).symm.trans (by decide +kernel : numericMixedCheck b306 = true), Bool.true_or]

def b307 : Bucket := ([442, 121, 201], [[5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs307 : b307.2.all (fun w => decide (numericShortKey w = b307.1)) = true := by decide +kernel

private theorem pass307 : (mixedCheck b307 || distinguishes numericFour b307) = true :=
  by rw [show mixedCheck b307 = true from (numericMixedCheck_eq b307).symm.trans (by decide +kernel : numericMixedCheck b307 = true), Bool.true_or]

def b308 : Bucket := ([442, 135, 211], [[6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs308 : b308.2.all (fun w => decide (numericShortKey w = b308.1)) = true := by decide +kernel

private theorem pass308 : (mixedCheck b308 || distinguishes numericFour b308) = true :=
  by rw [show mixedCheck b308 = true from (numericMixedCheck_eq b308).symm.trans (by decide +kernel : numericMixedCheck b308 = true), Bool.true_or]

def b309 : Bucket := ([444, 118, 192], [[5, 5, 4, 4, 3, 1, 1]])

private theorem hs309 : b309.2.all (fun w => decide (numericShortKey w = b309.1)) = true := by decide +kernel

private theorem pass309 : (mixedCheck b309 || distinguishes numericFour b309) = true :=
  by rw [show mixedCheck b309 = true from (numericMixedCheck_eq b309).symm.trans (by decide +kernel : numericMixedCheck b309 = true), Bool.true_or]

def b310 : Bucket := ([444, 122, 204], [[5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs310 : b310.2.all (fun w => decide (numericShortKey w = b310.1)) = true := by decide +kernel

private theorem pass310 : (mixedCheck b310 || distinguishes numericFour b310) = true :=
  by rw [show mixedCheck b310 = true from (numericMixedCheck_eq b310).symm.trans (by decide +kernel : numericMixedCheck b310 = true), Bool.true_or]

def b311 : Bucket := ([444, 129, 210], [[5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs311 : b311.2.all (fun w => decide (numericShortKey w = b311.1)) = true := by decide +kernel

private theorem pass311 : (mixedCheck b311 || distinguishes numericFour b311) = true :=
  by rw [show mixedCheck b311 = true from (numericMixedCheck_eq b311).symm.trans (by decide +kernel : numericMixedCheck b311 = true), Bool.true_or]

def b312 : Bucket := ([444, 134, 216], [[6, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs312 : b312.2.all (fun w => decide (numericShortKey w = b312.1)) = true := by decide +kernel

private theorem pass312 : (mixedCheck b312 || distinguishes numericFour b312) = true :=
  by rw [show mixedCheck b312 = true from (numericMixedCheck_eq b312).symm.trans (by decide +kernel : numericMixedCheck b312 = true), Bool.true_or]

def b313 : Bucket := ([445, 123, 205], [[6, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs313 : b313.2.all (fun w => decide (numericShortKey w = b313.1)) = true := by decide +kernel

private theorem pass313 : (mixedCheck b313 || distinguishes numericFour b313) = true :=
  by rw [show mixedCheck b313 = true from (numericMixedCheck_eq b313).symm.trans (by decide +kernel : numericMixedCheck b313 = true), Bool.true_or]

def b314 : Bucket := ([445, 126, 205], [[5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs314 : b314.2.all (fun w => decide (numericShortKey w = b314.1)) = true := by decide +kernel

private theorem pass314 : (mixedCheck b314 || distinguishes numericFour b314) = true :=
  by rw [show mixedCheck b314 = true from (numericMixedCheck_eq b314).symm.trans (by decide +kernel : numericMixedCheck b314 = true), Bool.true_or]

def b315 : Bucket := ([446, 127, 205], [[5, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs315 : b315.2.all (fun w => decide (numericShortKey w = b315.1)) = true := by decide +kernel

private theorem pass315 : (mixedCheck b315 || distinguishes numericFour b315) = true :=
  by rw [show mixedCheck b315 = true from (numericMixedCheck_eq b315).symm.trans (by decide +kernel : numericMixedCheck b315 = true), Bool.true_or]

def b316 : Bucket := ([447, 123, 195], [[5, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs316 : b316.2.all (fun w => decide (numericShortKey w = b316.1)) = true := by decide +kernel

private theorem pass316 : (mixedCheck b316 || distinguishes numericFour b316) = true :=
  by rw [show mixedCheck b316 = true from (numericMixedCheck_eq b316).symm.trans (by decide +kernel : numericMixedCheck b316 = true), Bool.true_or]

def b317 : Bucket := ([448, 120, 194], [[6, 6, 6, 2, 1, 1, 1]])

private theorem hs317 : b317.2.all (fun w => decide (numericShortKey w = b317.1)) = true := by decide +kernel

private theorem pass317 : (mixedCheck b317 || distinguishes numericFour b317) = true :=
  by rw [show mixedCheck b317 = true from (numericMixedCheck_eq b317).symm.trans (by decide +kernel : numericMixedCheck b317 = true), Bool.true_or]

def b318 : Bucket := ([448, 141, 235], [[9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs318 : b318.2.all (fun w => decide (numericShortKey w = b318.1)) = true := by decide +kernel

private theorem pass318 : (mixedCheck b318 || distinguishes numericFour b318) = true :=
  by rw [show mixedCheck b318 = true from (numericMixedCheck_eq b318).symm.trans (by decide +kernel : numericMixedCheck b318 = true), Bool.true_or]

def b319 : Bucket := ([449, 128, 213], [[7, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs319 : b319.2.all (fun w => decide (numericShortKey w = b319.1)) = true := by decide +kernel

private theorem pass319 : (mixedCheck b319 || distinguishes numericFour b319) = true :=
  by rw [show mixedCheck b319 = true from (numericMixedCheck_eq b319).symm.trans (by decide +kernel : numericMixedCheck b319 = true), Bool.true_or]

def b320 : Bucket := ([450, 128, 210], [[5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs320 : b320.2.all (fun w => decide (numericShortKey w = b320.1)) = true := by decide +kernel

private theorem pass320 : (mixedCheck b320 || distinguishes numericFour b320) = true :=
  by rw [show mixedCheck b320 = true from (numericMixedCheck_eq b320).symm.trans (by decide +kernel : numericMixedCheck b320 = true), Bool.true_or]

def b321 : Bucket := ([452, 123, 197], [[6, 6, 3, 3, 3, 2], [6, 6, 5, 2, 2, 2]])

private theorem hs321 : b321.2.all (fun w => decide (numericShortKey w = b321.1)) = true := by decide +kernel

private theorem pass321 : (mixedCheck b321 || distinguishes numericFour b321) = true :=
  by rw [show mixedCheck b321 = true from (numericMixedCheck_eq b321).symm.trans (by decide +kernel : numericMixedCheck b321 = true), Bool.true_or]

def b322 : Bucket := ([454, 130, 210], [[6, 6, 2, 2, 2, 2, 2, 1]])

private theorem hs322 : b322.2.all (fun w => decide (numericShortKey w = b322.1)) = true := by decide +kernel

private theorem pass322 : (mixedCheck b322 || distinguishes numericFour b322) = true :=
  by rw [show mixedCheck b322 = true from (numericMixedCheck_eq b322).symm.trans (by decide +kernel : numericMixedCheck b322 = true), Bool.true_or]

def b323 : Bucket := ([454, 142, 239], [[10, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs323 : b323.2.all (fun w => decide (numericShortKey w = b323.1)) = true := by decide +kernel

private theorem pass323 : (mixedCheck b323 || distinguishes numericFour b323) = true :=
  by rw [show mixedCheck b323 = true from (numericMixedCheck_eq b323).symm.trans (by decide +kernel : numericMixedCheck b323 = true), Bool.true_or]

def b324 : Bucket := ([455, 133, 223], [[6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs324 : b324.2.all (fun w => decide (numericShortKey w = b324.1)) = true := by decide +kernel

private theorem pass324 : (mixedCheck b324 || distinguishes numericFour b324) = true :=
  by rw [show mixedCheck b324 = true from (numericMixedCheck_eq b324).symm.trans (by decide +kernel : numericMixedCheck b324 = true), Bool.true_or]

def b325 : Bucket := ([455, 134, 221], [[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs325 : b325.2.all (fun w => decide (numericShortKey w = b325.1)) = true := by decide +kernel

private theorem pass325 : (mixedCheck b325 || distinguishes numericFour b325) = true :=
  by rw [show mixedCheck b325 = true from (numericMixedCheck_eq b325).symm.trans (by decide +kernel : numericMixedCheck b325 = true), Bool.true_or]

def b326 : Bucket := ([456, 132, 222], [[5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs326 : b326.2.all (fun w => decide (numericShortKey w = b326.1)) = true := by decide +kernel

private theorem pass326 : (mixedCheck b326 || distinguishes numericFour b326) = true :=
  by rw [show mixedCheck b326 = true from (numericMixedCheck_eq b326).symm.trans (by decide +kernel : numericMixedCheck b326 = true), Bool.true_or]

def b327 : Bucket := ([457, 131, 221], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs327 : b327.2.all (fun w => decide (numericShortKey w = b327.1)) = true := by decide +kernel

private theorem pass327 : (mixedCheck b327 || distinguishes numericFour b327) = true :=
  by rw [show mixedCheck b327 = true from (numericMixedCheck_eq b327).symm.trans (by decide +kernel : numericMixedCheck b327 = true), Bool.true_or]

def b328 : Bucket := ([457, 135, 217], [[6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs328 : b328.2.all (fun w => decide (numericShortKey w = b328.1)) = true := by decide +kernel

private theorem pass328 : (mixedCheck b328 || distinguishes numericFour b328) = true :=
  by rw [show mixedCheck b328 = true from (numericMixedCheck_eq b328).symm.trans (by decide +kernel : numericMixedCheck b328 = true), Bool.true_or]

def b329 : Bucket := ([458, 137, 217], [[7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs329 : b329.2.all (fun w => decide (numericShortKey w = b329.1)) = true := by decide +kernel

private theorem pass329 : (mixedCheck b329 || distinguishes numericFour b329) = true :=
  by rw [show mixedCheck b329 = true from (numericMixedCheck_eq b329).symm.trans (by decide +kernel : numericMixedCheck b329 = true), Bool.true_or]

def b330 : Bucket := ([459, 129, 214], [[5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs330 : b330.2.all (fun w => decide (numericShortKey w = b330.1)) = true := by decide +kernel

private theorem pass330 : (mixedCheck b330 || distinguishes numericFour b330) = true :=
  by rw [show mixedCheck b330 = true from (numericMixedCheck_eq b330).symm.trans (by decide +kernel : numericMixedCheck b330 = true), Bool.true_or]

def b331 : Bucket := ([459, 135, 220], [[6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs331 : b331.2.all (fun w => decide (numericShortKey w = b331.1)) = true := by decide +kernel

private theorem pass331 : (mixedCheck b331 || distinguishes numericFour b331) = true :=
  by rw [show mixedCheck b331 = true from (numericMixedCheck_eq b331).symm.trans (by decide +kernel : numericMixedCheck b331 = true), Bool.true_or]

def b332 : Bucket := ([460, 132, 220], [[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs332 : b332.2.all (fun w => decide (numericShortKey w = b332.1)) = true := by decide +kernel

private theorem pass332 : (mixedCheck b332 || distinguishes numericFour b332) = true :=
  by rw [show mixedCheck b332 = true from (numericMixedCheck_eq b332).symm.trans (by decide +kernel : numericMixedCheck b332 = true), Bool.true_or]

def b333 : Bucket := ([461, 120, 199], [[5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs333 : b333.2.all (fun w => decide (numericShortKey w = b333.1)) = true := by decide +kernel

private theorem pass333 : (mixedCheck b333 || distinguishes numericFour b333) = true :=
  by rw [show mixedCheck b333 = true from (numericMixedCheck_eq b333).symm.trans (by decide +kernel : numericMixedCheck b333 = true), Bool.true_or]

def b334 : Bucket := ([461, 125, 212], [[5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs334 : b334.2.all (fun w => decide (numericShortKey w = b334.1)) = true := by decide +kernel

private theorem pass334 : (mixedCheck b334 || distinguishes numericFour b334) = true :=
  by rw [show mixedCheck b334 = true from (numericMixedCheck_eq b334).symm.trans (by decide +kernel : numericMixedCheck b334 = true), Bool.true_or]

def b335 : Bucket := ([461, 128, 219], [[5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs335 : b335.2.all (fun w => decide (numericShortKey w = b335.1)) = true := by decide +kernel

private theorem pass335 : (mixedCheck b335 || distinguishes numericFour b335) = true :=
  by rw [show mixedCheck b335 = true from (numericMixedCheck_eq b335).symm.trans (by decide +kernel : numericMixedCheck b335 = true), Bool.true_or]

def b336 : Bucket := ([463, 137, 221], [[7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs336 : b336.2.all (fun w => decide (numericShortKey w = b336.1)) = true := by decide +kernel

private theorem pass336 : (mixedCheck b336 || distinguishes numericFour b336) = true :=
  by rw [show mixedCheck b336 = true from (numericMixedCheck_eq b336).symm.trans (by decide +kernel : numericMixedCheck b336 = true), Bool.true_or]

def b337 : Bucket := ([464, 124, 214], [[6, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs337 : b337.2.all (fun w => decide (numericShortKey w = b337.1)) = true := by decide +kernel

private theorem pass337 : (mixedCheck b337 || distinguishes numericFour b337) = true :=
  by rw [show mixedCheck b337 = true from (numericMixedCheck_eq b337).symm.trans (by decide +kernel : numericMixedCheck b337 = true), Bool.true_or]

def b338 : Bucket := ([464, 131, 208], [[5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs338 : b338.2.all (fun w => decide (numericShortKey w = b338.1)) = true := by decide +kernel

private theorem pass338 : (mixedCheck b338 || distinguishes numericFour b338) = true :=
  by rw [show mixedCheck b338 = true from (numericMixedCheck_eq b338).symm.trans (by decide +kernel : numericMixedCheck b338 = true), Bool.true_or]

def b339 : Bucket := ([466, 118, 198], [[5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs339 : b339.2.all (fun w => decide (numericShortKey w = b339.1)) = true := by decide +kernel

private theorem pass339 : (mixedCheck b339 || distinguishes numericFour b339) = true :=
  by rw [show mixedCheck b339 = true from (numericMixedCheck_eq b339).symm.trans (by decide +kernel : numericMixedCheck b339 = true), Bool.true_or]

def b340 : Bucket := ([466, 122, 199], [[5, 5, 5, 3, 2, 2, 1]])

private theorem hs340 : b340.2.all (fun w => decide (numericShortKey w = b340.1)) = true := by decide +kernel

private theorem pass340 : (mixedCheck b340 || distinguishes numericFour b340) = true :=
  by rw [show mixedCheck b340 = true from (numericMixedCheck_eq b340).symm.trans (by decide +kernel : numericMixedCheck b340 = true), Bool.true_or]

def b341 : Bucket := ([466, 130, 222], [[5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs341 : b341.2.all (fun w => decide (numericShortKey w = b341.1)) = true := by decide +kernel

private theorem pass341 : (mixedCheck b341 || distinguishes numericFour b341) = true :=
  by rw [show mixedCheck b341 = true from (numericMixedCheck_eq b341).symm.trans (by decide +kernel : numericMixedCheck b341 = true), Bool.true_or]

def b342 : Bucket := ([468, 130, 210], [[5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs342 : b342.2.all (fun w => decide (numericShortKey w = b342.1)) = true := by decide +kernel

private theorem pass342 : (mixedCheck b342 || distinguishes numericFour b342) = true :=
  by rw [show mixedCheck b342 = true from (numericMixedCheck_eq b342).symm.trans (by decide +kernel : numericMixedCheck b342 = true), Bool.true_or]

def b343 : Bucket := ([470, 121, 201], [[5, 5, 4, 4, 2, 2, 1]])

private theorem hs343 : b343.2.all (fun w => decide (numericShortKey w = b343.1)) = true := by decide +kernel

private theorem pass343 : (mixedCheck b343 || distinguishes numericFour b343) = true :=
  by rw [show mixedCheck b343 = true from (numericMixedCheck_eq b343).symm.trans (by decide +kernel : numericMixedCheck b343 = true), Bool.true_or]

def b344 : Bucket := ([470, 128, 218], [[7, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs344 : b344.2.all (fun w => decide (numericShortKey w = b344.1)) = true := by decide +kernel

private theorem pass344 : (mixedCheck b344 || distinguishes numericFour b344) = true :=
  by rw [show mixedCheck b344 = true from (numericMixedCheck_eq b344).symm.trans (by decide +kernel : numericMixedCheck b344 = true), Bool.true_or]

def b345 : Bucket := ([470, 131, 215], [[7, 6, 2, 2, 2, 2, 2], [7, 7, 2, 2, 2, 2, 1]])

private theorem hs345 : b345.2.all (fun w => decide (numericShortKey w = b345.1)) = true := by decide +kernel

private theorem pass345 : (mixedCheck b345 || distinguishes numericFour b345) = true :=
  by rw [show mixedCheck b345 = true from (numericMixedCheck_eq b345).symm.trans (by decide +kernel : numericMixedCheck b345 = true), Bool.true_or]

def b346 : Bucket := ([471, 123, 202], [[5, 5, 4, 3, 2, 2, 2]])

private theorem hs346 : b346.2.all (fun w => decide (numericShortKey w = b346.1)) = true := by decide +kernel

private theorem pass346 : (mixedCheck b346 || distinguishes numericFour b346) = true :=
  by rw [show mixedCheck b346 = true from (numericMixedCheck_eq b346).symm.trans (by decide +kernel : numericMixedCheck b346 = true), Bool.true_or]

def b347 : Bucket := ([471, 126, 208], [[5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs347 : b347.2.all (fun w => decide (numericShortKey w = b347.1)) = true := by decide +kernel

private theorem pass347 : (mixedCheck b347 || distinguishes numericFour b347) = true :=
  by rw [show mixedCheck b347 = true from (numericMixedCheck_eq b347).symm.trans (by decide +kernel : numericMixedCheck b347 = true), Bool.true_or]

def b348 : Bucket := ([471, 131, 215], [[5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs348 : b348.2.all (fun w => decide (numericShortKey w = b348.1)) = true := by decide +kernel

private theorem pass348 : (mixedCheck b348 || distinguishes numericFour b348) = true :=
  by rw [show mixedCheck b348 = true from (numericMixedCheck_eq b348).symm.trans (by decide +kernel : numericMixedCheck b348 = true), Bool.true_or]

def b349 : Bucket := ([472, 130, 228], [[6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs349 : b349.2.all (fun w => decide (numericShortKey w = b349.1)) = true := by decide +kernel

private theorem pass349 : (mixedCheck b349 || distinguishes numericFour b349) = true :=
  by rw [show mixedCheck b349 = true from (numericMixedCheck_eq b349).symm.trans (by decide +kernel : numericMixedCheck b349 = true), Bool.true_or]

def b350 : Bucket := ([472, 136, 222], [[6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs350 : b350.2.all (fun w => decide (numericShortKey w = b350.1)) = true := by decide +kernel

private theorem pass350 : (mixedCheck b350 || distinguishes numericFour b350) = true :=
  by rw [show mixedCheck b350 = true from (numericMixedCheck_eq b350).symm.trans (by decide +kernel : numericMixedCheck b350 = true), Bool.true_or]

def b351 : Bucket := ([473, 121, 201], [[5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs351 : b351.2.all (fun w => decide (numericShortKey w = b351.1)) = true := by decide +kernel

private theorem pass351 : (mixedCheck b351 || distinguishes numericFour b351) = true :=
  by rw [show mixedCheck b351 = true from (numericMixedCheck_eq b351).symm.trans (by decide +kernel : numericMixedCheck b351 = true), Bool.true_or]

def b352 : Bucket := ([474, 131, 216], [[5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs352 : b352.2.all (fun w => decide (numericShortKey w = b352.1)) = true := by decide +kernel

private theorem pass352 : (mixedCheck b352 || distinguishes numericFour b352) = true :=
  by rw [show mixedCheck b352 = true from (numericMixedCheck_eq b352).symm.trans (by decide +kernel : numericMixedCheck b352 = true), Bool.true_or]

def b353 : Bucket := ([475, 127, 219], [[6, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs353 : b353.2.all (fun w => decide (numericShortKey w = b353.1)) = true := by decide +kernel

private theorem pass353 : (mixedCheck b353 || distinguishes numericFour b353) = true :=
  by rw [show mixedCheck b353 = true from (numericMixedCheck_eq b353).symm.trans (by decide +kernel : numericMixedCheck b353 = true), Bool.true_or]

def b354 : Bucket := ([475, 133, 217], [[5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs354 : b354.2.all (fun w => decide (numericShortKey w = b354.1)) = true := by decide +kernel

private theorem pass354 : (mixedCheck b354 || distinguishes numericFour b354) = true :=
  by rw [show mixedCheck b354 = true from (numericMixedCheck_eq b354).symm.trans (by decide +kernel : numericMixedCheck b354 = true), Bool.true_or]

def b355 : Bucket := ([475, 133, 223], [[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs355 : b355.2.all (fun w => decide (numericShortKey w = b355.1)) = true := by decide +kernel

private theorem pass355 : (mixedCheck b355 || distinguishes numericFour b355) = true :=
  by rw [show mixedCheck b355 = true from (numericMixedCheck_eq b355).symm.trans (by decide +kernel : numericMixedCheck b355 = true), Bool.true_or]

def b356 : Bucket := ([475, 139, 231], [[8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs356 : b356.2.all (fun w => decide (numericShortKey w = b356.1)) = true := by decide +kernel

private theorem pass356 : (mixedCheck b356 || distinguishes numericFour b356) = true :=
  by rw [show mixedCheck b356 = true from (numericMixedCheck_eq b356).symm.trans (by decide +kernel : numericMixedCheck b356 = true), Bool.true_or]

def b357 : Bucket := ([476, 127, 221], [[5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs357 : b357.2.all (fun w => decide (numericShortKey w = b357.1)) = true := by decide +kernel

private theorem pass357 : (mixedCheck b357 || distinguishes numericFour b357) = true :=
  by rw [show mixedCheck b357 = true from (numericMixedCheck_eq b357).symm.trans (by decide +kernel : numericMixedCheck b357 = true), Bool.true_or]

def b358 : Bucket := ([476, 133, 223], [[5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs358 : b358.2.all (fun w => decide (numericShortKey w = b358.1)) = true := by decide +kernel

private theorem pass358 : (mixedCheck b358 || distinguishes numericFour b358) = true :=
  by rw [show mixedCheck b358 = true from (numericMixedCheck_eq b358).symm.trans (by decide +kernel : numericMixedCheck b358 = true), Bool.true_or]

def b359 : Bucket := ([477, 129, 219], [[7, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs359 : b359.2.all (fun w => decide (numericShortKey w = b359.1)) = true := by decide +kernel

private theorem pass359 : (mixedCheck b359 || distinguishes numericFour b359) = true :=
  by rw [show mixedCheck b359 = true from (numericMixedCheck_eq b359).symm.trans (by decide +kernel : numericMixedCheck b359 = true), Bool.true_or]

def b360 : Bucket := ([478, 126, 220], [[6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs360 : b360.2.all (fun w => decide (numericShortKey w = b360.1)) = true := by decide +kernel

private theorem pass360 : (mixedCheck b360 || distinguishes numericFour b360) = true :=
  by rw [show mixedCheck b360 = true from (numericMixedCheck_eq b360).symm.trans (by decide +kernel : numericMixedCheck b360 = true), Bool.true_or]

def b361 : Bucket := ([478, 129, 223], [[5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs361 : b361.2.all (fun w => decide (numericShortKey w = b361.1)) = true := by decide +kernel

private theorem pass361 : (mixedCheck b361 || distinguishes numericFour b361) = true :=
  by rw [show mixedCheck b361 = true from (numericMixedCheck_eq b361).symm.trans (by decide +kernel : numericMixedCheck b361 = true), Bool.true_or]

def b362 : Bucket := ([478, 132, 232], [[6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs362 : b362.2.all (fun w => decide (numericShortKey w = b362.1)) = true := by decide +kernel

private theorem pass362 : (mixedCheck b362 || distinguishes numericFour b362) = true :=
  by rw [show mixedCheck b362 = true from (numericMixedCheck_eq b362).symm.trans (by decide +kernel : numericMixedCheck b362 = true), Bool.true_or]

def b363 : Bucket := ([478, 136, 228], [[8, 7, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs363 : b363.2.all (fun w => decide (numericShortKey w = b363.1)) = true := by decide +kernel

private theorem pass363 : (mixedCheck b363 || distinguishes numericFour b363) = true :=
  by rw [show mixedCheck b363 = true from (numericMixedCheck_eq b363).symm.trans (by decide +kernel : numericMixedCheck b363 = true), Bool.true_or]

def b364 : Bucket := ([479, 133, 219], [[5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs364 : b364.2.all (fun w => decide (numericShortKey w = b364.1)) = true := by decide +kernel

private theorem pass364 : (mixedCheck b364 || distinguishes numericFour b364) = true :=
  by rw [show mixedCheck b364 = true from (numericMixedCheck_eq b364).symm.trans (by decide +kernel : numericMixedCheck b364 = true), Bool.true_or]

def b365 : Bucket := ([480, 126, 220], [[5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs365 : b365.2.all (fun w => decide (numericShortKey w = b365.1)) = true := by decide +kernel

private theorem pass365 : (mixedCheck b365 || distinguishes numericFour b365) = true :=
  by rw [show mixedCheck b365 = true from (numericMixedCheck_eq b365).symm.trans (by decide +kernel : numericMixedCheck b365 = true), Bool.true_or]

def b366 : Bucket := ([480, 132, 229], [[7, 7, 4, 1, 1, 1, 1, 1]])

private theorem hs366 : b366.2.all (fun w => decide (numericShortKey w = b366.1)) = true := by decide +kernel

private theorem pass366 : (mixedCheck b366 || distinguishes numericFour b366) = true :=
  by rw [show mixedCheck b366 = true from (numericMixedCheck_eq b366).symm.trans (by decide +kernel : numericMixedCheck b366 = true), Bool.true_or]

def b367 : Bucket := ([480, 138, 238], [[7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs367 : b367.2.all (fun w => decide (numericShortKey w = b367.1)) = true := by decide +kernel

private theorem pass367 : (mixedCheck b367 || distinguishes numericFour b367) = true :=
  by rw [show mixedCheck b367 = true from (numericMixedCheck_eq b367).symm.trans (by decide +kernel : numericMixedCheck b367 = true), Bool.true_or]

def b368 : Bucket := ([484, 135, 229], [[7, 7, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs368 : b368.2.all (fun w => decide (numericShortKey w = b368.1)) = true := by decide +kernel

private theorem pass368 : (mixedCheck b368 || distinguishes numericFour b368) = true :=
  by rw [show mixedCheck b368 = true from (numericMixedCheck_eq b368).symm.trans (by decide +kernel : numericMixedCheck b368 = true), Bool.true_or]

def b369 : Bucket := ([485, 131, 230], [[7, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs369 : b369.2.all (fun w => decide (numericShortKey w = b369.1)) = true := by decide +kernel

private theorem pass369 : (mixedCheck b369 || distinguishes numericFour b369) = true :=
  by rw [show mixedCheck b369 = true from (numericMixedCheck_eq b369).symm.trans (by decide +kernel : numericMixedCheck b369 = true), Bool.true_or]

def b370 : Bucket := ([486, 129, 217], [[5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs370 : b370.2.all (fun w => decide (numericShortKey w = b370.1)) = true := by decide +kernel

private theorem pass370 : (mixedCheck b370 || distinguishes numericFour b370) = true :=
  by rw [show mixedCheck b370 = true from (numericMixedCheck_eq b370).symm.trans (by decide +kernel : numericMixedCheck b370 = true), Bool.true_or]

def b371 : Bucket := ([487, 139, 239], [[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs371 : b371.2.all (fun w => decide (numericShortKey w = b371.1)) = true := by decide +kernel

private theorem pass371 : (mixedCheck b371 || distinguishes numericFour b371) = true :=
  by rw [show mixedCheck b371 = true from (numericMixedCheck_eq b371).symm.trans (by decide +kernel : numericMixedCheck b371 = true), Bool.true_or]

def b372 : Bucket := ([488, 122, 207], [[5, 5, 4, 3, 3, 2, 1]])

private theorem hs372 : b372.2.all (fun w => decide (numericShortKey w = b372.1)) = true := by decide +kernel

private theorem pass372 : (mixedCheck b372 || distinguishes numericFour b372) = true :=
  by rw [show mixedCheck b372 = true from (numericMixedCheck_eq b372).symm.trans (by decide +kernel : numericMixedCheck b372 = true), Bool.true_or]

def b373 : Bucket := ([488, 134, 234], [[7, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs373 : b373.2.all (fun w => decide (numericShortKey w = b373.1)) = true := by decide +kernel

private theorem pass373 : (mixedCheck b373 || distinguishes numericFour b373) = true :=
  by rw [show mixedCheck b373 = true from (numericMixedCheck_eq b373).symm.trans (by decide +kernel : numericMixedCheck b373 = true), Bool.true_or]

def b374 : Bucket := ([489, 120, 201], [[6, 5, 5, 3, 3, 1]])

private theorem hs374 : b374.2.all (fun w => decide (numericShortKey w = b374.1)) = true := by decide +kernel

private theorem pass374 : (mixedCheck b374 || distinguishes numericFour b374) = true :=
  by rw [show mixedCheck b374 = true from (numericMixedCheck_eq b374).symm.trans (by decide +kernel : numericMixedCheck b374 = true), Bool.true_or]

def b375 : Bucket := ([489, 122, 211], [[6, 5, 5, 4, 1, 1, 1]])

private theorem hs375 : b375.2.all (fun w => decide (numericShortKey w = b375.1)) = true := by decide +kernel

private theorem pass375 : (mixedCheck b375 || distinguishes numericFour b375) = true :=
  by rw [show mixedCheck b375 = true from (numericMixedCheck_eq b375).symm.trans (by decide +kernel : numericMixedCheck b375 = true), Bool.true_or]

def b376 : Bucket := ([489, 129, 226], [[5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs376 : b376.2.all (fun w => decide (numericShortKey w = b376.1)) = true := by decide +kernel

private theorem pass376 : (mixedCheck b376 || distinguishes numericFour b376) = true :=
  by rw [show mixedCheck b376 = true from (numericMixedCheck_eq b376).symm.trans (by decide +kernel : numericMixedCheck b376 = true), Bool.true_or]

def b377 : Bucket := ([489, 132, 226], [[5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs377 : b377.2.all (fun w => decide (numericShortKey w = b377.1)) = true := by decide +kernel

private theorem pass377 : (mixedCheck b377 || distinguishes numericFour b377) = true :=
  by rw [show mixedCheck b377 = true from (numericMixedCheck_eq b377).symm.trans (by decide +kernel : numericMixedCheck b377 = true), Bool.true_or]

def b378 : Bucket := ([490, 138, 238], [[7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs378 : b378.2.all (fun w => decide (numericShortKey w = b378.1)) = true := by decide +kernel

private theorem pass378 : (mixedCheck b378 || distinguishes numericFour b378) = true :=
  by rw [show mixedCheck b378 = true from (numericMixedCheck_eq b378).symm.trans (by decide +kernel : numericMixedCheck b378 = true), Bool.true_or]

def b379 : Bucket := ([491, 127, 216], [[5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs379 : b379.2.all (fun w => decide (numericShortKey w = b379.1)) = true := by decide +kernel

private theorem pass379 : (mixedCheck b379 || distinguishes numericFour b379) = true :=
  by rw [show mixedCheck b379 = true from (numericMixedCheck_eq b379).symm.trans (by decide +kernel : numericMixedCheck b379 = true), Bool.true_or]

def b380 : Bucket := ([491, 131, 234], [[6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs380 : b380.2.all (fun w => decide (numericShortKey w = b380.1)) = true := by decide +kernel

private theorem pass380 : (mixedCheck b380 || distinguishes numericFour b380) = true :=
  by rw [show mixedCheck b380 = true from (numericMixedCheck_eq b380).symm.trans (by decide +kernel : numericMixedCheck b380 = true), Bool.true_or]

def b381 : Bucket := ([492, 119, 202], [[6, 5, 4, 4, 3, 1], [6, 5, 5, 4, 2, 1]])

private theorem hs381 : b381.2.all (fun w => decide (numericShortKey w = b381.1)) = true := by decide +kernel

private theorem pass381 : (mixedCheck b381 || distinguishes numericFour b381) = true :=
  by rw [show mixedCheck b381 = true from (numericMixedCheck_eq b381).symm.trans (by decide +kernel : numericMixedCheck b381 = true), Bool.true_or]

def b382 : Bucket := ([493, 120, 207], [[6, 4, 3, 3, 3, 3, 1]])

private theorem hs382 : b382.2.all (fun w => decide (numericShortKey w = b382.1)) = true := by decide +kernel

private theorem pass382 : (mixedCheck b382 || distinguishes numericFour b382) = true :=
  by rw [show mixedCheck b382 = true from (numericMixedCheck_eq b382).symm.trans (by decide +kernel : numericMixedCheck b382 = true), Bool.true_or]

def b383 : Bucket := ([493, 136, 231], [[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs383 : b383.2.all (fun w => decide (numericShortKey w = b383.1)) = true := by decide +kernel

private theorem pass383 : (mixedCheck b383 || distinguishes numericFour b383) = true :=
  by rw [show mixedCheck b383 = true from (numericMixedCheck_eq b383).symm.trans (by decide +kernel : numericMixedCheck b383 = true), Bool.true_or]

def b384 : Bucket := ([496, 124, 214], [[5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs384 : b384.2.all (fun w => decide (numericShortKey w = b384.1)) = true := by decide +kernel

private theorem pass384 : (mixedCheck b384 || distinguishes numericFour b384) = true :=
  by rw [show mixedCheck b384 = true from (numericMixedCheck_eq b384).symm.trans (by decide +kernel : numericMixedCheck b384 = true), Bool.true_or]

def b385 : Bucket := ([499, 122, 211], [[5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs385 : b385.2.all (fun w => decide (numericShortKey w = b385.1)) = true := by decide +kernel

private theorem pass385 : (mixedCheck b385 || distinguishes numericFour b385) = true :=
  by rw [show mixedCheck b385 = true from (numericMixedCheck_eq b385).symm.trans (by decide +kernel : numericMixedCheck b385 = true), Bool.true_or]

def b386 : Bucket := ([499, 142, 245], [[9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs386 : b386.2.all (fun w => decide (numericShortKey w = b386.1)) = true := by decide +kernel

private theorem pass386 : (mixedCheck b386 || distinguishes numericFour b386) = true :=
  by rw [show mixedCheck b386 = true from (numericMixedCheck_eq b386).symm.trans (by decide +kernel : numericMixedCheck b386 = true), Bool.true_or]

def b387 : Bucket := ([500, 123, 211], [[5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs387 : b387.2.all (fun w => decide (numericShortKey w = b387.1)) = true := by decide +kernel

private theorem pass387 : (mixedCheck b387 || distinguishes numericFour b387) = true :=
  by rw [show mixedCheck b387 = true from (numericMixedCheck_eq b387).symm.trans (by decide +kernel : numericMixedCheck b387 = true), Bool.true_or]

def b388 : Bucket := ([500, 125, 219], [[6, 6, 4, 4, 1, 1, 1]])

private theorem hs388 : b388.2.all (fun w => decide (numericShortKey w = b388.1)) = true := by decide +kernel

private theorem pass388 : (mixedCheck b388 || distinguishes numericFour b388) = true :=
  by rw [show mixedCheck b388 = true from (numericMixedCheck_eq b388).symm.trans (by decide +kernel : numericMixedCheck b388 = true), Bool.true_or]

def b389 : Bucket := ([500, 134, 242], [[7, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs389 : b389.2.all (fun w => decide (numericShortKey w = b389.1)) = true := by decide +kernel

private theorem pass389 : (mixedCheck b389 || distinguishes numericFour b389) = true :=
  by rw [show mixedCheck b389 = true from (numericMixedCheck_eq b389).symm.trans (by decide +kernel : numericMixedCheck b389 = true), Bool.true_or]

def b390 : Bucket := ([500, 138, 250], [[7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs390 : b390.2.all (fun w => decide (numericShortKey w = b390.1)) = true := by decide +kernel

private theorem pass390 : (mixedCheck b390 || distinguishes numericFour b390) = true :=
  by rw [show mixedCheck b390 = true from (numericMixedCheck_eq b390).symm.trans (by decide +kernel : numericMixedCheck b390 = true), Bool.true_or]

def b391 : Bucket := ([501, 122, 209], [[6, 5, 4, 4, 2, 2], [6, 6, 4, 4, 2, 1]])

private theorem hs391 : b391.2.all (fun w => decide (numericShortKey w = b391.1)) = true := by decide +kernel

private theorem pass391 : (mixedCheck b391 || distinguishes numericFour b391) = true :=
  by rw [show mixedCheck b391 = true from (numericMixedCheck_eq b391).symm.trans (by decide +kernel : numericMixedCheck b391 = true), Bool.true_or]

def b392 : Bucket := ([501, 126, 217], [[5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs392 : b392.2.all (fun w => decide (numericShortKey w = b392.1)) = true := by decide +kernel

private theorem pass392 : (mixedCheck b392 || distinguishes numericFour b392) = true :=
  by rw [show mixedCheck b392 = true from (numericMixedCheck_eq b392).symm.trans (by decide +kernel : numericMixedCheck b392 = true), Bool.true_or]

def b393 : Bucket := ([502, 136, 242], [[8, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs393 : b393.2.all (fun w => decide (numericShortKey w = b393.1)) = true := by decide +kernel

private theorem pass393 : (mixedCheck b393 || distinguishes numericFour b393) = true :=
  by rw [show mixedCheck b393 = true from (numericMixedCheck_eq b393).symm.trans (by decide +kernel : numericMixedCheck b393 = true), Bool.true_or]

def b394 : Bucket := ([503, 123, 209], [[6, 5, 5, 3, 2, 2], [6, 6, 4, 3, 3, 1]])

private theorem hs394 : b394.2.all (fun w => decide (numericShortKey w = b394.1)) = true := by decide +kernel

private theorem pass394 : (mixedCheck b394 || distinguishes numericFour b394) = true :=
  by rw [show mixedCheck b394 = true from (numericMixedCheck_eq b394).symm.trans (by decide +kernel : numericMixedCheck b394 = true), Bool.true_or]

def b395 : Bucket := ([503, 137, 246], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs395 : b395.2.all (fun w => decide (numericShortKey w = b395.1)) = true := by decide +kernel

private theorem pass395 : (mixedCheck b395 || distinguishes numericFour b395) = true :=
  by rw [show mixedCheck b395 = true from (numericMixedCheck_eq b395).symm.trans (by decide +kernel : numericMixedCheck b395 = true), Bool.true_or]

def b396 : Bucket := ([504, 125, 218], [[5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs396 : b396.2.all (fun w => decide (numericShortKey w = b396.1)) = true := by decide +kernel

private theorem pass396 : (mixedCheck b396 || distinguishes numericFour b396) = true :=
  by rw [show mixedCheck b396 = true from (numericMixedCheck_eq b396).symm.trans (by decide +kernel : numericMixedCheck b396 = true), Bool.true_or]

def b397 : Bucket := ([505, 126, 217], [[5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs397 : b397.2.all (fun w => decide (numericShortKey w = b397.1)) = true := by decide +kernel

private theorem pass397 : (mixedCheck b397 || distinguishes numericFour b397) = true :=
  by rw [show mixedCheck b397 = true from (numericMixedCheck_eq b397).symm.trans (by decide +kernel : numericMixedCheck b397 = true), Bool.true_or]

def b398 : Bucket := ([505, 135, 238], [[6, 6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs398 : b398.2.all (fun w => decide (numericShortKey w = b398.1)) = true := by decide +kernel

private theorem pass398 : (mixedCheck b398 || distinguishes numericFour b398) = true :=
  by rw [show mixedCheck b398 = true from (numericMixedCheck_eq b398).symm.trans (by decide +kernel : numericMixedCheck b398 = true), Bool.true_or]

def b399 : Bucket := ([505, 136, 235], [[7, 7, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs399 : b399.2.all (fun w => decide (numericShortKey w = b399.1)) = true := by decide +kernel

private theorem pass399 : (mixedCheck b399 || distinguishes numericFour b399) = true :=
  by rw [show mixedCheck b399 = true from (numericMixedCheck_eq b399).symm.trans (by decide +kernel : numericMixedCheck b399 = true), Bool.true_or]

def b400 : Bucket := ([505, 142, 249], [[9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs400 : b400.2.all (fun w => decide (numericShortKey w = b400.1)) = true := by decide +kernel

private theorem pass400 : (mixedCheck b400 || distinguishes numericFour b400) = true :=
  by rw [show mixedCheck b400 = true from (numericMixedCheck_eq b400).symm.trans (by decide +kernel : numericMixedCheck b400 = true), Bool.true_or]

def b401 : Bucket := ([506, 140, 244], [[8, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs401 : b401.2.all (fun w => decide (numericShortKey w = b401.1)) = true := by decide +kernel

private theorem pass401 : (mixedCheck b401 || distinguishes numericFour b401) = true :=
  by rw [show mixedCheck b401 = true from (numericMixedCheck_eq b401).symm.trans (by decide +kernel : numericMixedCheck b401 = true), Bool.true_or]

def b402 : Bucket := ([507, 141, 246], [[8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs402 : b402.2.all (fun w => decide (numericShortKey w = b402.1)) = true := by decide +kernel

private theorem pass402 : (mixedCheck b402 || distinguishes numericFour b402) = true :=
  by rw [show mixedCheck b402 = true from (numericMixedCheck_eq b402).symm.trans (by decide +kernel : numericMixedCheck b402 = true), Bool.true_or]

def b403 : Bucket := ([508, 129, 217], [[6, 6, 3, 2, 2, 2, 2]])

private theorem hs403 : b403.2.all (fun w => decide (numericShortKey w = b403.1)) = true := by decide +kernel

private theorem pass403 : (mixedCheck b403 || distinguishes numericFour b403) = true :=
  by rw [show mixedCheck b403 = true from (numericMixedCheck_eq b403).symm.trans (by decide +kernel : numericMixedCheck b403 = true), Bool.true_or]

def b404 : Bucket := ([509, 122, 216], [[6, 4, 4, 4, 3, 1, 1]])

private theorem hs404 : b404.2.all (fun w => decide (numericShortKey w = b404.1)) = true := by decide +kernel

private theorem pass404 : (mixedCheck b404 || distinguishes numericFour b404) = true :=
  by rw [show mixedCheck b404 = true from (numericMixedCheck_eq b404).symm.trans (by decide +kernel : numericMixedCheck b404 = true), Bool.true_or]

def b405 : Bucket := ([509, 129, 236], [[6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs405 : b405.2.all (fun w => decide (numericShortKey w = b405.1)) = true := by decide +kernel

private theorem pass405 : (mixedCheck b405 || distinguishes numericFour b405) = true :=
  by rw [show mixedCheck b405 = true from (numericMixedCheck_eq b405).symm.trans (by decide +kernel : numericMixedCheck b405 = true), Bool.true_or]

def b406 : Bucket := ([509, 143, 251], [[10, 3, 2, 2, 1, 1, 1, 1, 1, 1], [10, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs406 : b406.2.all (fun w => decide (numericShortKey w = b406.1)) = true := by decide +kernel

private theorem pass406 : (mixedCheck b406 || distinguishes numericFour b406) = true :=
  by rw [show mixedCheck b406 = true from (numericMixedCheck_eq b406).symm.trans (by decide +kernel : numericMixedCheck b406 = true), Bool.true_or]

def b407 : Bucket := ([510, 129, 229], [[5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs407 : b407.2.all (fun w => decide (numericShortKey w = b407.1)) = true := by decide +kernel

private theorem pass407 : (mixedCheck b407 || distinguishes numericFour b407) = true :=
  by rw [show mixedCheck b407 = true from (numericMixedCheck_eq b407).symm.trans (by decide +kernel : numericMixedCheck b407 = true), Bool.true_or]

def b408 : Bucket := ([510, 138, 248], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs408 : b408.2.all (fun w => decide (numericShortKey w = b408.1)) = true := by decide +kernel

private theorem pass408 : (mixedCheck b408 || distinguishes numericFour b408) = true :=
  by rw [show mixedCheck b408 = true from (numericMixedCheck_eq b408).symm.trans (by decide +kernel : numericMixedCheck b408 = true), Bool.true_or]

def b409 : Bucket := ([511, 137, 242], [[6, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs409 : b409.2.all (fun w => decide (numericShortKey w = b409.1)) = true := by decide +kernel

private theorem pass409 : (mixedCheck b409 || distinguishes numericFour b409) = true :=
  by rw [show mixedCheck b409 = true from (numericMixedCheck_eq b409).symm.trans (by decide +kernel : numericMixedCheck b409 = true), Bool.true_or]

def b410 : Bucket := ([512, 124, 218], [[6, 4, 3, 3, 3, 2, 2]])

private theorem hs410 : b410.2.all (fun w => decide (numericShortKey w = b410.1)) = true := by decide +kernel

private theorem pass410 : (mixedCheck b410 || distinguishes numericFour b410) = true :=
  by rw [show mixedCheck b410 = true from (numericMixedCheck_eq b410).symm.trans (by decide +kernel : numericMixedCheck b410 = true), Bool.true_or]

def b411 : Bucket := ([513, 123, 213], [[6, 5, 4, 3, 3, 2], [6, 6, 5, 3, 2, 1]])

private theorem hs411 : b411.2.all (fun w => decide (numericShortKey w = b411.1)) = true := by decide +kernel

private theorem pass411 : (mixedCheck b411 || distinguishes numericFour b411) = true :=
  by rw [show mixedCheck b411 = true from (numericMixedCheck_eq b411).symm.trans (by decide +kernel : numericMixedCheck b411 = true), Bool.true_or]

def b412 : Bucket := ([513, 126, 223], [[5, 5, 3, 3, 3, 2, 1, 1], [5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs412 : b412.2.all (fun w => decide (numericShortKey w = b412.1)) = true := by decide +kernel

private theorem pass412 : (mixedCheck b412 || distinguishes numericFour b412) = true :=
  by rw [show mixedCheck b412 = true from (numericMixedCheck_eq b412).symm.trans (by decide +kernel : numericMixedCheck b412 = true), Bool.true_or]

def b413 : Bucket := ([515, 126, 224], [[6, 6, 5, 3, 1, 1, 1]])

private theorem hs413 : b413.2.all (fun w => decide (numericShortKey w = b413.1)) = true := by decide +kernel

private theorem pass413 : (mixedCheck b413 || distinguishes numericFour b413) = true :=
  by rw [show mixedCheck b413 = true from (numericMixedCheck_eq b413).symm.trans (by decide +kernel : numericMixedCheck b413 = true), Bool.true_or]

def b414 : Bucket := ([515, 127, 223], [[5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs414 : b414.2.all (fun w => decide (numericShortKey w = b414.1)) = true := by decide +kernel

private theorem pass414 : (mixedCheck b414 || distinguishes numericFour b414) = true :=
  by rw [show mixedCheck b414 = true from (numericMixedCheck_eq b414).symm.trans (by decide +kernel : numericMixedCheck b414 = true), Bool.true_or]

def b415 : Bucket := ([515, 130, 232], [[6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs415 : b415.2.all (fun w => decide (numericShortKey w = b415.1)) = true := by decide +kernel

private theorem pass415 : (mixedCheck b415 || distinguishes numericFour b415) = true :=
  by rw [show mixedCheck b415 = true from (numericMixedCheck_eq b415).symm.trans (by decide +kernel : numericMixedCheck b415 = true), Bool.true_or]

def b416 : Bucket := ([515, 141, 259], [[8, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs416 : b416.2.all (fun w => decide (numericShortKey w = b416.1)) = true := by decide +kernel

private theorem pass416 : (mixedCheck b416 || distinguishes numericFour b416) = true :=
  by rw [show mixedCheck b416 = true from (numericMixedCheck_eq b416).symm.trans (by decide +kernel : numericMixedCheck b416 = true), Bool.true_or]

def b417 : Bucket := ([517, 131, 242], [[7, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs417 : b417.2.all (fun w => decide (numericShortKey w = b417.1)) = true := by decide +kernel

private theorem pass417 : (mixedCheck b417 || distinguishes numericFour b417) = true :=
  by rw [show mixedCheck b417 = true from (numericMixedCheck_eq b417).symm.trans (by decide +kernel : numericMixedCheck b417 = true), Bool.true_or]

def b418 : Bucket := ([517, 133, 240], [[6, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs418 : b418.2.all (fun w => decide (numericShortKey w = b418.1)) = true := by decide +kernel

private theorem pass418 : (mixedCheck b418 || distinguishes numericFour b418) = true :=
  by rw [show mixedCheck b418 = true from (numericMixedCheck_eq b418).symm.trans (by decide +kernel : numericMixedCheck b418 = true), Bool.true_or]

def b419 : Bucket := ([518, 126, 218], [[6, 6, 4, 3, 2, 2]])

private theorem hs419 : b419.2.all (fun w => decide (numericShortKey w = b419.1)) = true := by decide +kernel

private theorem pass419 : (mixedCheck b419 || distinguishes numericFour b419) = true :=
  by rw [show mixedCheck b419 = true from (numericMixedCheck_eq b419).symm.trans (by decide +kernel : numericMixedCheck b419 = true), Bool.true_or]

def b420 : Bucket := ([518, 127, 225], [[5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs420 : b420.2.all (fun w => decide (numericShortKey w = b420.1)) = true := by decide +kernel

private theorem pass420 : (mixedCheck b420 || distinguishes numericFour b420) = true :=
  by rw [show mixedCheck b420 = true from (numericMixedCheck_eq b420).symm.trans (by decide +kernel : numericMixedCheck b420 = true), Bool.true_or]

def b421 : Bucket := ([518, 128, 226], [[5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs421 : b421.2.all (fun w => decide (numericShortKey w = b421.1)) = true := by decide +kernel

private theorem pass421 : (mixedCheck b421 || distinguishes numericFour b421) = true :=
  by rw [show mixedCheck b421 = true from (numericMixedCheck_eq b421).symm.trans (by decide +kernel : numericMixedCheck b421 = true), Bool.true_or]

def b422 : Bucket := ([518, 137, 253], [[7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs422 : b422.2.all (fun w => decide (numericShortKey w = b422.1)) = true := by decide +kernel

private theorem pass422 : (mixedCheck b422 || distinguishes numericFour b422) = true :=
  by rw [show mixedCheck b422 = true from (numericMixedCheck_eq b422).symm.trans (by decide +kernel : numericMixedCheck b422 = true), Bool.true_or]

def b423 : Bucket := ([519, 135, 240], [[7, 7, 2, 2, 2, 1, 1, 1]])

private theorem hs423 : b423.2.all (fun w => decide (numericShortKey w = b423.1)) = true := by decide +kernel

private theorem pass423 : (mixedCheck b423 || distinguishes numericFour b423) = true :=
  by rw [show mixedCheck b423 = true from (numericMixedCheck_eq b423).symm.trans (by decide +kernel : numericMixedCheck b423 = true), Bool.true_or]

def b424 : Bucket := ([519, 135, 250], [[8, 3, 3, 3, 3, 1, 1, 1], [8, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs424 : b424.2.all (fun w => decide (numericShortKey w = b424.1)) = true := by decide +kernel

private theorem pass424 : (mixedCheck b424 || distinguishes numericFour b424) = true :=
  by rw [show mixedCheck b424 = true from (numericMixedCheck_eq b424).symm.trans (by decide +kernel : numericMixedCheck b424 = true), Bool.true_or]

def b425 : Bucket := ([520, 134, 250], [[7, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs425 : b425.2.all (fun w => decide (numericShortKey w = b425.1)) = true := by decide +kernel

private theorem pass425 : (mixedCheck b425 || distinguishes numericFour b425) = true :=
  by rw [show mixedCheck b425 = true from (numericMixedCheck_eq b425).symm.trans (by decide +kernel : numericMixedCheck b425 = true), Bool.true_or]

def b426 : Bucket := ([521, 129, 229], [[5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs426 : b426.2.all (fun w => decide (numericShortKey w = b426.1)) = true := by decide +kernel

private theorem pass426 : (mixedCheck b426 || distinguishes numericFour b426) = true :=
  by rw [show mixedCheck b426 = true from (numericMixedCheck_eq b426).symm.trans (by decide +kernel : numericMixedCheck b426 = true), Bool.true_or]

def b427 : Bucket := ([522, 125, 219], [[5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs427 : b427.2.all (fun w => decide (numericShortKey w = b427.1)) = true := by decide +kernel

private theorem pass427 : (mixedCheck b427 || distinguishes numericFour b427) = true :=
  by rw [show mixedCheck b427 = true from (numericMixedCheck_eq b427).symm.trans (by decide +kernel : numericMixedCheck b427 = true), Bool.true_or]

def b428 : Bucket := ([523, 135, 247], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs428 : b428.2.all (fun w => decide (numericShortKey w = b428.1)) = true := by decide +kernel

private theorem pass428 : (mixedCheck b428 || distinguishes numericFour b428) = true :=
  by rw [show mixedCheck b428 = true from (numericMixedCheck_eq b428).symm.trans (by decide +kernel : numericMixedCheck b428 = true), Bool.true_or]

def b429 : Bucket := ([523, 139, 248], [[7, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs429 : b429.2.all (fun w => decide (numericShortKey w = b429.1)) = true := by decide +kernel

private theorem pass429 : (mixedCheck b429 || distinguishes numericFour b429) = true :=
  by rw [show mixedCheck b429 = true from (numericMixedCheck_eq b429).symm.trans (by decide +kernel : numericMixedCheck b429 = true), Bool.true_or]

def b430 : Bucket := ([524, 130, 241], [[6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs430 : b430.2.all (fun w => decide (numericShortKey w = b430.1)) = true := by decide +kernel

private theorem pass430 : (mixedCheck b430 || distinguishes numericFour b430) = true :=
  by rw [show mixedCheck b430 = true from (numericMixedCheck_eq b430).symm.trans (by decide +kernel : numericMixedCheck b430 = true), Bool.true_or]

def b431 : Bucket := ([524, 132, 244], [[7, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs431 : b431.2.all (fun w => decide (numericShortKey w = b431.1)) = true := by decide +kernel

private theorem pass431 : (mixedCheck b431 || distinguishes numericFour b431) = true :=
  by rw [show mixedCheck b431 = true from (numericMixedCheck_eq b431).symm.trans (by decide +kernel : numericMixedCheck b431 = true), Bool.true_or]

def b432 : Bucket := ([525, 124, 220], [[5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs432 : b432.2.all (fun w => decide (numericShortKey w = b432.1)) = true := by decide +kernel

private theorem pass432 : (mixedCheck b432 || distinguishes numericFour b432) = true :=
  by rw [show mixedCheck b432 = true from (numericMixedCheck_eq b432).symm.trans (by decide +kernel : numericMixedCheck b432 = true), Bool.true_or]

def b433 : Bucket := ([525, 137, 250], [[7, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs433 : b433.2.all (fun w => decide (numericShortKey w = b433.1)) = true := by decide +kernel

private theorem pass433 : (mixedCheck b433 || distinguishes numericFour b433) = true :=
  by rw [show mixedCheck b433 = true from (numericMixedCheck_eq b433).symm.trans (by decide +kernel : numericMixedCheck b433 = true), Bool.true_or]

def b434 : Bucket := ([525, 141, 265], [[8, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs434 : b434.2.all (fun w => decide (numericShortKey w = b434.1)) = true := by decide +kernel

private theorem pass434 : (mixedCheck b434 || distinguishes numericFour b434) = true :=
  by rw [show mixedCheck b434 = true from (numericMixedCheck_eq b434).symm.trans (by decide +kernel : numericMixedCheck b434 = true), Bool.true_or]

def b435 : Bucket := ([526, 130, 232], [[5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs435 : b435.2.all (fun w => decide (numericShortKey w = b435.1)) = true := by decide +kernel

private theorem pass435 : (mixedCheck b435 || distinguishes numericFour b435) = true :=
  by rw [show mixedCheck b435 = true from (numericMixedCheck_eq b435).symm.trans (by decide +kernel : numericMixedCheck b435 = true), Bool.true_or]

def b436 : Bucket := ([528, 130, 232], [[6, 6, 5, 2, 1, 1, 1, 1]])

private theorem hs436 : b436.2.all (fun w => decide (numericShortKey w = b436.1)) = true := by decide +kernel

private theorem pass436 : (mixedCheck b436 || distinguishes numericFour b436) = true :=
  by rw [show mixedCheck b436 = true from (numericMixedCheck_eq b436).symm.trans (by decide +kernel : numericMixedCheck b436 = true), Bool.true_or]

def b437 : Bucket := ([528, 140, 252], [[7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs437 : b437.2.all (fun w => decide (numericShortKey w = b437.1)) = true := by decide +kernel

private theorem pass437 : (mixedCheck b437 || distinguishes numericFour b437) = true :=
  by rw [show mixedCheck b437 = true from (numericMixedCheck_eq b437).symm.trans (by decide +kernel : numericMixedCheck b437 = true), Bool.true_or]

def b438 : Bucket := ([529, 133, 247], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs438 : b438.2.all (fun w => decide (numericShortKey w = b438.1)) = true := by decide +kernel

private theorem pass438 : (mixedCheck b438 || distinguishes numericFour b438) = true :=
  by rw [show mixedCheck b438 = true from (numericMixedCheck_eq b438).symm.trans (by decide +kernel : numericMixedCheck b438 = true), Bool.true_or]

def b439 : Bucket := ([529, 135, 250], [[6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs439 : b439.2.all (fun w => decide (numericShortKey w = b439.1)) = true := by decide +kernel

private theorem pass439 : (mixedCheck b439 || distinguishes numericFour b439) = true :=
  by rw [show mixedCheck b439 = true from (numericMixedCheck_eq b439).symm.trans (by decide +kernel : numericMixedCheck b439 = true), Bool.true_or]

def b440 : Bucket := ([529, 136, 249], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs440 : b440.2.all (fun w => decide (numericShortKey w = b440.1)) = true := by decide +kernel

private theorem pass440 : (mixedCheck b440 || distinguishes numericFour b440) = true :=
  by rw [show mixedCheck b440 = true from (numericMixedCheck_eq b440).symm.trans (by decide +kernel : numericMixedCheck b440 = true), Bool.true_or]

def b441 : Bucket := ([529, 139, 254], [[7, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs441 : b441.2.all (fun w => decide (numericShortKey w = b441.1)) = true := by decide +kernel

private theorem pass441 : (mixedCheck b441 || distinguishes numericFour b441) = true :=
  by rw [show mixedCheck b441 = true from (numericMixedCheck_eq b441).symm.trans (by decide +kernel : numericMixedCheck b441 = true), Bool.true_or]

def b442 : Bucket := ([530, 133, 235], [[5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs442 : b442.2.all (fun w => decide (numericShortKey w = b442.1)) = true := by decide +kernel

private theorem pass442 : (mixedCheck b442 || distinguishes numericFour b442) = true :=
  by rw [show mixedCheck b442 = true from (numericMixedCheck_eq b442).symm.trans (by decide +kernel : numericMixedCheck b442 = true), Bool.true_or]

def b443 : Bucket := ([530, 142, 260], [[8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs443 : b443.2.all (fun w => decide (numericShortKey w = b443.1)) = true := by decide +kernel

private theorem pass443 : (mixedCheck b443 || distinguishes numericFour b443) = true :=
  by rw [show mixedCheck b443 = true from (numericMixedCheck_eq b443).symm.trans (by decide +kernel : numericMixedCheck b443 = true), Bool.true_or]

def b444 : Bucket := ([530, 142, 268], [[9, 3, 3, 3, 1, 1, 1, 1, 1], [9, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs444 : b444.2.all (fun w => decide (numericShortKey w = b444.1)) = true := by decide +kernel

private theorem pass444 : (mixedCheck b444 || distinguishes numericFour b444) = true :=
  by rw [show mixedCheck b444 = true from (numericMixedCheck_eq b444).symm.trans (by decide +kernel : numericMixedCheck b444 = true), Bool.true_or]

def b445 : Bucket := ([531, 141, 261], [[8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs445 : b445.2.all (fun w => decide (numericShortKey w = b445.1)) = true := by decide +kernel

private theorem pass445 : (mixedCheck b445 || distinguishes numericFour b445) = true :=
  by rw [show mixedCheck b445 = true from (numericMixedCheck_eq b445).symm.trans (by decide +kernel : numericMixedCheck b445 = true), Bool.true_or]

def b446 : Bucket := ([532, 127, 226], [[6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs446 : b446.2.all (fun w => decide (numericShortKey w = b446.1)) = true := by decide +kernel

private theorem pass446 : (mixedCheck b446 || distinguishes numericFour b446) = true :=
  by rw [show mixedCheck b446 = true from (numericMixedCheck_eq b446).symm.trans (by decide +kernel : numericMixedCheck b446 = true), Bool.true_or]

def b447 : Bucket := ([532, 132, 247], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs447 : b447.2.all (fun w => decide (numericShortKey w = b447.1)) = true := by decide +kernel

private theorem pass447 : (mixedCheck b447 || distinguishes numericFour b447) = true :=
  by rw [show mixedCheck b447 = true from (numericMixedCheck_eq b447).symm.trans (by decide +kernel : numericMixedCheck b447 = true), Bool.true_or]

def b448 : Bucket := ([532, 141, 259], [[9, 3, 2, 2, 2, 2, 1, 1, 1], [9, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs448 : b448.2.all (fun w => decide (numericShortKey w = b448.1)) = true := by decide +kernel

private theorem pass448 : (mixedCheck b448 || distinguishes numericFour b448) = true :=
  by rw [show mixedCheck b448 = true from (numericMixedCheck_eq b448).symm.trans (by decide +kernel : numericMixedCheck b448 = true), Bool.true_or]

def b449 : Bucket := ([533, 128, 228], [[6, 6, 3, 3, 3, 1, 1]])

private theorem hs449 : b449.2.all (fun w => decide (numericShortKey w = b449.1)) = true := by decide +kernel

private theorem pass449 : (mixedCheck b449 || distinguishes numericFour b449) = true :=
  by rw [show mixedCheck b449 = true from (numericMixedCheck_eq b449).symm.trans (by decide +kernel : numericMixedCheck b449 = true), Bool.true_or]

def b450 : Bucket := ([533, 143, 261], [[9, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs450 : b450.2.all (fun w => decide (numericShortKey w = b450.1)) = true := by decide +kernel

private theorem pass450 : (mixedCheck b450 || distinguishes numericFour b450) = true :=
  by rw [show mixedCheck b450 = true from (numericMixedCheck_eq b450).symm.trans (by decide +kernel : numericMixedCheck b450 = true), Bool.true_or]

def b451 : Bucket := ([535, 139, 253], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs451 : b451.2.all (fun w => decide (numericShortKey w = b451.1)) = true := by decide +kernel

private theorem pass451 : (mixedCheck b451 || distinguishes numericFour b451) = true :=
  by rw [show mixedCheck b451 = true from (numericMixedCheck_eq b451).symm.trans (by decide +kernel : numericMixedCheck b451 = true), Bool.true_or]

def b452 : Bucket := ([536, 136, 251], [[8, 3, 3, 2, 2, 2, 2, 1], [8, 7, 3, 1, 1, 1, 1, 1]])

private theorem hs452 : b452.2.all (fun w => decide (numericShortKey w = b452.1)) = true := by decide +kernel

private theorem pass452 : (mixedCheck b452 || distinguishes numericFour b452) = true :=
  by rw [show mixedCheck b452 = true from (numericMixedCheck_eq b452).symm.trans (by decide +kernel : numericMixedCheck b452 = true), Bool.true_or]

def b453 : Bucket := ([536, 140, 262], [[8, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs453 : b453.2.all (fun w => decide (numericShortKey w = b453.1)) = true := by decide +kernel

private theorem pass453 : (mixedCheck b453 || distinguishes numericFour b453) = true :=
  by rw [show mixedCheck b453 = true from (numericMixedCheck_eq b453).symm.trans (by decide +kernel : numericMixedCheck b453 = true), Bool.true_or]

def b454 : Bucket := ([538, 133, 238], [[5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs454 : b454.2.all (fun w => decide (numericShortKey w = b454.1)) = true := by decide +kernel

private theorem pass454 : (mixedCheck b454 || distinguishes numericFour b454) = true :=
  by rw [show mixedCheck b454 = true from (numericMixedCheck_eq b454).symm.trans (by decide +kernel : numericMixedCheck b454 = true), Bool.true_or]

def b455 : Bucket := ([540, 125, 226], [[6, 4, 4, 4, 2, 2, 1]])

private theorem hs455 : b455.2.all (fun w => decide (numericShortKey w = b455.1)) = true := by decide +kernel

private theorem pass455 : (mixedCheck b455 || distinguishes numericFour b455) = true :=
  by rw [show mixedCheck b455 = true from (numericMixedCheck_eq b455).symm.trans (by decide +kernel : numericMixedCheck b455 = true), Bool.true_or]

def b456 : Bucket := ([540, 134, 242], [[5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs456 : b456.2.all (fun w => decide (numericShortKey w = b456.1)) = true := by decide +kernel

private theorem pass456 : (mixedCheck b456 || distinguishes numericFour b456) = true :=
  by rw [show mixedCheck b456 = true from (numericMixedCheck_eq b456).symm.trans (by decide +kernel : numericMixedCheck b456 = true), Bool.true_or]

def b457 : Bucket := ([540, 135, 243], [[5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs457 : b457.2.all (fun w => decide (numericShortKey w = b457.1)) = true := by decide +kernel

private theorem pass457 : (mixedCheck b457 || distinguishes numericFour b457) = true :=
  by rw [show mixedCheck b457 = true from (numericMixedCheck_eq b457).symm.trans (by decide +kernel : numericMixedCheck b457 = true), Bool.true_or]

def b458 : Bucket := ([541, 128, 231], [[6, 6, 5, 2, 2, 1, 1]])

private theorem hs458 : b458.2.all (fun w => decide (numericShortKey w = b458.1)) = true := by decide +kernel

private theorem pass458 : (mixedCheck b458 || distinguishes numericFour b458) = true :=
  by rw [show mixedCheck b458 = true from (numericMixedCheck_eq b458).symm.trans (by decide +kernel : numericMixedCheck b458 = true), Bool.true_or]

def b459 : Bucket := ([541, 143, 266], [[9, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs459 : b459.2.all (fun w => decide (numericShortKey w = b459.1)) = true := by decide +kernel

private theorem pass459 : (mixedCheck b459 || distinguishes numericFour b459) = true :=
  by rw [show mixedCheck b459 = true from (numericMixedCheck_eq b459).symm.trans (by decide +kernel : numericMixedCheck b459 = true), Bool.true_or]

def b460 : Bucket := ([542, 142, 266], [[8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs460 : b460.2.all (fun w => decide (numericShortKey w = b460.1)) = true := by decide +kernel

private theorem pass460 : (mixedCheck b460 || distinguishes numericFour b460) = true :=
  by rw [show mixedCheck b460 = true from (numericMixedCheck_eq b460).symm.trans (by decide +kernel : numericMixedCheck b460 = true), Bool.true_or]

def b461 : Bucket := ([543, 135, 249], [[7, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs461 : b461.2.all (fun w => decide (numericShortKey w = b461.1)) = true := by decide +kernel

private theorem pass461 : (mixedCheck b461 || distinguishes numericFour b461) = true :=
  by rw [show mixedCheck b461 = true from (numericMixedCheck_eq b461).symm.trans (by decide +kernel : numericMixedCheck b461 = true), Bool.true_or]

def b462 : Bucket := ([543, 138, 255], [[6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs462 : b462.2.all (fun w => decide (numericShortKey w = b462.1)) = true := by decide +kernel

private theorem pass462 : (mixedCheck b462 || distinguishes numericFour b462) = true :=
  by rw [show mixedCheck b462 = true from (numericMixedCheck_eq b462).symm.trans (by decide +kernel : numericMixedCheck b462 = true), Bool.true_or]

def b463 : Bucket := ([544, 132, 241], [[5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs463 : b463.2.all (fun w => decide (numericShortKey w = b463.1)) = true := by decide +kernel

private theorem pass463 : (mixedCheck b463 || distinguishes numericFour b463) = true :=
  by rw [show mixedCheck b463 = true from (numericMixedCheck_eq b463).symm.trans (by decide +kernel : numericMixedCheck b463 = true), Bool.true_or]

def b464 : Bucket := ([545, 127, 229], [[6, 4, 4, 3, 2, 2, 2]])

private theorem hs464 : b464.2.all (fun w => decide (numericShortKey w = b464.1)) = true := by decide +kernel

private theorem pass464 : (mixedCheck b464 || distinguishes numericFour b464) = true :=
  by rw [show mixedCheck b464 = true from (numericMixedCheck_eq b464).symm.trans (by decide +kernel : numericMixedCheck b464 = true), Bool.true_or]

def b465 : Bucket := ([546, 127, 232], [[5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs465 : b465.2.all (fun w => decide (numericShortKey w = b465.1)) = true := by decide +kernel

private theorem pass465 : (mixedCheck b465 || distinguishes numericFour b465) = true :=
  by rw [show mixedCheck b465 = true from (numericMixedCheck_eq b465).symm.trans (by decide +kernel : numericMixedCheck b465 = true), Bool.true_or]

def b466 : Bucket := ([547, 128, 229], [[6, 5, 5, 2, 2, 2, 1]])

private theorem hs466 : b466.2.all (fun w => decide (numericShortKey w = b466.1)) = true := by decide +kernel

private theorem pass466 : (mixedCheck b466 || distinguishes numericFour b466) = true :=
  by rw [show mixedCheck b466 = true from (numericMixedCheck_eq b466).symm.trans (by decide +kernel : numericMixedCheck b466 = true), Bool.true_or]

def b467 : Bucket := ([547, 129, 230], [[6, 5, 4, 2, 2, 2, 2]])

private theorem hs467 : b467.2.all (fun w => decide (numericShortKey w = b467.1)) = true := by decide +kernel

private theorem pass467 : (mixedCheck b467 || distinguishes numericFour b467) = true :=
  by rw [show mixedCheck b467 = true from (numericMixedCheck_eq b467).symm.trans (by decide +kernel : numericMixedCheck b467 = true), Bool.true_or]

def b468 : Bucket := ([547, 135, 256], [[6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs468 : b468.2.all (fun w => decide (numericShortKey w = b468.1)) = true := by decide +kernel

private theorem pass468 : (mixedCheck b468 || distinguishes numericFour b468) = true :=
  by rw [show mixedCheck b468 = true from (numericMixedCheck_eq b468).symm.trans (by decide +kernel : numericMixedCheck b468 = true), Bool.true_or]

def b469 : Bucket := ([547, 136, 257], [[6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs469 : b469.2.all (fun w => decide (numericShortKey w = b469.1)) = true := by decide +kernel

private theorem pass469 : (mixedCheck b469 || distinguishes numericFour b469) = true :=
  by rw [show mixedCheck b469 = true from (numericMixedCheck_eq b469).symm.trans (by decide +kernel : numericMixedCheck b469 = true), Bool.true_or]

def b470 : Bucket := ([548, 132, 241], [[5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs470 : b470.2.all (fun w => decide (numericShortKey w = b470.1)) = true := by decide +kernel

private theorem pass470 : (mixedCheck b470 || distinguishes numericFour b470) = true :=
  by rw [show mixedCheck b470 = true from (numericMixedCheck_eq b470).symm.trans (by decide +kernel : numericMixedCheck b470 = true), Bool.true_or]

def b471 : Bucket := ([550, 129, 238], [[6, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs471 : b471.2.all (fun w => decide (numericShortKey w = b471.1)) = true := by decide +kernel

private theorem pass471 : (mixedCheck b471 || distinguishes numericFour b471) = true :=
  by rw [show mixedCheck b471 = true from (numericMixedCheck_eq b471).symm.trans (by decide +kernel : numericMixedCheck b471 = true), Bool.true_or]

def b472 : Bucket := ([551, 137, 255], [[8, 4, 2, 2, 2, 2, 2, 1], [8, 7, 2, 2, 1, 1, 1, 1]])

private theorem hs472 : b472.2.all (fun w => decide (numericShortKey w = b472.1)) = true := by decide +kernel

private theorem pass472 : (mixedCheck b472 || distinguishes numericFour b472) = true :=
  by rw [show mixedCheck b472 = true from (numericMixedCheck_eq b472).symm.trans (by decide +kernel : numericMixedCheck b472 = true), Bool.true_or]

def b473 : Bucket := ([551, 137, 258], [[6, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs473 : b473.2.all (fun w => decide (numericShortKey w = b473.1)) = true := by decide +kernel

private theorem pass473 : (mixedCheck b473 || distinguishes numericFour b473) = true :=
  by rw [show mixedCheck b473 = true from (numericMixedCheck_eq b473).symm.trans (by decide +kernel : numericMixedCheck b473 = true), Bool.true_or]

def b474 : Bucket := ([551, 140, 257], [[7, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs474 : b474.2.all (fun w => decide (numericShortKey w = b474.1)) = true := by decide +kernel

private theorem pass474 : (mixedCheck b474 || distinguishes numericFour b474) = true :=
  by rw [show mixedCheck b474 = true from (numericMixedCheck_eq b474).symm.trans (by decide +kernel : numericMixedCheck b474 = true), Bool.true_or]

def b475 : Bucket := ([552, 130, 240], [[5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs475 : b475.2.all (fun w => decide (numericShortKey w = b475.1)) = true := by decide +kernel

private theorem pass475 : (mixedCheck b475 || distinguishes numericFour b475) = true :=
  by rw [show mixedCheck b475 = true from (numericMixedCheck_eq b475).symm.trans (by decide +kernel : numericMixedCheck b475 = true), Bool.true_or]

def b476 : Bucket := ([552, 134, 256], [[6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs476 : b476.2.all (fun w => decide (numericShortKey w = b476.1)) = true := by decide +kernel

private theorem pass476 : (mixedCheck b476 || distinguishes numericFour b476) = true :=
  by rw [show mixedCheck b476 = true from (numericMixedCheck_eq b476).symm.trans (by decide +kernel : numericMixedCheck b476 = true), Bool.true_or]

def b477 : Bucket := ([552, 135, 257], [[7, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs477 : b477.2.all (fun w => decide (numericShortKey w = b477.1)) = true := by decide +kernel

private theorem pass477 : (mixedCheck b477 || distinguishes numericFour b477) = true :=
  by rw [show mixedCheck b477 = true from (numericMixedCheck_eq b477).symm.trans (by decide +kernel : numericMixedCheck b477 = true), Bool.true_or]

def b478 : Bucket := ([552, 144, 272], [[9, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs478 : b478.2.all (fun w => decide (numericShortKey w = b478.1)) = true := by decide +kernel

private theorem pass478 : (mixedCheck b478 || distinguishes numericFour b478) = true :=
  by rw [show mixedCheck b478 = true from (numericMixedCheck_eq b478).symm.trans (by decide +kernel : numericMixedCheck b478 = true), Bool.true_or]

def b479 : Bucket := ([555, 132, 250], [[7, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs479 : b479.2.all (fun w => decide (numericShortKey w = b479.1)) = true := by decide +kernel

private theorem pass479 : (mixedCheck b479 || distinguishes numericFour b479) = true :=
  by rw [show mixedCheck b479 = true from (numericMixedCheck_eq b479).symm.trans (by decide +kernel : numericMixedCheck b479 = true), Bool.true_or]

def b480 : Bucket := ([555, 134, 247], [[5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs480 : b480.2.all (fun w => decide (numericShortKey w = b480.1)) = true := by decide +kernel

private theorem pass480 : (mixedCheck b480 || distinguishes numericFour b480) = true :=
  by rw [show mixedCheck b480 = true from (numericMixedCheck_eq b480).symm.trans (by decide +kernel : numericMixedCheck b480 = true), Bool.true_or]

def b481 : Bucket := ([556, 144, 274], [[9, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs481 : b481.2.all (fun w => decide (numericShortKey w = b481.1)) = true := by decide +kernel

private theorem pass481 : (mixedCheck b481 || distinguishes numericFour b481) = true :=
  by rw [show mixedCheck b481 = true from (numericMixedCheck_eq b481).symm.trans (by decide +kernel : numericMixedCheck b481 = true), Bool.true_or]

def b482 : Bucket := ([557, 130, 240], [[6, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs482 : b482.2.all (fun w => decide (numericShortKey w = b482.1)) = true := by decide +kernel

private theorem pass482 : (mixedCheck b482 || distinguishes numericFour b482) = true :=
  by rw [show mixedCheck b482 = true from (numericMixedCheck_eq b482).symm.trans (by decide +kernel : numericMixedCheck b482 = true), Bool.true_or]

def b483 : Bucket := ([557, 133, 241], [[6, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs483 : b483.2.all (fun w => decide (numericShortKey w = b483.1)) = true := by decide +kernel

private theorem pass483 : (mixedCheck b483 || distinguishes numericFour b483) = true :=
  by rw [show mixedCheck b483 = true from (numericMixedCheck_eq b483).symm.trans (by decide +kernel : numericMixedCheck b483 = true), Bool.true_or]

def b484 : Bucket := ([557, 133, 243], [[5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs484 : b484.2.all (fun w => decide (numericShortKey w = b484.1)) = true := by decide +kernel

private theorem pass484 : (mixedCheck b484 || distinguishes numericFour b484) = true :=
  by rw [show mixedCheck b484 = true from (numericMixedCheck_eq b484).symm.trans (by decide +kernel : numericMixedCheck b484 = true), Bool.true_or]

def b485 : Bucket := ([557, 134, 248], [[5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs485 : b485.2.all (fun w => decide (numericShortKey w = b485.1)) = true := by decide +kernel

private theorem pass485 : (mixedCheck b485 || distinguishes numericFour b485) = true :=
  by rw [show mixedCheck b485 = true from (numericMixedCheck_eq b485).symm.trans (by decide +kernel : numericMixedCheck b485 = true), Bool.true_or]

def b486 : Bucket := ([557, 137, 256], [[7, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs486 : b486.2.all (fun w => decide (numericShortKey w = b486.1)) = true := by decide +kernel

private theorem pass486 : (mixedCheck b486 || distinguishes numericFour b486) = true :=
  by rw [show mixedCheck b486 = true from (numericMixedCheck_eq b486).symm.trans (by decide +kernel : numericMixedCheck b486 = true), Bool.true_or]

def b487 : Bucket := ([558, 128, 236], [[5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs487 : b487.2.all (fun w => decide (numericShortKey w = b487.1)) = true := by decide +kernel

private theorem pass487 : (mixedCheck b487 || distinguishes numericFour b487) = true :=
  by rw [show mixedCheck b487 = true from (numericMixedCheck_eq b487).symm.trans (by decide +kernel : numericMixedCheck b487 = true), Bool.true_or]

def b488 : Bucket := ([559, 132, 241], [[5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs488 : b488.2.all (fun w => decide (numericShortKey w = b488.1)) = true := by decide +kernel

private theorem pass488 : (mixedCheck b488 || distinguishes numericFour b488) = true :=
  by rw [show mixedCheck b488 = true from (numericMixedCheck_eq b488).symm.trans (by decide +kernel : numericMixedCheck b488 = true), Bool.true_or]

def b489 : Bucket := ([559, 136, 259], [[7, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs489 : b489.2.all (fun w => decide (numericShortKey w = b489.1)) = true := by decide +kernel

private theorem pass489 : (mixedCheck b489 || distinguishes numericFour b489) = true :=
  by rw [show mixedCheck b489 = true from (numericMixedCheck_eq b489).symm.trans (by decide +kernel : numericMixedCheck b489 = true), Bool.true_or]

def b490 : Bucket := ([560, 132, 244], [[7, 4, 4, 2, 2, 2, 2], [7, 7, 3, 3, 1, 1, 1]])

private theorem hs490 : b490.2.all (fun w => decide (numericShortKey w = b490.1)) = true := by decide +kernel

private theorem pass490 : (mixedCheck b490 || distinguishes numericFour b490) = true :=
  by rw [show mixedCheck b490 = true from (numericMixedCheck_eq b490).symm.trans (by decide +kernel : numericMixedCheck b490 = true), Bool.true_or]

def b491 : Bucket := ([560, 136, 253], [[6, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs491 : b491.2.all (fun w => decide (numericShortKey w = b491.1)) = true := by decide +kernel

private theorem pass491 : (mixedCheck b491 || distinguishes numericFour b491) = true :=
  by rw [show mixedCheck b491 = true from (numericMixedCheck_eq b491).symm.trans (by decide +kernel : numericMixedCheck b491 = true), Bool.true_or]

def b492 : Bucket := ([561, 129, 237], [[5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs492 : b492.2.all (fun w => decide (numericShortKey w = b492.1)) = true := by decide +kernel

private theorem pass492 : (mixedCheck b492 || distinguishes numericFour b492) = true :=
  by rw [show mixedCheck b492 = true from (numericMixedCheck_eq b492).symm.trans (by decide +kernel : numericMixedCheck b492 = true), Bool.true_or]

def b493 : Bucket := ([561, 137, 251], [[6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs493 : b493.2.all (fun w => decide (numericShortKey w = b493.1)) = true := by decide +kernel

private theorem pass493 : (mixedCheck b493 || distinguishes numericFour b493) = true :=
  by rw [show mixedCheck b493 = true from (numericMixedCheck_eq b493).symm.trans (by decide +kernel : numericMixedCheck b493 = true), Bool.true_or]

def b494 : Bucket := ([562, 129, 235], [[6, 5, 3, 3, 2, 2, 2]])

private theorem hs494 : b494.2.all (fun w => decide (numericShortKey w = b494.1)) = true := by decide +kernel

private theorem pass494 : (mixedCheck b494 || distinguishes numericFour b494) = true :=
  by rw [show mixedCheck b494 = true from (numericMixedCheck_eq b494).symm.trans (by decide +kernel : numericMixedCheck b494 = true), Bool.true_or]

def b495 : Bucket := ([563, 126, 233], [[6, 4, 4, 3, 3, 2, 1]])

private theorem hs495 : b495.2.all (fun w => decide (numericShortKey w = b495.1)) = true := by decide +kernel

private theorem pass495 : (mixedCheck b495 || distinguishes numericFour b495) = true :=
  by rw [show mixedCheck b495 = true from (numericMixedCheck_eq b495).symm.trans (by decide +kernel : numericMixedCheck b495 = true), Bool.true_or]

def b496 : Bucket := ([564, 141, 264], [[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs496 : b496.2.all (fun w => decide (numericShortKey w = b496.1)) = true := by decide +kernel

private theorem pass496 : (mixedCheck b496 || distinguishes numericFour b496) = true :=
  by rw [show mixedCheck b496 = true from (numericMixedCheck_eq b496).symm.trans (by decide +kernel : numericMixedCheck b496 = true), Bool.true_or]

def b497 : Bucket := ([566, 133, 248], [[5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs497 : b497.2.all (fun w => decide (numericShortKey w = b497.1)) = true := by decide +kernel

private theorem pass497 : (mixedCheck b497 || distinguishes numericFour b497) = true :=
  by rw [show mixedCheck b497 = true from (numericMixedCheck_eq b497).symm.trans (by decide +kernel : numericMixedCheck b497 = true), Bool.true_or]

def b498 : Bucket := ([566, 137, 252], [[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs498 : b498.2.all (fun w => decide (numericShortKey w = b498.1)) = true := by decide +kernel

private theorem pass498 : (mixedCheck b498 || distinguishes numericFour b498) = true :=
  by rw [show mixedCheck b498 = true from (numericMixedCheck_eq b498).symm.trans (by decide +kernel : numericMixedCheck b498 = true), Bool.true_or]

def b499 : Bucket := ([566, 137, 256], [[6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs499 : b499.2.all (fun w => decide (numericShortKey w = b499.1)) = true := by decide +kernel

private theorem pass499 : (mixedCheck b499 || distinguishes numericFour b499) = true :=
  by rw [show mixedCheck b499 = true from (numericMixedCheck_eq b499).symm.trans (by decide +kernel : numericMixedCheck b499 = true), Bool.true_or]

def b500 : Bucket := ([567, 131, 240], [[6, 6, 4, 2, 2, 2, 1]])

private theorem hs500 : b500.2.all (fun w => decide (numericShortKey w = b500.1)) = true := by decide +kernel

private theorem pass500 : (mixedCheck b500 || distinguishes numericFour b500) = true :=
  by rw [show mixedCheck b500 = true from (numericMixedCheck_eq b500).symm.trans (by decide +kernel : numericMixedCheck b500 = true), Bool.true_or]

def b501 : Bucket := ([567, 132, 245], [[5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs501 : b501.2.all (fun w => decide (numericShortKey w = b501.1)) = true := by decide +kernel

private theorem pass501 : (mixedCheck b501 || distinguishes numericFour b501) = true :=
  by rw [show mixedCheck b501 = true from (numericMixedCheck_eq b501).symm.trans (by decide +kernel : numericMixedCheck b501 = true), Bool.true_or]

def b502 : Bucket := ([568, 132, 247], [[5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs502 : b502.2.all (fun w => decide (numericShortKey w = b502.1)) = true := by decide +kernel

private theorem pass502 : (mixedCheck b502 || distinguishes numericFour b502) = true :=
  by rw [show mixedCheck b502 = true from (numericMixedCheck_eq b502).symm.trans (by decide +kernel : numericMixedCheck b502 = true), Bool.true_or]

def b503 : Bucket := ([569, 136, 256], [[6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs503 : b503.2.all (fun w => decide (numericShortKey w = b503.1)) = true := by decide +kernel

private theorem pass503 : (mixedCheck b503 || distinguishes numericFour b503) = true :=
  by rw [show mixedCheck b503 = true from (numericMixedCheck_eq b503).symm.trans (by decide +kernel : numericMixedCheck b503 = true), Bool.true_or]

def b504 : Bucket := ([570, 138, 268], [[8, 3, 3, 3, 2, 2, 1, 1], [8, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs504 : b504.2.all (fun w => decide (numericShortKey w = b504.1)) = true := by decide +kernel

private theorem pass504 : (mixedCheck b504 || distinguishes numericFour b504) = true :=
  by rw [show mixedCheck b504 = true from (numericMixedCheck_eq b504).symm.trans (by decide +kernel : numericMixedCheck b504 = true), Bool.true_or]

def b505 : Bucket := ([571, 138, 253], [[6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs505 : b505.2.all (fun w => decide (numericShortKey w = b505.1)) = true := by decide +kernel

private theorem pass505 : (mixedCheck b505 || distinguishes numericFour b505) = true :=
  by rw [show mixedCheck b505 = true from (numericMixedCheck_eq b505).symm.trans (by decide +kernel : numericMixedCheck b505 = true), Bool.true_or]

def b506 : Bucket := ([571, 139, 272], [[7, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs506 : b506.2.all (fun w => decide (numericShortKey w = b506.1)) = true := by decide +kernel

private theorem pass506 : (mixedCheck b506 || distinguishes numericFour b506) = true :=
  by rw [show mixedCheck b506 = true from (numericMixedCheck_eq b506).symm.trans (by decide +kernel : numericMixedCheck b506 = true), Bool.true_or]

def b507 : Bucket := ([571, 141, 274], [[8, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs507 : b507.2.all (fun w => decide (numericShortKey w = b507.1)) = true := by decide +kernel

private theorem pass507 : (mixedCheck b507 || distinguishes numericFour b507) = true :=
  by rw [show mixedCheck b507 = true from (numericMixedCheck_eq b507).symm.trans (by decide +kernel : numericMixedCheck b507 = true), Bool.true_or]

def b508 : Bucket := ([572, 140, 272], [[7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs508 : b508.2.all (fun w => decide (numericShortKey w = b508.1)) = true := by decide +kernel

private theorem pass508 : (mixedCheck b508 || distinguishes numericFour b508) = true :=
  by rw [show mixedCheck b508 = true from (numericMixedCheck_eq b508).symm.trans (by decide +kernel : numericMixedCheck b508 = true), Bool.true_or]

def b509 : Bucket := ([573, 131, 241], [[6, 6, 3, 3, 2, 2, 1]])

private theorem hs509 : b509.2.all (fun w => decide (numericShortKey w = b509.1)) = true := by decide +kernel

private theorem pass509 : (mixedCheck b509 || distinguishes numericFour b509) = true :=
  by rw [show mixedCheck b509 = true from (numericMixedCheck_eq b509).symm.trans (by decide +kernel : numericMixedCheck b509 = true), Bool.true_or]

def b510 : Bucket := ([573, 131, 245], [[6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs510 : b510.2.all (fun w => decide (numericShortKey w = b510.1)) = true := by decide +kernel

private theorem pass510 : (mixedCheck b510 || distinguishes numericFour b510) = true :=
  by rw [show mixedCheck b510 = true from (numericMixedCheck_eq b510).symm.trans (by decide +kernel : numericMixedCheck b510 = true), Bool.true_or]

def b511 : Bucket := ([574, 141, 271], [[8, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs511 : b511.2.all (fun w => decide (numericShortKey w = b511.1)) = true := by decide +kernel

private theorem pass511 : (mixedCheck b511 || distinguishes numericFour b511) = true :=
  by rw [show mixedCheck b511 = true from (numericMixedCheck_eq b511).symm.trans (by decide +kernel : numericMixedCheck b511 = true), Bool.true_or]

def b512 : Bucket := ([575, 128, 238], [[6, 5, 3, 3, 3, 2, 1]])

private theorem hs512 : b512.2.all (fun w => decide (numericShortKey w = b512.1)) = true := by decide +kernel

private theorem pass512 : (mixedCheck b512 || distinguishes numericFour b512) = true :=
  by rw [show mixedCheck b512 = true from (numericMixedCheck_eq b512).symm.trans (by decide +kernel : numericMixedCheck b512 = true), Bool.true_or]

def b513 : Bucket := ([575, 130, 242], [[5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs513 : b513.2.all (fun w => decide (numericShortKey w = b513.1)) = true := by decide +kernel

private theorem pass513 : (mixedCheck b513 || distinguishes numericFour b513) = true :=
  by rw [show mixedCheck b513 = true from (numericMixedCheck_eq b513).symm.trans (by decide +kernel : numericMixedCheck b513 = true), Bool.true_or]

def b514 : Bucket := ([575, 133, 251], [[6, 6, 4, 3, 1, 1, 1, 1]])

private theorem hs514 : b514.2.all (fun w => decide (numericShortKey w = b514.1)) = true := by decide +kernel

private theorem pass514 : (mixedCheck b514 || distinguishes numericFour b514) = true :=
  by rw [show mixedCheck b514 = true from (numericMixedCheck_eq b514).symm.trans (by decide +kernel : numericMixedCheck b514 = true), Bool.true_or]

def b515 : Bucket := ([575, 143, 273], [[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs515 : b515.2.all (fun w => decide (numericShortKey w = b515.1)) = true := by decide +kernel

private theorem pass515 : (mixedCheck b515 || distinguishes numericFour b515) = true :=
  by rw [show mixedCheck b515 = true from (numericMixedCheck_eq b515).symm.trans (by decide +kernel : numericMixedCheck b515 = true), Bool.true_or]

def b516 : Bucket := ([575, 143, 275], [[8, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs516 : b516.2.all (fun w => decide (numericShortKey w = b516.1)) = true := by decide +kernel

private theorem pass516 : (mixedCheck b516 || distinguishes numericFour b516) = true :=
  by rw [show mixedCheck b516 = true from (numericMixedCheck_eq b516).symm.trans (by decide +kernel : numericMixedCheck b516 = true), Bool.true_or]

def b517 : Bucket := ([578, 136, 254], [[6, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs517 : b517.2.all (fun w => decide (numericShortKey w = b517.1)) = true := by decide +kernel

private theorem pass517 : (mixedCheck b517 || distinguishes numericFour b517) = true :=
  by rw [show mixedCheck b517 = true from (numericMixedCheck_eq b517).symm.trans (by decide +kernel : numericMixedCheck b517 = true), Bool.true_or]

def b518 : Bucket := ([579, 137, 270], [[7, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs518 : b518.2.all (fun w => decide (numericShortKey w = b518.1)) = true := by decide +kernel

private theorem pass518 : (mixedCheck b518 || distinguishes numericFour b518) = true :=
  by rw [show mixedCheck b518 = true from (numericMixedCheck_eq b518).symm.trans (by decide +kernel : numericMixedCheck b518 = true), Bool.true_or]

def b519 : Bucket := ([580, 129, 244], [[6, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs519 : b519.2.all (fun w => decide (numericShortKey w = b519.1)) = true := by decide +kernel

private theorem pass519 : (mixedCheck b519 || distinguishes numericFour b519) = true :=
  by rw [show mixedCheck b519 = true from (numericMixedCheck_eq b519).symm.trans (by decide +kernel : numericMixedCheck b519 = true), Bool.true_or]

def b520 : Bucket := ([584, 140, 270], [[7, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs520 : b520.2.all (fun w => decide (numericShortKey w = b520.1)) = true := by decide +kernel

private theorem pass520 : (mixedCheck b520 || distinguishes numericFour b520) = true :=
  by rw [show mixedCheck b520 = true from (numericMixedCheck_eq b520).symm.trans (by decide +kernel : numericMixedCheck b520 = true), Bool.true_or]

def b521 : Bucket := ([585, 141, 280], [[8, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs521 : b521.2.all (fun w => decide (numericShortKey w = b521.1)) = true := by decide +kernel

private theorem pass521 : (mixedCheck b521 || distinguishes numericFour b521) = true :=
  by rw [show mixedCheck b521 = true from (numericMixedCheck_eq b521).symm.trans (by decide +kernel : numericMixedCheck b521 = true), Bool.true_or]

def b522 : Bucket := ([586, 132, 250], [[5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs522 : b522.2.all (fun w => decide (numericShortKey w = b522.1)) = true := by decide +kernel

private theorem pass522 : (mixedCheck b522 || distinguishes numericFour b522) = true :=
  by rw [show mixedCheck b522 = true from (numericMixedCheck_eq b522).symm.trans (by decide +kernel : numericMixedCheck b522 = true), Bool.true_or]

def b523 : Bucket := ([586, 139, 275], [[7, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs523 : b523.2.all (fun w => decide (numericShortKey w = b523.1)) = true := by decide +kernel

private theorem pass523 : (mixedCheck b523 || distinguishes numericFour b523) = true :=
  by rw [show mixedCheck b523 = true from (numericMixedCheck_eq b523).symm.trans (by decide +kernel : numericMixedCheck b523 = true), Bool.true_or]

def b524 : Bucket := ([588, 141, 276], [[7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs524 : b524.2.all (fun w => decide (numericShortKey w = b524.1)) = true := by decide +kernel

private theorem pass524 : (mixedCheck b524 || distinguishes numericFour b524) = true :=
  by rw [show mixedCheck b524 = true from (numericMixedCheck_eq b524).symm.trans (by decide +kernel : numericMixedCheck b524 = true), Bool.true_or]

def b525 : Bucket := ([590, 132, 250], [[7, 4, 3, 3, 2, 2, 2], [7, 7, 4, 2, 1, 1, 1]])

private theorem hs525 : b525.2.all (fun w => decide (numericShortKey w = b525.1)) = true := by decide +kernel

private theorem pass525 : (mixedCheck b525 || distinguishes numericFour b525) = true :=
  by rw [show mixedCheck b525 = true from (numericMixedCheck_eq b525).symm.trans (by decide +kernel : numericMixedCheck b525 = true), Bool.true_or]

def b526 : Bucket := ([593, 130, 250], [[6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs526 : b526.2.all (fun w => decide (numericShortKey w = b526.1)) = true := by decide +kernel

private theorem pass526 : (mixedCheck b526 || distinguishes numericFour b526) = true :=
  by rw [show mixedCheck b526 = true from (numericMixedCheck_eq b526).symm.trans (by decide +kernel : numericMixedCheck b526 = true), Bool.true_or]

def b527 : Bucket := ([595, 130, 251], [[7, 4, 4, 4, 2, 1, 1], [7, 5, 4, 4, 1, 1, 1]])

private theorem hs527 : b527.2.all (fun w => decide (numericShortKey w = b527.1)) = true := by decide +kernel

private theorem pass527 : (mixedCheck b527 || distinguishes numericFour b527) = true :=
  by rw [show mixedCheck b527 = true from (numericMixedCheck_eq b527).symm.trans (by decide +kernel : numericMixedCheck b527 = true), Bool.true_or]

def b528 : Bucket := ([595, 138, 265], [[6, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs528 : b528.2.all (fun w => decide (numericShortKey w = b528.1)) = true := by decide +kernel

private theorem pass528 : (mixedCheck b528 || distinguishes numericFour b528) = true :=
  by rw [show mixedCheck b528 = true from (numericMixedCheck_eq b528).symm.trans (by decide +kernel : numericMixedCheck b528 = true), Bool.true_or]

def b529 : Bucket := ([595, 141, 280], [[8, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs529 : b529.2.all (fun w => decide (numericShortKey w = b529.1)) = true := by decide +kernel

private theorem pass529 : (mixedCheck b529 || distinguishes numericFour b529) = true :=
  by rw [show mixedCheck b529 = true from (numericMixedCheck_eq b529).symm.trans (by decide +kernel : numericMixedCheck b529 = true), Bool.true_or]

def b530 : Bucket := ([595, 145, 283], [[9, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs530 : b530.2.all (fun w => decide (numericShortKey w = b530.1)) = true := by decide +kernel

private theorem pass530 : (mixedCheck b530 || distinguishes numericFour b530) = true :=
  by rw [show mixedCheck b530 = true from (numericMixedCheck_eq b530).symm.trans (by decide +kernel : numericMixedCheck b530 = true), Bool.true_or]

def b531 : Bucket := ([596, 127, 240], [[6, 5, 4, 4, 2, 1, 1]])

private theorem hs531 : b531.2.all (fun w => decide (numericShortKey w = b531.1)) = true := by decide +kernel

private theorem pass531 : (mixedCheck b531 || distinguishes numericFour b531) = true :=
  by rw [show mixedCheck b531 = true from (numericMixedCheck_eq b531).symm.trans (by decide +kernel : numericMixedCheck b531 = true), Bool.true_or]

def b532 : Bucket := ([596, 140, 278], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs532 : b532.2.all (fun w => decide (numericShortKey w = b532.1)) = true := by decide +kernel

private theorem pass532 : (mixedCheck b532 || distinguishes numericFour b532) = true :=
  by rw [show mixedCheck b532 = true from (numericMixedCheck_eq b532).symm.trans (by decide +kernel : numericMixedCheck b532 = true), Bool.true_or]

def b533 : Bucket := ([597, 132, 250], [[6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs533 : b533.2.all (fun w => decide (numericShortKey w = b533.1)) = true := by decide +kernel

private theorem pass533 : (mixedCheck b533 || distinguishes numericFour b533) = true :=
  by rw [show mixedCheck b533 = true from (numericMixedCheck_eq b533).symm.trans (by decide +kernel : numericMixedCheck b533 = true), Bool.true_or]

def b534 : Bucket := ([597, 143, 285], [[8, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs534 : b534.2.all (fun w => decide (numericShortKey w = b534.1)) = true := by decide +kernel

private theorem pass534 : (mixedCheck b534 || distinguishes numericFour b534) = true :=
  by rw [show mixedCheck b534 = true from (numericMixedCheck_eq b534).symm.trans (by decide +kernel : numericMixedCheck b534 = true), Bool.true_or]

def b535 : Bucket := ([598, 139, 262], [[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs535 : b535.2.all (fun w => decide (numericShortKey w = b535.1)) = true := by decide +kernel

private theorem pass535 : (mixedCheck b535 || distinguishes numericFour b535) = true :=
  by rw [show mixedCheck b535 = true from (numericMixedCheck_eq b535).symm.trans (by decide +kernel : numericMixedCheck b535 = true), Bool.true_or]

def b536 : Bucket := ([598, 142, 278], [[8, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs536 : b536.2.all (fun w => decide (numericShortKey w = b536.1)) = true := by decide +kernel

private theorem pass536 : (mixedCheck b536 || distinguishes numericFour b536) = true :=
  by rw [show mixedCheck b536 = true from (numericMixedCheck_eq b536).symm.trans (by decide +kernel : numericMixedCheck b536 = true), Bool.true_or]

def b537 : Bucket := ([598, 144, 286], [[9, 3, 3, 2, 2, 1, 1, 1, 1], [9, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs537 : b537.2.all (fun w => decide (numericShortKey w = b537.1)) = true := by decide +kernel

private theorem pass537 : (mixedCheck b537 || distinguishes numericFour b537) = true :=
  by rw [show mixedCheck b537 = true from (numericMixedCheck_eq b537).symm.trans (by decide +kernel : numericMixedCheck b537 = true), Bool.true_or]

def b538 : Bucket := ([599, 128, 241], [[6, 5, 5, 3, 2, 1, 1]])

private theorem hs538 : b538.2.all (fun w => decide (numericShortKey w = b538.1)) = true := by decide +kernel

private theorem pass538 : (mixedCheck b538 || distinguishes numericFour b538) = true :=
  by rw [show mixedCheck b538 = true from (numericMixedCheck_eq b538).symm.trans (by decide +kernel : numericMixedCheck b538 = true), Bool.true_or]

def b539 : Bucket := ([600, 136, 258], [[7, 7, 3, 2, 1, 1, 1, 1]])

private theorem hs539 : b539.2.all (fun w => decide (numericShortKey w = b539.1)) = true := by decide +kernel

private theorem pass539 : (mixedCheck b539 || distinguishes numericFour b539) = true :=
  by rw [show mixedCheck b539 = true from (numericMixedCheck_eq b539).symm.trans (by decide +kernel : numericMixedCheck b539 = true), Bool.true_or]

def b540 : Bucket := ([602, 131, 252], [[7, 4, 3, 3, 3, 2, 1], [7, 6, 5, 2, 1, 1, 1]])

private theorem hs540 : b540.2.all (fun w => decide (numericShortKey w = b540.1)) = true := by decide +kernel

private theorem pass540 : (mixedCheck b540 || distinguishes numericFour b540) = true :=
  by rw [show mixedCheck b540 = true from (numericMixedCheck_eq b540).symm.trans (by decide +kernel : numericMixedCheck b540 = true), Bool.true_or]

def b541 : Bucket := ([603, 128, 243], [[6, 5, 4, 3, 3, 1, 1]])

private theorem hs541 : b541.2.all (fun w => decide (numericShortKey w = b541.1)) = true := by decide +kernel

private theorem pass541 : (mixedCheck b541 || distinguishes numericFour b541) = true :=
  by rw [show mixedCheck b541 = true from (numericMixedCheck_eq b541).symm.trans (by decide +kernel : numericMixedCheck b541 = true), Bool.true_or]

def b542 : Bucket := ([604, 135, 256], [[6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs542 : b542.2.all (fun w => decide (numericShortKey w = b542.1)) = true := by decide +kernel

private theorem pass542 : (mixedCheck b542 || distinguishes numericFour b542) = true :=
  by rw [show mixedCheck b542 = true from (numericMixedCheck_eq b542).symm.trans (by decide +kernel : numericMixedCheck b542 = true), Bool.true_or]

def b543 : Bucket := ([604, 140, 278], [[7, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs543 : b543.2.all (fun w => decide (numericShortKey w = b543.1)) = true := by decide +kernel

private theorem pass543 : (mixedCheck b543 || distinguishes numericFour b543) = true :=
  by rw [show mixedCheck b543 = true from (numericMixedCheck_eq b543).symm.trans (by decide +kernel : numericMixedCheck b543 = true), Bool.true_or]

def b544 : Bucket := ([605, 133, 259], [[6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs544 : b544.2.all (fun w => decide (numericShortKey w = b544.1)) = true := by decide +kernel

private theorem pass544 : (mixedCheck b544 || distinguishes numericFour b544) = true :=
  by rw [show mixedCheck b544 = true from (numericMixedCheck_eq b544).symm.trans (by decide +kernel : numericMixedCheck b544 = true), Bool.true_or]

def b545 : Bucket := ([606, 131, 255], [[7, 4, 4, 3, 3, 1, 1], [7, 5, 5, 3, 1, 1, 1]])

private theorem hs545 : b545.2.all (fun w => decide (numericShortKey w = b545.1)) = true := by decide +kernel

private theorem pass545 : (mixedCheck b545 || distinguishes numericFour b545) = true :=
  by rw [show mixedCheck b545 = true from (numericMixedCheck_eq b545).symm.trans (by decide +kernel : numericMixedCheck b545 = true), Bool.true_or]

def b546 : Bucket := ([607, 133, 253], [[6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs546 : b546.2.all (fun w => decide (numericShortKey w = b546.1)) = true := by decide +kernel

private theorem pass546 : (mixedCheck b546 || distinguishes numericFour b546) = true :=
  by rw [show mixedCheck b546 = true from (numericMixedCheck_eq b546).symm.trans (by decide +kernel : numericMixedCheck b546 = true), Bool.true_or]

def b547 : Bucket := ([607, 138, 263], [[6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs547 : b547.2.all (fun w => decide (numericShortKey w = b547.1)) = true := by decide +kernel

private theorem pass547 : (mixedCheck b547 || distinguishes numericFour b547) = true :=
  by rw [show mixedCheck b547 = true from (numericMixedCheck_eq b547).symm.trans (by decide +kernel : numericMixedCheck b547 = true), Bool.true_or]

def b548 : Bucket := ([608, 130, 252], [[6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs548 : b548.2.all (fun w => decide (numericShortKey w = b548.1)) = true := by decide +kernel

private theorem pass548 : (mixedCheck b548 || distinguishes numericFour b548) = true :=
  by rw [show mixedCheck b548 = true from (numericMixedCheck_eq b548).symm.trans (by decide +kernel : numericMixedCheck b548 = true), Bool.true_or]

def b549 : Bucket := ([608, 134, 254], [[7, 5, 3, 2, 2, 2, 2], [7, 7, 3, 2, 2, 1, 1]])

private theorem hs549 : b549.2.all (fun w => decide (numericShortKey w = b549.1)) = true := by decide +kernel

private theorem pass549 : (mixedCheck b549 || distinguishes numericFour b549) = true :=
  by rw [show mixedCheck b549 = true from (numericMixedCheck_eq b549).symm.trans (by decide +kernel : numericMixedCheck b549 = true), Bool.true_or]

def b550 : Bucket := ([609, 132, 256], [[6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs550 : b550.2.all (fun w => decide (numericShortKey w = b550.1)) = true := by decide +kernel

private theorem pass550 : (mixedCheck b550 || distinguishes numericFour b550) = true :=
  by rw [show mixedCheck b550 = true from (numericMixedCheck_eq b550).symm.trans (by decide +kernel : numericMixedCheck b550 = true), Bool.true_or]

def b551 : Bucket := ([609, 144, 285], [[8, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs551 : b551.2.all (fun w => decide (numericShortKey w = b551.1)) = true := by decide +kernel

private theorem pass551 : (mixedCheck b551 || distinguishes numericFour b551) = true :=
  by rw [show mixedCheck b551 = true from (numericMixedCheck_eq b551).symm.trans (by decide +kernel : numericMixedCheck b551 = true), Bool.true_or]

def b552 : Bucket := ([611, 131, 253], [[6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs552 : b552.2.all (fun w => decide (numericShortKey w = b552.1)) = true := by decide +kernel

private theorem pass552 : (mixedCheck b552 || distinguishes numericFour b552) = true :=
  by rw [show mixedCheck b552 = true from (numericMixedCheck_eq b552).symm.trans (by decide +kernel : numericMixedCheck b552 = true), Bool.true_or]

def b553 : Bucket := ([611, 142, 283], [[7, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs553 : b553.2.all (fun w => decide (numericShortKey w = b553.1)) = true := by decide +kernel

private theorem pass553 : (mixedCheck b553 || distinguishes numericFour b553) = true :=
  by rw [show mixedCheck b553 = true from (numericMixedCheck_eq b553).symm.trans (by decide +kernel : numericMixedCheck b553 = true), Bool.true_or]

def b554 : Bucket := ([613, 142, 285], [[8, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs554 : b554.2.all (fun w => decide (numericShortKey w = b554.1)) = true := by decide +kernel

private theorem pass554 : (mixedCheck b554 || distinguishes numericFour b554) = true :=
  by rw [show mixedCheck b554 = true from (numericMixedCheck_eq b554).symm.trans (by decide +kernel : numericMixedCheck b554 = true), Bool.true_or]

def b555 : Bucket := ([615, 136, 265], [[6, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs555 : b555.2.all (fun w => decide (numericShortKey w = b555.1)) = true := by decide +kernel

private theorem pass555 : (mixedCheck b555 || distinguishes numericFour b555) = true :=
  by rw [show mixedCheck b555 = true from (numericMixedCheck_eq b555).symm.trans (by decide +kernel : numericMixedCheck b555 = true), Bool.true_or]

def b556 : Bucket := ([615, 141, 282], [[8, 5, 2, 2, 2, 2, 1, 1], [8, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs556 : b556.2.all (fun w => decide (numericShortKey w = b556.1)) = true := by decide +kernel

private theorem pass556 : (mixedCheck b556 || distinguishes numericFour b556) = true :=
  by rw [show mixedCheck b556 = true from (numericMixedCheck_eq b556).symm.trans (by decide +kernel : numericMixedCheck b556 = true), Bool.true_or]

def b557 : Bucket := ([617, 131, 251], [[6, 6, 4, 3, 2, 1, 1]])

private theorem hs557 : b557.2.all (fun w => decide (numericShortKey w = b557.1)) = true := by decide +kernel

private theorem pass557 : (mixedCheck b557 || distinguishes numericFour b557) = true :=
  by rw [show mixedCheck b557 = true from (numericMixedCheck_eq b557).symm.trans (by decide +kernel : numericMixedCheck b557 = true), Bool.true_or]

def b558 : Bucket := ([619, 135, 262], [[6, 6, 3, 3, 2, 1, 1, 1], [6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs558 : b558.2.all (fun w => decide (numericShortKey w = b558.1)) = true := by decide +kernel

private theorem pass558 : (mixedCheck b558 || distinguishes numericFour b558) = true :=
  by rw [show distinguishes numericFour b558 = true by decide +kernel, Bool.or_true]

def b559 : Bucket := ([621, 144, 291], [[8, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs559 : b559.2.all (fun w => decide (numericShortKey w = b559.1)) = true := by decide +kernel

private theorem pass559 : (mixedCheck b559 || distinguishes numericFour b559) = true :=
  by rw [show mixedCheck b559 = true from (numericMixedCheck_eq b559).symm.trans (by decide +kernel : numericMixedCheck b559 = true), Bool.true_or]

def b560 : Bucket := ([623, 135, 265], [[7, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs560 : b560.2.all (fun w => decide (numericShortKey w = b560.1)) = true := by decide +kernel

private theorem pass560 : (mixedCheck b560 || distinguishes numericFour b560) = true :=
  by rw [show mixedCheck b560 = true from (numericMixedCheck_eq b560).symm.trans (by decide +kernel : numericMixedCheck b560 = true), Bool.true_or]

def b561 : Bucket := ([625, 138, 268], [[6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs561 : b561.2.all (fun w => decide (numericShortKey w = b561.1)) = true := by decide +kernel

private theorem pass561 : (mixedCheck b561 || distinguishes numericFour b561) = true :=
  by rw [show mixedCheck b561 = true from (numericMixedCheck_eq b561).symm.trans (by decide +kernel : numericMixedCheck b561 = true), Bool.true_or]

def b562 : Bucket := ([626, 134, 264], [[6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs562 : b562.2.all (fun w => decide (numericShortKey w = b562.1)) = true := by decide +kernel

private theorem pass562 : (mixedCheck b562 || distinguishes numericFour b562) = true :=
  by rw [show mixedCheck b562 = true from (numericMixedCheck_eq b562).symm.trans (by decide +kernel : numericMixedCheck b562 = true), Bool.true_or]

def b563 : Bucket := ([626, 139, 280], [[7, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs563 : b563.2.all (fun w => decide (numericShortKey w = b563.1)) = true := by decide +kernel

private theorem pass563 : (mixedCheck b563 || distinguishes numericFour b563) = true :=
  by rw [show mixedCheck b563 = true from (numericMixedCheck_eq b563).symm.trans (by decide +kernel : numericMixedCheck b563 = true), Bool.true_or]

def b564 : Bucket := ([626, 141, 280], [[7, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs564 : b564.2.all (fun w => decide (numericShortKey w = b564.1)) = true := by decide +kernel

private theorem pass564 : (mixedCheck b564 || distinguishes numericFour b564) = true :=
  by rw [show mixedCheck b564 = true from (numericMixedCheck_eq b564).symm.trans (by decide +kernel : numericMixedCheck b564 = true), Bool.true_or]

def b565 : Bucket := ([628, 145, 294], [[9, 4, 2, 2, 2, 1, 1, 1, 1], [9, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs565 : b565.2.all (fun w => decide (numericShortKey w = b565.1)) = true := by decide +kernel

private theorem pass565 : (mixedCheck b565 || distinguishes numericFour b565) = true :=
  by rw [show mixedCheck b565 = true from (numericMixedCheck_eq b565).symm.trans (by decide +kernel : numericMixedCheck b565 = true), Bool.true_or]

def b566 : Bucket := ([629, 141, 283], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs566 : b566.2.all (fun w => decide (numericShortKey w = b566.1)) = true := by decide +kernel

private theorem pass566 : (mixedCheck b566 || distinguishes numericFour b566) = true :=
  by rw [show mixedCheck b566 = true from (numericMixedCheck_eq b566).symm.trans (by decide +kernel : numericMixedCheck b566 = true), Bool.true_or]

def b567 : Bucket := ([631, 138, 273], [[6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs567 : b567.2.all (fun w => decide (numericShortKey w = b567.1)) = true := by decide +kernel

private theorem pass567 : (mixedCheck b567 || distinguishes numericFour b567) = true :=
  by rw [show mixedCheck b567 = true from (numericMixedCheck_eq b567).symm.trans (by decide +kernel : numericMixedCheck b567 = true), Bool.true_or]

def b568 : Bucket := ([635, 136, 271], [[6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs568 : b568.2.all (fun w => decide (numericShortKey w = b568.1)) = true := by decide +kernel

private theorem pass568 : (mixedCheck b568 || distinguishes numericFour b568) = true :=
  by rw [show mixedCheck b568 = true from (numericMixedCheck_eq b568).symm.trans (by decide +kernel : numericMixedCheck b568 = true), Bool.true_or]

def b569 : Bucket := ([636, 142, 282], [[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs569 : b569.2.all (fun w => decide (numericShortKey w = b569.1)) = true := by decide +kernel

private theorem pass569 : (mixedCheck b569 || distinguishes numericFour b569) = true :=
  by rw [show mixedCheck b569 = true from (numericMixedCheck_eq b569).symm.trans (by decide +kernel : numericMixedCheck b569 = true), Bool.true_or]

def b570 : Bucket := ([638, 133, 263], [[7, 5, 3, 3, 3, 1, 1], [7, 5, 5, 2, 2, 1, 1]])

private theorem hs570 : b570.2.all (fun w => decide (numericShortKey w = b570.1)) = true := by decide +kernel

private theorem pass570 : (mixedCheck b570 || distinguishes numericFour b570) = true :=
  by rw [show mixedCheck b570 = true from (numericMixedCheck_eq b570).symm.trans (by decide +kernel : numericMixedCheck b570 = true), Bool.true_or]

def b571 : Bucket := ([639, 135, 271], [[7, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs571 : b571.2.all (fun w => decide (numericShortKey w = b571.1)) = true := by decide +kernel

private theorem pass571 : (mixedCheck b571 || distinguishes numericFour b571) = true :=
  by rw [show mixedCheck b571 = true from (numericMixedCheck_eq b571).symm.trans (by decide +kernel : numericMixedCheck b571 = true), Bool.true_or]

def b572 : Bucket := ([641, 138, 277], [[7, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs572 : b572.2.all (fun w => decide (numericShortKey w = b572.1)) = true := by decide +kernel

private theorem pass572 : (mixedCheck b572 || distinguishes numericFour b572) = true :=
  by rw [show mixedCheck b572 = true from (numericMixedCheck_eq b572).symm.trans (by decide +kernel : numericMixedCheck b572 = true), Bool.true_or]

def b573 : Bucket := ([642, 136, 270], [[7, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs573 : b573.2.all (fun w => decide (numericShortKey w = b573.1)) = true := by decide +kernel

private theorem pass573 : (mixedCheck b573 || distinguishes numericFour b573) = true :=
  by rw [show mixedCheck b573 = true from (numericMixedCheck_eq b573).symm.trans (by decide +kernel : numericMixedCheck b573 = true), Bool.true_or]

def b574 : Bucket := ([643, 139, 277], [[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs574 : b574.2.all (fun w => decide (numericShortKey w = b574.1)) = true := by decide +kernel

private theorem pass574 : (mixedCheck b574 || distinguishes numericFour b574) = true :=
  by rw [show mixedCheck b574 = true from (numericMixedCheck_eq b574).symm.trans (by decide +kernel : numericMixedCheck b574 = true), Bool.true_or]

def b575 : Bucket := ([645, 131, 255], [[6, 5, 4, 3, 2, 2, 1]])

private theorem hs575 : b575.2.all (fun w => decide (numericShortKey w = b575.1)) = true := by decide +kernel

private theorem pass575 : (mixedCheck b575 || distinguishes numericFour b575) = true :=
  by rw [show mixedCheck b575 = true from (numericMixedCheck_eq b575).symm.trans (by decide +kernel : numericMixedCheck b575 = true), Bool.true_or]

def b576 : Bucket := ([645, 140, 288], [[8, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs576 : b576.2.all (fun w => decide (numericShortKey w = b576.1)) = true := by decide +kernel

private theorem pass576 : (mixedCheck b576 || distinguishes numericFour b576) = true :=
  by rw [show mixedCheck b576 = true from (numericMixedCheck_eq b576).symm.trans (by decide +kernel : numericMixedCheck b576 = true), Bool.true_or]

def b577 : Bucket := ([645, 144, 297], [[8, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs577 : b577.2.all (fun w => decide (numericShortKey w = b577.1)) = true := by decide +kernel

private theorem pass577 : (mixedCheck b577 || distinguishes numericFour b577) = true :=
  by rw [show mixedCheck b577 = true from (numericMixedCheck_eq b577).symm.trans (by decide +kernel : numericMixedCheck b577 = true), Bool.true_or]

def b578 : Bucket := ([646, 136, 266], [[7, 6, 3, 2, 2, 2, 1]])

private theorem hs578 : b578.2.all (fun w => decide (numericShortKey w = b578.1)) = true := by decide +kernel

private theorem pass578 : (mixedCheck b578 || distinguishes numericFour b578) = true :=
  by rw [show mixedCheck b578 = true from (numericMixedCheck_eq b578).symm.trans (by decide +kernel : numericMixedCheck b578 = true), Bool.true_or]

def b579 : Bucket := ([649, 133, 265], [[6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs579 : b579.2.all (fun w => decide (numericShortKey w = b579.1)) = true := by decide +kernel

private theorem pass579 : (mixedCheck b579 || distinguishes numericFour b579) = true :=
  by rw [show mixedCheck b579 = true from (numericMixedCheck_eq b579).symm.trans (by decide +kernel : numericMixedCheck b579 = true), Bool.true_or]

def b580 : Bucket := ([649, 134, 268], [[7, 4, 4, 3, 2, 2, 1], [7, 6, 4, 3, 1, 1, 1]])

private theorem hs580 : b580.2.all (fun w => decide (numericShortKey w = b580.1)) = true := by decide +kernel

private theorem pass580 : (mixedCheck b580 || distinguishes numericFour b580) = true :=
  by rw [show mixedCheck b580 = true from (numericMixedCheck_eq b580).symm.trans (by decide +kernel : numericMixedCheck b580 = true), Bool.true_or]

def b581 : Bucket := ([651, 135, 268], [[6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs581 : b581.2.all (fun w => decide (numericShortKey w = b581.1)) = true := by decide +kernel

private theorem pass581 : (mixedCheck b581 || distinguishes numericFour b581) = true :=
  by rw [show mixedCheck b581 = true from (numericMixedCheck_eq b581).symm.trans (by decide +kernel : numericMixedCheck b581 = true), Bool.true_or]

def b582 : Bucket := ([657, 136, 274], [[6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs582 : b582.2.all (fun w => decide (numericShortKey w = b582.1)) = true := by decide +kernel

private theorem pass582 : (mixedCheck b582 || distinguishes numericFour b582) = true :=
  by rw [show mixedCheck b582 = true from (numericMixedCheck_eq b582).symm.trans (by decide +kernel : numericMixedCheck b582 = true), Bool.true_or]

def b583 : Bucket := ([659, 138, 279], [[6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs583 : b583.2.all (fun w => decide (numericShortKey w = b583.1)) = true := by decide +kernel

private theorem pass583 : (mixedCheck b583 || distinguishes numericFour b583) = true :=
  by rw [show mixedCheck b583 = true from (numericMixedCheck_eq b583).symm.trans (by decide +kernel : numericMixedCheck b583 = true), Bool.true_or]

def b584 : Bucket := ([659, 143, 295], [[8, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs584 : b584.2.all (fun w => decide (numericShortKey w = b584.1)) = true := by decide +kernel

private theorem pass584 : (mixedCheck b584 || distinguishes numericFour b584) = true :=
  by rw [show mixedCheck b584 = true from (numericMixedCheck_eq b584).symm.trans (by decide +kernel : numericMixedCheck b584 = true), Bool.true_or]

def b585 : Bucket := ([660, 143, 296], [[8, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs585 : b585.2.all (fun w => decide (numericShortKey w = b585.1)) = true := by decide +kernel

private theorem pass585 : (mixedCheck b585 || distinguishes numericFour b585) = true :=
  by rw [show mixedCheck b585 = true from (numericMixedCheck_eq b585).symm.trans (by decide +kernel : numericMixedCheck b585 = true), Bool.true_or]

def b586 : Bucket := ([663, 138, 281], [[6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs586 : b586.2.all (fun w => decide (numericShortKey w = b586.1)) = true := by decide +kernel

private theorem pass586 : (mixedCheck b586 || distinguishes numericFour b586) = true :=
  by rw [show mixedCheck b586 = true from (numericMixedCheck_eq b586).symm.trans (by decide +kernel : numericMixedCheck b586 = true), Bool.true_or]

def b587 : Bucket := ([666, 138, 283], [[7, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs587 : b587.2.all (fun w => decide (numericShortKey w = b587.1)) = true := by decide +kernel

private theorem pass587 : (mixedCheck b587 || distinguishes numericFour b587) = true :=
  by rw [show mixedCheck b587 = true from (numericMixedCheck_eq b587).symm.trans (by decide +kernel : numericMixedCheck b587 = true), Bool.true_or]

def b588 : Bucket := ([666, 141, 284], [[7, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs588 : b588.2.all (fun w => decide (numericShortKey w = b588.1)) = true := by decide +kernel

private theorem pass588 : (mixedCheck b588 || distinguishes numericFour b588) = true :=
  by rw [show mixedCheck b588 = true from (numericMixedCheck_eq b588).symm.trans (by decide +kernel : numericMixedCheck b588 = true), Bool.true_or]

def b589 : Bucket := ([669, 135, 272], [[6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs589 : b589.2.all (fun w => decide (numericShortKey w = b589.1)) = true := by decide +kernel

private theorem pass589 : (mixedCheck b589 || distinguishes numericFour b589) = true :=
  by rw [show mixedCheck b589 = true from (numericMixedCheck_eq b589).symm.trans (by decide +kernel : numericMixedCheck b589 = true), Bool.true_or]

def b590 : Bucket := ([670, 138, 280], [[7, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs590 : b590.2.all (fun w => decide (numericShortKey w = b590.1)) = true := by decide +kernel

private theorem pass590 : (mixedCheck b590 || distinguishes numericFour b590) = true :=
  by rw [show mixedCheck b590 = true from (numericMixedCheck_eq b590).symm.trans (by decide +kernel : numericMixedCheck b590 = true), Bool.true_or]

def b591 : Bucket := ([670, 140, 283], [[6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs591 : b591.2.all (fun w => decide (numericShortKey w = b591.1)) = true := by decide +kernel

private theorem pass591 : (mixedCheck b591 || distinguishes numericFour b591) = true :=
  by rw [show mixedCheck b591 = true from (numericMixedCheck_eq b591).symm.trans (by decide +kernel : numericMixedCheck b591 = true), Bool.true_or]

def b592 : Bucket := ([670, 141, 291], [[7, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs592 : b592.2.all (fun w => decide (numericShortKey w = b592.1)) = true := by decide +kernel

private theorem pass592 : (mixedCheck b592 || distinguishes numericFour b592) = true :=
  by rw [show mixedCheck b592 = true from (numericMixedCheck_eq b592).symm.trans (by decide +kernel : numericMixedCheck b592 = true), Bool.true_or]

def b593 : Bucket := ([671, 138, 279], [[6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs593 : b593.2.all (fun w => decide (numericShortKey w = b593.1)) = true := by decide +kernel

private theorem pass593 : (mixedCheck b593 || distinguishes numericFour b593) = true :=
  by rw [show mixedCheck b593 = true from (numericMixedCheck_eq b593).symm.trans (by decide +kernel : numericMixedCheck b593 = true), Bool.true_or]

def b594 : Bucket := ([673, 138, 280], [[6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs594 : b594.2.all (fun w => decide (numericShortKey w = b594.1)) = true := by decide +kernel

private theorem pass594 : (mixedCheck b594 || distinguishes numericFour b594) = true :=
  by rw [show mixedCheck b594 = true from (numericMixedCheck_eq b594).symm.trans (by decide +kernel : numericMixedCheck b594 = true), Bool.true_or]

def b595 : Bucket := ([674, 136, 278], [[6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs595 : b595.2.all (fun w => decide (numericShortKey w = b595.1)) = true := by decide +kernel

private theorem pass595 : (mixedCheck b595 || distinguishes numericFour b595) = true :=
  by rw [show mixedCheck b595 = true from (numericMixedCheck_eq b595).symm.trans (by decide +kernel : numericMixedCheck b595 = true), Bool.true_or]

def b596 : Bucket := ([676, 136, 275], [[7, 5, 4, 2, 2, 2, 1], [7, 6, 3, 3, 2, 1, 1]])

private theorem hs596 : b596.2.all (fun w => decide (numericShortKey w = b596.1)) = true := by decide +kernel

private theorem pass596 : (mixedCheck b596 || distinguishes numericFour b596) = true :=
  by rw [show mixedCheck b596 = true from (numericMixedCheck_eq b596).symm.trans (by decide +kernel : numericMixedCheck b596 = true), Bool.true_or]

def b597 : Bucket := ([678, 145, 300], [[8, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs597 : b597.2.all (fun w => decide (numericShortKey w = b597.1)) = true := by decide +kernel

private theorem pass597 : (mixedCheck b597 || distinguishes numericFour b597) = true :=
  by rw [show mixedCheck b597 = true from (numericMixedCheck_eq b597).symm.trans (by decide +kernel : numericMixedCheck b597 = true), Bool.true_or]

def b598 : Bucket := ([680, 138, 282], [[6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs598 : b598.2.all (fun w => decide (numericShortKey w = b598.1)) = true := by decide +kernel

private theorem pass598 : (mixedCheck b598 || distinguishes numericFour b598) = true :=
  by rw [show mixedCheck b598 = true from (numericMixedCheck_eq b598).symm.trans (by decide +kernel : numericMixedCheck b598 = true), Bool.true_or]

def b599 : Bucket := ([683, 143, 293], [[7, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs599 : b599.2.all (fun w => decide (numericShortKey w = b599.1)) = true := by decide +kernel

private theorem pass599 : (mixedCheck b599 || distinguishes numericFour b599) = true :=
  by rw [show mixedCheck b599 = true from (numericMixedCheck_eq b599).symm.trans (by decide +kernel : numericMixedCheck b599 = true), Bool.true_or]

def b600 : Bucket := ([685, 138, 286], [[7, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs600 : b600.2.all (fun w => decide (numericShortKey w = b600.1)) = true := by decide +kernel

private theorem pass600 : (mixedCheck b600 || distinguishes numericFour b600) = true :=
  by rw [show mixedCheck b600 = true from (numericMixedCheck_eq b600).symm.trans (by decide +kernel : numericMixedCheck b600 = true), Bool.true_or]

def b601 : Bucket := ([686, 136, 277], [[7, 5, 3, 3, 2, 2, 1], [7, 6, 4, 2, 2, 1, 1]])

private theorem hs601 : b601.2.all (fun w => decide (numericShortKey w = b601.1)) = true := by decide +kernel

private theorem pass601 : (mixedCheck b601 || distinguishes numericFour b601) = true :=
  by rw [show mixedCheck b601 = true from (numericMixedCheck_eq b601).symm.trans (by decide +kernel : numericMixedCheck b601 = true), Bool.true_or]

def b602 : Bucket := ([688, 141, 295], [[7, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs602 : b602.2.all (fun w => decide (numericShortKey w = b602.1)) = true := by decide +kernel

private theorem pass602 : (mixedCheck b602 || distinguishes numericFour b602) = true :=
  by rw [show mixedCheck b602 = true from (numericMixedCheck_eq b602).symm.trans (by decide +kernel : numericMixedCheck b602 = true), Bool.true_or]

def b603 : Bucket := ([689, 141, 291], [[7, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs603 : b603.2.all (fun w => decide (numericShortKey w = b603.1)) = true := by decide +kernel

private theorem pass603 : (mixedCheck b603 || distinguishes numericFour b603) = true :=
  by rw [show mixedCheck b603 = true from (numericMixedCheck_eq b603).symm.trans (by decide +kernel : numericMixedCheck b603 = true), Bool.true_or]

def b604 : Bucket := ([692, 146, 306], [[9, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs604 : b604.2.all (fun w => decide (numericShortKey w = b604.1)) = true := by decide +kernel

private theorem pass604 : (mixedCheck b604 || distinguishes numericFour b604) = true :=
  by rw [show mixedCheck b604 = true from (numericMixedCheck_eq b604).symm.trans (by decide +kernel : numericMixedCheck b604 = true), Bool.true_or]

def b605 : Bucket := ([693, 135, 275], [[6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs605 : b605.2.all (fun w => decide (numericShortKey w = b605.1)) = true := by decide +kernel

private theorem pass605 : (mixedCheck b605 || distinguishes numericFour b605) = true :=
  by rw [show mixedCheck b605 = true from (numericMixedCheck_eq b605).symm.trans (by decide +kernel : numericMixedCheck b605 = true), Bool.true_or]

def b606 : Bucket := ([699, 138, 289], [[7, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs606 : b606.2.all (fun w => decide (numericShortKey w = b606.1)) = true := by decide +kernel

private theorem pass606 : (mixedCheck b606 || distinguishes numericFour b606) = true :=
  by rw [show mixedCheck b606 = true from (numericMixedCheck_eq b606).symm.trans (by decide +kernel : numericMixedCheck b606 = true), Bool.true_or]

def b607 : Bucket := ([701, 142, 301], [[8, 4, 4, 2, 2, 1, 1, 1], [8, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs607 : b607.2.all (fun w => decide (numericShortKey w = b607.1)) = true := by decide +kernel

private theorem pass607 : (mixedCheck b607 || distinguishes numericFour b607) = true :=
  by rw [show mixedCheck b607 = true from (numericMixedCheck_eq b607).symm.trans (by decide +kernel : numericMixedCheck b607 = true), Bool.true_or]

def b608 : Bucket := ([702, 138, 288], [[7, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs608 : b608.2.all (fun w => decide (numericShortKey w = b608.1)) = true := by decide +kernel

private theorem pass608 : (mixedCheck b608 || distinguishes numericFour b608) = true :=
  by rw [show mixedCheck b608 = true from (numericMixedCheck_eq b608).symm.trans (by decide +kernel : numericMixedCheck b608 = true), Bool.true_or]

def b609 : Bucket := ([707, 140, 290], [[7, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs609 : b609.2.all (fun w => decide (numericShortKey w = b609.1)) = true := by decide +kernel

private theorem pass609 : (mixedCheck b609 || distinguishes numericFour b609) = true :=
  by rw [show mixedCheck b609 = true from (numericMixedCheck_eq b609).symm.trans (by decide +kernel : numericMixedCheck b609 = true), Bool.true_or]

def b610 : Bucket := ([710, 143, 302], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs610 : b610.2.all (fun w => decide (numericShortKey w = b610.1)) = true := by decide +kernel

private theorem pass610 : (mixedCheck b610 || distinguishes numericFour b610) = true :=
  by rw [show mixedCheck b610 = true from (numericMixedCheck_eq b610).symm.trans (by decide +kernel : numericMixedCheck b610 = true), Bool.true_or]

def b611 : Bucket := ([712, 141, 298], [[7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs611 : b611.2.all (fun w => decide (numericShortKey w = b611.1)) = true := by decide +kernel

private theorem pass611 : (mixedCheck b611 || distinguishes numericFour b611) = true :=
  by rw [show mixedCheck b611 = true from (numericMixedCheck_eq b611).symm.trans (by decide +kernel : numericMixedCheck b611 = true), Bool.true_or]

def b612 : Bucket := ([713, 142, 299], [[8, 4, 3, 2, 2, 2, 1, 1], [8, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs612 : b612.2.all (fun w => decide (numericShortKey w = b612.1)) = true := by decide +kernel

private theorem pass612 : (mixedCheck b612 || distinguishes numericFour b612) = true :=
  by rw [show mixedCheck b612 = true from (numericMixedCheck_eq b612).symm.trans (by decide +kernel : numericMixedCheck b612 = true), Bool.true_or]

def b613 : Bucket := ([715, 141, 299], [[7, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs613 : b613.2.all (fun w => decide (numericShortKey w = b613.1)) = true := by decide +kernel

private theorem pass613 : (mixedCheck b613 || distinguishes numericFour b613) = true :=
  by rw [show mixedCheck b613 = true from (numericMixedCheck_eq b613).symm.trans (by decide +kernel : numericMixedCheck b613 = true), Bool.true_or]

def b614 : Bucket := ([723, 140, 294], [[7, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs614 : b614.2.all (fun w => decide (numericShortKey w = b614.1)) = true := by decide +kernel

private theorem pass614 : (mixedCheck b614 || distinguishes numericFour b614) = true :=
  by rw [show mixedCheck b614 = true from (numericMixedCheck_eq b614).symm.trans (by decide +kernel : numericMixedCheck b614 = true), Bool.true_or]

def b615 : Bucket := ([725, 142, 303], [[8, 4, 3, 3, 2, 1, 1, 1], [8, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs615 : b615.2.all (fun w => decide (numericShortKey w = b615.1)) = true := by decide +kernel

private theorem pass615 : (mixedCheck b615 || distinguishes numericFour b615) = true :=
  by rw [show mixedCheck b615 = true from (numericMixedCheck_eq b615).symm.trans (by decide +kernel : numericMixedCheck b615 = true), Bool.true_or]

def b616 : Bucket := ([730, 145, 310], [[8, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs616 : b616.2.all (fun w => decide (numericShortKey w = b616.1)) = true := by decide +kernel

private theorem pass616 : (mixedCheck b616 || distinguishes numericFour b616) = true :=
  by rw [show mixedCheck b616 = true from (numericMixedCheck_eq b616).symm.trans (by decide +kernel : numericMixedCheck b616 = true), Bool.true_or]

def b617 : Bucket := ([735, 136, 285], [[7, 5, 4, 3, 2, 1, 1]])

private theorem hs617 : b617.2.all (fun w => decide (numericShortKey w = b617.1)) = true := by decide +kernel

private theorem pass617 : (mixedCheck b617 || distinguishes numericFour b617) = true :=
  by rw [show mixedCheck b617 = true from (numericMixedCheck_eq b617).symm.trans (by decide +kernel : numericMixedCheck b617 = true), Bool.true_or]

def b618 : Bucket := ([738, 140, 298], [[7, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs618 : b618.2.all (fun w => decide (numericShortKey w = b618.1)) = true := by decide +kernel

private theorem pass618 : (mixedCheck b618 || distinguishes numericFour b618) = true :=
  by rw [show mixedCheck b618 = true from (numericMixedCheck_eq b618).symm.trans (by decide +kernel : numericMixedCheck b618 = true), Bool.true_or]

def b619 : Bucket := ([739, 145, 313], [[8, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs619 : b619.2.all (fun w => decide (numericShortKey w = b619.1)) = true := by decide +kernel

private theorem pass619 : (mixedCheck b619 || distinguishes numericFour b619) = true :=
  by rw [show mixedCheck b619 = true from (numericMixedCheck_eq b619).symm.trans (by decide +kernel : numericMixedCheck b619 = true), Bool.true_or]

def b620 : Bucket := ([741, 140, 299], [[7, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs620 : b620.2.all (fun w => decide (numericShortKey w = b620.1)) = true := by decide +kernel

private theorem pass620 : (mixedCheck b620 || distinguishes numericFour b620) = true :=
  by rw [show mixedCheck b620 = true from (numericMixedCheck_eq b620).symm.trans (by decide +kernel : numericMixedCheck b620 = true), Bool.true_or]

def b621 : Bucket := ([748, 143, 307], [[7, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs621 : b621.2.all (fun w => decide (numericShortKey w = b621.1)) = true := by decide +kernel

private theorem pass621 : (mixedCheck b621 || distinguishes numericFour b621) = true :=
  by rw [show mixedCheck b621 = true from (numericMixedCheck_eq b621).symm.trans (by decide +kernel : numericMixedCheck b621 = true), Bool.true_or]

def b622 : Bucket := ([774, 144, 315], [[8, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs622 : b622.2.all (fun w => decide (numericShortKey w = b622.1)) = true := by decide +kernel

private theorem pass622 : (mixedCheck b622 || distinguishes numericFour b622) = true :=
  by rw [show mixedCheck b622 = true from (numericMixedCheck_eq b622).symm.trans (by decide +kernel : numericMixedCheck b622 = true), Bool.true_or]

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255, b256, b257, b258, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279, b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319, b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339, b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359, b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379, b380, b381, b382, b383, b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398, b399, b400, b401, b402, b403, b404, b405, b406, b407, b408, b409, b410, b411, b412, b413, b414, b415, b416, b417, b418, b419, b420, b421, b422, b423, b424, b425, b426, b427, b428, b429, b430, b431, b432, b433, b434, b435, b436, b437, b438, b439, b440, b441, b442, b443, b444, b445, b446, b447, b448, b449, b450, b451, b452, b453, b454, b455, b456, b457, b458, b459, b460, b461, b462, b463, b464, b465, b466, b467, b468, b469, b470, b471, b472, b473, b474, b475, b476, b477, b478, b479, b480, b481, b482, b483, b484, b485, b486, b487, b488, b489, b490, b491, b492, b493, b494, b495, b496, b497, b498, b499, b500, b501, b502, b503, b504, b505, b506, b507, b508, b509, b510, b511, b512, b513, b514, b515, b516, b517, b518, b519, b520, b521, b522, b523, b524, b525, b526, b527, b528, b529, b530, b531, b532, b533, b534, b535, b536, b537, b538, b539, b540, b541, b542, b543, b544, b545, b546, b547, b548, b549, b550, b551, b552, b553, b554, b555, b556, b557, b558, b559, b560, b561, b562, b563, b564, b565, b566, b567, b568, b569, b570, b571, b572, b573, b574, b575, b576, b577, b578, b579, b580, b581, b582, b583, b584, b585, b586, b587, b588, b589, b590, b591, b592, b593, b594, b595, b596, b597, b598, b599, b600, b601, b602, b603, b604, b605, b606, b607, b608, b609, b610, b611, b612, b613, b614, b615, b616, b617, b618, b619, b620, b621, b622]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 23).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericFour g) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264, pass265, pass266, pass267, pass268, pass269, pass270, pass271, pass272, pass273, pass274, pass275, pass276, pass277, pass278, pass279, pass280, pass281, pass282, pass283, pass284, pass285, pass286, pass287, pass288, pass289, pass290, pass291, pass292, pass293, pass294, pass295, pass296, pass297, pass298, pass299, pass300, pass301, pass302, pass303, pass304, pass305, pass306, pass307, pass308, pass309, pass310, pass311, pass312, pass313, pass314, pass315, pass316, pass317, pass318, pass319, pass320, pass321, pass322, pass323, pass324, pass325, pass326, pass327, pass328, pass329, pass330, pass331, pass332, pass333, pass334, pass335, pass336, pass337, pass338, pass339, pass340, pass341, pass342, pass343, pass344, pass345, pass346, pass347, pass348, pass349, pass350, pass351, pass352, pass353, pass354, pass355, pass356, pass357, pass358, pass359, pass360, pass361, pass362, pass363, pass364, pass365, pass366, pass367, pass368, pass369, pass370, pass371, pass372, pass373, pass374, pass375, pass376, pass377, pass378, pass379, pass380, pass381, pass382, pass383, pass384, pass385, pass386, pass387, pass388, pass389, pass390, pass391, pass392, pass393, pass394, pass395, pass396, pass397, pass398, pass399, pass400, pass401, pass402, pass403, pass404, pass405, pass406, pass407, pass408, pass409, pass410, pass411, pass412, pass413, pass414, pass415, pass416, pass417, pass418, pass419, pass420, pass421, pass422, pass423, pass424, pass425, pass426, pass427, pass428, pass429, pass430, pass431, pass432, pass433, pass434, pass435, pass436, pass437, pass438, pass439, pass440, pass441, pass442, pass443, pass444, pass445, pass446, pass447, pass448, pass449, pass450, pass451, pass452, pass453, pass454, pass455, pass456, pass457, pass458, pass459, pass460, pass461, pass462, pass463, pass464, pass465, pass466, pass467, pass468, pass469, pass470, pass471, pass472, pass473, pass474, pass475, pass476, pass477, pass478, pass479, pass480, pass481, pass482, pass483, pass484, pass485, pass486, pass487, pass488, pass489, pass490, pass491, pass492, pass493, pass494, pass495, pass496, pass497, pass498, pass499, pass500, pass501, pass502, pass503, pass504, pass505, pass506, pass507, pass508, pass509, pass510, pass511, pass512, pass513, pass514, pass515, pass516, pass517, pass518, pass519, pass520, pass521, pass522, pass523, pass524, pass525, pass526, pass527, pass528, pass529, pass530, pass531, pass532, pass533, pass534, pass535, pass536, pass537, pass538, pass539, pass540, pass541, pass542, pass543, pass544, pass545, pass546, pass547, pass548, pass549, pass550, pass551, pass552, pass553, pass554, pass555, pass556, pass557, pass558, pass559, pass560, pass561, pass562, pass563, pass564, pass565, pass566, pass567, pass568, pass569, pass570, pass571, pass572, pass573, pass574, pass575, pass576, pass577, pass578, pass579, pass580, pass581, pass582, pass583, pass584, pass585, pass586, pass587, pass588, pass589, pass590, pass591, pass592, pass593, pass594, pass595, pass596, pass597, pass598, pass599, pass600, pass601, pass602, pass603, pass604, pass605, pass606, pass607, pass608, pass609, pass610, pass611, pass612, pass613, pass614, pass615, pass616, pass617, pass618, pass619, pass620, pass621, pass622]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264, hs265, hs266, hs267, hs268, hs269, hs270, hs271, hs272, hs273, hs274, hs275, hs276, hs277, hs278, hs279, hs280, hs281, hs282, hs283, hs284, hs285, hs286, hs287, hs288, hs289, hs290, hs291, hs292, hs293, hs294, hs295, hs296, hs297, hs298, hs299, hs300, hs301, hs302, hs303, hs304, hs305, hs306, hs307, hs308, hs309, hs310, hs311, hs312, hs313, hs314, hs315, hs316, hs317, hs318, hs319, hs320, hs321, hs322, hs323, hs324, hs325, hs326, hs327, hs328, hs329, hs330, hs331, hs332, hs333, hs334, hs335, hs336, hs337, hs338, hs339, hs340, hs341, hs342, hs343, hs344, hs345, hs346, hs347, hs348, hs349, hs350, hs351, hs352, hs353, hs354, hs355, hs356, hs357, hs358, hs359, hs360, hs361, hs362, hs363, hs364, hs365, hs366, hs367, hs368, hs369, hs370, hs371, hs372, hs373, hs374, hs375, hs376, hs377, hs378, hs379, hs380, hs381, hs382, hs383, hs384, hs385, hs386, hs387, hs388, hs389, hs390, hs391, hs392, hs393, hs394, hs395, hs396, hs397, hs398, hs399, hs400, hs401, hs402, hs403, hs404, hs405, hs406, hs407, hs408, hs409, hs410, hs411, hs412, hs413, hs414, hs415, hs416, hs417, hs418, hs419, hs420, hs421, hs422, hs423, hs424, hs425, hs426, hs427, hs428, hs429, hs430, hs431, hs432, hs433, hs434, hs435, hs436, hs437, hs438, hs439, hs440, hs441, hs442, hs443, hs444, hs445, hs446, hs447, hs448, hs449, hs450, hs451, hs452, hs453, hs454, hs455, hs456, hs457, hs458, hs459, hs460, hs461, hs462, hs463, hs464, hs465, hs466, hs467, hs468, hs469, hs470, hs471, hs472, hs473, hs474, hs475, hs476, hs477, hs478, hs479, hs480, hs481, hs482, hs483, hs484, hs485, hs486, hs487, hs488, hs489, hs490, hs491, hs492, hs493, hs494, hs495, hs496, hs497, hs498, hs499, hs500, hs501, hs502, hs503, hs504, hs505, hs506, hs507, hs508, hs509, hs510, hs511, hs512, hs513, hs514, hs515, hs516, hs517, hs518, hs519, hs520, hs521, hs522, hs523, hs524, hs525, hs526, hs527, hs528, hs529, hs530, hs531, hs532, hs533, hs534, hs535, hs536, hs537, hs538, hs539, hs540, hs541, hs542, hs543, hs544, hs545, hs546, hs547, hs548, hs549, hs550, hs551, hs552, hs553, hs554, hs555, hs556, hs557, hs558, hs559, hs560, hs561, hs562, hs563, hs564, hs565, hs566, hs567, hs568, hs569, hs570, hs571, hs572, hs573, hs574, hs575, hs576, hs577, hs578, hs579, hs580, hs581, hs582, hs583, hs584, hs585, hs586, hs587, hs588, hs589, hs590, hs591, hs592, hs593, hs594, hs595, hs596, hs597, hs598, hs599, hs600, hs601, hs602, hs603, hs604, hs605, hs606, hs607, hs608, hs609, hs610, hs611, hs612, hs613, hs614, hs615, hs616, hs617, hs618, hs619, hs620, hs621, hs622]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 23) (he : E.card = 23)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 23 (fun D E => exact_bucket_four_sound 23 table
    (narrow_covers_from_rows cover) (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.NumericCompact23

#print axioms AllDiagrams.NumericCompact23.no_collision
