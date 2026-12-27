import NumericPairChecks

namespace AllDiagrams.NumericCompact24

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([25, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by decide +kernel

private theorem pass0 : mixedCheck b0 = true :=
  (numericMixedCheck_eq b0).symm.trans (by decide +kernel : numericMixedCheck b0 = true)

def b1 : Bucket := ([47, 22, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by decide +kernel

private theorem pass1 : mixedCheck b1 = true :=
  (numericMixedCheck_eq b1).symm.trans (by decide +kernel : numericMixedCheck b1 = true)

def b2 : Bucket := ([66, 41, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by decide +kernel

private theorem pass2 : mixedCheck b2 = true :=
  (numericMixedCheck_eq b2).symm.trans (by decide +kernel : numericMixedCheck b2 = true)

def b3 : Bucket := ([67, 42, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by decide +kernel

private theorem pass3 : mixedCheck b3 = true :=
  (numericMixedCheck_eq b3).symm.trans (by decide +kernel : numericMixedCheck b3 = true)

def b4 : Bucket := ([82, 57, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by decide +kernel

private theorem pass4 : mixedCheck b4 = true :=
  (numericMixedCheck_eq b4).symm.trans (by decide +kernel : numericMixedCheck b4 = true)

def b5 : Bucket := ([85, 60, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by decide +kernel

private theorem pass5 : mixedCheck b5 = true :=
  (numericMixedCheck_eq b5).symm.trans (by decide +kernel : numericMixedCheck b5 = true)

def b6 : Bucket := ([91, 66, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by decide +kernel

private theorem pass6 : mixedCheck b6 = true :=
  (numericMixedCheck_eq b6).symm.trans (by decide +kernel : numericMixedCheck b6 = true)

def b7 : Bucket := ([95, 70, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by decide +kernel

private theorem pass7 : mixedCheck b7 = true :=
  (numericMixedCheck_eq b7).symm.trans (by decide +kernel : numericMixedCheck b7 = true)

def b8 : Bucket := ([101, 76, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by decide +kernel

private theorem pass8 : mixedCheck b8 = true :=
  (numericMixedCheck_eq b8).symm.trans (by decide +kernel : numericMixedCheck b8 = true)

def b9 : Bucket := ([102, 77, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by decide +kernel

private theorem pass9 : mixedCheck b9 = true :=
  (numericMixedCheck_eq b9).symm.trans (by decide +kernel : numericMixedCheck b9 = true)

def b10 : Bucket := ([104, 60, 19], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by decide +kernel

private theorem pass10 : mixedCheck b10 = true :=
  (numericMixedCheck_eq b10).symm.trans (by decide +kernel : numericMixedCheck b10 = true)

def b11 : Bucket := ([105, 80, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by decide +kernel

private theorem pass11 : mixedCheck b11 = true :=
  (numericMixedCheck_eq b11).symm.trans (by decide +kernel : numericMixedCheck b11 = true)

def b12 : Bucket := ([110, 85, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by decide +kernel

private theorem pass12 : mixedCheck b12 = true :=
  (numericMixedCheck_eq b12).symm.trans (by decide +kernel : numericMixedCheck b12 = true)

def b13 : Bucket := ([112, 87, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by decide +kernel

private theorem pass13 : mixedCheck b13 = true :=
  (numericMixedCheck_eq b13).symm.trans (by decide +kernel : numericMixedCheck b13 = true)

def b14 : Bucket := ([115, 90, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by decide +kernel

private theorem pass14 : mixedCheck b14 = true :=
  (numericMixedCheck_eq b14).symm.trans (by decide +kernel : numericMixedCheck b14 = true)

def b15 : Bucket := ([116, 91, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by decide +kernel

private theorem pass15 : mixedCheck b15 = true :=
  (numericMixedCheck_eq b15).symm.trans (by decide +kernel : numericMixedCheck b15 = true)

def b16 : Bucket := ([117, 92, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by decide +kernel

private theorem pass16 : mixedCheck b16 = true :=
  (numericMixedCheck_eq b16).symm.trans (by decide +kernel : numericMixedCheck b16 = true)

def b17 : Bucket := ([118, 75, 18], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by decide +kernel

private theorem pass17 : mixedCheck b17 = true :=
  (numericMixedCheck_eq b17).symm.trans (by decide +kernel : numericMixedCheck b17 = true)

def b18 : Bucket := ([127, 102, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by decide +kernel

private theorem pass18 : mixedCheck b18 = true :=
  (numericMixedCheck_eq b18).symm.trans (by decide +kernel : numericMixedCheck b18 = true)

def b19 : Bucket := ([135, 75, 35], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by decide +kernel

private theorem pass19 : mixedCheck b19 = true :=
  (numericMixedCheck_eq b19).symm.trans (by decide +kernel : numericMixedCheck b19 = true)

def b20 : Bucket := ([137, 112, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by decide +kernel

private theorem pass20 : mixedCheck b20 = true :=
  (numericMixedCheck_eq b20).symm.trans (by decide +kernel : numericMixedCheck b20 = true)

def b21 : Bucket := ([138, 77, 36], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by decide +kernel

private theorem pass21 : mixedCheck b21 = true :=
  (numericMixedCheck_eq b21).symm.trans (by decide +kernel : numericMixedCheck b21 = true)

def b22 : Bucket := ([145, 120, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by decide +kernel

private theorem pass22 : mixedCheck b22 = true :=
  (numericMixedCheck_eq b22).symm.trans (by decide +kernel : numericMixedCheck b22 = true)

def b23 : Bucket := ([151, 126, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by decide +kernel

private theorem pass23 : mixedCheck b23 = true :=
  (numericMixedCheck_eq b23).symm.trans (by decide +kernel : numericMixedCheck b23 = true)

def b24 : Bucket := ([155, 130, 0], [[11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by decide +kernel

private theorem pass24 : mixedCheck b24 = true :=
  (numericMixedCheck_eq b24).symm.trans (by decide +kernel : numericMixedCheck b24 = true)

def b25 : Bucket := ([157, 132, 0], [[12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by decide +kernel

private theorem pass25 : mixedCheck b25 = true :=
  (numericMixedCheck_eq b25).symm.trans (by decide +kernel : numericMixedCheck b25 = true)

def b26 : Bucket := ([160, 87, 48], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by decide +kernel

private theorem pass26 : mixedCheck b26 = true :=
  (numericMixedCheck_eq b26).symm.trans (by decide +kernel : numericMixedCheck b26 = true)

def b27 : Bucket := ([163, 89, 49], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by decide +kernel

private theorem pass27 : mixedCheck b27 = true :=
  (numericMixedCheck_eq b27).symm.trans (by decide +kernel : numericMixedCheck b27 = true)

def b28 : Bucket := ([165, 84, 56], [[3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by decide +kernel

private theorem pass28 : mixedCheck b28 = true :=
  (numericMixedCheck_eq b28).symm.trans (by decide +kernel : numericMixedCheck b28 = true)

def b29 : Bucket := ([167, 87, 55], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by decide +kernel

private theorem pass29 : mixedCheck b29 = true :=
  (numericMixedCheck_eq b29).symm.trans (by decide +kernel : numericMixedCheck b29 = true)

def b30 : Bucket := ([167, 91, 51], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by decide +kernel

private theorem pass30 : mixedCheck b30 = true :=
  (numericMixedCheck_eq b30).symm.trans (by decide +kernel : numericMixedCheck b30 = true)

def b31 : Bucket := ([168, 92, 51], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by decide +kernel

private theorem pass31 : mixedCheck b31 = true :=
  (numericMixedCheck_eq b31).symm.trans (by decide +kernel : numericMixedCheck b31 = true)

def b32 : Bucket := ([170, 99, 46], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by decide +kernel

private theorem pass32 : mixedCheck b32 = true :=
  (numericMixedCheck_eq b32).symm.trans (by decide +kernel : numericMixedCheck b32 = true)

def b33 : Bucket := ([175, 102, 48], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by decide +kernel

private theorem pass33 : mixedCheck b33 = true :=
  (numericMixedCheck_eq b33).symm.trans (by decide +kernel : numericMixedCheck b33 = true)

def b34 : Bucket := ([179, 96, 58], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by decide +kernel

private theorem pass34 : mixedCheck b34 = true :=
  (numericMixedCheck_eq b34).symm.trans (by decide +kernel : numericMixedCheck b34 = true)

def b35 : Bucket := ([182, 91, 66], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by decide +kernel

private theorem pass35 : mixedCheck b35 = true :=
  (numericMixedCheck_eq b35).symm.trans (by decide +kernel : numericMixedCheck b35 = true)

def b36 : Bucket := ([184, 96, 63], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by decide +kernel

private theorem pass36 : mixedCheck b36 = true :=
  (numericMixedCheck_eq b36).symm.trans (by decide +kernel : numericMixedCheck b36 = true)

def b37 : Bucket := ([192, 102, 65], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by decide +kernel

private theorem pass37 : mixedCheck b37 = true :=
  (numericMixedCheck_eq b37).symm.trans (by decide +kernel : numericMixedCheck b37 = true)

def b38 : Bucket := ([194, 105, 64], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by decide +kernel

private theorem pass38 : mixedCheck b38 = true :=
  (numericMixedCheck_eq b38).symm.trans (by decide +kernel : numericMixedCheck b38 = true)

def b39 : Bucket := ([195, 102, 68], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by decide +kernel

private theorem pass39 : mixedCheck b39 = true :=
  (numericMixedCheck_eq b39).symm.trans (by decide +kernel : numericMixedCheck b39 = true)

def b40 : Bucket := ([199, 93, 81], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by decide +kernel

private theorem pass40 : mixedCheck b40 = true :=
  (numericMixedCheck_eq b40).symm.trans (by decide +kernel : numericMixedCheck b40 = true)

def b41 : Bucket := ([199, 100, 74], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by decide +kernel

private theorem pass41 : mixedCheck b41 = true :=
  (numericMixedCheck_eq b41).symm.trans (by decide +kernel : numericMixedCheck b41 = true)

def b42 : Bucket := ([199, 105, 69], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by decide +kernel

private theorem pass42 : mixedCheck b42 = true :=
  (numericMixedCheck_eq b42).symm.trans (by decide +kernel : numericMixedCheck b42 = true)

def b43 : Bucket := ([200, 105, 70], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by decide +kernel

private theorem pass43 : mixedCheck b43 = true :=
  (numericMixedCheck_eq b43).symm.trans (by decide +kernel : numericMixedCheck b43 = true)

def b44 : Bucket := ([208, 99, 84], [[3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by decide +kernel

private theorem pass44 : mixedCheck b44 = true :=
  (numericMixedCheck_eq b44).symm.trans (by decide +kernel : numericMixedCheck b44 = true)

def b45 : Bucket := ([210, 90, 80], [[4, 4, 4, 4, 4, 4]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by decide +kernel

private theorem pass45 : mixedCheck b45 = true :=
  (numericMixedCheck_eq b45).symm.trans (by decide +kernel : numericMixedCheck b45 = true)

def b46 : Bucket := ([210, 95, 90], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by decide +kernel

private theorem pass46 : mixedCheck b46 = true :=
  (numericMixedCheck_eq b46).symm.trans (by decide +kernel : numericMixedCheck b46 = true)

def b47 : Bucket := ([210, 102, 83], [[3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by decide +kernel

private theorem pass47 : mixedCheck b47 = true :=
  (numericMixedCheck_eq b47).symm.trans (by decide +kernel : numericMixedCheck b47 = true)

def b48 : Bucket := ([210, 105, 80], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by decide +kernel

private theorem pass48 : mixedCheck b48 = true :=
  (numericMixedCheck_eq b48).symm.trans (by decide +kernel : numericMixedCheck b48 = true)

def b49 : Bucket := ([215, 114, 76], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by decide +kernel

private theorem pass49 : mixedCheck b49 = true :=
  (numericMixedCheck_eq b49).symm.trans (by decide +kernel : numericMixedCheck b49 = true)

def b50 : Bucket := ([216, 109, 82], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by decide +kernel

private theorem pass50 : mixedCheck b50 = true :=
  (numericMixedCheck_eq b50).symm.trans (by decide +kernel : numericMixedCheck b50 = true)

def b51 : Bucket := ([216, 116, 75], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by decide +kernel

private theorem pass51 : mixedCheck b51 = true :=
  (numericMixedCheck_eq b51).symm.trans (by decide +kernel : numericMixedCheck b51 = true)

def b52 : Bucket := ([217, 102, 90], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by decide +kernel

private theorem pass52 : mixedCheck b52 = true :=
  (numericMixedCheck_eq b52).symm.trans (by decide +kernel : numericMixedCheck b52 = true)

def b53 : Bucket := ([223, 105, 93], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by decide +kernel

private theorem pass53 : mixedCheck b53 = true :=
  (numericMixedCheck_eq b53).symm.trans (by decide +kernel : numericMixedCheck b53 = true)

def b54 : Bucket := ([226, 103, 98], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by decide +kernel

private theorem pass54 : mixedCheck b54 = true :=
  (numericMixedCheck_eq b54).symm.trans (by decide +kernel : numericMixedCheck b54 = true)

def b55 : Bucket := ([226, 108, 93], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by decide +kernel

private theorem pass55 : mixedCheck b55 = true :=
  (numericMixedCheck_eq b55).symm.trans (by decide +kernel : numericMixedCheck b55 = true)

def b56 : Bucket := ([228, 105, 98], [[3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by decide +kernel

private theorem pass56 : mixedCheck b56 = true :=
  (numericMixedCheck_eq b56).symm.trans (by decide +kernel : numericMixedCheck b56 = true)

def b57 : Bucket := ([230, 105, 100], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by decide +kernel

private theorem pass57 : mixedCheck b57 = true :=
  (numericMixedCheck_eq b57).symm.trans (by decide +kernel : numericMixedCheck b57 = true)

def b58 : Bucket := ([230, 115, 90], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by decide +kernel

private theorem pass58 : mixedCheck b58 = true :=
  (numericMixedCheck_eq b58).symm.trans (by decide +kernel : numericMixedCheck b58 = true)

def b59 : Bucket := ([231, 122, 84], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by decide +kernel

private theorem pass59 : mixedCheck b59 = true :=
  (numericMixedCheck_eq b59).symm.trans (by decide +kernel : numericMixedCheck b59 = true)

def b60 : Bucket := ([234, 125, 84], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by decide +kernel

private theorem pass60 : mixedCheck b60 = true :=
  (numericMixedCheck_eq b60).symm.trans (by decide +kernel : numericMixedCheck b60 = true)

def b61 : Bucket := ([238, 104, 94], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by decide +kernel

private theorem pass61 : mixedCheck b61 = true :=
  (numericMixedCheck_eq b61).symm.trans (by decide +kernel : numericMixedCheck b61 = true)

def b62 : Bucket := ([238, 105, 108], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by decide +kernel

private theorem pass62 : mixedCheck b62 = true :=
  (numericMixedCheck_eq b62).symm.trans (by decide +kernel : numericMixedCheck b62 = true)

def b63 : Bucket := ([240, 106, 109], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by decide +kernel

private theorem pass63 : mixedCheck b63 = true :=
  (numericMixedCheck_eq b63).symm.trans (by decide +kernel : numericMixedCheck b63 = true)

def b64 : Bucket := ([243, 110, 108], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by decide +kernel

private theorem pass64 : mixedCheck b64 = true :=
  (numericMixedCheck_eq b64).symm.trans (by decide +kernel : numericMixedCheck b64 = true)

def b65 : Bucket := ([244, 110, 109], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by decide +kernel

private theorem pass65 : mixedCheck b65 = true :=
  (numericMixedCheck_eq b65).symm.trans (by decide +kernel : numericMixedCheck b65 = true)

def b66 : Bucket := ([244, 113, 106], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by decide +kernel

private theorem pass66 : mixedCheck b66 = true :=
  (numericMixedCheck_eq b66).symm.trans (by decide +kernel : numericMixedCheck b66 = true)

def b67 : Bucket := ([245, 110, 110], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 1], [3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by decide +kernel

private theorem pass67 : mixedCheck b67 = true :=
  (numericMixedCheck_eq b67).symm.trans (by decide +kernel : numericMixedCheck b67 = true)

def b68 : Bucket := ([245, 120, 100], [[3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by decide +kernel

private theorem pass68 : mixedCheck b68 = true :=
  (numericMixedCheck_eq b68).symm.trans (by decide +kernel : numericMixedCheck b68 = true)

def b69 : Bucket := ([247, 117, 105], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by decide +kernel

private theorem pass69 : mixedCheck b69 = true :=
  (numericMixedCheck_eq b69).symm.trans (by decide +kernel : numericMixedCheck b69 = true)

def b70 : Bucket := ([248, 132, 91], [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by decide +kernel

private theorem pass70 : mixedCheck b70 = true :=
  (numericMixedCheck_eq b70).symm.trans (by decide +kernel : numericMixedCheck b70 = true)

def b71 : Bucket := ([250, 116, 109], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by decide +kernel

private theorem pass71 : mixedCheck b71 = true :=
  (numericMixedCheck_eq b71).symm.trans (by decide +kernel : numericMixedCheck b71 = true)

def b72 : Bucket := ([251, 100, 100], [[5, 5, 5, 5, 4]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by decide +kernel

private theorem pass72 : mixedCheck b72 = true :=
  (numericMixedCheck_eq b72).symm.trans (by decide +kernel : numericMixedCheck b72 = true)

def b73 : Bucket := ([252, 117, 110], [[3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by decide +kernel

private theorem pass73 : mixedCheck b73 = true :=
  (numericMixedCheck_eq b73).symm.trans (by decide +kernel : numericMixedCheck b73 = true)

def b74 : Bucket := ([253, 114, 114], [[3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by decide +kernel

private theorem pass74 : mixedCheck b74 = true :=
  (numericMixedCheck_eq b74).symm.trans (by decide +kernel : numericMixedCheck b74 = true)

def b75 : Bucket := ([253, 115, 113], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by decide +kernel

private theorem pass75 : mixedCheck b75 = true :=
  (numericMixedCheck_eq b75).symm.trans (by decide +kernel : numericMixedCheck b75 = true)

def b76 : Bucket := ([254, 113, 102], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by decide +kernel

private theorem pass76 : mixedCheck b76 = true :=
  (numericMixedCheck_eq b76).symm.trans (by decide +kernel : numericMixedCheck b76 = true)

def b77 : Bucket := ([255, 114, 102], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by decide +kernel

private theorem pass77 : mixedCheck b77 = true :=
  (numericMixedCheck_eq b77).symm.trans (by decide +kernel : numericMixedCheck b77 = true)

def b78 : Bucket := ([255, 120, 110], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by decide +kernel

private theorem pass78 : mixedCheck b78 = true :=
  (numericMixedCheck_eq b78).symm.trans (by decide +kernel : numericMixedCheck b78 = true)

def b79 : Bucket := ([257, 112, 120], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by decide +kernel

private theorem pass79 : mixedCheck b79 = true :=
  (numericMixedCheck_eq b79).symm.trans (by decide +kernel : numericMixedCheck b79 = true)

def b80 : Bucket := ([258, 117, 116], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by decide +kernel

private theorem pass80 : mixedCheck b80 = true :=
  (numericMixedCheck_eq b80).symm.trans (by decide +kernel : numericMixedCheck b80 = true)

def b81 : Bucket := ([258, 137, 96], [[10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by decide +kernel

private theorem pass81 : mixedCheck b81 = true :=
  (numericMixedCheck_eq b81).symm.trans (by decide +kernel : numericMixedCheck b81 = true)

def b82 : Bucket := ([259, 115, 119], [[3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by decide +kernel

private theorem pass82 : mixedCheck b82 = true :=
  (numericMixedCheck_eq b82).symm.trans (by decide +kernel : numericMixedCheck b82 = true)

def b83 : Bucket := ([260, 115, 120], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by decide +kernel

private theorem pass83 : mixedCheck b83 = true :=
  (numericMixedCheck_eq b83).symm.trans (by decide +kernel : numericMixedCheck b83 = true)

def b84 : Bucket := ([264, 140, 99], [[11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by decide +kernel

private theorem pass84 : mixedCheck b84 = true :=
  (numericMixedCheck_eq b84).symm.trans (by decide +kernel : numericMixedCheck b84 = true)

def b85 : Bucket := ([265, 114, 126], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by decide +kernel

private theorem pass85 : mixedCheck b85 = true :=
  (numericMixedCheck_eq b85).symm.trans (by decide +kernel : numericMixedCheck b85 = true)

def b86 : Bucket := ([266, 114, 127], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by decide +kernel

private theorem pass86 : mixedCheck b86 = true :=
  (numericMixedCheck_eq b86).symm.trans (by decide +kernel : numericMixedCheck b86 = true)

def b87 : Bucket := ([266, 115, 126], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by decide +kernel

private theorem pass87 : mixedCheck b87 = true :=
  (numericMixedCheck_eq b87).symm.trans (by decide +kernel : numericMixedCheck b87 = true)

def b88 : Bucket := ([266, 141, 100], [[12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by decide +kernel

private theorem pass88 : mixedCheck b88 = true :=
  (numericMixedCheck_eq b88).symm.trans (by decide +kernel : numericMixedCheck b88 = true)

def b89 : Bucket := ([267, 116, 126], [[4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by decide +kernel

private theorem pass89 : mixedCheck b89 = true :=
  (numericMixedCheck_eq b89).symm.trans (by decide +kernel : numericMixedCheck b89 = true)

def b90 : Bucket := ([268, 117, 126], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by decide +kernel

private theorem pass90 : mixedCheck b90 = true :=
  (numericMixedCheck_eq b90).symm.trans (by decide +kernel : numericMixedCheck b90 = true)

def b91 : Bucket := ([272, 112, 135], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by decide +kernel

private theorem pass91 : mixedCheck b91 = true :=
  (numericMixedCheck_eq b91).symm.trans (by decide +kernel : numericMixedCheck b91 = true)

def b92 : Bucket := ([272, 117, 130], [[3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by decide +kernel

private theorem pass92 : mixedCheck b92 = true :=
  (numericMixedCheck_eq b92).symm.trans (by decide +kernel : numericMixedCheck b92 = true)

def b93 : Bucket := ([272, 120, 127], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by decide +kernel

private theorem pass93 : mixedCheck b93 = true :=
  (numericMixedCheck_eq b93).symm.trans (by decide +kernel : numericMixedCheck b93 = true)

def b94 : Bucket := ([272, 122, 125], [[3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by decide +kernel

private theorem pass94 : mixedCheck b94 = true :=
  (numericMixedCheck_eq b94).symm.trans (by decide +kernel : numericMixedCheck b94 = true)

def b95 : Bucket := ([275, 126, 112], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by decide +kernel

private theorem pass95 : mixedCheck b95 = true :=
  (numericMixedCheck_eq b95).symm.trans (by decide +kernel : numericMixedCheck b95 = true)

def b96 : Bucket := ([277, 126, 126], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by decide +kernel

private theorem pass96 : mixedCheck b96 = true :=
  (numericMixedCheck_eq b96).symm.trans (by decide +kernel : numericMixedCheck b96 = true)

def b97 : Bucket := ([278, 127, 126], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by decide +kernel

private theorem pass97 : mixedCheck b97 = true :=
  (numericMixedCheck_eq b97).symm.trans (by decide +kernel : numericMixedCheck b97 = true)

def b98 : Bucket := ([280, 119, 136], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by decide +kernel

private theorem pass98 : mixedCheck b98 = true :=
  (numericMixedCheck_eq b98).symm.trans (by decide +kernel : numericMixedCheck b98 = true)

def b99 : Bucket := ([280, 123, 132], [[3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by decide +kernel

private theorem pass99 : mixedCheck b99 = true :=
  (numericMixedCheck_eq b99).symm.trans (by decide +kernel : numericMixedCheck b99 = true)

def b100 : Bucket := ([280, 135, 120], [[6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by decide +kernel

private theorem pass100 : mixedCheck b100 = true :=
  (numericMixedCheck_eq b100).symm.trans (by decide +kernel : numericMixedCheck b100 = true)

def b101 : Bucket := ([281, 121, 135], [[3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by decide +kernel

private theorem pass101 : mixedCheck b101 = true :=
  (numericMixedCheck_eq b101).symm.trans (by decide +kernel : numericMixedCheck b101 = true)

def b102 : Bucket := ([281, 122, 121], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by decide +kernel

private theorem pass102 : mixedCheck b102 = true :=
  (numericMixedCheck_eq b102).symm.trans (by decide +kernel : numericMixedCheck b102 = true)

def b103 : Bucket := ([282, 121, 136], [[3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by decide +kernel

private theorem pass103 : mixedCheck b103 = true :=
  (numericMixedCheck_eq b103).symm.trans (by decide +kernel : numericMixedCheck b103 = true)

def b104 : Bucket := ([283, 104, 119], [[4, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by decide +kernel

private theorem pass104 : mixedCheck b104 = true :=
  (numericMixedCheck_eq b104).symm.trans (by decide +kernel : numericMixedCheck b104 = true)

def b105 : Bucket := ([285, 120, 140], [[3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by decide +kernel

private theorem pass105 : mixedCheck b105 = true :=
  (numericMixedCheck_eq b105).symm.trans (by decide +kernel : numericMixedCheck b105 = true)

def b106 : Bucket := ([286, 117, 144], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by decide +kernel

private theorem pass106 : mixedCheck b106 = true :=
  (numericMixedCheck_eq b106).symm.trans (by decide +kernel : numericMixedCheck b106 = true)

def b107 : Bucket := ([287, 127, 135], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by decide +kernel

private theorem pass107 : mixedCheck b107 = true :=
  (numericMixedCheck_eq b107).symm.trans (by decide +kernel : numericMixedCheck b107 = true)

def b108 : Bucket := ([287, 132, 130], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by decide +kernel

private theorem pass108 : mixedCheck b108 = true :=
  (numericMixedCheck_eq b108).symm.trans (by decide +kernel : numericMixedCheck b108 = true)

def b109 : Bucket := ([290, 123, 142], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by decide +kernel

private theorem pass109 : mixedCheck b109 = true :=
  (numericMixedCheck_eq b109).symm.trans (by decide +kernel : numericMixedCheck b109 = true)

def b110 : Bucket := ([292, 107, 125], [[4, 4, 4, 4, 4, 3, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by decide +kernel

private theorem pass110 : mixedCheck b110 = true :=
  (numericMixedCheck_eq b110).symm.trans (by decide +kernel : numericMixedCheck b110 = true)

def b111 : Bucket := ([294, 114, 128], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by decide +kernel

private theorem pass111 : mixedCheck b111 = true :=
  (numericMixedCheck_eq b111).symm.trans (by decide +kernel : numericMixedCheck b111 = true)

def b112 : Bucket := ([295, 108, 128], [[4, 4, 4, 3, 3, 3, 3]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by decide +kernel

private theorem pass112 : mixedCheck b112 = true :=
  (numericMixedCheck_eq b112).symm.trans (by decide +kernel : numericMixedCheck b112 = true)

def b113 : Bucket := ([297, 122, 150], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by decide +kernel

private theorem pass113 : mixedCheck b113 = true :=
  (numericMixedCheck_eq b113).symm.trans (by decide +kernel : numericMixedCheck b113 = true)

def b114 : Bucket := ([301, 111, 130], [[4, 4, 4, 4, 4, 2, 2]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by decide +kernel

private theorem pass114 : mixedCheck b114 = true :=
  (numericMixedCheck_eq b114).symm.trans (by decide +kernel : numericMixedCheck b114 = true)

def b115 : Bucket := ([301, 120, 156], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by decide +kernel

private theorem pass115 : mixedCheck b115 = true :=
  (numericMixedCheck_eq b115).symm.trans (by decide +kernel : numericMixedCheck b115 = true)

def b116 : Bucket := ([303, 117, 133], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by decide +kernel

private theorem pass116 : mixedCheck b116 = true :=
  (numericMixedCheck_eq b116).symm.trans (by decide +kernel : numericMixedCheck b116 = true)

def b117 : Bucket := ([303, 135, 143], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by decide +kernel

private theorem pass117 : mixedCheck b117 = true :=
  (numericMixedCheck_eq b117).symm.trans (by decide +kernel : numericMixedCheck b117 = true)

def b118 : Bucket := ([307, 126, 156], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by decide +kernel

private theorem pass118 : mixedCheck b118 = true :=
  (numericMixedCheck_eq b118).symm.trans (by decide +kernel : numericMixedCheck b118 = true)

def b119 : Bucket := ([310, 113, 137], [[4, 4, 4, 4, 3, 3, 2]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by decide +kernel

private theorem pass119 : mixedCheck b119 = true :=
  (numericMixedCheck_eq b119).symm.trans (by decide +kernel : numericMixedCheck b119 = true)

def b120 : Bucket := ([310, 135, 150], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by decide +kernel

private theorem pass120 : mixedCheck b120 = true :=
  (numericMixedCheck_eq b120).symm.trans (by decide +kernel : numericMixedCheck b120 = true)

def b121 : Bucket := ([311, 114, 144], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by decide +kernel

private theorem pass121 : mixedCheck b121 = true :=
  (numericMixedCheck_eq b121).symm.trans (by decide +kernel : numericMixedCheck b121 = true)

def b122 : Bucket := ([315, 111, 143], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by decide +kernel

private theorem pass122 : mixedCheck b122 = true :=
  (numericMixedCheck_eq b122).symm.trans (by decide +kernel : numericMixedCheck b122 = true)

def b123 : Bucket := ([316, 126, 165], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by decide +kernel

private theorem pass123 : mixedCheck b123 = true :=
  (numericMixedCheck_eq b123).symm.trans (by decide +kernel : numericMixedCheck b123 = true)

def b124 : Bucket := ([316, 135, 156], [[7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by decide +kernel

private theorem pass124 : mixedCheck b124 = true :=
  (numericMixedCheck_eq b124).symm.trans (by decide +kernel : numericMixedCheck b124 = true)

def b125 : Bucket := ([316, 141, 150], [[7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by decide +kernel

private theorem pass125 : mixedCheck b125 = true :=
  (numericMixedCheck_eq b125).symm.trans (by decide +kernel : numericMixedCheck b125 = true)

def b126 : Bucket := ([317, 123, 144], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by decide +kernel

private theorem pass126 : mixedCheck b126 = true :=
  (numericMixedCheck_eq b126).symm.trans (by decide +kernel : numericMixedCheck b126 = true)

def b127 : Bucket := ([318, 125, 168], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by decide +kernel

private theorem pass127 : mixedCheck b127 = true :=
  (numericMixedCheck_eq b127).symm.trans (by decide +kernel : numericMixedCheck b127 = true)

def b128 : Bucket := ([322, 141, 156], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by decide +kernel

private theorem pass128 : mixedCheck b128 = true :=
  (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true)

def b129 : Bucket := ([323, 127, 171], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by decide +kernel

private theorem pass129 : mixedCheck b129 = true :=
  (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true)

def b130 : Bucket := ([325, 132, 168], [[8, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by decide +kernel

private theorem pass130 : mixedCheck b130 = true :=
  (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true)

def b131 : Bucket := ([326, 125, 150], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by decide +kernel

private theorem pass131 : mixedCheck b131 = true :=
  (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true)

def b132 : Bucket := ([327, 126, 176], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by decide +kernel

private theorem pass132 : mixedCheck b132 = true :=
  (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true)

def b133 : Bucket := ([327, 141, 161], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by decide +kernel

private theorem pass133 : mixedCheck b133 = true :=
  (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true)

def b134 : Bucket := ([329, 122, 145], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by decide +kernel

private theorem pass134 : mixedCheck b134 = true :=
  (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true)

def b135 : Bucket := ([330, 126, 145], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by decide +kernel

private theorem pass135 : mixedCheck b135 = true :=
  (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true)

def b136 : Bucket := ([332, 111, 146], [[4, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by decide +kernel

private theorem pass136 : mixedCheck b136 = true :=
  (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true)

def b137 : Bucket := ([332, 142, 165], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by decide +kernel

private theorem pass137 : mixedCheck b137 = true :=
  (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true)

def b138 : Bucket := ([333, 140, 168], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 8, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by decide +kernel

private theorem pass138 : mixedCheck b138 = true :=
  (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true)

def b139 : Bucket := ([334, 109, 140], [[5, 4, 4, 4, 4, 3]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by decide +kernel

private theorem pass139 : mixedCheck b139 = true :=
  (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true)

def b140 : Bucket := ([335, 121, 153], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by decide +kernel

private theorem pass140 : mixedCheck b140 = true :=
  (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true)

def b141 : Bucket := ([335, 130, 180], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by decide +kernel

private theorem pass141 : mixedCheck b141 = true :=
  (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true)

def b142 : Bucket := ([335, 145, 165], [[10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by decide +kernel

private theorem pass142 : mixedCheck b142 = true :=
  (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true)

def b143 : Bucket := ([338, 113, 151], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by decide +kernel

private theorem pass143 : mixedCheck b143 = true :=
  (numericMixedCheck_eq b143).symm.trans (by decide +kernel : numericMixedCheck b143 = true)

def b144 : Bucket := ([338, 145, 168], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by decide +kernel

private theorem pass144 : mixedCheck b144 = true :=
  (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true)

def b145 : Bucket := ([340, 135, 180], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by decide +kernel

private theorem pass145 : mixedCheck b145 = true :=
  (numericMixedCheck_eq b145).symm.trans (by decide +kernel : numericMixedCheck b145 = true)

def b146 : Bucket := ([341, 132, 184], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by decide +kernel

private theorem pass146 : mixedCheck b146 = true :=
  (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true)

def b147 : Bucket := ([342, 126, 152], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by decide +kernel

private theorem pass147 : mixedCheck b147 = true :=
  (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true)

def b148 : Bucket := ([342, 147, 170], [[11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by decide +kernel

private theorem pass148 : mixedCheck b148 = true :=
  (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true)

def b149 : Bucket := ([343, 147, 171], [[11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by decide +kernel

private theorem pass149 : mixedCheck b149 = true :=
  (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true)

def b150 : Bucket := ([345, 112, 153], [[4, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by decide +kernel

private theorem pass150 : mixedCheck b150 = true :=
  (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true)

def b151 : Bucket := ([345, 116, 152], [[4, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by decide +kernel

private theorem pass151 : mixedCheck b151 = true :=
  (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true)

def b152 : Bucket := ([346, 132, 153], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by decide +kernel

private theorem pass152 : mixedCheck b152 = true :=
  (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true)

def b153 : Bucket := ([347, 142, 180], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by decide +kernel

private theorem pass153 : mixedCheck b153 = true :=
  (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true)

def b154 : Bucket := ([349, 119, 163], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by decide +kernel

private theorem pass154 : mixedCheck b154 = true :=
  (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true)

def b155 : Bucket := ([350, 120, 160], [[4, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by decide +kernel

private theorem pass155 : mixedCheck b155 = true :=
  (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true)

def b156 : Bucket := ([350, 132, 160], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by decide +kernel

private theorem pass156 : mixedCheck b156 = true :=
  (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true)

def b157 : Bucket := ([352, 116, 156], [[4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by decide +kernel

private theorem pass157 : mixedCheck b157 = true :=
  (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true)

def b158 : Bucket := ([353, 132, 196], [[6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by decide +kernel

private theorem pass158 : mixedCheck b158 = true :=
  (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true)

def b159 : Bucket := ([357, 117, 160], [[4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by decide +kernel

private theorem pass159 : mixedCheck b159 = true :=
  (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true)

def b160 : Bucket := ([357, 123, 174], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by decide +kernel

private theorem pass160 : mixedCheck b160 = true :=
  (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true)

def b161 : Bucket := ([358, 128, 166], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by decide +kernel

private theorem pass161 : mixedCheck b161 = true :=
  (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true)

def b162 : Bucket := ([359, 145, 189], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by decide +kernel

private theorem pass162 : mixedCheck b162 = true :=
  (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true)

def b163 : Bucket := ([360, 122, 160], [[4, 4, 4, 4, 2, 2, 2, 2]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by decide +kernel

private theorem pass163 : mixedCheck b163 = true :=
  (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true)

def b164 : Bucket := ([360, 135, 200], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by decide +kernel

private theorem pass164 : mixedCheck b164 = true :=
  (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true)

def b165 : Bucket := ([361, 125, 169], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by decide +kernel

private theorem pass165 : mixedCheck b165 = true :=
  (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true)

def b166 : Bucket := ([361, 129, 174], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by decide +kernel

private theorem pass166 : mixedCheck b166 = true :=
  (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true)

def b167 : Bucket := ([362, 141, 196], [[9, 2, 2, 2, 2, 2, 2, 2, 1], [9, 8, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by decide +kernel

private theorem pass167 : mixedCheck b167 = true :=
  (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true)

def b168 : Bucket := ([364, 135, 204], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by decide +kernel

private theorem pass168 : mixedCheck b168 = true :=
  (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true)

def b169 : Bucket := ([365, 119, 166], [[4, 4, 4, 4, 3, 3, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by decide +kernel

private theorem pass169 : mixedCheck b169 = true :=
  (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true)

def b170 : Bucket := ([365, 123, 166], [[4, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by decide +kernel

private theorem pass170 : mixedCheck b170 = true :=
  (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true)

def b171 : Bucket := ([365, 133, 166], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by decide +kernel

private theorem pass171 : mixedCheck b171 = true :=
  (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true)

def b172 : Bucket := ([365, 142, 198], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by decide +kernel

private theorem pass172 : mixedCheck b172 = true :=
  (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true)

def b173 : Bucket := ([366, 114, 156], [[5, 5, 5, 5, 3, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by decide +kernel

private theorem pass173 : mixedCheck b173 = true :=
  (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true)

def b174 : Bucket := ([366, 117, 168], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by decide +kernel

private theorem pass174 : mixedCheck b174 = true :=
  (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true)

def b175 : Bucket := ([367, 114, 157], [[5, 5, 5, 4, 4, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by decide +kernel

private theorem pass175 : mixedCheck b175 = true :=
  (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true)

def b176 : Bucket := ([368, 124, 174], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by decide +kernel

private theorem pass176 : mixedCheck b176 = true :=
  (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true)

def b177 : Bucket := ([369, 146, 198], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by decide +kernel

private theorem pass177 : mixedCheck b177 = true :=
  (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true)

def b178 : Bucket := ([370, 130, 170], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by decide +kernel

private theorem pass178 : mixedCheck b178 = true :=
  (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true)

def b179 : Bucket := ([370, 147, 198], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by decide +kernel

private theorem pass179 : mixedCheck b179 = true :=
  (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true)

def b180 : Bucket := ([371, 117, 160], [[5, 5, 5, 5, 2, 2]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by decide +kernel

private theorem pass180 : mixedCheck b180 = true :=
  (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true)

def b181 : Bucket := ([371, 138, 172], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by decide +kernel

private theorem pass181 : mixedCheck b181 = true :=
  (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true)

def b182 : Bucket := ([372, 117, 170], [[6, 3, 3, 3, 3, 3, 3]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by decide +kernel

private theorem pass182 : mixedCheck b182 = true :=
  (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true)

def b183 : Bucket := ([372, 126, 176], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by decide +kernel

private theorem pass183 : mixedCheck b183 = true :=
  (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true)

def b184 : Bucket := ([372, 137, 210], [[7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by decide +kernel

private theorem pass184 : mixedCheck b184 = true :=
  (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true)

def b185 : Bucket := ([372, 147, 200], [[8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by decide +kernel

private theorem pass185 : mixedCheck b185 = true :=
  (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true)

def b186 : Bucket := ([375, 126, 174], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by decide +kernel

private theorem pass186 : mixedCheck b186 = true :=
  (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true)

def b187 : Bucket := ([375, 133, 176], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by decide +kernel

private theorem pass187 : mixedCheck b187 = true :=
  (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true)

def b188 : Bucket := ([375, 135, 178], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by decide +kernel

private theorem pass188 : mixedCheck b188 = true :=
  (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true)

def b189 : Bucket := ([375, 140, 210], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by decide +kernel

private theorem pass189 : mixedCheck b189 = true :=
  (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true)

def b190 : Bucket := ([379, 130, 172], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by decide +kernel

private theorem pass190 : mixedCheck b190 = true :=
  (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true)

def b191 : Bucket := ([380, 115, 170], [[5, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by decide +kernel

private theorem pass191 : mixedCheck b191 = true :=
  (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true)

def b192 : Bucket := ([380, 136, 175], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem pass192 : mixedCheck b192 = true :=
  (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true)

def b193 : Bucket := ([381, 120, 164], [[5, 5, 5, 3, 3, 3]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem pass193 : mixedCheck b193 = true :=
  (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true)

def b194 : Bucket := ([382, 147, 210], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem pass194 : mixedCheck b194 = true :=
  (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true)

def b195 : Bucket := ([383, 128, 176], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem pass195 : mixedCheck b195 = true :=
  (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true)

def b196 : Bucket := ([384, 133, 178], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem pass196 : mixedCheck b196 = true :=
  (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true)

def b197 : Bucket := ([385, 121, 175], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem pass197 : mixedCheck b197 = true :=
  (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true)

def b198 : Bucket := ([385, 123, 175], [[4, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem pass198 : mixedCheck b198 = true :=
  (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true)

def b199 : Bucket := ([385, 125, 175], [[4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem pass199 : mixedCheck b199 = true :=
  (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true)

def b200 : Bucket := ([385, 129, 192], [[4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem pass200 : mixedCheck b200 = true :=
  (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true)

def b201 : Bucket := ([385, 150, 210], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem pass201 : mixedCheck b201 = true :=
  (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true)

def b202 : Bucket := ([386, 135, 190], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem pass202 : mixedCheck b202 = true :=
  (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true)

def b203 : Bucket := ([387, 121, 176], [[4, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem pass203 : mixedCheck b203 = true :=
  (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true)

def b204 : Bucket := ([387, 132, 192], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem pass204 : mixedCheck b204 = true :=
  (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true)

def b205 : Bucket := ([388, 117, 169], [[5, 5, 4, 4, 4, 2]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem pass205 : mixedCheck b205 = true :=
  (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true)

def b206 : Bucket := ([388, 122, 176], [[4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem pass206 : mixedCheck b206 = true :=
  (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true)

def b207 : Bucket := ([388, 147, 216], [[9, 7, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem pass207 : mixedCheck b207 = true :=
  (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true)

def b208 : Bucket := ([389, 122, 180], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem pass208 : mixedCheck b208 = true :=
  (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true)

def b209 : Bucket := ([390, 123, 177], [[4, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem pass209 : mixedCheck b209 = true :=
  (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true)

def b210 : Bucket := ([391, 119, 170], [[5, 5, 4, 4, 3, 3]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem pass210 : mixedCheck b210 = true :=
  (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true)

def b211 : Bucket := ([391, 141, 225], [[7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem pass211 : mixedCheck b211 = true :=
  (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true)

def b212 : Bucket := ([391, 150, 216], [[10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem pass212 : mixedCheck b212 = true :=
  (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true)

def b213 : Bucket := ([392, 142, 225], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem pass213 : mixedCheck b213 = true :=
  (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true)

def b214 : Bucket := ([392, 151, 216], [[11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem pass214 : mixedCheck b214 = true :=
  (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true)

def b215 : Bucket := ([393, 120, 178], [[5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem pass215 : mixedCheck b215 = true :=
  (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true)

def b216 : Bucket := ([393, 138, 186], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem pass216 : mixedCheck b216 = true :=
  (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true)

def b217 : Bucket := ([395, 131, 181], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem pass217 : mixedCheck b217 = true :=
  (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true)

def b218 : Bucket := ([395, 132, 198], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem pass218 : mixedCheck b218 = true :=
  (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true)

def b219 : Bucket := ([395, 140, 190], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem pass219 : mixedCheck b219 = true :=
  (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true)

def b220 : Bucket := ([395, 150, 220], [[9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem pass220 : mixedCheck b220 = true :=
  (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true)

def b221 : Bucket := ([399, 146, 228], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem pass221 : mixedCheck b221 = true :=
  (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true)

def b222 : Bucket := ([400, 115, 170], [[5, 4, 3, 3, 3, 3, 3]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem pass222 : mixedCheck b222 = true :=
  (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true)

def b223 : Bucket := ([400, 123, 181], [[4, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem pass223 : mixedCheck b223 = true :=
  (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true)

def b224 : Bucket := ([400, 130, 190], [[4, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem pass224 : mixedCheck b224 = true :=
  (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true)

def b225 : Bucket := ([400, 150, 225], [[9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem pass225 : mixedCheck b225 = true :=
  (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true)

def b226 : Bucket := ([403, 124, 184], [[4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem pass226 : mixedCheck b226 = true :=
  (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true)

def b227 : Bucket := ([403, 137, 193], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem pass227 : mixedCheck b227 = true :=
  (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true)

def b228 : Bucket := ([403, 147, 231], [[9, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem pass228 : mixedCheck b228 = true :=
  (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true)

def b229 : Bucket := ([404, 145, 234], [[8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem pass229 : mixedCheck b229 = true :=
  (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true)

def b230 : Bucket := ([406, 124, 184], [[5, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem pass230 : mixedCheck b230 = true :=
  (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true)

def b231 : Bucket := ([406, 129, 189], [[5, 5, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem pass231 : mixedCheck b231 = true :=
  (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true)

def b232 : Bucket := ([407, 122, 179], [[5, 5, 5, 4, 3, 2]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem pass232 : mixedCheck b232 = true :=
  (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true)

def b233 : Bucket := ([410, 125, 190], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem pass233 : mixedCheck b233 = true :=
  (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true)

def b234 : Bucket := ([411, 152, 234], [[10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem pass234 : mixedCheck b234 = true :=
  (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true)

def b235 : Bucket := ([412, 147, 240], [[8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem pass235 : mixedCheck b235 = true :=
  (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true)

def b236 : Bucket := ([413, 150, 238], [[9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem pass236 : mixedCheck b236 = true :=
  (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true)

def b237 : Bucket := ([415, 136, 194], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem pass237 : mixedCheck b237 = true :=
  (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true)

def b238 : Bucket := ([416, 131, 195], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem pass238 : mixedCheck b238 = true :=
  (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true)

def b239 : Bucket := ([416, 151, 240], [[10, 2, 2, 2, 2, 2, 1, 1, 1, 1], [10, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem pass239 : mixedCheck b239 = true :=
  (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true)

def b240 : Bucket := ([417, 126, 194], [[4, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem pass240 : mixedCheck b240 = true :=
  (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true)

def b241 : Bucket := ([417, 152, 240], [[10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem pass241 : mixedCheck b241 = true :=
  (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true)

def b242 : Bucket := ([419, 128, 197], [[4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem pass242 : mixedCheck b242 = true :=
  (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true)

def b243 : Bucket := ([420, 126, 199], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by decide +kernel

private theorem pass243 : mixedCheck b243 = true :=
  (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true)

def b244 : Bucket := ([420, 131, 194], [[4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by decide +kernel

private theorem pass244 : mixedCheck b244 = true :=
  (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true)

def b245 : Bucket := ([420, 134, 196], [[4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by decide +kernel

private theorem pass245 : mixedCheck b245 = true :=
  (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true)

def b246 : Bucket := ([420, 135, 200], [[6, 6, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by decide +kernel

private theorem pass246 : mixedCheck b246 = true :=
  (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true)

def b247 : Bucket := ([420, 150, 245], [[9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by decide +kernel

private theorem pass247 : mixedCheck b247 = true :=
  (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true)

def b248 : Bucket := ([421, 124, 192], [[4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by decide +kernel

private theorem pass248 : mixedCheck b248 = true :=
  (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true)

def b249 : Bucket := ([424, 133, 198], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by decide +kernel

private theorem pass249 : mixedCheck b249 = true :=
  (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true)

def b250 : Bucket := ([424, 143, 196], [[6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by decide +kernel

private theorem pass250 : mixedCheck b250 = true :=
  (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true)

def b251 : Bucket := ([425, 128, 197], [[4, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by decide +kernel

private theorem pass251 : mixedCheck b251 = true :=
  (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true)

def b252 : Bucket := ([425, 129, 196], [[4, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by decide +kernel

private theorem pass252 : mixedCheck b252 = true :=
  (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true)

def b253 : Bucket := ([425, 131, 202], [[4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by decide +kernel

private theorem pass253 : mixedCheck b253 = true :=
  (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true)

def b254 : Bucket := ([425, 136, 202], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by decide +kernel

private theorem pass254 : mixedCheck b254 = true :=
  (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true)

def b255 : Bucket := ([425, 137, 202], [[4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by decide +kernel

private theorem pass255 : mixedCheck b255 = true :=
  (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true)

def b256 : Bucket := ([426, 132, 203], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (numericShortKey w = b256.1)) = true := by decide +kernel

private theorem pass256 : mixedCheck b256 = true :=
  (numericMixedCheck_eq b256).symm.trans (by decide +kernel : numericMixedCheck b256 = true)

def b257 : Bucket := ([427, 134, 199], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs257 : b257.2.all (fun w => decide (numericShortKey w = b257.1)) = true := by decide +kernel

private theorem pass257 : mixedCheck b257 = true :=
  (numericMixedCheck_eq b257).symm.trans (by decide +kernel : numericMixedCheck b257 = true)

def b258 : Bucket := ([428, 128, 199], [[4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs258 : b258.2.all (fun w => decide (numericShortKey w = b258.1)) = true := by decide +kernel

private theorem pass258 : mixedCheck b258 = true :=
  (numericMixedCheck_eq b258).symm.trans (by decide +kernel : numericMixedCheck b258 = true)

def b259 : Bucket := ([428, 129, 198], [[4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs259 : b259.2.all (fun w => decide (numericShortKey w = b259.1)) = true := by decide +kernel

private theorem pass259 : mixedCheck b259 = true :=
  (numericMixedCheck_eq b259).symm.trans (by decide +kernel : numericMixedCheck b259 = true)

def b260 : Bucket := ([428, 131, 202], [[4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs260 : b260.2.all (fun w => decide (numericShortKey w = b260.1)) = true := by decide +kernel

private theorem pass260 : mixedCheck b260 = true :=
  (numericMixedCheck_eq b260).symm.trans (by decide +kernel : numericMixedCheck b260 = true)

def b261 : Bucket := ([430, 126, 196], [[4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs261 : b261.2.all (fun w => decide (numericShortKey w = b261.1)) = true := by decide +kernel

private theorem pass261 : mixedCheck b261 = true :=
  (numericMixedCheck_eq b261).symm.trans (by decide +kernel : numericMixedCheck b261 = true)

def b262 : Bucket := ([431, 128, 200], [[4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs262 : b262.2.all (fun w => decide (numericShortKey w = b262.1)) = true := by decide +kernel

private theorem pass262 : mixedCheck b262 = true :=
  (numericMixedCheck_eq b262).symm.trans (by decide +kernel : numericMixedCheck b262 = true)

def b263 : Bucket := ([431, 139, 204], [[5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs263 : b263.2.all (fun w => decide (numericShortKey w = b263.1)) = true := by decide +kernel

private theorem pass263 : mixedCheck b263 = true :=
  (numericMixedCheck_eq b263).symm.trans (by decide +kernel : numericMixedCheck b263 = true)

def b264 : Bucket := ([432, 135, 204], [[4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (numericShortKey w = b264.1)) = true := by decide +kernel

private theorem pass264 : mixedCheck b264 = true :=
  (numericMixedCheck_eq b264).symm.trans (by decide +kernel : numericMixedCheck b264 = true)

def b265 : Bucket := ([433, 133, 202], [[4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs265 : b265.2.all (fun w => decide (numericShortKey w = b265.1)) = true := by decide +kernel

private theorem pass265 : mixedCheck b265 = true :=
  (numericMixedCheck_eq b265).symm.trans (by decide +kernel : numericMixedCheck b265 = true)

def b266 : Bucket := ([433, 135, 205], [[4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs266 : b266.2.all (fun w => decide (numericShortKey w = b266.1)) = true := by decide +kernel

private theorem pass266 : mixedCheck b266 = true :=
  (numericMixedCheck_eq b266).symm.trans (by decide +kernel : numericMixedCheck b266 = true)

def b267 : Bucket := ([433, 135, 208], [[4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs267 : b267.2.all (fun w => decide (numericShortKey w = b267.1)) = true := by decide +kernel

private theorem pass267 : mixedCheck b267 = true :=
  (numericMixedCheck_eq b267).symm.trans (by decide +kernel : numericMixedCheck b267 = true)

def b268 : Bucket := ([434, 143, 222], [[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs268 : b268.2.all (fun w => decide (numericShortKey w = b268.1)) = true := by decide +kernel

private theorem pass268 : mixedCheck b268 = true :=
  (numericMixedCheck_eq b268).symm.trans (by decide +kernel : numericMixedCheck b268 = true)

def b269 : Bucket := ([435, 129, 200], [[4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs269 : b269.2.all (fun w => decide (numericShortKey w = b269.1)) = true := by decide +kernel

private theorem pass269 : mixedCheck b269 = true :=
  (numericMixedCheck_eq b269).symm.trans (by decide +kernel : numericMixedCheck b269 = true)

def b270 : Bucket := ([435, 141, 203], [[6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs270 : b270.2.all (fun w => decide (numericShortKey w = b270.1)) = true := by decide +kernel

private theorem pass270 : mixedCheck b270 = true :=
  (numericMixedCheck_eq b270).symm.trans (by decide +kernel : numericMixedCheck b270 = true)

def b271 : Bucket := ([438, 144, 214], [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs271 : b271.2.all (fun w => decide (numericShortKey w = b271.1)) = true := by decide +kernel

private theorem pass271 : mixedCheck b271 = true :=
  (numericMixedCheck_eq b271).symm.trans (by decide +kernel : numericMixedCheck b271 = true)

def b272 : Bucket := ([441, 122, 190], [[5, 5, 5, 5, 2, 1, 1]])

private theorem hs272 : b272.2.all (fun w => decide (numericShortKey w = b272.1)) = true := by decide +kernel

private theorem pass272 : mixedCheck b272 = true :=
  (numericMixedCheck_eq b272).symm.trans (by decide +kernel : numericMixedCheck b272 = true)

def b273 : Bucket := ([442, 136, 212], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs273 : b273.2.all (fun w => decide (numericShortKey w = b273.1)) = true := by decide +kernel

private theorem pass273 : mixedCheck b273 = true :=
  (numericMixedCheck_eq b273).symm.trans (by decide +kernel : numericMixedCheck b273 = true)

def b274 : Bucket := ([443, 121, 192], [[6, 4, 4, 4, 4, 2], [6, 6, 5, 5, 1, 1]])

private theorem hs274 : b274.2.all (fun w => decide (numericShortKey w = b274.1)) = true := by decide +kernel

private theorem pass274 : mixedCheck b274 = true :=
  (numericMixedCheck_eq b274).symm.trans (by decide +kernel : numericMixedCheck b274 = true)

def b275 : Bucket := ([444, 132, 208], [[4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs275 : b275.2.all (fun w => decide (numericShortKey w = b275.1)) = true := by decide +kernel

private theorem pass275 : mixedCheck b275 = true :=
  (numericMixedCheck_eq b275).symm.trans (by decide +kernel : numericMixedCheck b275 = true)

def b276 : Bucket := ([445, 126, 202], [[5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs276 : b276.2.all (fun w => decide (numericShortKey w = b276.1)) = true := by decide +kernel

private theorem pass276 : mixedCheck b276 = true :=
  (numericMixedCheck_eq b276).symm.trans (by decide +kernel : numericMixedCheck b276 = true)

def b277 : Bucket := ([445, 133, 208], [[4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs277 : b277.2.all (fun w => decide (numericShortKey w = b277.1)) = true := by decide +kernel

private theorem pass277 : mixedCheck b277 = true :=
  (numericMixedCheck_eq b277).symm.trans (by decide +kernel : numericMixedCheck b277 = true)

def b278 : Bucket := ([447, 123, 194], [[6, 4, 4, 4, 3, 3], [6, 6, 6, 4, 1, 1]])

private theorem hs278 : b278.2.all (fun w => decide (numericShortKey w = b278.1)) = true := by decide +kernel

private theorem pass278 : mixedCheck b278 = true :=
  (numericMixedCheck_eq b278).symm.trans (by decide +kernel : numericMixedCheck b278 = true)

def b279 : Bucket := ([447, 129, 209], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs279 : b279.2.all (fun w => decide (numericShortKey w = b279.1)) = true := by decide +kernel

private theorem pass279 : mixedCheck b279 = true :=
  (numericMixedCheck_eq b279).symm.trans (by decide +kernel : numericMixedCheck b279 = true)

def b280 : Bucket := ([450, 120, 189], [[5, 4, 4, 4, 4, 2, 1]])

private theorem hs280 : b280.2.all (fun w => decide (numericShortKey w = b280.1)) = true := by decide +kernel

private theorem pass280 : mixedCheck b280 = true :=
  (numericMixedCheck_eq b280).symm.trans (by decide +kernel : numericMixedCheck b280 = true)

def b281 : Bucket := ([450, 126, 199], [[5, 5, 3, 3, 3, 3, 2]])

private theorem hs281 : b281.2.all (fun w => decide (numericShortKey w = b281.1)) = true := by decide +kernel

private theorem pass281 : mixedCheck b281 = true :=
  (numericMixedCheck_eq b281).symm.trans (by decide +kernel : numericMixedCheck b281 = true)

def b282 : Bucket := ([451, 131, 215], [[7, 3, 3, 3, 3, 3, 2], [7, 7, 6, 1, 1, 1, 1]])

private theorem hs282 : b282.2.all (fun w => decide (numericShortKey w = b282.1)) = true := by decide +kernel

private theorem pass282 : mixedCheck b282 = true :=
  (numericMixedCheck_eq b282).symm.trans (by decide +kernel : numericMixedCheck b282 = true)

def b283 : Bucket := ([452, 137, 213], [[4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs283 : b283.2.all (fun w => decide (numericShortKey w = b283.1)) = true := by decide +kernel

private theorem pass283 : mixedCheck b283 = true :=
  (numericMixedCheck_eq b283).symm.trans (by decide +kernel : numericMixedCheck b283 = true)

def b284 : Bucket := ([453, 122, 196], [[5, 5, 4, 4, 4, 1, 1]])

private theorem hs284 : b284.2.all (fun w => decide (numericShortKey w = b284.1)) = true := by decide +kernel

private theorem pass284 : mixedCheck b284 = true :=
  (numericMixedCheck_eq b284).symm.trans (by decide +kernel : numericMixedCheck b284 = true)

def b285 : Bucket := ([453, 132, 218], [[5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs285 : b285.2.all (fun w => decide (numericShortKey w = b285.1)) = true := by decide +kernel

private theorem pass285 : mixedCheck b285 = true :=
  (numericMixedCheck_eq b285).symm.trans (by decide +kernel : numericMixedCheck b285 = true)

def b286 : Bucket := ([453, 138, 215], [[4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs286 : b286.2.all (fun w => decide (numericShortKey w = b286.1)) = true := by decide +kernel

private theorem pass286 : mixedCheck b286 = true :=
  (numericMixedCheck_eq b286).symm.trans (by decide +kernel : numericMixedCheck b286 = true)

def b287 : Bucket := ([455, 130, 210], [[4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs287 : b287.2.all (fun w => decide (numericShortKey w = b287.1)) = true := by decide +kernel

private theorem pass287 : mixedCheck b287 = true :=
  (numericMixedCheck_eq b287).symm.trans (by decide +kernel : numericMixedCheck b287 = true)

def b288 : Bucket := ([455, 136, 220], [[4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs288 : b288.2.all (fun w => decide (numericShortKey w = b288.1)) = true := by decide +kernel

private theorem pass288 : mixedCheck b288 = true :=
  (numericMixedCheck_eq b288).symm.trans (by decide +kernel : numericMixedCheck b288 = true)

def b289 : Bucket := ([455, 138, 220], [[4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs289 : b289.2.all (fun w => decide (numericShortKey w = b289.1)) = true := by decide +kernel

private theorem pass289 : mixedCheck b289 = true :=
  (numericMixedCheck_eq b289).symm.trans (by decide +kernel : numericMixedCheck b289 = true)

def b290 : Bucket := ([456, 132, 216], [[4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs290 : b290.2.all (fun w => decide (numericShortKey w = b290.1)) = true := by decide +kernel

private theorem pass290 : mixedCheck b290 = true :=
  (numericMixedCheck_eq b290).symm.trans (by decide +kernel : numericMixedCheck b290 = true)

def b291 : Bucket := ([456, 135, 220], [[5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs291 : b291.2.all (fun w => decide (numericShortKey w = b291.1)) = true := by decide +kernel

private theorem pass291 : mixedCheck b291 = true :=
  (numericMixedCheck_eq b291).symm.trans (by decide +kernel : numericMixedCheck b291 = true)

def b292 : Bucket := ([457, 131, 217], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs292 : b292.2.all (fun w => decide (numericShortKey w = b292.1)) = true := by decide +kernel

private theorem pass292 : mixedCheck b292 = true :=
  (numericMixedCheck_eq b292).symm.trans (by decide +kernel : numericMixedCheck b292 = true)

def b293 : Bucket := ([458, 122, 193], [[5, 4, 4, 4, 3, 3, 1]])

private theorem hs293 : b293.2.all (fun w => decide (numericShortKey w = b293.1)) = true := by decide +kernel

private theorem pass293 : mixedCheck b293 = true :=
  (numericMixedCheck_eq b293).symm.trans (by decide +kernel : numericMixedCheck b293 = true)

def b294 : Bucket := ([460, 134, 217], [[7, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs294 : b294.2.all (fun w => decide (numericShortKey w = b294.1)) = true := by decide +kernel

private theorem pass294 : mixedCheck b294 = true :=
  (numericMixedCheck_eq b294).symm.trans (by decide +kernel : numericMixedCheck b294 = true)

def b295 : Bucket := ([462, 129, 200], [[6, 6, 3, 3, 3, 3], [6, 6, 6, 2, 2, 2]])

private theorem hs295 : b295.2.all (fun w => decide (numericShortKey w = b295.1)) = true := by decide +kernel

private theorem pass295 : mixedCheck b295 = true :=
  (numericMixedCheck_eq b295).symm.trans (by decide +kernel : numericMixedCheck b295 = true)

def b296 : Bucket := ([463, 124, 198], [[5, 4, 4, 3, 3, 3, 2]])

private theorem hs296 : b296.2.all (fun w => decide (numericShortKey w = b296.1)) = true := by decide +kernel

private theorem pass296 : mixedCheck b296 = true :=
  (numericMixedCheck_eq b296).symm.trans (by decide +kernel : numericMixedCheck b296 = true)

def b297 : Bucket := ([463, 127, 211], [[5, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs297 : b297.2.all (fun w => decide (numericShortKey w = b297.1)) = true := by decide +kernel

private theorem pass297 : mixedCheck b297 = true :=
  (numericMixedCheck_eq b297).symm.trans (by decide +kernel : numericMixedCheck b297 = true)

def b298 : Bucket := ([463, 149, 229], [[9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs298 : b298.2.all (fun w => decide (numericShortKey w = b298.1)) = true := by decide +kernel

private theorem pass298 : mixedCheck b298 = true :=
  (numericMixedCheck_eq b298).symm.trans (by decide +kernel : numericMixedCheck b298 = true)

def b299 : Bucket := ([464, 128, 213], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs299 : b299.2.all (fun w => decide (numericShortKey w = b299.1)) = true := by decide +kernel

private theorem pass299 : mixedCheck b299 = true :=
  (numericMixedCheck_eq b299).symm.trans (by decide +kernel : numericMixedCheck b299 = true)

def b300 : Bucket := ([465, 135, 225], [[5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs300 : b300.2.all (fun w => decide (numericShortKey w = b300.1)) = true := by decide +kernel

private theorem pass300 : mixedCheck b300 = true :=
  (numericMixedCheck_eq b300).symm.trans (by decide +kernel : numericMixedCheck b300 = true)

def b301 : Bucket := ([465, 144, 226], [[6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs301 : b301.2.all (fun w => decide (numericShortKey w = b301.1)) = true := by decide +kernel

private theorem pass301 : mixedCheck b301 = true :=
  (numericMixedCheck_eq b301).symm.trans (by decide +kernel : numericMixedCheck b301 = true)

def b302 : Bucket := ([467, 131, 216], [[4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs302 : b302.2.all (fun w => decide (numericShortKey w = b302.1)) = true := by decide +kernel

private theorem pass302 : mixedCheck b302 = true :=
  (numericMixedCheck_eq b302).symm.trans (by decide +kernel : numericMixedCheck b302 = true)

def b303 : Bucket := ([467, 137, 223], [[4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs303 : b303.2.all (fun w => decide (numericShortKey w = b303.1)) = true := by decide +kernel

private theorem pass303 : mixedCheck b303 = true :=
  (numericMixedCheck_eq b303).symm.trans (by decide +kernel : numericMixedCheck b303 = true)

def b304 : Bucket := ([468, 143, 230], [[6, 6, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs304 : b304.2.all (fun w => decide (numericShortKey w = b304.1)) = true := by decide +kernel

private theorem pass304 : mixedCheck b304 = true :=
  (numericMixedCheck_eq b304).symm.trans (by decide +kernel : numericMixedCheck b304 = true)

def b305 : Bucket := ([469, 124, 202], [[5, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs305 : b305.2.all (fun w => decide (numericShortKey w = b305.1)) = true := by decide +kernel

private theorem pass305 : mixedCheck b305 = true :=
  (numericMixedCheck_eq b305).symm.trans (by decide +kernel : numericMixedCheck b305 = true)

def b306 : Bucket := ([469, 138, 216], [[6, 6, 2, 2, 2, 2, 2, 2]])

private theorem hs306 : b306.2.all (fun w => decide (numericShortKey w = b306.1)) = true := by decide +kernel

private theorem pass306 : mixedCheck b306 = true :=
  (numericMixedCheck_eq b306).symm.trans (by decide +kernel : numericMixedCheck b306 = true)

def b307 : Bucket := ([469, 142, 225], [[6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs307 : b307.2.all (fun w => decide (numericShortKey w = b307.1)) = true := by decide +kernel

private theorem pass307 : mixedCheck b307 = true :=
  (numericMixedCheck_eq b307).symm.trans (by decide +kernel : numericMixedCheck b307 = true)

def b308 : Bucket := ([470, 135, 220], [[5, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs308 : b308.2.all (fun w => decide (numericShortKey w = b308.1)) = true := by decide +kernel

private theorem pass308 : mixedCheck b308 = true :=
  (numericMixedCheck_eq b308).symm.trans (by decide +kernel : numericMixedCheck b308 = true)

def b309 : Bucket := ([470, 149, 246], [[8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs309 : b309.2.all (fun w => decide (numericShortKey w = b309.1)) = true := by decide +kernel

private theorem pass309 : mixedCheck b309 = true :=
  (numericMixedCheck_eq b309).symm.trans (by decide +kernel : numericMixedCheck b309 = true)

def b310 : Bucket := ([471, 134, 221], [[4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs310 : b310.2.all (fun w => decide (numericShortKey w = b310.1)) = true := by decide +kernel

private theorem pass310 : mixedCheck b310 = true :=
  (numericMixedCheck_eq b310).symm.trans (by decide +kernel : numericMixedCheck b310 = true)

def b311 : Bucket := ([471, 137, 228], [[5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs311 : b311.2.all (fun w => decide (numericShortKey w = b311.1)) = true := by decide +kernel

private theorem pass311 : mixedCheck b311 = true :=
  (numericMixedCheck_eq b311).symm.trans (by decide +kernel : numericMixedCheck b311 = true)

def b312 : Bucket := ([474, 126, 202], [[5, 4, 4, 4, 3, 2, 2]])

private theorem hs312 : b312.2.all (fun w => decide (numericShortKey w = b312.1)) = true := by decide +kernel

private theorem pass312 : mixedCheck b312 = true :=
  (numericMixedCheck_eq b312).symm.trans (by decide +kernel : numericMixedCheck b312 = true)

def b313 : Bucket := ([474, 129, 216], [[5, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs313 : b313.2.all (fun w => decide (numericShortKey w = b313.1)) = true := by decide +kernel

private theorem pass313 : mixedCheck b313 = true :=
  (numericMixedCheck_eq b313).symm.trans (by decide +kernel : numericMixedCheck b313 = true)

def b314 : Bucket := ([474, 144, 228], [[7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs314 : b314.2.all (fun w => decide (numericShortKey w = b314.1)) = true := by decide +kernel

private theorem pass314 : mixedCheck b314 = true :=
  (numericMixedCheck_eq b314).symm.trans (by decide +kernel : numericMixedCheck b314 = true)

def b315 : Bucket := ([475, 136, 227], [[4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs315 : b315.2.all (fun w => decide (numericShortKey w = b315.1)) = true := by decide +kernel

private theorem pass315 : mixedCheck b315 = true :=
  (numericMixedCheck_eq b315).symm.trans (by decide +kernel : numericMixedCheck b315 = true)

def b316 : Bucket := ([476, 127, 208], [[5, 5, 5, 4, 3, 1, 1]])

private theorem hs316 : b316.2.all (fun w => decide (numericShortKey w = b316.1)) = true := by decide +kernel

private theorem pass316 : mixedCheck b316 = true :=
  (numericMixedCheck_eq b316).symm.trans (by decide +kernel : numericMixedCheck b316 = true)

def b317 : Bucket := ([476, 131, 220], [[5, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs317 : b317.2.all (fun w => decide (numericShortKey w = b317.1)) = true := by decide +kernel

private theorem pass317 : mixedCheck b317 = true :=
  (numericMixedCheck_eq b317).symm.trans (by decide +kernel : numericMixedCheck b317 = true)

def b318 : Bucket := ([476, 132, 220], [[4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs318 : b318.2.all (fun w => decide (numericShortKey w = b318.1)) = true := by decide +kernel

private theorem pass318 : mixedCheck b318 = true :=
  (numericMixedCheck_eq b318).symm.trans (by decide +kernel : numericMixedCheck b318 = true)

def b319 : Bucket := ([477, 135, 223], [[4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs319 : b319.2.all (fun w => decide (numericShortKey w = b319.1)) = true := by decide +kernel

private theorem pass319 : mixedCheck b319 = true :=
  (numericMixedCheck_eq b319).symm.trans (by decide +kernel : numericMixedCheck b319 = true)

def b320 : Bucket := ([477, 144, 228], [[6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs320 : b320.2.all (fun w => decide (numericShortKey w = b320.1)) = true := by decide +kernel

private theorem pass320 : mixedCheck b320 = true :=
  (numericMixedCheck_eq b320).symm.trans (by decide +kernel : numericMixedCheck b320 = true)

def b321 : Bucket := ([477, 147, 225], [[7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs321 : b321.2.all (fun w => decide (numericShortKey w = b321.1)) = true := by decide +kernel

private theorem pass321 : mixedCheck b321 = true :=
  (numericMixedCheck_eq b321).symm.trans (by decide +kernel : numericMixedCheck b321 = true)

def b322 : Bucket := ([478, 152, 238], [[10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs322 : b322.2.all (fun w => decide (numericShortKey w = b322.1)) = true := by decide +kernel

private theorem pass322 : mixedCheck b322 = true :=
  (numericMixedCheck_eq b322).symm.trans (by decide +kernel : numericMixedCheck b322 = true)

def b323 : Bucket := ([483, 135, 226], [[4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs323 : b323.2.all (fun w => decide (numericShortKey w = b323.1)) = true := by decide +kernel

private theorem pass323 : mixedCheck b323 = true :=
  (numericMixedCheck_eq b323).symm.trans (by decide +kernel : numericMixedCheck b323 = true)

def b324 : Bucket := ([483, 138, 228], [[5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs324 : b324.2.all (fun w => decide (numericShortKey w = b324.1)) = true := by decide +kernel

private theorem pass324 : mixedCheck b324 = true :=
  (numericMixedCheck_eq b324).symm.trans (by decide +kernel : numericMixedCheck b324 = true)

def b325 : Bucket := ([483, 153, 241], [[11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs325 : b325.2.all (fun w => decide (numericShortKey w = b325.1)) = true := by decide +kernel

private theorem pass325 : mixedCheck b325 = true :=
  (numericMixedCheck_eq b325).symm.trans (by decide +kernel : numericMixedCheck b325 = true)

def b326 : Bucket := ([484, 130, 224], [[6, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs326 : b326.2.all (fun w => decide (numericShortKey w = b326.1)) = true := by decide +kernel

private theorem pass326 : mixedCheck b326 = true :=
  (numericMixedCheck_eq b326).symm.trans (by decide +kernel : numericMixedCheck b326 = true)

def b327 : Bucket := ([485, 132, 226], [[6, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs327 : b327.2.all (fun w => decide (numericShortKey w = b327.1)) = true := by decide +kernel

private theorem pass327 : mixedCheck b327 = true :=
  (numericMixedCheck_eq b327).symm.trans (by decide +kernel : numericMixedCheck b327 = true)

def b328 : Bucket := ([485, 139, 231], [[5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs328 : b328.2.all (fun w => decide (numericShortKey w = b328.1)) = true := by decide +kernel

private theorem pass328 : mixedCheck b328 = true :=
  (numericMixedCheck_eq b328).symm.trans (by decide +kernel : numericMixedCheck b328 = true)

def b329 : Bucket := ([486, 143, 237], [[5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs329 : b329.2.all (fun w => decide (numericShortKey w = b329.1)) = true := by decide +kernel

private theorem pass329 : mixedCheck b329 = true :=
  (numericMixedCheck_eq b329).symm.trans (by decide +kernel : numericMixedCheck b329 = true)

def b330 : Bucket := ([487, 133, 224], [[6, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs330 : b330.2.all (fun w => decide (numericShortKey w = b330.1)) = true := by decide +kernel

private theorem pass330 : mixedCheck b330 = true :=
  (numericMixedCheck_eq b330).symm.trans (by decide +kernel : numericMixedCheck b330 = true)

def b331 : Bucket := ([488, 147, 235], [[6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs331 : b331.2.all (fun w => decide (numericShortKey w = b331.1)) = true := by decide +kernel

private theorem pass331 : mixedCheck b331 = true :=
  (numericMixedCheck_eq b331).symm.trans (by decide +kernel : numericMixedCheck b331 = true)

def b332 : Bucket := ([489, 138, 231], [[4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs332 : b332.2.all (fun w => decide (numericShortKey w = b332.1)) = true := by decide +kernel

private theorem pass332 : mixedCheck b332 = true :=
  (numericMixedCheck_eq b332).symm.trans (by decide +kernel : numericMixedCheck b332 = true)

def b333 : Bucket := ([490, 139, 223], [[5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs333 : b333.2.all (fun w => decide (numericShortKey w = b333.1)) = true := by decide +kernel

private theorem pass333 : mixedCheck b333 = true :=
  (numericMixedCheck_eq b333).symm.trans (by decide +kernel : numericMixedCheck b333 = true)

def b334 : Bucket := ([491, 132, 226], [[6, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs334 : b334.2.all (fun w => decide (numericShortKey w = b334.1)) = true := by decide +kernel

private theorem pass334 : mixedCheck b334 = true :=
  (numericMixedCheck_eq b334).symm.trans (by decide +kernel : numericMixedCheck b334 = true)

def b335 : Bucket := ([491, 141, 225], [[7, 7, 2, 2, 2, 2, 2]])

private theorem hs335 : b335.2.all (fun w => decide (numericShortKey w = b335.1)) = true := by decide +kernel

private theorem pass335 : mixedCheck b335 = true :=
  (numericMixedCheck_eq b335).symm.trans (by decide +kernel : numericMixedCheck b335 = true)

def b336 : Bucket := ([492, 138, 231], [[5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs336 : b336.2.all (fun w => decide (numericShortKey w = b336.1)) = true := by decide +kernel

private theorem pass336 : mixedCheck b336 = true :=
  (numericMixedCheck_eq b336).symm.trans (by decide +kernel : numericMixedCheck b336 = true)

def b337 : Bucket := ([493, 138, 232], [[4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs337 : b337.2.all (fun w => decide (numericShortKey w = b337.1)) = true := by decide +kernel

private theorem pass337 : mixedCheck b337 = true :=
  (numericMixedCheck_eq b337).symm.trans (by decide +kernel : numericMixedCheck b337 = true)

def b338 : Bucket := ([493, 144, 234], [[8, 8, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs338 : b338.2.all (fun w => decide (numericShortKey w = b338.1)) = true := by decide +kernel

private theorem pass338 : mixedCheck b338 = true :=
  (numericMixedCheck_eq b338).symm.trans (by decide +kernel : numericMixedCheck b338 = true)

def b339 : Bucket := ([494, 153, 262], [[9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs339 : b339.2.all (fun w => decide (numericShortKey w = b339.1)) = true := by decide +kernel

private theorem pass339 : mixedCheck b339 = true :=
  (numericMixedCheck_eq b339).symm.trans (by decide +kernel : numericMixedCheck b339 = true)

def b340 : Bucket := ([495, 144, 242], [[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs340 : b340.2.all (fun w => decide (numericShortKey w = b340.1)) = true := by decide +kernel

private theorem pass340 : mixedCheck b340 = true :=
  (numericMixedCheck_eq b340).symm.trans (by decide +kernel : numericMixedCheck b340 = true)

def b341 : Bucket := ([496, 132, 214], [[5, 5, 5, 3, 2, 2, 2]])

private theorem hs341 : b341.2.all (fun w => decide (numericShortKey w = b341.1)) = true := by decide +kernel

private theorem pass341 : mixedCheck b341 = true :=
  (numericMixedCheck_eq b341).symm.trans (by decide +kernel : numericMixedCheck b341 = true)

def b342 : Bucket := ([496, 142, 226], [[5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs342 : b342.2.all (fun w => decide (numericShortKey w = b342.1)) = true := by decide +kernel

private theorem pass342 : mixedCheck b342 = true :=
  (numericMixedCheck_eq b342).symm.trans (by decide +kernel : numericMixedCheck b342 = true)

def b343 : Bucket := ([496, 147, 244], [[6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs343 : b343.2.all (fun w => decide (numericShortKey w = b343.1)) = true := by decide +kernel

private theorem pass343 : mixedCheck b343 = true :=
  (numericMixedCheck_eq b343).symm.trans (by decide +kernel : numericMixedCheck b343 = true)

def b344 : Bucket := ([497, 126, 214], [[6, 5, 5, 5, 1, 1, 1]])

private theorem hs344 : b344.2.all (fun w => decide (numericShortKey w = b344.1)) = true := by decide +kernel

private theorem pass344 : mixedCheck b344 = true :=
  (numericMixedCheck_eq b344).symm.trans (by decide +kernel : numericMixedCheck b344 = true)

def b345 : Bucket := ([497, 136, 237], [[5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs345 : b345.2.all (fun w => decide (numericShortKey w = b345.1)) = true := by decide +kernel

private theorem pass345 : mixedCheck b345 = true :=
  (numericMixedCheck_eq b345).symm.trans (by decide +kernel : numericMixedCheck b345 = true)

def b346 : Bucket := ([497, 137, 235], [[7, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs346 : b346.2.all (fun w => decide (numericShortKey w = b346.1)) = true := by decide +kernel

private theorem pass346 : mixedCheck b346 = true :=
  (numericMixedCheck_eq b346).symm.trans (by decide +kernel : numericMixedCheck b346 = true)

def b347 : Bucket := ([498, 136, 233], [[4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs347 : b347.2.all (fun w => decide (numericShortKey w = b347.1)) = true := by decide +kernel

private theorem pass347 : mixedCheck b347 = true :=
  (numericMixedCheck_eq b347).symm.trans (by decide +kernel : numericMixedCheck b347 = true)

def b348 : Bucket := ([499, 141, 243], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs348 : b348.2.all (fun w => decide (numericShortKey w = b348.1)) = true := by decide +kernel

private theorem pass348 : mixedCheck b348 = true :=
  (numericMixedCheck_eq b348).symm.trans (by decide +kernel : numericMixedCheck b348 = true)

def b349 : Bucket := ([500, 144, 247], [[6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs349 : b349.2.all (fun w => decide (numericShortKey w = b349.1)) = true := by decide +kernel

private theorem pass349 : mixedCheck b349 = true :=
  (numericMixedCheck_eq b349).symm.trans (by decide +kernel : numericMixedCheck b349 = true)

def b350 : Bucket := ([500, 146, 239], [[6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs350 : b350.2.all (fun w => decide (numericShortKey w = b350.1)) = true := by decide +kernel

private theorem pass350 : mixedCheck b350 = true :=
  (numericMixedCheck_eq b350).symm.trans (by decide +kernel : numericMixedCheck b350 = true)

def b351 : Bucket := ([501, 131, 217], [[5, 5, 4, 4, 2, 2, 2]])

private theorem hs351 : b351.2.all (fun w => decide (numericShortKey w = b351.1)) = true := by decide +kernel

private theorem pass351 : mixedCheck b351 = true :=
  (numericMixedCheck_eq b351).symm.trans (by decide +kernel : numericMixedCheck b351 = true)

def b352 : Bucket := ([501, 142, 241], [[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs352 : b352.2.all (fun w => decide (numericShortKey w = b352.1)) = true := by decide +kernel

private theorem pass352 : mixedCheck b352 = true :=
  (numericMixedCheck_eq b352).symm.trans (by decide +kernel : numericMixedCheck b352 = true)

def b353 : Bucket := ([502, 123, 206], [[6, 5, 4, 4, 4, 1], [6, 5, 5, 5, 2, 1]])

private theorem hs353 : b353.2.all (fun w => decide (numericShortKey w = b353.1)) = true := by decide +kernel

private theorem pass353 : mixedCheck b353 = true :=
  (numericMixedCheck_eq b353).symm.trans (by decide +kernel : numericMixedCheck b353 = true)

def b354 : Bucket := ([502, 130, 217], [[5, 5, 5, 4, 2, 2, 1]])

private theorem hs354 : b354.2.all (fun w => decide (numericShortKey w = b354.1)) = true := by decide +kernel

private theorem pass354 : mixedCheck b354 = true :=
  (numericMixedCheck_eq b354).symm.trans (by decide +kernel : numericMixedCheck b354 = true)

def b355 : Bucket := ([505, 149, 241], [[7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs355 : b355.2.all (fun w => decide (numericShortKey w = b355.1)) = true := by decide +kernel

private theorem pass355 : mixedCheck b355 = true :=
  (numericMixedCheck_eq b355).symm.trans (by decide +kernel : numericMixedCheck b355 = true)

def b356 : Bucket := ([506, 128, 215], [[5, 5, 4, 3, 3, 3, 1]])

private theorem hs356 : b356.2.all (fun w => decide (numericShortKey w = b356.1)) = true := by decide +kernel

private theorem pass356 : mixedCheck b356 = true :=
  (numericMixedCheck_eq b356).symm.trans (by decide +kernel : numericMixedCheck b356 = true)

def b357 : Bucket := ([506, 142, 249], [[5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs357 : b357.2.all (fun w => decide (numericShortKey w = b357.1)) = true := by decide +kernel

private theorem pass357 : mixedCheck b357 = true :=
  (numericMixedCheck_eq b357).symm.trans (by decide +kernel : numericMixedCheck b357 = true)

def b358 : Bucket := ([506, 148, 243], [[7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs358 : b358.2.all (fun w => decide (numericShortKey w = b358.1)) = true := by decide +kernel

private theorem pass358 : mixedCheck b358 = true :=
  (numericMixedCheck_eq b358).symm.trans (by decide +kernel : numericMixedCheck b358 = true)

def b359 : Bucket := ([506, 155, 270], [[10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs359 : b359.2.all (fun w => decide (numericShortKey w = b359.1)) = true := by decide +kernel

private theorem pass359 : mixedCheck b359 = true :=
  (numericMixedCheck_eq b359).symm.trans (by decide +kernel : numericMixedCheck b359 = true)

def b360 : Bucket := ([507, 140, 238], [[5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs360 : b360.2.all (fun w => decide (numericShortKey w = b360.1)) = true := by decide +kernel

private theorem pass360 : mixedCheck b360 = true :=
  (numericMixedCheck_eq b360).symm.trans (by decide +kernel : numericMixedCheck b360 = true)

def b361 : Bucket := ([507, 147, 245], [[6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs361 : b361.2.all (fun w => decide (numericShortKey w = b361.1)) = true := by decide +kernel

private theorem pass361 : mixedCheck b361 = true :=
  (numericMixedCheck_eq b361).symm.trans (by decide +kernel : numericMixedCheck b361 = true)

def b362 : Bucket := ([508, 138, 246], [[6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs362 : b362.2.all (fun w => decide (numericShortKey w = b362.1)) = true := by decide +kernel

private theorem pass362 : mixedCheck b362 = true :=
  (numericMixedCheck_eq b362).symm.trans (by decide +kernel : numericMixedCheck b362 = true)

def b363 : Bucket := ([510, 130, 220], [[5, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs363 : b363.2.all (fun w => decide (numericShortKey w = b363.1)) = true := by decide +kernel

private theorem pass363 : mixedCheck b363 = true :=
  (numericMixedCheck_eq b363).symm.trans (by decide +kernel : numericMixedCheck b363 = true)

def b364 : Bucket := ([510, 135, 225], [[5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs364 : b364.2.all (fun w => decide (numericShortKey w = b364.1)) = true := by decide +kernel

private theorem pass364 : mixedCheck b364 = true :=
  (numericMixedCheck_eq b364).symm.trans (by decide +kernel : numericMixedCheck b364 = true)

def b365 : Bucket := ([510, 140, 230], [[5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs365 : b365.2.all (fun w => decide (numericShortKey w = b365.1)) = true := by decide +kernel

private theorem pass365 : mixedCheck b365 = true :=
  (numericMixedCheck_eq b365).symm.trans (by decide +kernel : numericMixedCheck b365 = true)

def b366 : Bucket := ([510, 140, 238], [[5, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs366 : b366.2.all (fun w => decide (numericShortKey w = b366.1)) = true := by decide +kernel

private theorem pass366 : mixedCheck b366 = true :=
  (numericMixedCheck_eq b366).symm.trans (by decide +kernel : numericMixedCheck b366 = true)

def b367 : Bucket := ([510, 142, 230], [[5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs367 : b367.2.all (fun w => decide (numericShortKey w = b367.1)) = true := by decide +kernel

private theorem pass367 : mixedCheck b367 = true :=
  (numericMixedCheck_eq b367).symm.trans (by decide +kernel : numericMixedCheck b367 = true)

def b368 : Bucket := ([511, 136, 226], [[5, 5, 5, 2, 2, 2, 2, 1]])

private theorem hs368 : b368.2.all (fun w => decide (numericShortKey w = b368.1)) = true := by decide +kernel

private theorem pass368 : mixedCheck b368 = true :=
  (numericMixedCheck_eq b368).symm.trans (by decide +kernel : numericMixedCheck b368 = true)

def b369 : Bucket := ([511, 141, 238], [[5, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs369 : b369.2.all (fun w => decide (numericShortKey w = b369.1)) = true := by decide +kernel

private theorem pass369 : mixedCheck b369 = true :=
  (numericMixedCheck_eq b369).symm.trans (by decide +kernel : numericMixedCheck b369 = true)

def b370 : Bucket := ([511, 144, 252], [[5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs370 : b370.2.all (fun w => decide (numericShortKey w = b370.1)) = true := by decide +kernel

private theorem pass370 : mixedCheck b370 = true :=
  (numericMixedCheck_eq b370).symm.trans (by decide +kernel : numericMixedCheck b370 = true)

def b371 : Bucket := ([516, 131, 221], [[5, 5, 5, 3, 3, 2, 1]])

private theorem hs371 : b371.2.all (fun w => decide (numericShortKey w = b371.1)) = true := by decide +kernel

private theorem pass371 : mixedCheck b371 = true :=
  (numericMixedCheck_eq b371).symm.trans (by decide +kernel : numericMixedCheck b371 = true)

def b372 : Bucket := ([516, 135, 240], [[5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs372 : b372.2.all (fun w => decide (numericShortKey w = b372.1)) = true := by decide +kernel

private theorem pass372 : mixedCheck b372 = true :=
  (numericMixedCheck_eq b372).symm.trans (by decide +kernel : numericMixedCheck b372 = true)

def b373 : Bucket := ([516, 141, 248], [[5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs373 : b373.2.all (fun w => decide (numericShortKey w = b373.1)) = true := by decide +kernel

private theorem pass373 : mixedCheck b373 = true :=
  (numericMixedCheck_eq b373).symm.trans (by decide +kernel : numericMixedCheck b373 = true)

def b374 : Bucket := ([516, 141, 250], [[7, 7, 5, 1, 1, 1, 1, 1]])

private theorem hs374 : b374.2.all (fun w => decide (numericShortKey w = b374.1)) = true := by decide +kernel

private theorem pass374 : mixedCheck b374 = true :=
  (numericMixedCheck_eq b374).symm.trans (by decide +kernel : numericMixedCheck b374 = true)

def b375 : Bucket := ([517, 143, 244], [[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs375 : b375.2.all (fun w => decide (numericShortKey w = b375.1)) = true := by decide +kernel

private theorem pass375 : mixedCheck b375 = true :=
  (numericMixedCheck_eq b375).symm.trans (by decide +kernel : numericMixedCheck b375 = true)

def b376 : Bucket := ([518, 126, 220], [[6, 4, 4, 4, 4, 1, 1]])

private theorem hs376 : b376.2.all (fun w => decide (numericShortKey w = b376.1)) = true := by decide +kernel

private theorem pass376 : mixedCheck b376 = true :=
  (numericMixedCheck_eq b376).symm.trans (by decide +kernel : numericMixedCheck b376 = true)

def b377 : Bucket := ([518, 142, 238], [[5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs377 : b377.2.all (fun w => decide (numericShortKey w = b377.1)) = true := by decide +kernel

private theorem pass377 : mixedCheck b377 = true :=
  (numericMixedCheck_eq b377).symm.trans (by decide +kernel : numericMixedCheck b377 = true)

def b378 : Bucket := ([519, 134, 238], [[5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs378 : b378.2.all (fun w => decide (numericShortKey w = b378.1)) = true := by decide +kernel

private theorem pass378 : mixedCheck b378 = true :=
  (numericMixedCheck_eq b378).symm.trans (by decide +kernel : numericMixedCheck b378 = true)

def b379 : Bucket := ([519, 150, 254], [[8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs379 : b379.2.all (fun w => decide (numericShortKey w = b379.1)) = true := by decide +kernel

private theorem pass379 : mixedCheck b379 = true :=
  (numericMixedCheck_eq b379).symm.trans (by decide +kernel : numericMixedCheck b379 = true)

def b380 : Bucket := ([520, 140, 250], [[5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs380 : b380.2.all (fun w => decide (numericShortKey w = b380.1)) = true := by decide +kernel

private theorem pass380 : mixedCheck b380 = true :=
  (numericMixedCheck_eq b380).symm.trans (by decide +kernel : numericMixedCheck b380 = true)

def b381 : Bucket := ([522, 144, 240], [[5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs381 : b381.2.all (fun w => decide (numericShortKey w = b381.1)) = true := by decide +kernel

private theorem pass381 : mixedCheck b381 = true :=
  (numericMixedCheck_eq b381).symm.trans (by decide +kernel : numericMixedCheck b381 = true)

def b382 : Bucket := ([523, 130, 223], [[5, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs382 : b382.2.all (fun w => decide (numericShortKey w = b382.1)) = true := by decide +kernel

private theorem pass382 : mixedCheck b382 = true :=
  (numericMixedCheck_eq b382).symm.trans (by decide +kernel : numericMixedCheck b382 = true)

def b383 : Bucket := ([523, 148, 248], [[6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs383 : b383.2.all (fun w => decide (numericShortKey w = b383.1)) = true := by decide +kernel

private theorem pass383 : mixedCheck b383 = true :=
  (numericMixedCheck_eq b383).symm.trans (by decide +kernel : numericMixedCheck b383 = true)

def b384 : Bucket := ([524, 128, 222], [[5, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs384 : b384.2.all (fun w => decide (numericShortKey w = b384.1)) = true := by decide +kernel

private theorem pass384 : mixedCheck b384 = true :=
  (numericMixedCheck_eq b384).symm.trans (by decide +kernel : numericMixedCheck b384 = true)

def b385 : Bucket := ([525, 132, 226], [[5, 5, 4, 3, 3, 2, 2]])

private theorem hs385 : b385.2.all (fun w => decide (numericShortKey w = b385.1)) = true := by decide +kernel

private theorem pass385 : mixedCheck b385 = true :=
  (numericMixedCheck_eq b385).symm.trans (by decide +kernel : numericMixedCheck b385 = true)

def b386 : Bucket := ([525, 135, 241], [[5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs386 : b386.2.all (fun w => decide (numericShortKey w = b386.1)) = true := by decide +kernel

private theorem pass386 : mixedCheck b386 = true :=
  (numericMixedCheck_eq b386).symm.trans (by decide +kernel : numericMixedCheck b386 = true)

def b387 : Bucket := ([525, 135, 245], [[6, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs387 : b387.2.all (fun w => decide (numericShortKey w = b387.1)) = true := by decide +kernel

private theorem pass387 : mixedCheck b387 = true :=
  (numericMixedCheck_eq b387).symm.trans (by decide +kernel : numericMixedCheck b387 = true)

def b388 : Bucket := ([527, 129, 219], [[6, 5, 4, 3, 3, 3], [6, 6, 6, 3, 2, 1]])

private theorem hs388 : b388.2.all (fun w => decide (numericShortKey w = b388.1)) = true := by decide +kernel

private theorem pass388 : mixedCheck b388 = true :=
  (numericMixedCheck_eq b388).symm.trans (by decide +kernel : numericMixedCheck b388 = true)

def b389 : Bucket := ([527, 143, 242], [[5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs389 : b389.2.all (fun w => decide (numericShortKey w = b389.1)) = true := by decide +kernel

private theorem pass389 : mixedCheck b389 = true :=
  (numericMixedCheck_eq b389).symm.trans (by decide +kernel : numericMixedCheck b389 = true)

def b390 : Bucket := ([528, 132, 230], [[6, 6, 6, 3, 1, 1, 1]])

private theorem hs390 : b390.2.all (fun w => decide (numericShortKey w = b390.1)) = true := by decide +kernel

private theorem pass390 : mixedCheck b390 = true :=
  (numericMixedCheck_eq b390).symm.trans (by decide +kernel : numericMixedCheck b390 = true)

def b391 : Bucket := ([528, 138, 245], [[5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs391 : b391.2.all (fun w => decide (numericShortKey w = b391.1)) = true := by decide +kernel

private theorem pass391 : mixedCheck b391 = true :=
  (numericMixedCheck_eq b391).symm.trans (by decide +kernel : numericMixedCheck b391 = true)

def b392 : Bucket := ([528, 144, 254], [[8, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs392 : b392.2.all (fun w => decide (numericShortKey w = b392.1)) = true := by decide +kernel

private theorem pass392 : mixedCheck b392 = true :=
  (numericMixedCheck_eq b392).symm.trans (by decide +kernel : numericMixedCheck b392 = true)

def b393 : Bucket := ([529, 143, 259], [[6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs393 : b393.2.all (fun w => decide (numericShortKey w = b393.1)) = true := by decide +kernel

private theorem pass393 : mixedCheck b393 = true :=
  (numericMixedCheck_eq b393).symm.trans (by decide +kernel : numericMixedCheck b393 = true)

def b394 : Bucket := ([529, 145, 250], [[5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs394 : b394.2.all (fun w => decide (numericShortKey w = b394.1)) = true := by decide +kernel

private theorem pass394 : mixedCheck b394 = true :=
  (numericMixedCheck_eq b394).symm.trans (by decide +kernel : numericMixedCheck b394 = true)

def b395 : Bucket := ([530, 130, 225], [[5, 5, 4, 4, 3, 2, 1]])

private theorem hs395 : b395.2.all (fun w => decide (numericShortKey w = b395.1)) = true := by decide +kernel

private theorem pass395 : mixedCheck b395 = true :=
  (numericMixedCheck_eq b395).symm.trans (by decide +kernel : numericMixedCheck b395 = true)

def b396 : Bucket := ([530, 140, 249], [[5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs396 : b396.2.all (fun w => decide (numericShortKey w = b396.1)) = true := by decide +kernel

private theorem pass396 : mixedCheck b396 = true :=
  (numericMixedCheck_eq b396).symm.trans (by decide +kernel : numericMixedCheck b396 = true)

def b397 : Bucket := ([530, 150, 265], [[7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs397 : b397.2.all (fun w => decide (numericShortKey w = b397.1)) = true := by decide +kernel

private theorem pass397 : mixedCheck b397 = true :=
  (numericMixedCheck_eq b397).symm.trans (by decide +kernel : numericMixedCheck b397 = true)

def b398 : Bucket := ([531, 132, 232], [[5, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs398 : b398.2.all (fun w => decide (numericShortKey w = b398.1)) = true := by decide +kernel

private theorem pass398 : mixedCheck b398 = true :=
  (numericMixedCheck_eq b398).symm.trans (by decide +kernel : numericMixedCheck b398 = true)

def b399 : Bucket := ([532, 137, 250], [[7, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs399 : b399.2.all (fun w => decide (numericShortKey w = b399.1)) = true := by decide +kernel

private theorem pass399 : mixedCheck b399 = true :=
  (numericMixedCheck_eq b399).symm.trans (by decide +kernel : numericMixedCheck b399 = true)

def b400 : Bucket := ([532, 142, 260], [[6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs400 : b400.2.all (fun w => decide (numericShortKey w = b400.1)) = true := by decide +kernel

private theorem pass400 : mixedCheck b400 = true :=
  (numericMixedCheck_eq b400).symm.trans (by decide +kernel : numericMixedCheck b400 = true)

def b401 : Bucket := ([532, 145, 245], [[5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs401 : b401.2.all (fun w => decide (numericShortKey w = b401.1)) = true := by decide +kernel

private theorem pass401 : mixedCheck b401 = true :=
  (numericMixedCheck_eq b401).symm.trans (by decide +kernel : numericMixedCheck b401 = true)

def b402 : Bucket := ([533, 130, 228], [[6, 4, 3, 3, 3, 3, 2]])

private theorem hs402 : b402.2.all (fun w => decide (numericShortKey w = b402.1)) = true := by decide +kernel

private theorem pass402 : mixedCheck b402 = true :=
  (numericMixedCheck_eq b402).symm.trans (by decide +kernel : numericMixedCheck b402 = true)

def b403 : Bucket := ([533, 142, 258], [[7, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs403 : b403.2.all (fun w => decide (numericShortKey w = b403.1)) = true := by decide +kernel

private theorem pass403 : mixedCheck b403 = true :=
  (numericMixedCheck_eq b403).symm.trans (by decide +kernel : numericMixedCheck b403 = true)

def b404 : Bucket := ([534, 150, 264], [[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs404 : b404.2.all (fun w => decide (numericShortKey w = b404.1)) = true := by decide +kernel

private theorem pass404 : mixedCheck b404 = true :=
  (numericMixedCheck_eq b404).symm.trans (by decide +kernel : numericMixedCheck b404 = true)

def b405 : Bucket := ([536, 149, 262], [[7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs405 : b405.2.all (fun w => decide (numericShortKey w = b405.1)) = true := by decide +kernel

private theorem pass405 : mixedCheck b405 = true :=
  (numericMixedCheck_eq b405).symm.trans (by decide +kernel : numericMixedCheck b405 = true)

def b406 : Bucket := ([537, 134, 235], [[5, 5, 5, 4, 2, 1, 1, 1]])

private theorem hs406 : b406.2.all (fun w => decide (numericShortKey w = b406.1)) = true := by decide +kernel

private theorem pass406 : mixedCheck b406 = true :=
  (numericMixedCheck_eq b406).symm.trans (by decide +kernel : numericMixedCheck b406 = true)

def b407 : Bucket := ([537, 135, 234], [[5, 5, 3, 3, 2, 2, 2, 2]])

private theorem hs407 : b407.2.all (fun w => decide (numericShortKey w = b407.1)) = true := by decide +kernel

private theorem pass407 : mixedCheck b407 = true :=
  (numericMixedCheck_eq b407).symm.trans (by decide +kernel : numericMixedCheck b407 = true)

def b408 : Bucket := ([538, 128, 221], [[6, 5, 5, 4, 3, 1]])

private theorem hs408 : b408.2.all (fun w => decide (numericShortKey w = b408.1)) = true := by decide +kernel

private theorem pass408 : mixedCheck b408 = true :=
  (numericMixedCheck_eq b408).symm.trans (by decide +kernel : numericMixedCheck b408 = true)

def b409 : Bucket := ([538, 139, 252], [[5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs409 : b409.2.all (fun w => decide (numericShortKey w = b409.1)) = true := by decide +kernel

private theorem pass409 : mixedCheck b409 = true :=
  (numericMixedCheck_eq b409).symm.trans (by decide +kernel : numericMixedCheck b409 = true)

def b410 : Bucket := ([539, 136, 236], [[6, 6, 6, 2, 1, 1, 1, 1]])

private theorem hs410 : b410.2.all (fun w => decide (numericShortKey w = b410.1)) = true := by decide +kernel

private theorem pass410 : mixedCheck b410 = true :=
  (numericMixedCheck_eq b410).symm.trans (by decide +kernel : numericMixedCheck b410 = true)

def b411 : Bucket := ([540, 150, 260], [[8, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs411 : b411.2.all (fun w => decide (numericShortKey w = b411.1)) = true := by decide +kernel

private theorem pass411 : mixedCheck b411 = true :=
  (numericMixedCheck_eq b411).symm.trans (by decide +kernel : numericMixedCheck b411 = true)

def b412 : Bucket := ([541, 135, 238], [[5, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs412 : b412.2.all (fun w => decide (numericShortKey w = b412.1)) = true := by decide +kernel

private theorem pass412 : mixedCheck b412 = true :=
  (numericMixedCheck_eq b412).symm.trans (by decide +kernel : numericMixedCheck b412 = true)

def b413 : Bucket := ([541, 147, 255], [[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs413 : b413.2.all (fun w => decide (numericShortKey w = b413.1)) = true := by decide +kernel

private theorem pass413 : mixedCheck b413 = true :=
  (numericMixedCheck_eq b413).symm.trans (by decide +kernel : numericMixedCheck b413 = true)

def b414 : Bucket := ([545, 131, 228], [[6, 5, 5, 4, 2, 2], [6, 6, 4, 4, 3, 1]])

private theorem hs414 : b414.2.all (fun w => decide (numericShortKey w = b414.1)) = true := by decide +kernel

private theorem pass414 : mixedCheck b414 = true :=
  (numericMixedCheck_eq b414).symm.trans (by decide +kernel : numericMixedCheck b414 = true)

def b415 : Bucket := ([545, 133, 230], [[5, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs415 : b415.2.all (fun w => decide (numericShortKey w = b415.1)) = true := by decide +kernel

private theorem pass415 : mixedCheck b415 = true :=
  (numericMixedCheck_eq b415).symm.trans (by decide +kernel : numericMixedCheck b415 = true)

def b416 : Bucket := ([545, 140, 256], [[7, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs416 : b416.2.all (fun w => decide (numericShortKey w = b416.1)) = true := by decide +kernel

private theorem pass416 : mixedCheck b416 = true :=
  (numericMixedCheck_eq b416).symm.trans (by decide +kernel : numericMixedCheck b416 = true)

def b417 : Bucket := ([545, 141, 253], [[6, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs417 : b417.2.all (fun w => decide (numericShortKey w = b417.1)) = true := by decide +kernel

private theorem pass417 : mixedCheck b417 = true :=
  (numericMixedCheck_eq b417).symm.trans (by decide +kernel : numericMixedCheck b417 = true)

def b418 : Bucket := ([546, 130, 230], [[5, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs418 : b418.2.all (fun w => decide (numericShortKey w = b418.1)) = true := by decide +kernel

private theorem pass418 : mixedCheck b418 = true :=
  (numericMixedCheck_eq b418).symm.trans (by decide +kernel : numericMixedCheck b418 = true)

def b419 : Bucket := ([548, 149, 262], [[7, 7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs419 : b419.2.all (fun w => decide (numericShortKey w = b419.1)) = true := by decide +kernel

private theorem pass419 : mixedCheck b419 = true :=
  (numericMixedCheck_eq b419).symm.trans (by decide +kernel : numericMixedCheck b419 = true)

def b420 : Bucket := ([550, 133, 232], [[5, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs420 : b420.2.all (fun w => decide (numericShortKey w = b420.1)) = true := by decide +kernel

private theorem pass420 : mixedCheck b420 = true :=
  (numericMixedCheck_eq b420).symm.trans (by decide +kernel : numericMixedCheck b420 = true)

def b421 : Bucket := ([550, 135, 240], [[5, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs421 : b421.2.all (fun w => decide (numericShortKey w = b421.1)) = true := by decide +kernel

private theorem pass421 : mixedCheck b421 = true :=
  (numericMixedCheck_eq b421).symm.trans (by decide +kernel : numericMixedCheck b421 = true)

def b422 : Bucket := ([550, 136, 240], [[5, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs422 : b422.2.all (fun w => decide (numericShortKey w = b422.1)) = true := by decide +kernel

private theorem pass422 : mixedCheck b422 = true :=
  (numericMixedCheck_eq b422).symm.trans (by decide +kernel : numericMixedCheck b422 = true)

def b423 : Bucket := ([550, 141, 256], [[5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs423 : b423.2.all (fun w => decide (numericShortKey w = b423.1)) = true := by decide +kernel

private theorem pass423 : mixedCheck b423 = true :=
  (numericMixedCheck_eq b423).symm.trans (by decide +kernel : numericMixedCheck b423 = true)

def b424 : Bucket := ([550, 145, 260], [[6, 6, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs424 : b424.2.all (fun w => decide (numericShortKey w = b424.1)) = true := by decide +kernel

private theorem pass424 : mixedCheck b424 = true :=
  (numericMixedCheck_eq b424).symm.trans (by decide +kernel : numericMixedCheck b424 = true)

def b425 : Bucket := ([550, 154, 272], [[9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs425 : b425.2.all (fun w => decide (numericShortKey w = b425.1)) = true := by decide +kernel

private theorem pass425 : mixedCheck b425 = true :=
  (numericMixedCheck_eq b425).symm.trans (by decide +kernel : numericMixedCheck b425 = true)

def b426 : Bucket := ([551, 132, 230], [[6, 5, 5, 3, 3, 2], [6, 6, 5, 3, 3, 1]])

private theorem hs426 : b426.2.all (fun w => decide (numericShortKey w = b426.1)) = true := by decide +kernel

private theorem pass426 : mixedCheck b426 = true :=
  (numericMixedCheck_eq b426).symm.trans (by decide +kernel : numericMixedCheck b426 = true)

def b427 : Bucket := ([551, 134, 242], [[6, 6, 5, 4, 1, 1, 1]])

private theorem hs427 : b427.2.all (fun w => decide (numericShortKey w = b427.1)) = true := by decide +kernel

private theorem pass427 : mixedCheck b427 = true :=
  (numericMixedCheck_eq b427).symm.trans (by decide +kernel : numericMixedCheck b427 = true)

def b428 : Bucket := ([551, 145, 257], [[5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs428 : b428.2.all (fun w => decide (numericShortKey w = b428.1)) = true := by decide +kernel

private theorem pass428 : mixedCheck b428 = true :=
  (numericMixedCheck_eq b428).symm.trans (by decide +kernel : numericMixedCheck b428 = true)

def b429 : Bucket := ([552, 134, 241], [[5, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs429 : b429.2.all (fun w => decide (numericShortKey w = b429.1)) = true := by decide +kernel

private theorem pass429 : mixedCheck b429 = true :=
  (numericMixedCheck_eq b429).symm.trans (by decide +kernel : numericMixedCheck b429 = true)

def b430 : Bucket := ([553, 134, 236], [[6, 6, 6, 2, 2, 1, 1]])

private theorem hs430 : b430.2.all (fun w => decide (numericShortKey w = b430.1)) = true := by decide +kernel

private theorem pass430 : mixedCheck b430 = true :=
  (numericMixedCheck_eq b430).symm.trans (by decide +kernel : numericMixedCheck b430 = true)

def b431 : Bucket := ([553, 148, 268], [[7, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs431 : b431.2.all (fun w => decide (numericShortKey w = b431.1)) = true := by decide +kernel

private theorem pass431 : mixedCheck b431 = true :=
  (numericMixedCheck_eq b431).symm.trans (by decide +kernel : numericMixedCheck b431 = true)

def b432 : Bucket := ([554, 134, 236], [[6, 6, 4, 4, 2, 2]])

private theorem hs432 : b432.2.all (fun w => decide (numericShortKey w = b432.1)) = true := by decide +kernel

private theorem pass432 : mixedCheck b432 = true :=
  (numericMixedCheck_eq b432).symm.trans (by decide +kernel : numericMixedCheck b432 = true)

def b433 : Bucket := ([554, 139, 256], [[5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs433 : b433.2.all (fun w => decide (numericShortKey w = b433.1)) = true := by decide +kernel

private theorem pass433 : mixedCheck b433 = true :=
  (numericMixedCheck_eq b433).symm.trans (by decide +kernel : numericMixedCheck b433 = true)

def b434 : Bucket := ([554, 147, 268], [[7, 7, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs434 : b434.2.all (fun w => decide (numericShortKey w = b434.1)) = true := by decide +kernel

private theorem pass434 : mixedCheck b434 = true :=
  (numericMixedCheck_eq b434).symm.trans (by decide +kernel : numericMixedCheck b434 = true)

def b435 : Bucket := ([554, 148, 273], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs435 : b435.2.all (fun w => decide (numericShortKey w = b435.1)) = true := by decide +kernel

private theorem pass435 : mixedCheck b435 = true :=
  (numericMixedCheck_eq b435).symm.trans (by decide +kernel : numericMixedCheck b435 = true)

def b436 : Bucket := ([555, 144, 261], [[8, 3, 3, 2, 2, 2, 2, 2], [8, 8, 3, 1, 1, 1, 1, 1]])

private theorem hs436 : b436.2.all (fun w => decide (numericShortKey w = b436.1)) = true := by decide +kernel

private theorem pass436 : mixedCheck b436 = true :=
  (numericMixedCheck_eq b436).symm.trans (by decide +kernel : numericMixedCheck b436 = true)

def b437 : Bucket := ([555, 150, 280], [[7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs437 : b437.2.all (fun w => decide (numericShortKey w = b437.1)) = true := by decide +kernel

private theorem pass437 : mixedCheck b437 = true :=
  (numericMixedCheck_eq b437).symm.trans (by decide +kernel : numericMixedCheck b437 = true)

def b438 : Bucket := ([557, 144, 268], [[6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs438 : b438.2.all (fun w => decide (numericShortKey w = b438.1)) = true := by decide +kernel

private theorem pass438 : mixedCheck b438 = true :=
  (numericMixedCheck_eq b438).symm.trans (by decide +kernel : numericMixedCheck b438 = true)

def b439 : Bucket := ([558, 131, 232], [[6, 5, 4, 4, 3, 2], [6, 6, 5, 4, 2, 1]])

private theorem hs439 : b439.2.all (fun w => decide (numericShortKey w = b439.1)) = true := by decide +kernel

private theorem pass439 : mixedCheck b439 = true :=
  (numericMixedCheck_eq b439).symm.trans (by decide +kernel : numericMixedCheck b439 = true)

def b440 : Bucket := ([558, 138, 246], [[5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs440 : b440.2.all (fun w => decide (numericShortKey w = b440.1)) = true := by decide +kernel

private theorem pass440 : mixedCheck b440 = true :=
  (numericMixedCheck_eq b440).symm.trans (by decide +kernel : numericMixedCheck b440 = true)

def b441 : Bucket := ([558, 138, 257], [[6, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs441 : b441.2.all (fun w => decide (numericShortKey w = b441.1)) = true := by decide +kernel

private theorem pass441 : mixedCheck b441 = true :=
  (numericMixedCheck_eq b441).symm.trans (by decide +kernel : numericMixedCheck b441 = true)

def b442 : Bucket := ([559, 153, 273], [[8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs442 : b442.2.all (fun w => decide (numericShortKey w = b442.1)) = true := by decide +kernel

private theorem pass442 : mixedCheck b442 = true :=
  (numericMixedCheck_eq b442).symm.trans (by decide +kernel : numericMixedCheck b442 = true)

def b443 : Bucket := ([559, 154, 278], [[9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs443 : b443.2.all (fun w => decide (numericShortKey w = b443.1)) = true := by decide +kernel

private theorem pass443 : mixedCheck b443 = true :=
  (numericMixedCheck_eq b443).symm.trans (by decide +kernel : numericMixedCheck b443 = true)

def b444 : Bucket := ([560, 146, 269], [[7, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs444 : b444.2.all (fun w => decide (numericShortKey w = b444.1)) = true := by decide +kernel

private theorem pass444 : mixedCheck b444 = true :=
  (numericMixedCheck_eq b444).symm.trans (by decide +kernel : numericMixedCheck b444 = true)

def b445 : Bucket := ([560, 149, 274], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs445 : b445.2.all (fun w => decide (numericShortKey w = b445.1)) = true := by decide +kernel

private theorem pass445 : mixedCheck b445 = true :=
  (numericMixedCheck_eq b445).symm.trans (by decide +kernel : numericMixedCheck b445 = true)

def b446 : Bucket := ([561, 143, 253], [[5, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs446 : b446.2.all (fun w => decide (numericShortKey w = b446.1)) = true := by decide +kernel

private theorem pass446 : mixedCheck b446 = true :=
  (numericMixedCheck_eq b446).symm.trans (by decide +kernel : numericMixedCheck b446 = true)

def b447 : Bucket := ([561, 143, 258], [[7, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs447 : b447.2.all (fun w => decide (numericShortKey w = b447.1)) = true := by decide +kernel

private theorem pass447 : mixedCheck b447 = true :=
  (numericMixedCheck_eq b447).symm.trans (by decide +kernel : numericMixedCheck b447 = true)

def b448 : Bucket := ([563, 132, 236], [[5, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs448 : b448.2.all (fun w => decide (numericShortKey w = b448.1)) = true := by decide +kernel

private theorem pass448 : mixedCheck b448 = true :=
  (numericMixedCheck_eq b448).symm.trans (by decide +kernel : numericMixedCheck b448 = true)

def b449 : Bucket := ([564, 153, 274], [[8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs449 : b449.2.all (fun w => decide (numericShortKey w = b449.1)) = true := by decide +kernel

private theorem pass449 : mixedCheck b449 = true :=
  (numericMixedCheck_eq b449).symm.trans (by decide +kernel : numericMixedCheck b449 = true)

def b450 : Bucket := ([565, 141, 264], [[6, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs450 : b450.2.all (fun w => decide (numericShortKey w = b450.1)) = true := by decide +kernel

private theorem pass450 : mixedCheck b450 = true :=
  (numericMixedCheck_eq b450).symm.trans (by decide +kernel : numericMixedCheck b450 = true)

def b451 : Bucket := ([566, 133, 242], [[5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs451 : b451.2.all (fun w => decide (numericShortKey w = b451.1)) = true := by decide +kernel

private theorem pass451 : mixedCheck b451 = true :=
  (numericMixedCheck_eq b451).symm.trans (by decide +kernel : numericMixedCheck b451 = true)

def b452 : Bucket := ([566, 135, 239], [[6, 6, 4, 3, 3, 2], [6, 6, 5, 3, 2, 2]])

private theorem hs452 : b452.2.all (fun w => decide (numericShortKey w = b452.1)) = true := by decide +kernel

private theorem pass452 : mixedCheck b452 = true :=
  (numericMixedCheck_eq b452).symm.trans (by decide +kernel : numericMixedCheck b452 = true)

def b453 : Bucket := ([566, 141, 253], [[5, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs453 : b453.2.all (fun w => decide (numericShortKey w = b453.1)) = true := by decide +kernel

private theorem pass453 : mixedCheck b453 = true :=
  (numericMixedCheck_eq b453).symm.trans (by decide +kernel : numericMixedCheck b453 = true)

def b454 : Bucket := ([567, 156, 282], [[10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs454 : b454.2.all (fun w => decide (numericShortKey w = b454.1)) = true := by decide +kernel

private theorem pass454 : mixedCheck b454 = true :=
  (numericMixedCheck_eq b454).symm.trans (by decide +kernel : numericMixedCheck b454 = true)

def b455 : Bucket := ([569, 136, 247], [[5, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs455 : b455.2.all (fun w => decide (numericShortKey w = b455.1)) = true := by decide +kernel

private theorem pass455 : mixedCheck b455 = true :=
  (numericMixedCheck_eq b455).symm.trans (by decide +kernel : numericMixedCheck b455 = true)

def b456 : Bucket := ([569, 141, 267], [[7, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs456 : b456.2.all (fun w => decide (numericShortKey w = b456.1)) = true := by decide +kernel

private theorem pass456 : mixedCheck b456 = true :=
  (numericMixedCheck_eq b456).symm.trans (by decide +kernel : numericMixedCheck b456 = true)

def b457 : Bucket := ([569, 145, 264], [[8, 4, 2, 2, 2, 2, 2, 2], [8, 8, 2, 2, 1, 1, 1, 1]])

private theorem hs457 : b457.2.all (fun w => decide (numericShortKey w = b457.1)) = true := by decide +kernel

private theorem pass457 : mixedCheck b457 = true :=
  (numericMixedCheck_eq b457).symm.trans (by decide +kernel : numericMixedCheck b457 = true)

def b458 : Bucket := ([570, 156, 284], [[10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs458 : b458.2.all (fun w => decide (numericShortKey w = b458.1)) = true := by decide +kernel

private theorem pass458 : mixedCheck b458 = true :=
  (numericMixedCheck_eq b458).symm.trans (by decide +kernel : numericMixedCheck b458 = true)

def b459 : Bucket := ([571, 140, 265], [[6, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs459 : b459.2.all (fun w => decide (numericShortKey w = b459.1)) = true := by decide +kernel

private theorem pass459 : mixedCheck b459 = true :=
  (numericMixedCheck_eq b459).symm.trans (by decide +kernel : numericMixedCheck b459 = true)

def b460 : Bucket := ([572, 139, 264], [[6, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs460 : b460.2.all (fun w => decide (numericShortKey w = b460.1)) = true := by decide +kernel

private theorem pass460 : mixedCheck b460 = true :=
  (numericMixedCheck_eq b460).symm.trans (by decide +kernel : numericMixedCheck b460 = true)

def b461 : Bucket := ([573, 147, 281], [[7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs461 : b461.2.all (fun w => decide (numericShortKey w = b461.1)) = true := by decide +kernel

private theorem pass461 : mixedCheck b461 = true :=
  (numericMixedCheck_eq b461).symm.trans (by decide +kernel : numericMixedCheck b461 = true)

def b462 : Bucket := ([575, 135, 244], [[6, 4, 4, 4, 2, 2, 2]])

private theorem hs462 : b462.2.all (fun w => decide (numericShortKey w = b462.1)) = true := by decide +kernel

private theorem pass462 : mixedCheck b462 = true :=
  (numericMixedCheck_eq b462).symm.trans (by decide +kernel : numericMixedCheck b462 = true)

def b463 : Bucket := ([575, 150, 270], [[7, 7, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs463 : b463.2.all (fun w => decide (numericShortKey w = b463.1)) = true := by decide +kernel

private theorem pass463 : mixedCheck b463 = true :=
  (numericMixedCheck_eq b463).symm.trans (by decide +kernel : numericMixedCheck b463 = true)

def b464 : Bucket := ([575, 154, 292], [[8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs464 : b464.2.all (fun w => decide (numericShortKey w = b464.1)) = true := by decide +kernel

private theorem pass464 : mixedCheck b464 = true :=
  (numericMixedCheck_eq b464).symm.trans (by decide +kernel : numericMixedCheck b464 = true)

def b465 : Bucket := ([577, 138, 244], [[6, 5, 5, 2, 2, 2, 2]])

private theorem hs465 : b465.2.all (fun w => decide (numericShortKey w = b465.1)) = true := by decide +kernel

private theorem pass465 : mixedCheck b465 = true :=
  (numericMixedCheck_eq b465).symm.trans (by decide +kernel : numericMixedCheck b465 = true)

def b466 : Bucket := ([577, 146, 274], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs466 : b466.2.all (fun w => decide (numericShortKey w = b466.1)) = true := by decide +kernel

private theorem pass466 : mixedCheck b466 = true :=
  (numericMixedCheck_eq b466).symm.trans (by decide +kernel : numericMixedCheck b466 = true)

def b467 : Bucket := ([577, 150, 276], [[6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs467 : b467.2.all (fun w => decide (numericShortKey w = b467.1)) = true := by decide +kernel

private theorem pass467 : mixedCheck b467 = true :=
  (numericMixedCheck_eq b467).symm.trans (by decide +kernel : numericMixedCheck b467 = true)

def b468 : Bucket := ([577, 151, 281], [[9, 3, 2, 2, 2, 2, 2, 1, 1], [9, 7, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs468 : b468.2.all (fun w => decide (numericShortKey w = b468.1)) = true := by decide +kernel

private theorem pass468 : mixedCheck b468 = true :=
  (numericMixedCheck_eq b468).symm.trans (by decide +kernel : numericMixedCheck b468 = true)

def b469 : Bucket := ([580, 149, 286], [[7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs469 : b469.2.all (fun w => decide (numericShortKey w = b469.1)) = true := by decide +kernel

private theorem pass469 : mixedCheck b469 = true :=
  (numericMixedCheck_eq b469).symm.trans (by decide +kernel : numericMixedCheck b469 = true)

def b470 : Bucket := ([582, 147, 270], [[7, 7, 2, 2, 2, 2, 1, 1]])

private theorem hs470 : b470.2.all (fun w => decide (numericShortKey w = b470.1)) = true := by decide +kernel

private theorem pass470 : mixedCheck b470 = true :=
  (numericMixedCheck_eq b470).symm.trans (by decide +kernel : numericMixedCheck b470 = true)

def b471 : Bucket := ([583, 132, 242], [[6, 4, 4, 3, 3, 3, 1]])

private theorem hs471 : b471.2.all (fun w => decide (numericShortKey w = b471.1)) = true := by decide +kernel

private theorem pass471 : mixedCheck b471 = true :=
  (numericMixedCheck_eq b471).symm.trans (by decide +kernel : numericMixedCheck b471 = true)

def b472 : Bucket := ([583, 147, 276], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs472 : b472.2.all (fun w => decide (numericShortKey w = b472.1)) = true := by decide +kernel

private theorem pass472 : mixedCheck b472 = true :=
  (numericMixedCheck_eq b472).symm.trans (by decide +kernel : numericMixedCheck b472 = true)

def b473 : Bucket := ([583, 152, 280], [[7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs473 : b473.2.all (fun w => decide (numericShortKey w = b473.1)) = true := by decide +kernel

private theorem pass473 : mixedCheck b473 = true :=
  (numericMixedCheck_eq b473).symm.trans (by decide +kernel : numericMixedCheck b473 = true)

def b474 : Bucket := ([584, 143, 272], [[7, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs474 : b474.2.all (fun w => decide (numericShortKey w = b474.1)) = true := by decide +kernel

private theorem pass474 : mixedCheck b474 = true :=
  (numericMixedCheck_eq b474).symm.trans (by decide +kernel : numericMixedCheck b474 = true)

def b475 : Bucket := ([584, 152, 279], [[7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs475 : b475.2.all (fun w => decide (numericShortKey w = b475.1)) = true := by decide +kernel

private theorem pass475 : mixedCheck b475 = true :=
  (numericMixedCheck_eq b475).symm.trans (by decide +kernel : numericMixedCheck b475 = true)

def b476 : Bucket := ([585, 134, 244], [[5, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs476 : b476.2.all (fun w => decide (numericShortKey w = b476.1)) = true := by decide +kernel

private theorem pass476 : mixedCheck b476 = true :=
  (numericMixedCheck_eq b476).symm.trans (by decide +kernel : numericMixedCheck b476 = true)

def b477 : Bucket := ([585, 140, 253], [[5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs477 : b477.2.all (fun w => decide (numericShortKey w = b477.1)) = true := by decide +kernel

private theorem pass477 : mixedCheck b477 = true :=
  (numericMixedCheck_eq b477).symm.trans (by decide +kernel : numericMixedCheck b477 = true)

def b478 : Bucket := ([585, 154, 289], [[8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs478 : b478.2.all (fun w => decide (numericShortKey w = b478.1)) = true := by decide +kernel

private theorem pass478 : mixedCheck b478 = true :=
  (numericMixedCheck_eq b478).symm.trans (by decide +kernel : numericMixedCheck b478 = true)

def b479 : Bucket := ([586, 149, 280], [[6, 6, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs479 : b479.2.all (fun w => decide (numericShortKey w = b479.1)) = true := by decide +kernel

private theorem pass479 : mixedCheck b479 = true :=
  (numericMixedCheck_eq b479).symm.trans (by decide +kernel : numericMixedCheck b479 = true)

def b480 : Bucket := ([587, 150, 279], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs480 : b480.2.all (fun w => decide (numericShortKey w = b480.1)) = true := by decide +kernel

private theorem pass480 : mixedCheck b480 = true :=
  (numericMixedCheck_eq b480).symm.trans (by decide +kernel : numericMixedCheck b480 = true)

def b481 : Bucket := ([588, 150, 288], [[8, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs481 : b481.2.all (fun w => decide (numericShortKey w = b481.1)) = true := by decide +kernel

private theorem pass481 : mixedCheck b481 = true :=
  (numericMixedCheck_eq b481).symm.trans (by decide +kernel : numericMixedCheck b481 = true)

def b482 : Bucket := ([589, 144, 273], [[7, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs482 : b482.2.all (fun w => decide (numericShortKey w = b482.1)) = true := by decide +kernel

private theorem pass482 : mixedCheck b482 = true :=
  (numericMixedCheck_eq b482).symm.trans (by decide +kernel : numericMixedCheck b482 = true)

def b483 : Bucket := ([590, 144, 268], [[6, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs483 : b483.2.all (fun w => decide (numericShortKey w = b483.1)) = true := by decide +kernel

private theorem pass483 : mixedCheck b483 = true :=
  (numericMixedCheck_eq b483).symm.trans (by decide +kernel : numericMixedCheck b483 = true)

def b484 : Bucket := ([590, 154, 301], [[8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs484 : b484.2.all (fun w => decide (numericShortKey w = b484.1)) = true := by decide +kernel

private theorem pass484 : mixedCheck b484 = true :=
  (numericMixedCheck_eq b484).symm.trans (by decide +kernel : numericMixedCheck b484 = true)

def b485 : Bucket := ([591, 138, 252], [[5, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs485 : b485.2.all (fun w => decide (numericShortKey w = b485.1)) = true := by decide +kernel

private theorem pass485 : mixedCheck b485 = true :=
  (numericMixedCheck_eq b485).symm.trans (by decide +kernel : numericMixedCheck b485 = true)

def b486 : Bucket := ([591, 143, 268], [[5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs486 : b486.2.all (fun w => decide (numericShortKey w = b486.1)) = true := by decide +kernel

private theorem pass486 : mixedCheck b486 = true :=
  (numericMixedCheck_eq b486).symm.trans (by decide +kernel : numericMixedCheck b486 = true)

def b487 : Bucket := ([591, 147, 281], [[6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs487 : b487.2.all (fun w => decide (numericShortKey w = b487.1)) = true := by decide +kernel

private theorem pass487 : mixedCheck b487 = true :=
  (numericMixedCheck_eq b487).symm.trans (by decide +kernel : numericMixedCheck b487 = true)

def b488 : Bucket := ([591, 152, 286], [[7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs488 : b488.2.all (fun w => decide (numericShortKey w = b488.1)) = true := by decide +kernel

private theorem pass488 : mixedCheck b488 = true :=
  (numericMixedCheck_eq b488).symm.trans (by decide +kernel : numericMixedCheck b488 = true)

def b489 : Bucket := ([591, 153, 293], [[8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs489 : b489.2.all (fun w => decide (numericShortKey w = b489.1)) = true := by decide +kernel

private theorem pass489 : mixedCheck b489 = true :=
  (numericMixedCheck_eq b489).symm.trans (by decide +kernel : numericMixedCheck b489 = true)

def b490 : Bucket := ([592, 138, 258], [[6, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs490 : b490.2.all (fun w => decide (numericShortKey w = b490.1)) = true := by decide +kernel

private theorem pass490 : mixedCheck b490 = true :=
  (numericMixedCheck_eq b490).symm.trans (by decide +kernel : numericMixedCheck b490 = true)

def b491 : Bucket := ([592, 142, 262], [[5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs491 : b491.2.all (fun w => decide (numericShortKey w = b491.1)) = true := by decide +kernel

private theorem pass491 : mixedCheck b491 = true :=
  (numericMixedCheck_eq b491).symm.trans (by decide +kernel : numericMixedCheck b491 = true)

def b492 : Bucket := ([592, 145, 264], [[5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs492 : b492.2.all (fun w => decide (numericShortKey w = b492.1)) = true := by decide +kernel

private theorem pass492 : mixedCheck b492 = true :=
  (numericMixedCheck_eq b492).symm.trans (by decide +kernel : numericMixedCheck b492 = true)

def b493 : Bucket := ([593, 134, 246], [[6, 5, 3, 3, 3, 3, 1]])

private theorem hs493 : b493.2.all (fun w => decide (numericShortKey w = b493.1)) = true := by decide +kernel

private theorem pass493 : mixedCheck b493 = true :=
  (numericMixedCheck_eq b493).symm.trans (by decide +kernel : numericMixedCheck b493 = true)

def b494 : Bucket := ([594, 138, 258], [[5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs494 : b494.2.all (fun w => decide (numericShortKey w = b494.1)) = true := by decide +kernel

private theorem pass494 : mixedCheck b494 = true :=
  (numericMixedCheck_eq b494).symm.trans (by decide +kernel : numericMixedCheck b494 = true)

def b495 : Bucket := ([594, 144, 264], [[5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs495 : b495.2.all (fun w => decide (numericShortKey w = b495.1)) = true := by decide +kernel

private theorem pass495 : mixedCheck b495 = true :=
  (numericMixedCheck_eq b495).symm.trans (by decide +kernel : numericMixedCheck b495 = true)

def b496 : Bucket := ([594, 156, 293], [[9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs496 : b496.2.all (fun w => decide (numericShortKey w = b496.1)) = true := by decide +kernel

private theorem pass496 : mixedCheck b496 = true :=
  (numericMixedCheck_eq b496).symm.trans (by decide +kernel : numericMixedCheck b496 = true)

def b497 : Bucket := ([595, 139, 256], [[6, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs497 : b497.2.all (fun w => decide (numericShortKey w = b497.1)) = true := by decide +kernel

private theorem pass497 : mixedCheck b497 = true :=
  (numericMixedCheck_eq b497).symm.trans (by decide +kernel : numericMixedCheck b497 = true)

def b498 : Bucket := ([595, 151, 286], [[7, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs498 : b498.2.all (fun w => decide (numericShortKey w = b498.1)) = true := by decide +kernel

private theorem pass498 : mixedCheck b498 = true :=
  (numericMixedCheck_eq b498).symm.trans (by decide +kernel : numericMixedCheck b498 = true)

def b499 : Bucket := ([596, 136, 252], [[5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs499 : b499.2.all (fun w => decide (numericShortKey w = b499.1)) = true := by decide +kernel

private theorem pass499 : mixedCheck b499 = true :=
  (numericMixedCheck_eq b499).symm.trans (by decide +kernel : numericMixedCheck b499 = true)

def b500 : Bucket := ([596, 141, 260], [[5, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs500 : b500.2.all (fun w => decide (numericShortKey w = b500.1)) = true := by decide +kernel

private theorem pass500 : mixedCheck b500 = true :=
  (numericMixedCheck_eq b500).symm.trans (by decide +kernel : numericMixedCheck b500 = true)

def b501 : Bucket := ([596, 143, 278], [[6, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs501 : b501.2.all (fun w => decide (numericShortKey w = b501.1)) = true := by decide +kernel

private theorem pass501 : mixedCheck b501 = true :=
  (numericMixedCheck_eq b501).symm.trans (by decide +kernel : numericMixedCheck b501 = true)

def b502 : Bucket := ([597, 137, 254], [[5, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs502 : b502.2.all (fun w => decide (numericShortKey w = b502.1)) = true := by decide +kernel

private theorem pass502 : mixedCheck b502 = true :=
  (numericMixedCheck_eq b502).symm.trans (by decide +kernel : numericMixedCheck b502 = true)

def b503 : Bucket := ([597, 147, 275], [[7, 6, 2, 2, 2, 2, 2, 1]])

private theorem hs503 : b503.2.all (fun w => decide (numericShortKey w = b503.1)) = true := by decide +kernel

private theorem pass503 : mixedCheck b503 = true :=
  (numericMixedCheck_eq b503).symm.trans (by decide +kernel : numericMixedCheck b503 = true)

def b504 : Bucket := ([598, 141, 256], [[6, 6, 4, 2, 2, 2, 2]])

private theorem hs504 : b504.2.all (fun w => decide (numericShortKey w = b504.1)) = true := by decide +kernel

private theorem pass504 : mixedCheck b504 = true :=
  (numericMixedCheck_eq b504).symm.trans (by decide +kernel : numericMixedCheck b504 = true)

def b505 : Bucket := ([599, 150, 292], [[8, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs505 : b505.2.all (fun w => decide (numericShortKey w = b505.1)) = true := by decide +kernel

private theorem pass505 : mixedCheck b505 = true :=
  (numericMixedCheck_eq b505).symm.trans (by decide +kernel : numericMixedCheck b505 = true)

def b506 : Bucket := ([600, 140, 261], [[5, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs506 : b506.2.all (fun w => decide (numericShortKey w = b506.1)) = true := by decide +kernel

private theorem pass506 : mixedCheck b506 = true :=
  (numericMixedCheck_eq b506).symm.trans (by decide +kernel : numericMixedCheck b506 = true)

def b507 : Bucket := ([600, 156, 307], [[9, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs507 : b507.2.all (fun w => decide (numericShortKey w = b507.1)) = true := by decide +kernel

private theorem pass507 : mixedCheck b507 = true :=
  (numericMixedCheck_eq b507).symm.trans (by decide +kernel : numericMixedCheck b507 = true)

def b508 : Bucket := ([601, 141, 263], [[5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs508 : b508.2.all (fun w => decide (numericShortKey w = b508.1)) = true := by decide +kernel

private theorem pass508 : mixedCheck b508 = true :=
  (numericMixedCheck_eq b508).symm.trans (by decide +kernel : numericMixedCheck b508 = true)

def b509 : Bucket := ([601, 142, 266], [[5, 5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs509 : b509.2.all (fun w => decide (numericShortKey w = b509.1)) = true := by decide +kernel

private theorem pass509 : mixedCheck b509 = true :=
  (numericMixedCheck_eq b509).symm.trans (by decide +kernel : numericMixedCheck b509 = true)

def b510 : Bucket := ([601, 148, 292], [[7, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs510 : b510.2.all (fun w => decide (numericShortKey w = b510.1)) = true := by decide +kernel

private theorem pass510 : mixedCheck b510 = true :=
  (numericMixedCheck_eq b510).symm.trans (by decide +kernel : numericMixedCheck b510 = true)

def b511 : Bucket := ([601, 154, 297], [[8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs511 : b511.2.all (fun w => decide (numericShortKey w = b511.1)) = true := by decide +kernel

private theorem pass511 : mixedCheck b511 = true :=
  (numericMixedCheck_eq b511).symm.trans (by decide +kernel : numericMixedCheck b511 = true)

def b512 : Bucket := ([601, 155, 295], [[9, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs512 : b512.2.all (fun w => decide (numericShortKey w = b512.1)) = true := by decide +kernel

private theorem pass512 : mixedCheck b512 = true :=
  (numericMixedCheck_eq b512).symm.trans (by decide +kernel : numericMixedCheck b512 = true)

def b513 : Bucket := ([603, 147, 273], [[5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs513 : b513.2.all (fun w => decide (numericShortKey w = b513.1)) = true := by decide +kernel

private theorem pass513 : mixedCheck b513 = true :=
  (numericMixedCheck_eq b513).symm.trans (by decide +kernel : numericMixedCheck b513 = true)

def b514 : Bucket := ([605, 134, 251], [[6, 4, 4, 4, 3, 2, 1]])

private theorem hs514 : b514.2.all (fun w => decide (numericShortKey w = b514.1)) = true := by decide +kernel

private theorem pass514 : mixedCheck b514 = true :=
  (numericMixedCheck_eq b514).symm.trans (by decide +kernel : numericMixedCheck b514 = true)

def b515 : Bucket := ([605, 136, 254], [[6, 4, 4, 3, 3, 2, 2]])

private theorem hs515 : b515.2.all (fun w => decide (numericShortKey w = b515.1)) = true := by decide +kernel

private theorem pass515 : mixedCheck b515 = true :=
  (numericMixedCheck_eq b515).symm.trans (by decide +kernel : numericMixedCheck b515 = true)

def b516 : Bucket := ([605, 138, 256], [[5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs516 : b516.2.all (fun w => decide (numericShortKey w = b516.1)) = true := by decide +kernel

private theorem pass516 : mixedCheck b516 = true :=
  (numericMixedCheck_eq b516).symm.trans (by decide +kernel : numericMixedCheck b516 = true)

def b517 : Bucket := ([605, 141, 268], [[6, 6, 4, 4, 1, 1, 1, 1]])

private theorem hs517 : b517.2.all (fun w => decide (numericShortKey w = b517.1)) = true := by decide +kernel

private theorem pass517 : mixedCheck b517 = true :=
  (numericMixedCheck_eq b517).symm.trans (by decide +kernel : numericMixedCheck b517 = true)

def b518 : Bucket := ([605, 150, 286], [[6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs518 : b518.2.all (fun w => decide (numericShortKey w = b518.1)) = true := by decide +kernel

private theorem pass518 : mixedCheck b518 = true :=
  (numericMixedCheck_eq b518).symm.trans (by decide +kernel : numericMixedCheck b518 = true)

def b519 : Bucket := ([605, 156, 310], [[9, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs519 : b519.2.all (fun w => decide (numericShortKey w = b519.1)) = true := by decide +kernel

private theorem pass519 : mixedCheck b519 = true :=
  (numericMixedCheck_eq b519).symm.trans (by decide +kernel : numericMixedCheck b519 = true)

def b520 : Bucket := ([607, 146, 286], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs520 : b520.2.all (fun w => decide (numericShortKey w = b520.1)) = true := by decide +kernel

private theorem pass520 : mixedCheck b520 = true :=
  (numericMixedCheck_eq b520).symm.trans (by decide +kernel : numericMixedCheck b520 = true)

def b521 : Bucket := ([607, 147, 285], [[6, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs521 : b521.2.all (fun w => decide (numericShortKey w = b521.1)) = true := by decide +kernel

private theorem pass521 : mixedCheck b521 = true :=
  (numericMixedCheck_eq b521).symm.trans (by decide +kernel : numericMixedCheck b521 = true)

def b522 : Bucket := ([608, 141, 259], [[6, 6, 3, 3, 2, 2, 2]])

private theorem hs522 : b522.2.all (fun w => decide (numericShortKey w = b522.1)) = true := by decide +kernel

private theorem pass522 : mixedCheck b522 = true :=
  (numericMixedCheck_eq b522).symm.trans (by decide +kernel : numericMixedCheck b522 = true)

def b523 : Bucket := ([609, 140, 260], [[6, 6, 5, 2, 2, 2, 1]])

private theorem hs523 : b523.2.all (fun w => decide (numericShortKey w = b523.1)) = true := by decide +kernel

private theorem pass523 : mixedCheck b523 = true :=
  (numericMixedCheck_eq b523).symm.trans (by decide +kernel : numericMixedCheck b523 = true)

def b524 : Bucket := ([609, 153, 301], [[8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs524 : b524.2.all (fun w => decide (numericShortKey w = b524.1)) = true := by decide +kernel

private theorem pass524 : mixedCheck b524 = true :=
  (numericMixedCheck_eq b524).symm.trans (by decide +kernel : numericMixedCheck b524 = true)

def b525 : Bucket := ([610, 150, 285], [[7, 7, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs525 : b525.2.all (fun w => decide (numericShortKey w = b525.1)) = true := by decide +kernel

private theorem pass525 : mixedCheck b525 = true :=
  (numericMixedCheck_eq b525).symm.trans (by decide +kernel : numericMixedCheck b525 = true)

def b526 : Bucket := ([610, 156, 303], [[9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs526 : b526.2.all (fun w => decide (numericShortKey w = b526.1)) = true := by decide +kernel

private theorem pass526 : mixedCheck b526 = true :=
  (numericMixedCheck_eq b526).symm.trans (by decide +kernel : numericMixedCheck b526 = true)

def b527 : Bucket := ([611, 157, 303], [[10, 3, 2, 2, 2, 1, 1, 1, 1, 1], [10, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs527 : b527.2.all (fun w => decide (numericShortKey w = b527.1)) = true := by decide +kernel

private theorem pass527 : mixedCheck b527 = true :=
  (numericMixedCheck_eq b527).symm.trans (by decide +kernel : numericMixedCheck b527 = true)

def b528 : Bucket := ([612, 141, 268], [[5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs528 : b528.2.all (fun w => decide (numericShortKey w = b528.1)) = true := by decide +kernel

private theorem pass528 : mixedCheck b528 = true :=
  (numericMixedCheck_eq b528).symm.trans (by decide +kernel : numericMixedCheck b528 = true)

def b529 : Bucket := ([612, 142, 269], [[5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs529 : b529.2.all (fun w => decide (numericShortKey w = b529.1)) = true := by decide +kernel

private theorem pass529 : mixedCheck b529 = true :=
  (numericMixedCheck_eq b529).symm.trans (by decide +kernel : numericMixedCheck b529 = true)

def b530 : Bucket := ([612, 145, 286], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs530 : b530.2.all (fun w => decide (numericShortKey w = b530.1)) = true := by decide +kernel

private theorem pass530 : mixedCheck b530 = true :=
  (numericMixedCheck_eq b530).symm.trans (by decide +kernel : numericMixedCheck b530 = true)

def b531 : Bucket := ([612, 147, 276], [[5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs531 : b531.2.all (fun w => decide (numericShortKey w = b531.1)) = true := by decide +kernel

private theorem pass531 : mixedCheck b531 = true :=
  (numericMixedCheck_eq b531).symm.trans (by decide +kernel : numericMixedCheck b531 = true)

def b532 : Bucket := ([612, 147, 290], [[8, 3, 3, 3, 3, 2, 1, 1], [8, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs532 : b532.2.all (fun w => decide (numericShortKey w = b532.1)) = true := by decide +kernel

private theorem pass532 : mixedCheck b532 = true :=
  (numericMixedCheck_eq b532).symm.trans (by decide +kernel : numericMixedCheck b532 = true)

def b533 : Bucket := ([613, 148, 290], [[6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs533 : b533.2.all (fun w => decide (numericShortKey w = b533.1)) = true := by decide +kernel

private theorem pass533 : mixedCheck b533 = true :=
  (numericMixedCheck_eq b533).symm.trans (by decide +kernel : numericMixedCheck b533 = true)

def b534 : Bucket := ([614, 147, 289], [[6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs534 : b534.2.all (fun w => decide (numericShortKey w = b534.1)) = true := by decide +kernel

private theorem pass534 : mixedCheck b534 = true :=
  (numericMixedCheck_eq b534).symm.trans (by decide +kernel : numericMixedCheck b534 = true)

def b535 : Bucket := ([615, 150, 300], [[8, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs535 : b535.2.all (fun w => decide (numericShortKey w = b535.1)) = true := by decide +kernel

private theorem pass535 : mixedCheck b535 = true :=
  (numericMixedCheck_eq b535).symm.trans (by decide +kernel : numericMixedCheck b535 = true)

def b536 : Bucket := ([616, 138, 259], [[6, 5, 3, 3, 3, 2, 2]])

private theorem hs536 : b536.2.all (fun w => decide (numericShortKey w = b536.1)) = true := by decide +kernel

private theorem pass536 : mixedCheck b536 = true :=
  (numericMixedCheck_eq b536).symm.trans (by decide +kernel : numericMixedCheck b536 = true)

def b537 : Bucket := ([616, 155, 304], [[9, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs537 : b537.2.all (fun w => decide (numericShortKey w = b537.1)) = true := by decide +kernel

private theorem pass537 : mixedCheck b537 = true :=
  (numericMixedCheck_eq b537).symm.trans (by decide +kernel : numericMixedCheck b537 = true)

def b538 : Bucket := ([616, 157, 306], [[9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs538 : b538.2.all (fun w => decide (numericShortKey w = b538.1)) = true := by decide +kernel

private theorem pass538 : mixedCheck b538 = true :=
  (numericMixedCheck_eq b538).symm.trans (by decide +kernel : numericMixedCheck b538 = true)

def b539 : Bucket := ([617, 139, 260], [[5, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs539 : b539.2.all (fun w => decide (numericShortKey w = b539.1)) = true := by decide +kernel

private theorem pass539 : mixedCheck b539 = true :=
  (numericMixedCheck_eq b539).symm.trans (by decide +kernel : numericMixedCheck b539 = true)

def b540 : Bucket := ([617, 145, 273], [[6, 6, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs540 : b540.2.all (fun w => decide (numericShortKey w = b540.1)) = true := by decide +kernel

private theorem pass540 : mixedCheck b540 = true :=
  (numericMixedCheck_eq b540).symm.trans (by decide +kernel : numericMixedCheck b540 = true)

def b541 : Bucket := ([618, 137, 260], [[5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs541 : b541.2.all (fun w => decide (numericShortKey w = b541.1)) = true := by decide +kernel

private theorem pass541 : mixedCheck b541 = true :=
  (numericMixedCheck_eq b541).symm.trans (by decide +kernel : numericMixedCheck b541 = true)

def b542 : Bucket := ([618, 151, 292], [[8, 7, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs542 : b542.2.all (fun w => decide (numericShortKey w = b542.1)) = true := by decide +kernel

private theorem pass542 : mixedCheck b542 = true :=
  (numericMixedCheck_eq b542).symm.trans (by decide +kernel : numericMixedCheck b542 = true)

def b543 : Bucket := ([618, 153, 290], [[7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs543 : b543.2.all (fun w => decide (numericShortKey w = b543.1)) = true := by decide +kernel

private theorem pass543 : mixedCheck b543 = true :=
  (numericMixedCheck_eq b543).symm.trans (by decide +kernel : numericMixedCheck b543 = true)

def b544 : Bucket := ([620, 137, 260], [[7, 4, 3, 3, 3, 3, 1], [7, 6, 6, 2, 1, 1, 1]])

private theorem hs544 : b544.2.all (fun w => decide (numericShortKey w = b544.1)) = true := by decide +kernel

private theorem pass544 : mixedCheck b544 = true :=
  (numericMixedCheck_eq b544).symm.trans (by decide +kernel : numericMixedCheck b544 = true)

def b545 : Bucket := ([620, 144, 286], [[6, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs545 : b545.2.all (fun w => decide (numericShortKey w = b545.1)) = true := by decide +kernel

private theorem pass545 : mixedCheck b545 = true :=
  (numericMixedCheck_eq b545).symm.trans (by decide +kernel : numericMixedCheck b545 = true)

def b546 : Bucket := ([620, 148, 292], [[8, 3, 3, 3, 2, 2, 2, 1], [8, 7, 4, 1, 1, 1, 1, 1]])

private theorem hs546 : b546.2.all (fun w => decide (numericShortKey w = b546.1)) = true := by decide +kernel

private theorem pass546 : mixedCheck b546 = true :=
  (numericMixedCheck_eq b546).symm.trans (by decide +kernel : numericMixedCheck b546 = true)

def b547 : Bucket := ([621, 144, 276], [[5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs547 : b547.2.all (fun w => decide (numericShortKey w = b547.1)) = true := by decide +kernel

private theorem pass547 : mixedCheck b547 = true :=
  (numericMixedCheck_eq b547).symm.trans (by decide +kernel : numericMixedCheck b547 = true)

def b548 : Bucket := ([622, 141, 271], [[5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs548 : b548.2.all (fun w => decide (numericShortKey w = b548.1)) = true := by decide +kernel

private theorem pass548 : mixedCheck b548 = true :=
  (numericMixedCheck_eq b548).symm.trans (by decide +kernel : numericMixedCheck b548 = true)

def b549 : Bucket := ([622, 148, 278], [[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs549 : b549.2.all (fun w => decide (numericShortKey w = b549.1)) = true := by decide +kernel

private theorem pass549 : mixedCheck b549 = true :=
  (numericMixedCheck_eq b549).symm.trans (by decide +kernel : numericMixedCheck b549 = true)

def b550 : Bucket := ([623, 140, 263], [[6, 6, 3, 3, 3, 2, 1]])

private theorem hs550 : b550.2.all (fun w => decide (numericShortKey w = b550.1)) = true := by decide +kernel

private theorem pass550 : mixedCheck b550 = true :=
  (numericMixedCheck_eq b550).symm.trans (by decide +kernel : numericMixedCheck b550 = true)

def b551 : Bucket := ([623, 142, 273], [[6, 6, 5, 3, 1, 1, 1, 1]])

private theorem hs551 : b551.2.all (fun w => decide (numericShortKey w = b551.1)) = true := by decide +kernel

private theorem pass551 : mixedCheck b551 = true :=
  (numericMixedCheck_eq b551).symm.trans (by decide +kernel : numericMixedCheck b551 = true)

def b552 : Bucket := ([623, 145, 273], [[5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs552 : b552.2.all (fun w => decide (numericShortKey w = b552.1)) = true := by decide +kernel

private theorem pass552 : mixedCheck b552 = true :=
  (numericMixedCheck_eq b552).symm.trans (by decide +kernel : numericMixedCheck b552 = true)

def b553 : Bucket := ([623, 149, 280], [[6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs553 : b553.2.all (fun w => decide (numericShortKey w = b553.1)) = true := by decide +kernel

private theorem pass553 : mixedCheck b553 = true :=
  (numericMixedCheck_eq b553).symm.trans (by decide +kernel : numericMixedCheck b553 = true)

def b554 : Bucket := ([624, 138, 262], [[5, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs554 : b554.2.all (fun w => decide (numericShortKey w = b554.1)) = true := by decide +kernel

private theorem pass554 : mixedCheck b554 = true :=
  (numericMixedCheck_eq b554).symm.trans (by decide +kernel : numericMixedCheck b554 = true)

def b555 : Bucket := ([624, 146, 293], [[7, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs555 : b555.2.all (fun w => decide (numericShortKey w = b555.1)) = true := by decide +kernel

private theorem pass555 : mixedCheck b555 = true :=
  (numericMixedCheck_eq b555).symm.trans (by decide +kernel : numericMixedCheck b555 = true)

def b556 : Bucket := ([624, 157, 310], [[9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs556 : b556.2.all (fun w => decide (numericShortKey w = b556.1)) = true := by decide +kernel

private theorem pass556 : mixedCheck b556 = true :=
  (numericMixedCheck_eq b556).symm.trans (by decide +kernel : numericMixedCheck b556 = true)

def b557 : Bucket := ([625, 153, 294], [[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs557 : b557.2.all (fun w => decide (numericShortKey w = b557.1)) = true := by decide +kernel

private theorem pass557 : mixedCheck b557 = true :=
  (numericMixedCheck_eq b557).symm.trans (by decide +kernel : numericMixedCheck b557 = true)

def b558 : Bucket := ([626, 145, 277], [[5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs558 : b558.2.all (fun w => decide (numericShortKey w = b558.1)) = true := by decide +kernel

private theorem pass558 : mixedCheck b558 = true :=
  (numericMixedCheck_eq b558).symm.trans (by decide +kernel : numericMixedCheck b558 = true)

def b559 : Bucket := ([627, 150, 296], [[6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs559 : b559.2.all (fun w => decide (numericShortKey w = b559.1)) = true := by decide +kernel

private theorem pass559 : mixedCheck b559 = true :=
  (numericMixedCheck_eq b559).symm.trans (by decide +kernel : numericMixedCheck b559 = true)

def b560 : Bucket := ([629, 136, 262], [[6, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs560 : b560.2.all (fun w => decide (numericShortKey w = b560.1)) = true := by decide +kernel

private theorem pass560 : mixedCheck b560 = true :=
  (numericMixedCheck_eq b560).symm.trans (by decide +kernel : numericMixedCheck b560 = true)

def b561 : Bucket := ([629, 149, 286], [[6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs561 : b561.2.all (fun w => decide (numericShortKey w = b561.1)) = true := by decide +kernel

private theorem pass561 : mixedCheck b561 = true :=
  (numericMixedCheck_eq b561).symm.trans (by decide +kernel : numericMixedCheck b561 = true)

def b562 : Bucket := ([629, 158, 313], [[10, 3, 3, 2, 1, 1, 1, 1, 1, 1], [10, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs562 : b562.2.all (fun w => decide (numericShortKey w = b562.1)) = true := by decide +kernel

private theorem pass562 : mixedCheck b562 = true :=
  (numericMixedCheck_eq b562).symm.trans (by decide +kernel : numericMixedCheck b562 = true)

def b563 : Bucket := ([630, 141, 264], [[6, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs563 : b563.2.all (fun w => decide (numericShortKey w = b563.1)) = true := by decide +kernel

private theorem pass563 : mixedCheck b563 = true :=
  (numericMixedCheck_eq b563).symm.trans (by decide +kernel : numericMixedCheck b563 = true)

def b564 : Bucket := ([630, 147, 282], [[5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs564 : b564.2.all (fun w => decide (numericShortKey w = b564.1)) = true := by decide +kernel

private theorem pass564 : mixedCheck b564 = true :=
  (numericMixedCheck_eq b564).symm.trans (by decide +kernel : numericMixedCheck b564 = true)

def b565 : Bucket := ([631, 147, 294], [[6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs565 : b565.2.all (fun w => decide (numericShortKey w = b565.1)) = true := by decide +kernel

private theorem pass565 : mixedCheck b565 = true :=
  (numericMixedCheck_eq b565).symm.trans (by decide +kernel : numericMixedCheck b565 = true)

def b566 : Bucket := ([632, 138, 268], [[6, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs566 : b566.2.all (fun w => decide (numericShortKey w = b566.1)) = true := by decide +kernel

private theorem pass566 : mixedCheck b566 = true :=
  (numericMixedCheck_eq b566).symm.trans (by decide +kernel : numericMixedCheck b566 = true)

def b567 : Bucket := ([634, 142, 274], [[5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs567 : b567.2.all (fun w => decide (numericShortKey w = b567.1)) = true := by decide +kernel

private theorem pass567 : mixedCheck b567 = true :=
  (numericMixedCheck_eq b567).symm.trans (by decide +kernel : numericMixedCheck b567 = true)

def b568 : Bucket := ([635, 145, 275], [[5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs568 : b568.2.all (fun w => decide (numericShortKey w = b568.1)) = true := by decide +kernel

private theorem pass568 : mixedCheck b568 = true :=
  (numericMixedCheck_eq b568).symm.trans (by decide +kernel : numericMixedCheck b568 = true)

def b569 : Bucket := ([635, 146, 283], [[5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs569 : b569.2.all (fun w => decide (numericShortKey w = b569.1)) = true := by decide +kernel

private theorem pass569 : mixedCheck b569 = true :=
  (numericMixedCheck_eq b569).symm.trans (by decide +kernel : numericMixedCheck b569 = true)

def b570 : Bucket := ([636, 143, 278], [[5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs570 : b570.2.all (fun w => decide (numericShortKey w = b570.1)) = true := by decide +kernel

private theorem pass570 : mixedCheck b570 = true :=
  (numericMixedCheck_eq b570).symm.trans (by decide +kernel : numericMixedCheck b570 = true)

def b571 : Bucket := ([636, 145, 280], [[5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs571 : b571.2.all (fun w => decide (numericShortKey w = b571.1)) = true := by decide +kernel

private theorem pass571 : mixedCheck b571 = true :=
  (numericMixedCheck_eq b571).symm.trans (by decide +kernel : numericMixedCheck b571 = true)

def b572 : Bucket := ([636, 147, 285], [[5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs572 : b572.2.all (fun w => decide (numericShortKey w = b572.1)) = true := by decide +kernel

private theorem pass572 : mixedCheck b572 = true :=
  (numericMixedCheck_eq b572).symm.trans (by decide +kernel : numericMixedCheck b572 = true)

def b573 : Bucket := ([637, 139, 266], [[6, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs573 : b573.2.all (fun w => decide (numericShortKey w = b573.1)) = true := by decide +kernel

private theorem pass573 : mixedCheck b573 = true :=
  (numericMixedCheck_eq b573).symm.trans (by decide +kernel : numericMixedCheck b573 = true)

def b574 : Bucket := ([637, 147, 277], [[6, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs574 : b574.2.all (fun w => decide (numericShortKey w = b574.1)) = true := by decide +kernel

private theorem pass574 : mixedCheck b574 = true :=
  (numericMixedCheck_eq b574).symm.trans (by decide +kernel : numericMixedCheck b574 = true)

def b575 : Bucket := ([637, 155, 304], [[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs575 : b575.2.all (fun w => decide (numericShortKey w = b575.1)) = true := by decide +kernel

private theorem pass575 : mixedCheck b575 = true :=
  (numericMixedCheck_eq b575).symm.trans (by decide +kernel : numericMixedCheck b575 = true)

def b576 : Bucket := ([638, 139, 267], [[5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs576 : b576.2.all (fun w => decide (numericShortKey w = b576.1)) = true := by decide +kernel

private theorem pass576 : mixedCheck b576 = true :=
  (numericMixedCheck_eq b576).symm.trans (by decide +kernel : numericMixedCheck b576 = true)

def b577 : Bucket := ([638, 152, 305], [[7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs577 : b577.2.all (fun w => decide (numericShortKey w = b577.1)) = true := by decide +kernel

private theorem pass577 : mixedCheck b577 = true :=
  (numericMixedCheck_eq b577).symm.trans (by decide +kernel : numericMixedCheck b577 = true)

def b578 : Bucket := ([640, 152, 298], [[8, 7, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs578 : b578.2.all (fun w => decide (numericShortKey w = b578.1)) = true := by decide +kernel

private theorem pass578 : mixedCheck b578 = true :=
  (numericMixedCheck_eq b578).symm.trans (by decide +kernel : numericMixedCheck b578 = true)

def b579 : Bucket := ([641, 141, 273], [[5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs579 : b579.2.all (fun w => decide (numericShortKey w = b579.1)) = true := by decide +kernel

private theorem pass579 : mixedCheck b579 = true :=
  (numericMixedCheck_eq b579).symm.trans (by decide +kernel : numericMixedCheck b579 = true)

def b580 : Bucket := ([641, 149, 290], [[6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs580 : b580.2.all (fun w => decide (numericShortKey w = b580.1)) = true := by decide +kernel

private theorem pass580 : mixedCheck b580 = true :=
  (numericMixedCheck_eq b580).symm.trans (by decide +kernel : numericMixedCheck b580 = true)

def b581 : Bucket := ([641, 150, 292], [[6, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs581 : b581.2.all (fun w => decide (numericShortKey w = b581.1)) = true := by decide +kernel

private theorem pass581 : mixedCheck b581 = true :=
  (numericMixedCheck_eq b581).symm.trans (by decide +kernel : numericMixedCheck b581 = true)

def b582 : Bucket := ([642, 147, 298], [[7, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs582 : b582.2.all (fun w => decide (numericShortKey w = b582.1)) = true := by decide +kernel

private theorem pass582 : mixedCheck b582 = true :=
  (numericMixedCheck_eq b582).symm.trans (by decide +kernel : numericMixedCheck b582 = true)

def b583 : Bucket := ([642, 151, 286], [[6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs583 : b583.2.all (fun w => decide (numericShortKey w = b583.1)) = true := by decide +kernel

private theorem pass583 : mixedCheck b583 = true :=
  (numericMixedCheck_eq b583).symm.trans (by decide +kernel : numericMixedCheck b583 = true)

def b584 : Bucket := ([642, 156, 309], [[8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs584 : b584.2.all (fun w => decide (numericShortKey w = b584.1)) = true := by decide +kernel

private theorem pass584 : mixedCheck b584 = true :=
  (numericMixedCheck_eq b584).symm.trans (by decide +kernel : numericMixedCheck b584 = true)

def b585 : Bucket := ([644, 140, 269], [[5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs585 : b585.2.all (fun w => decide (numericShortKey w = b585.1)) = true := by decide +kernel

private theorem pass585 : mixedCheck b585 = true :=
  (numericMixedCheck_eq b585).symm.trans (by decide +kernel : numericMixedCheck b585 = true)

def b586 : Bucket := ([644, 141, 274], [[7, 4, 3, 3, 3, 2, 2], [7, 7, 5, 2, 1, 1, 1]])

private theorem hs586 : b586.2.all (fun w => decide (numericShortKey w = b586.1)) = true := by decide +kernel

private theorem pass586 : mixedCheck b586 = true :=
  (numericMixedCheck_eq b586).symm.trans (by decide +kernel : numericMixedCheck b586 = true)

def b587 : Bucket := ([645, 144, 281], [[6, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs587 : b587.2.all (fun w => decide (numericShortKey w = b587.1)) = true := by decide +kernel

private theorem pass587 : mixedCheck b587 = true :=
  (numericMixedCheck_eq b587).symm.trans (by decide +kernel : numericMixedCheck b587 = true)

def b588 : Bucket := ([646, 139, 274], [[7, 4, 4, 4, 3, 1, 1], [7, 5, 5, 4, 1, 1, 1]])

private theorem hs588 : b588.2.all (fun w => decide (numericShortKey w = b588.1)) = true := by decide +kernel

private theorem pass588 : mixedCheck b588 = true :=
  (numericMixedCheck_eq b588).symm.trans (by decide +kernel : numericMixedCheck b588 = true)

def b589 : Bucket := ([647, 137, 262], [[6, 5, 5, 3, 3, 1, 1]])

private theorem hs589 : b589.2.all (fun w => decide (numericShortKey w = b589.1)) = true := by decide +kernel

private theorem pass589 : mixedCheck b589 = true :=
  (numericMixedCheck_eq b589).symm.trans (by decide +kernel : numericMixedCheck b589 = true)

def b590 : Bucket := ([647, 152, 310], [[7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs590 : b590.2.all (fun w => decide (numericShortKey w = b590.1)) = true := by decide +kernel

private theorem pass590 : mixedCheck b590 = true :=
  (numericMixedCheck_eq b590).symm.trans (by decide +kernel : numericMixedCheck b590 = true)

def b591 : Bucket := ([647, 155, 313], [[8, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs591 : b591.2.all (fun w => decide (numericShortKey w = b591.1)) = true := by decide +kernel

private theorem pass591 : mixedCheck b591 = true :=
  (numericMixedCheck_eq b591).symm.trans (by decide +kernel : numericMixedCheck b591 = true)

def b592 : Bucket := ([648, 136, 261], [[6, 5, 5, 4, 2, 1, 1]])

private theorem hs592 : b592.2.all (fun w => decide (numericShortKey w = b592.1)) = true := by decide +kernel

private theorem pass592 : mixedCheck b592 = true :=
  (numericMixedCheck_eq b592).symm.trans (by decide +kernel : numericMixedCheck b592 = true)

def b593 : Bucket := ([650, 147, 295], [[7, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs593 : b593.2.all (fun w => decide (numericShortKey w = b593.1)) = true := by decide +kernel

private theorem pass593 : mixedCheck b593 = true :=
  (numericMixedCheck_eq b593).symm.trans (by decide +kernel : numericMixedCheck b593 = true)

def b594 : Bucket := ([650, 149, 304], [[7, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs594 : b594.2.all (fun w => decide (numericShortKey w = b594.1)) = true := by decide +kernel

private theorem pass594 : mixedCheck b594 = true :=
  (numericMixedCheck_eq b594).symm.trans (by decide +kernel : numericMixedCheck b594 = true)

def b595 : Bucket := ([650, 155, 309], [[8, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs595 : b595.2.all (fun w => decide (numericShortKey w = b595.1)) = true := by decide +kernel

private theorem pass595 : mixedCheck b595 = true :=
  (numericMixedCheck_eq b595).symm.trans (by decide +kernel : numericMixedCheck b595 = true)

def b596 : Bucket := ([652, 151, 306], [[8, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs596 : b596.2.all (fun w => decide (numericShortKey w = b596.1)) = true := by decide +kernel

private theorem pass596 : mixedCheck b596 = true :=
  (numericMixedCheck_eq b596).symm.trans (by decide +kernel : numericMixedCheck b596 = true)

def b597 : Bucket := ([653, 136, 263], [[6, 5, 4, 4, 3, 1, 1]])

private theorem hs597 : b597.2.all (fun w => decide (numericShortKey w = b597.1)) = true := by decide +kernel

private theorem pass597 : mixedCheck b597 = true :=
  (numericMixedCheck_eq b597).symm.trans (by decide +kernel : numericMixedCheck b597 = true)

def b598 : Bucket := ([653, 145, 283], [[6, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs598 : b598.2.all (fun w => decide (numericShortKey w = b598.1)) = true := by decide +kernel

private theorem pass598 : mixedCheck b598 = true :=
  (numericMixedCheck_eq b598).symm.trans (by decide +kernel : numericMixedCheck b598 = true)

def b599 : Bucket := ([654, 145, 277], [[6, 6, 3, 2, 2, 2, 2, 1]])

private theorem hs599 : b599.2.all (fun w => decide (numericShortKey w = b599.1)) = true := by decide +kernel

private theorem pass599 : mixedCheck b599 = true :=
  (numericMixedCheck_eq b599).symm.trans (by decide +kernel : numericMixedCheck b599 = true)

def b600 : Bucket := ([655, 153, 309], [[7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs600 : b600.2.all (fun w => decide (numericShortKey w = b600.1)) = true := by decide +kernel

private theorem pass600 : mixedCheck b600 = true :=
  (numericMixedCheck_eq b600).symm.trans (by decide +kernel : numericMixedCheck b600 = true)

def b601 : Bucket := ([656, 150, 306], [[7, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs601 : b601.2.all (fun w => decide (numericShortKey w = b601.1)) = true := by decide +kernel

private theorem pass601 : mixedCheck b601 = true :=
  (numericMixedCheck_eq b601).symm.trans (by decide +kernel : numericMixedCheck b601 = true)

def b602 : Bucket := ([657, 146, 285], [[5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs602 : b602.2.all (fun w => decide (numericShortKey w = b602.1)) = true := by decide +kernel

private theorem pass602 : mixedCheck b602 = true :=
  (numericMixedCheck_eq b602).symm.trans (by decide +kernel : numericMixedCheck b602 = true)

def b603 : Bucket := ([658, 150, 303], [[7, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs603 : b603.2.all (fun w => decide (numericShortKey w = b603.1)) = true := by decide +kernel

private theorem pass603 : mixedCheck b603 = true :=
  (numericMixedCheck_eq b603).symm.trans (by decide +kernel : numericMixedCheck b603 = true)

def b604 : Bucket := ([658, 153, 312], [[8, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs604 : b604.2.all (fun w => decide (numericShortKey w = b604.1)) = true := by decide +kernel

private theorem pass604 : mixedCheck b604 = true :=
  (numericMixedCheck_eq b604).symm.trans (by decide +kernel : numericMixedCheck b604 = true)

def b605 : Bucket := ([659, 139, 270], [[6, 6, 4, 4, 2, 1, 1]])

private theorem hs605 : b605.2.all (fun w => decide (numericShortKey w = b605.1)) = true := by decide +kernel

private theorem pass605 : mixedCheck b605 = true :=
  (numericMixedCheck_eq b605).symm.trans (by decide +kernel : numericMixedCheck b605 = true)

def b606 : Bucket := ([659, 144, 283], [[6, 6, 3, 3, 3, 1, 1, 1]])

private theorem hs606 : b606.2.all (fun w => decide (numericShortKey w = b606.1)) = true := by decide +kernel

private theorem pass606 : mixedCheck b606 = true :=
  (numericMixedCheck_eq b606).symm.trans (by decide +kernel : numericMixedCheck b606 = true)

def b607 : Bucket := ([659, 151, 303], [[8, 5, 2, 2, 2, 2, 2, 1], [8, 7, 2, 2, 2, 1, 1, 1]])

private theorem hs607 : b607.2.all (fun w => decide (numericShortKey w = b607.1)) = true := by decide +kernel

private theorem pass607 : mixedCheck b607 = true :=
  (numericMixedCheck_eq b607).symm.trans (by decide +kernel : numericMixedCheck b607 = true)

def b608 : Bucket := ([661, 150, 292], [[6, 6, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs608 : b608.2.all (fun w => decide (numericShortKey w = b608.1)) = true := by decide +kernel

private theorem pass608 : mixedCheck b608 = true :=
  (numericMixedCheck_eq b608).symm.trans (by decide +kernel : numericMixedCheck b608 = true)

def b609 : Bucket := ([662, 142, 280], [[5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs609 : b609.2.all (fun w => decide (numericShortKey w = b609.1)) = true := by decide +kernel

private theorem pass609 : mixedCheck b609 = true :=
  (numericMixedCheck_eq b609).symm.trans (by decide +kernel : numericMixedCheck b609 = true)

def b610 : Bucket := ([664, 142, 280], [[6, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs610 : b610.2.all (fun w => decide (numericShortKey w = b610.1)) = true := by decide +kernel

private theorem pass610 : mixedCheck b610 = true :=
  (numericMixedCheck_eq b610).symm.trans (by decide +kernel : numericMixedCheck b610 = true)

def b611 : Bucket := ([664, 144, 283], [[6, 6, 5, 2, 2, 1, 1, 1]])

private theorem hs611 : b611.2.all (fun w => decide (numericShortKey w = b611.1)) = true := by decide +kernel

private theorem pass611 : mixedCheck b611 = true :=
  (numericMixedCheck_eq b611).symm.trans (by decide +kernel : numericMixedCheck b611 = true)

def b612 : Bucket := ([664, 151, 292], [[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs612 : b612.2.all (fun w => decide (numericShortKey w = b612.1)) = true := by decide +kernel

private theorem pass612 : mixedCheck b612 = true :=
  (numericMixedCheck_eq b612).symm.trans (by decide +kernel : numericMixedCheck b612 = true)

def b613 : Bucket := ([664, 152, 307], [[7, 6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs613 : b613.2.all (fun w => decide (numericShortKey w = b613.1)) = true := by decide +kernel

private theorem pass613 : mixedCheck b613 = true :=
  (numericMixedCheck_eq b613).symm.trans (by decide +kernel : numericMixedCheck b613 = true)

def b614 : Bucket := ([665, 140, 272], [[6, 6, 4, 3, 3, 1, 1]])

private theorem hs614 : b614.2.all (fun w => decide (numericShortKey w = b614.1)) = true := by decide +kernel

private theorem pass614 : mixedCheck b614 = true :=
  (numericMixedCheck_eq b614).symm.trans (by decide +kernel : numericMixedCheck b614 = true)

def b615 : Bucket := ([665, 146, 290], [[5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs615 : b615.2.all (fun w => decide (numericShortKey w = b615.1)) = true := by decide +kernel

private theorem pass615 : mixedCheck b615 = true :=
  (numericMixedCheck_eq b615).symm.trans (by decide +kernel : numericMixedCheck b615 = true)

def b616 : Bucket := ([666, 144, 282], [[7, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs616 : b616.2.all (fun w => decide (numericShortKey w = b616.1)) = true := by decide +kernel

private theorem pass616 : mixedCheck b616 = true :=
  (numericMixedCheck_eq b616).symm.trans (by decide +kernel : numericMixedCheck b616 = true)

def b617 : Bucket := ([667, 152, 310], [[8, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs617 : b617.2.all (fun w => decide (numericShortKey w = b617.1)) = true := by decide +kernel

private theorem pass617 : mixedCheck b617 = true :=
  (numericMixedCheck_eq b617).symm.trans (by decide +kernel : numericMixedCheck b617 = true)

def b618 : Bucket := ([667, 158, 319], [[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs618 : b618.2.all (fun w => decide (numericShortKey w = b618.1)) = true := by decide +kernel

private theorem pass618 : mixedCheck b618 = true :=
  (numericMixedCheck_eq b618).symm.trans (by decide +kernel : numericMixedCheck b618 = true)

def b619 : Bucket := ([668, 152, 315], [[7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs619 : b619.2.all (fun w => decide (numericShortKey w = b619.1)) = true := by decide +kernel

private theorem pass619 : mixedCheck b619 = true :=
  (numericMixedCheck_eq b619).symm.trans (by decide +kernel : numericMixedCheck b619 = true)

def b620 : Bucket := ([670, 148, 304], [[8, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs620 : b620.2.all (fun w => decide (numericShortKey w = b620.1)) = true := by decide +kernel

private theorem pass620 : mixedCheck b620 = true :=
  (numericMixedCheck_eq b620).symm.trans (by decide +kernel : numericMixedCheck b620 = true)

def b621 : Bucket := ([670, 151, 300], [[6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs621 : b621.2.all (fun w => decide (numericShortKey w = b621.1)) = true := by decide +kernel

private theorem pass621 : mixedCheck b621 = true :=
  (numericMixedCheck_eq b621).symm.trans (by decide +kernel : numericMixedCheck b621 = true)

def b622 : Bucket := ([671, 145, 287], [[5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs622 : b622.2.all (fun w => decide (numericShortKey w = b622.1)) = true := by decide +kernel

private theorem pass622 : mixedCheck b622 = true :=
  (numericMixedCheck_eq b622).symm.trans (by decide +kernel : numericMixedCheck b622 = true)

def b623 : Bucket := ([671, 154, 312], [[7, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs623 : b623.2.all (fun w => decide (numericShortKey w = b623.1)) = true := by decide +kernel

private theorem pass623 : mixedCheck b623 = true :=
  (numericMixedCheck_eq b623).symm.trans (by decide +kernel : numericMixedCheck b623 = true)

def b624 : Bucket := ([674, 140, 274], [[6, 6, 5, 3, 2, 1, 1]])

private theorem hs624 : b624.2.all (fun w => decide (numericShortKey w = b624.1)) = true := by decide +kernel

private theorem pass624 : mixedCheck b624 = true :=
  (numericMixedCheck_eq b624).symm.trans (by decide +kernel : numericMixedCheck b624 = true)

def b625 : Bucket := ([674, 140, 278], [[6, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs625 : b625.2.all (fun w => decide (numericShortKey w = b625.1)) = true := by decide +kernel

private theorem pass625 : mixedCheck b625 = true :=
  (numericMixedCheck_eq b625).symm.trans (by decide +kernel : numericMixedCheck b625 = true)

def b626 : Bucket := ([674, 144, 284], [[5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs626 : b626.2.all (fun w => decide (numericShortKey w = b626.1)) = true := by decide +kernel

private theorem pass626 : mixedCheck b626 = true :=
  (numericMixedCheck_eq b626).symm.trans (by decide +kernel : numericMixedCheck b626 = true)

def b627 : Bucket := ([674, 148, 296], [[6, 6, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs627 : b627.2.all (fun w => decide (numericShortKey w = b627.1)) = true := by decide +kernel

private theorem pass627 : mixedCheck b627 = true :=
  (numericMixedCheck_eq b627).symm.trans (by decide +kernel : numericMixedCheck b627 = true)

def b628 : Bucket := ([675, 148, 296], [[7, 7, 3, 3, 1, 1, 1, 1]])

private theorem hs628 : b628.2.all (fun w => decide (numericShortKey w = b628.1)) = true := by decide +kernel

private theorem pass628 : mixedCheck b628 = true :=
  (numericMixedCheck_eq b628).symm.trans (by decide +kernel : numericMixedCheck b628 = true)

def b629 : Bucket := ([675, 155, 325], [[8, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs629 : b629.2.all (fun w => decide (numericShortKey w = b629.1)) = true := by decide +kernel

private theorem pass629 : mixedCheck b629 = true :=
  (numericMixedCheck_eq b629).symm.trans (by decide +kernel : numericMixedCheck b629 = true)

def b630 : Bucket := ([675, 156, 324], [[8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs630 : b630.2.all (fun w => decide (numericShortKey w = b630.1)) = true := by decide +kernel

private theorem pass630 : mixedCheck b630 = true :=
  (numericMixedCheck_eq b630).symm.trans (by decide +kernel : numericMixedCheck b630 = true)

def b631 : Bucket := ([675, 156, 326], [[9, 3, 3, 3, 2, 1, 1, 1, 1], [9, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs631 : b631.2.all (fun w => decide (numericShortKey w = b631.1)) = true := by decide +kernel

private theorem pass631 : mixedCheck b631 = true :=
  (numericMixedCheck_eq b631).symm.trans (by decide +kernel : numericMixedCheck b631 = true)

def b632 : Bucket := ([676, 151, 316], [[7, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs632 : b632.2.all (fun w => decide (numericShortKey w = b632.1)) = true := by decide +kernel

private theorem pass632 : mixedCheck b632 = true :=
  (numericMixedCheck_eq b632).symm.trans (by decide +kernel : numericMixedCheck b632 = true)

def b633 : Bucket := ([677, 158, 326], [[9, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs633 : b633.2.all (fun w => decide (numericShortKey w = b633.1)) = true := by decide +kernel

private theorem pass633 : mixedCheck b633 = true :=
  (numericMixedCheck_eq b633).symm.trans (by decide +kernel : numericMixedCheck b633 = true)

def b634 : Bucket := ([677, 159, 324], [[10, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs634 : b634.2.all (fun w => decide (numericShortKey w = b634.1)) = true := by decide +kernel

private theorem pass634 : mixedCheck b634 = true :=
  (numericMixedCheck_eq b634).symm.trans (by decide +kernel : numericMixedCheck b634 = true)

def b635 : Bucket := ([678, 153, 318], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs635 : b635.2.all (fun w => decide (numericShortKey w = b635.1)) = true := by decide +kernel

private theorem pass635 : mixedCheck b635 = true :=
  (numericMixedCheck_eq b635).symm.trans (by decide +kernel : numericMixedCheck b635 = true)

def b636 : Bucket := ([679, 144, 286], [[5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs636 : b636.2.all (fun w => decide (numericShortKey w = b636.1)) = true := by decide +kernel

private theorem pass636 : mixedCheck b636 = true :=
  (numericMixedCheck_eq b636).symm.trans (by decide +kernel : numericMixedCheck b636 = true)

def b637 : Bucket := ([680, 146, 283], [[7, 6, 3, 2, 2, 2, 2], [7, 7, 3, 2, 2, 2, 1]])

private theorem hs637 : b637.2.all (fun w => decide (numericShortKey w = b637.1)) = true := by decide +kernel

private theorem pass637 : mixedCheck b637 = true :=
  (numericMixedCheck_eq b637).symm.trans (by decide +kernel : numericMixedCheck b637 = true)

def b638 : Bucket := ([681, 156, 318], [[8, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs638 : b638.2.all (fun w => decide (numericShortKey w = b638.1)) = true := by decide +kernel

private theorem pass638 : mixedCheck b638 = true :=
  (numericMixedCheck_eq b638).symm.trans (by decide +kernel : numericMixedCheck b638 = true)

def b639 : Bucket := ([683, 151, 297], [[6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs639 : b639.2.all (fun w => decide (numericShortKey w = b639.1)) = true := by decide +kernel

private theorem pass639 : mixedCheck b639 = true :=
  (numericMixedCheck_eq b639).symm.trans (by decide +kernel : numericMixedCheck b639 = true)

def b640 : Bucket := ([683, 157, 321], [[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs640 : b640.2.all (fun w => decide (numericShortKey w = b640.1)) = true := by decide +kernel

private theorem pass640 : mixedCheck b640 = true :=
  (numericMixedCheck_eq b640).symm.trans (by decide +kernel : numericMixedCheck b640 = true)

def b641 : Bucket := ([685, 141, 282], [[6, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs641 : b641.2.all (fun w => decide (numericShortKey w = b641.1)) = true := by decide +kernel

private theorem pass641 : mixedCheck b641 = true :=
  (numericMixedCheck_eq b641).symm.trans (by decide +kernel : numericMixedCheck b641 = true)

def b642 : Bucket := ([685, 142, 286], [[7, 4, 4, 4, 2, 2, 1], [7, 6, 4, 4, 1, 1, 1]])

private theorem hs642 : b642.2.all (fun w => decide (numericShortKey w = b642.1)) = true := by decide +kernel

private theorem pass642 : mixedCheck b642 = true :=
  (numericMixedCheck_eq b642).symm.trans (by decide +kernel : numericMixedCheck b642 = true)

def b643 : Bucket := ([685, 153, 322], [[8, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs643 : b643.2.all (fun w => decide (numericShortKey w = b643.1)) = true := by decide +kernel

private theorem pass643 : mixedCheck b643 = true :=
  (numericMixedCheck_eq b643).symm.trans (by decide +kernel : numericMixedCheck b643 = true)

def b644 : Bucket := ([686, 156, 325], [[9, 3, 3, 2, 2, 2, 1, 1, 1], [9, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs644 : b644.2.all (fun w => decide (numericShortKey w = b644.1)) = true := by decide +kernel

private theorem pass644 : mixedCheck b644 = true :=
  (numericMixedCheck_eq b644).symm.trans (by decide +kernel : numericMixedCheck b644 = true)

def b645 : Bucket := ([687, 141, 275], [[6, 5, 4, 3, 2, 2, 2]])

private theorem hs645 : b645.2.all (fun w => decide (numericShortKey w = b645.1)) = true := by decide +kernel

private theorem pass645 : mixedCheck b645 = true :=
  (numericMixedCheck_eq b645).symm.trans (by decide +kernel : numericMixedCheck b645 = true)

def b646 : Bucket := ([687, 144, 285], [[6, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs646 : b646.2.all (fun w => decide (numericShortKey w = b646.1)) = true := by decide +kernel

private theorem pass646 : mixedCheck b646 = true :=
  (numericMixedCheck_eq b646).symm.trans (by decide +kernel : numericMixedCheck b646 = true)

def b647 : Bucket := ([688, 158, 331], [[9, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs647 : b647.2.all (fun w => decide (numericShortKey w = b647.1)) = true := by decide +kernel

private theorem pass647 : mixedCheck b647 = true :=
  (numericMixedCheck_eq b647).symm.trans (by decide +kernel : numericMixedCheck b647 = true)

def b648 : Bucket := ([690, 139, 274], [[6, 5, 4, 4, 2, 2, 1]])

private theorem hs648 : b648.2.all (fun w => decide (numericShortKey w = b648.1)) = true := by decide +kernel

private theorem pass648 : mixedCheck b648 = true :=
  (numericMixedCheck_eq b648).symm.trans (by decide +kernel : numericMixedCheck b648 = true)

def b649 : Bucket := ([690, 144, 289], [[7, 4, 4, 3, 2, 2, 2], [7, 7, 4, 3, 1, 1, 1]])

private theorem hs649 : b649.2.all (fun w => decide (numericShortKey w = b649.1)) = true := by decide +kernel

private theorem pass649 : mixedCheck b649 = true :=
  (numericMixedCheck_eq b649).symm.trans (by decide +kernel : numericMixedCheck b649 = true)

def b650 : Bucket := ([690, 144, 290], [[6, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs650 : b650.2.all (fun w => decide (numericShortKey w = b650.1)) = true := by decide +kernel

private theorem pass650 : mixedCheck b650 = true :=
  (numericMixedCheck_eq b650).symm.trans (by decide +kernel : numericMixedCheck b650 = true)

def b651 : Bucket := ([690, 153, 316], [[8, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs651 : b651.2.all (fun w => decide (numericShortKey w = b651.1)) = true := by decide +kernel

private theorem pass651 : mixedCheck b651 = true :=
  (numericMixedCheck_eq b651).symm.trans (by decide +kernel : numericMixedCheck b651 = true)

def b652 : Bucket := ([690, 155, 321], [[7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs652 : b652.2.all (fun w => decide (numericShortKey w = b652.1)) = true := by decide +kernel

private theorem pass652 : mixedCheck b652 = true :=
  (numericMixedCheck_eq b652).symm.trans (by decide +kernel : numericMixedCheck b652 = true)

def b653 : Bucket := ([691, 140, 274], [[6, 5, 5, 3, 2, 2, 1]])

private theorem hs653 : b653.2.all (fun w => decide (numericShortKey w = b653.1)) = true := by decide +kernel

private theorem pass653 : mixedCheck b653 = true :=
  (numericMixedCheck_eq b653).symm.trans (by decide +kernel : numericMixedCheck b653 = true)

def b654 : Bucket := ([692, 155, 327], [[8, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs654 : b654.2.all (fun w => decide (numericShortKey w = b654.1)) = true := by decide +kernel

private theorem pass654 : mixedCheck b654 = true :=
  (numericMixedCheck_eq b654).symm.trans (by decide +kernel : numericMixedCheck b654 = true)

def b655 : Bucket := ([700, 151, 302], [[7, 7, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs655 : b655.2.all (fun w => decide (numericShortKey w = b655.1)) = true := by decide +kernel

private theorem pass655 : mixedCheck b655 = true :=
  (numericMixedCheck_eq b655).symm.trans (by decide +kernel : numericMixedCheck b655 = true)

def b656 : Bucket := ([701, 146, 298], [[6, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs656 : b656.2.all (fun w => decide (numericShortKey w = b656.1)) = true := by decide +kernel

private theorem pass656 : mixedCheck b656 = true :=
  (numericMixedCheck_eq b656).symm.trans (by decide +kernel : numericMixedCheck b656 = true)

def b657 : Bucket := ([701, 147, 301], [[6, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs657 : b657.2.all (fun w => decide (numericShortKey w = b657.1)) = true := by decide +kernel

private theorem pass657 : mixedCheck b657 = true :=
  (numericMixedCheck_eq b657).symm.trans (by decide +kernel : numericMixedCheck b657 = true)

def b658 : Bucket := ([701, 154, 324], [[7, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs658 : b658.2.all (fun w => decide (numericShortKey w = b658.1)) = true := by decide +kernel

private theorem pass658 : mixedCheck b658 = true :=
  (numericMixedCheck_eq b658).symm.trans (by decide +kernel : numericMixedCheck b658 = true)

def b659 : Bucket := ([701, 157, 330], [[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs659 : b659.2.all (fun w => decide (numericShortKey w = b659.1)) = true := by decide +kernel

private theorem pass659 : mixedCheck b659 = true :=
  (numericMixedCheck_eq b659).symm.trans (by decide +kernel : numericMixedCheck b659 = true)

def b660 : Bucket := ([704, 154, 316], [[7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs660 : b660.2.all (fun w => decide (numericShortKey w = b660.1)) = true := by decide +kernel

private theorem pass660 : mixedCheck b660 = true :=
  (numericMixedCheck_eq b660).symm.trans (by decide +kernel : numericMixedCheck b660 = true)

def b661 : Bucket := ([705, 150, 305], [[6, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs661 : b661.2.all (fun w => decide (numericShortKey w = b661.1)) = true := by decide +kernel

private theorem pass661 : mixedCheck b661 = true :=
  (numericMixedCheck_eq b661).symm.trans (by decide +kernel : numericMixedCheck b661 = true)

def b662 : Bucket := ([706, 154, 314], [[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs662 : b662.2.all (fun w => decide (numericShortKey w = b662.1)) = true := by decide +kernel

private theorem pass662 : mixedCheck b662 = true :=
  (numericMixedCheck_eq b662).symm.trans (by decide +kernel : numericMixedCheck b662 = true)

def b663 : Bucket := ([707, 145, 291], [[6, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs663 : b663.2.all (fun w => decide (numericShortKey w = b663.1)) = true := by decide +kernel

private theorem pass663 : mixedCheck b663 = true :=
  (numericMixedCheck_eq b663).symm.trans (by decide +kernel : numericMixedCheck b663 = true)

def b664 : Bucket := ([707, 145, 298], [[6, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs664 : b664.2.all (fun w => decide (numericShortKey w = b664.1)) = true := by decide +kernel

private theorem pass664 : mixedCheck b664 = true :=
  (numericMixedCheck_eq b664).symm.trans (by decide +kernel : numericMixedCheck b664 = true)

def b665 : Bucket := ([707, 147, 296], [[6, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs665 : b665.2.all (fun w => decide (numericShortKey w = b665.1)) = true := by decide +kernel

private theorem pass665 : mixedCheck b665 = true :=
  (numericMixedCheck_eq b665).symm.trans (by decide +kernel : numericMixedCheck b665 = true)

def b666 : Bucket := ([708, 154, 320], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs666 : b666.2.all (fun w => decide (numericShortKey w = b666.1)) = true := by decide +kernel

private theorem pass666 : mixedCheck b666 = true :=
  (numericMixedCheck_eq b666).symm.trans (by decide +kernel : numericMixedCheck b666 = true)

def b667 : Bucket := ([710, 148, 301], [[7, 7, 4, 2, 1, 1, 1, 1]])

private theorem hs667 : b667.2.all (fun w => decide (numericShortKey w = b667.1)) = true := by decide +kernel

private theorem pass667 : mixedCheck b667 = true :=
  (numericMixedCheck_eq b667).symm.trans (by decide +kernel : numericMixedCheck b667 = true)

def b668 : Bucket := ([711, 143, 285], [[6, 6, 4, 3, 2, 2, 1]])

private theorem hs668 : b668.2.all (fun w => decide (numericShortKey w = b668.1)) = true := by decide +kernel

private theorem pass668 : mixedCheck b668 = true :=
  (numericMixedCheck_eq b668).symm.trans (by decide +kernel : numericMixedCheck b668 = true)

def b669 : Bucket := ([711, 156, 332], [[8, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs669 : b669.2.all (fun w => decide (numericShortKey w = b669.1)) = true := by decide +kernel

private theorem pass669 : mixedCheck b669 = true :=
  (numericMixedCheck_eq b669).symm.trans (by decide +kernel : numericMixedCheck b669 = true)

def b670 : Bucket := ([712, 147, 298], [[6, 6, 4, 2, 2, 2, 1, 1]])

private theorem hs670 : b670.2.all (fun w => decide (numericShortKey w = b670.1)) = true := by decide +kernel

private theorem pass670 : mixedCheck b670 = true :=
  (numericMixedCheck_eq b670).symm.trans (by decide +kernel : numericMixedCheck b670 = true)

def b671 : Bucket := ([712, 157, 332], [[9, 4, 2, 2, 2, 2, 1, 1, 1], [9, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs671 : b671.2.all (fun w => decide (numericShortKey w = b671.1)) = true := by decide +kernel

private theorem pass671 : mixedCheck b671 = true :=
  (numericMixedCheck_eq b671).symm.trans (by decide +kernel : numericMixedCheck b671 = true)

def b672 : Bucket := ([713, 143, 290], [[6, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs672 : b672.2.all (fun w => decide (numericShortKey w = b672.1)) = true := by decide +kernel

private theorem pass672 : mixedCheck b672 = true :=
  (numericMixedCheck_eq b672).symm.trans (by decide +kernel : numericMixedCheck b672 = true)

def b673 : Bucket := ([713, 146, 294], [[7, 5, 4, 2, 2, 2, 2], [7, 7, 3, 3, 2, 1, 1]])

private theorem hs673 : b673.2.all (fun w => decide (numericShortKey w = b673.1)) = true := by decide +kernel

private theorem pass673 : mixedCheck b673 = true :=
  (numericMixedCheck_eq b673).symm.trans (by decide +kernel : numericMixedCheck b673 = true)

def b674 : Bucket := ([714, 143, 293], [[7, 4, 4, 3, 3, 2, 1], [7, 6, 5, 3, 1, 1, 1]])

private theorem hs674 : b674.2.all (fun w => decide (numericShortKey w = b674.1)) = true := by decide +kernel

private theorem pass674 : mixedCheck b674 = true :=
  (numericMixedCheck_eq b674).symm.trans (by decide +kernel : numericMixedCheck b674 = true)

def b675 : Bucket := ([715, 140, 280], [[6, 5, 4, 3, 3, 2, 1]])

private theorem hs675 : b675.2.all (fun w => decide (numericShortKey w = b675.1)) = true := by decide +kernel

private theorem pass675 : mixedCheck b675 = true :=
  (numericMixedCheck_eq b675).symm.trans (by decide +kernel : numericMixedCheck b675 = true)

def b676 : Bucket := ([715, 151, 310], [[6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs676 : b676.2.all (fun w => decide (numericShortKey w = b676.1)) = true := by decide +kernel

private theorem pass676 : mixedCheck b676 = true :=
  (numericMixedCheck_eq b676).symm.trans (by decide +kernel : numericMixedCheck b676 = true)

def b677 : Bucket := ([715, 159, 336], [[9, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs677 : b677.2.all (fun w => decide (numericShortKey w = b677.1)) = true := by decide +kernel

private theorem pass677 : mixedCheck b677 = true :=
  (numericMixedCheck_eq b677).symm.trans (by decide +kernel : numericMixedCheck b677 = true)

def b678 : Bucket := ([717, 153, 322], [[7, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs678 : b678.2.all (fun w => decide (numericShortKey w = b678.1)) = true := by decide +kernel

private theorem pass678 : mixedCheck b678 = true :=
  (numericMixedCheck_eq b678).symm.trans (by decide +kernel : numericMixedCheck b678 = true)

def b679 : Bucket := ([718, 145, 295], [[7, 5, 5, 2, 2, 2, 1], [7, 6, 3, 3, 3, 1, 1]])

private theorem hs679 : b679.2.all (fun w => decide (numericShortKey w = b679.1)) = true := by decide +kernel

private theorem pass679 : mixedCheck b679 = true :=
  (numericMixedCheck_eq b679).symm.trans (by decide +kernel : numericMixedCheck b679 = true)

def b680 : Bucket := ([718, 151, 310], [[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs680 : b680.2.all (fun w => decide (numericShortKey w = b680.1)) = true := by decide +kernel

private theorem pass680 : mixedCheck b680 = true :=
  (numericMixedCheck_eq b680).symm.trans (by decide +kernel : numericMixedCheck b680 = true)

def b681 : Bucket := ([719, 142, 291], [[6, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs681 : b681.2.all (fun w => decide (numericShortKey w = b681.1)) = true := by decide +kernel

private theorem pass681 : mixedCheck b681 = true :=
  (numericMixedCheck_eq b681).symm.trans (by decide +kernel : numericMixedCheck b681 = true)

def b682 : Bucket := ([720, 146, 304], [[7, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs682 : b682.2.all (fun w => decide (numericShortKey w = b682.1)) = true := by decide +kernel

private theorem pass682 : mixedCheck b682 = true :=
  (numericMixedCheck_eq b682).symm.trans (by decide +kernel : numericMixedCheck b682 = true)

def b683 : Bucket := ([721, 152, 310], [[6, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs683 : b683.2.all (fun w => decide (numericShortKey w = b683.1)) = true := by decide +kernel

private theorem pass683 : mixedCheck b683 = true :=
  (numericMixedCheck_eq b683).symm.trans (by decide +kernel : numericMixedCheck b683 = true)

def b684 : Bucket := ([721, 159, 339], [[9, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs684 : b684.2.all (fun w => decide (numericShortKey w = b684.1)) = true := by decide +kernel

private theorem pass684 : mixedCheck b684 = true :=
  (numericMixedCheck_eq b684).symm.trans (by decide +kernel : numericMixedCheck b684 = true)

def b685 : Bucket := ([722, 148, 307], [[7, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs685 : b685.2.all (fun w => decide (numericShortKey w = b685.1)) = true := by decide +kernel

private theorem pass685 : mixedCheck b685 = true :=
  (numericMixedCheck_eq b685).symm.trans (by decide +kernel : numericMixedCheck b685 = true)

def b686 : Bucket := ([723, 156, 332], [[8, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs686 : b686.2.all (fun w => decide (numericShortKey w = b686.1)) = true := by decide +kernel

private theorem pass686 : mixedCheck b686 = true :=
  (numericMixedCheck_eq b686).symm.trans (by decide +kernel : numericMixedCheck b686 = true)

def b687 : Bucket := ([724, 147, 300], [[6, 6, 3, 3, 2, 2, 1, 1]])

private theorem hs687 : b687.2.all (fun w => decide (numericShortKey w = b687.1)) = true := by decide +kernel

private theorem pass687 : mixedCheck b687 = true :=
  (numericMixedCheck_eq b687).symm.trans (by decide +kernel : numericMixedCheck b687 = true)

def b688 : Bucket := ([725, 147, 303], [[7, 6, 5, 2, 1, 1, 1, 1]])

private theorem hs688 : b688.2.all (fun w => decide (numericShortKey w = b688.1)) = true := by decide +kernel

private theorem pass688 : mixedCheck b688 = true :=
  (numericMixedCheck_eq b688).symm.trans (by decide +kernel : numericMixedCheck b688 = true)

def b689 : Bucket := ([725, 147, 305], [[6, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs689 : b689.2.all (fun w => decide (numericShortKey w = b689.1)) = true := by decide +kernel

private theorem pass689 : mixedCheck b689 = true :=
  (numericMixedCheck_eq b689).symm.trans (by decide +kernel : numericMixedCheck b689 = true)

def b690 : Bucket := ([725, 150, 307], [[6, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs690 : b690.2.all (fun w => decide (numericShortKey w = b690.1)) = true := by decide +kernel

private theorem pass690 : mixedCheck b690 = true :=
  (numericMixedCheck_eq b690).symm.trans (by decide +kernel : numericMixedCheck b690 = true)

def b691 : Bucket := ([728, 146, 298], [[7, 5, 3, 3, 2, 2, 2], [7, 7, 4, 2, 2, 1, 1]])

private theorem hs691 : b691.2.all (fun w => decide (numericShortKey w = b691.1)) = true := by decide +kernel

private theorem pass691 : mixedCheck b691 = true :=
  (numericMixedCheck_eq b691).symm.trans (by decide +kernel : numericMixedCheck b691 = true)

def b692 : Bucket := ([728, 150, 310], [[7, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs692 : b692.2.all (fun w => decide (numericShortKey w = b692.1)) = true := by decide +kernel

private theorem pass692 : mixedCheck b692 = true :=
  (numericMixedCheck_eq b692).symm.trans (by decide +kernel : numericMixedCheck b692 = true)

def b693 : Bucket := ([732, 144, 297], [[6, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs693 : b693.2.all (fun w => decide (numericShortKey w = b693.1)) = true := by decide +kernel

private theorem pass693 : mixedCheck b693 = true :=
  (numericMixedCheck_eq b693).symm.trans (by decide +kernel : numericMixedCheck b693 = true)

def b694 : Bucket := ([733, 145, 297], [[6, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs694 : b694.2.all (fun w => decide (numericShortKey w = b694.1)) = true := by decide +kernel

private theorem pass694 : mixedCheck b694 = true :=
  (numericMixedCheck_eq b694).symm.trans (by decide +kernel : numericMixedCheck b694 = true)

def b695 : Bucket := ([733, 147, 308], [[7, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs695 : b695.2.all (fun w => decide (numericShortKey w = b695.1)) = true := by decide +kernel

private theorem pass695 : mixedCheck b695 = true :=
  (numericMixedCheck_eq b695).symm.trans (by decide +kernel : numericMixedCheck b695 = true)

def b696 : Bucket := ([733, 150, 310], [[6, 6, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs696 : b696.2.all (fun w => decide (numericShortKey w = b696.1)) = true := by decide +kernel

private theorem pass696 : mixedCheck b696 = true :=
  (numericMixedCheck_eq b696).symm.trans (by decide +kernel : numericMixedCheck b696 = true)

def b697 : Bucket := ([733, 156, 336], [[8, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs697 : b697.2.all (fun w => decide (numericShortKey w = b697.1)) = true := by decide +kernel

private theorem pass697 : mixedCheck b697 = true :=
  (numericMixedCheck_eq b697).symm.trans (by decide +kernel : numericMixedCheck b697 = true)

def b698 : Bucket := ([735, 146, 307], [[7, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs698 : b698.2.all (fun w => decide (numericShortKey w = b698.1)) = true := by decide +kernel

private theorem pass698 : mixedCheck b698 = true :=
  (numericMixedCheck_eq b698).symm.trans (by decide +kernel : numericMixedCheck b698 = true)

def b699 : Bucket := ([735, 150, 311], [[6, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs699 : b699.2.all (fun w => decide (numericShortKey w = b699.1)) = true := by decide +kernel

private theorem pass699 : mixedCheck b699 = true :=
  (numericMixedCheck_eq b699).symm.trans (by decide +kernel : numericMixedCheck b699 = true)

def b700 : Bucket := ([737, 145, 303], [[6, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs700 : b700.2.all (fun w => decide (numericShortKey w = b700.1)) = true := by decide +kernel

private theorem pass700 : mixedCheck b700 = true :=
  (numericMixedCheck_eq b700).symm.trans (by decide +kernel : numericMixedCheck b700 = true)

def b701 : Bucket := ([738, 143, 294], [[6, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs701 : b701.2.all (fun w => decide (numericShortKey w = b701.1)) = true := by decide +kernel

private theorem pass701 : mixedCheck b701 = true :=
  (numericMixedCheck_eq b701).symm.trans (by decide +kernel : numericMixedCheck b701 = true)

def b702 : Bucket := ([739, 148, 311], [[6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs702 : b702.2.all (fun w => decide (numericShortKey w = b702.1)) = true := by decide +kernel

private theorem pass702 : mixedCheck b702 = true :=
  (numericMixedCheck_eq b702).symm.trans (by decide +kernel : numericMixedCheck b702 = true)

def b703 : Bucket := ([741, 144, 295], [[6, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs703 : b703.2.all (fun w => decide (numericShortKey w = b703.1)) = true := by decide +kernel

private theorem pass703 : mixedCheck b703 = true :=
  (numericMixedCheck_eq b703).symm.trans (by decide +kernel : numericMixedCheck b703 = true)

def b704 : Bucket := ([741, 150, 316], [[6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs704 : b704.2.all (fun w => decide (numericShortKey w = b704.1)) = true := by decide +kernel

private theorem pass704 : mixedCheck b704 = true :=
  (numericMixedCheck_eq b704).symm.trans (by decide +kernel : numericMixedCheck b704 = true)

def b705 : Bucket := ([741, 158, 342], [[8, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs705 : b705.2.all (fun w => decide (numericShortKey w = b705.1)) = true := by decide +kernel

private theorem pass705 : mixedCheck b705 = true :=
  (numericMixedCheck_eq b705).symm.trans (by decide +kernel : numericMixedCheck b705 = true)

def b706 : Bucket := ([742, 148, 307], [[6, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs706 : b706.2.all (fun w => decide (numericShortKey w = b706.1)) = true := by decide +kernel

private theorem pass706 : mixedCheck b706 = true :=
  (numericMixedCheck_eq b706).symm.trans (by decide +kernel : numericMixedCheck b706 = true)

def b707 : Bucket := ([744, 150, 309], [[7, 7, 3, 2, 2, 1, 1, 1]])

private theorem hs707 : b707.2.all (fun w => decide (numericShortKey w = b707.1)) = true := by decide +kernel

private theorem pass707 : mixedCheck b707 = true :=
  (numericMixedCheck_eq b707).symm.trans (by decide +kernel : numericMixedCheck b707 = true)

def b708 : Bucket := ([746, 145, 301], [[7, 5, 3, 3, 3, 2, 1], [7, 6, 5, 2, 2, 1, 1]])

private theorem hs708 : b708.2.all (fun w => decide (numericShortKey w = b708.1)) = true := by decide +kernel

private theorem pass708 : mixedCheck b708 = true :=
  (numericMixedCheck_eq b708).symm.trans (by decide +kernel : numericMixedCheck b708 = true)

def b709 : Bucket := ([748, 151, 317], [[6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs709 : b709.2.all (fun w => decide (numericShortKey w = b709.1)) = true := by decide +kernel

private theorem pass709 : mixedCheck b709 = true :=
  (numericMixedCheck_eq b709).symm.trans (by decide +kernel : numericMixedCheck b709 = true)

def b710 : Bucket := ([749, 144, 299], [[6, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs710 : b710.2.all (fun w => decide (numericShortKey w = b710.1)) = true := by decide +kernel

private theorem pass710 : mixedCheck b710 = true :=
  (numericMixedCheck_eq b710).symm.trans (by decide +kernel : numericMixedCheck b710 = true)

def b711 : Bucket := ([750, 153, 325], [[7, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs711 : b711.2.all (fun w => decide (numericShortKey w = b711.1)) = true := by decide +kernel

private theorem pass711 : mixedCheck b711 = true :=
  (numericMixedCheck_eq b711).symm.trans (by decide +kernel : numericMixedCheck b711 = true)

def b712 : Bucket := ([751, 147, 313], [[7, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs712 : b712.2.all (fun w => decide (numericShortKey w = b712.1)) = true := by decide +kernel

private theorem pass712 : mixedCheck b712 = true :=
  (numericMixedCheck_eq b712).symm.trans (by decide +kernel : numericMixedCheck b712 = true)

def b713 : Bucket := ([752, 146, 307], [[6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs713 : b713.2.all (fun w => decide (numericShortKey w = b713.1)) = true := by decide +kernel

private theorem pass713 : mixedCheck b713 = true :=
  (numericMixedCheck_eq b713).symm.trans (by decide +kernel : numericMixedCheck b713 = true)

def b714 : Bucket := ([753, 157, 338], [[8, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs714 : b714.2.all (fun w => decide (numericShortKey w = b714.1)) = true := by decide +kernel

private theorem pass714 : mixedCheck b714 = true :=
  (numericMixedCheck_eq b714).symm.trans (by decide +kernel : numericMixedCheck b714 = true)

def b715 : Bucket := ([755, 155, 338], [[8, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs715 : b715.2.all (fun w => decide (numericShortKey w = b715.1)) = true := by decide +kernel

private theorem pass715 : mixedCheck b715 = true :=
  (numericMixedCheck_eq b715).symm.trans (by decide +kernel : numericMixedCheck b715 = true)

def b716 : Bucket := ([755, 157, 340], [[8, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs716 : b716.2.all (fun w => decide (numericShortKey w = b716.1)) = true := by decide +kernel

private theorem pass716 : mixedCheck b716 = true :=
  (numericMixedCheck_eq b716).symm.trans (by decide +kernel : numericMixedCheck b716 = true)

def b717 : Bucket := ([757, 151, 321], [[6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs717 : b717.2.all (fun w => decide (numericShortKey w = b717.1)) = true := by decide +kernel

private theorem pass717 : mixedCheck b717 = true :=
  (numericMixedCheck_eq b717).symm.trans (by decide +kernel : numericMixedCheck b717 = true)

def b718 : Bucket := ([758, 159, 349], [[9, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs718 : b718.2.all (fun w => decide (numericShortKey w = b718.1)) = true := by decide +kernel

private theorem pass718 : mixedCheck b718 = true :=
  (numericMixedCheck_eq b718).symm.trans (by decide +kernel : numericMixedCheck b718 = true)

def b719 : Bucket := ([759, 153, 321], [[6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs719 : b719.2.all (fun w => decide (numericShortKey w = b719.1)) = true := by decide +kernel

private theorem pass719 : mixedCheck b719 = true :=
  (numericMixedCheck_eq b719).symm.trans (by decide +kernel : numericMixedCheck b719 = true)

def b720 : Bucket := ([760, 150, 322], [[7, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs720 : b720.2.all (fun w => decide (numericShortKey w = b720.1)) = true := by decide +kernel

private theorem pass720 : mixedCheck b720 = true :=
  (numericMixedCheck_eq b720).symm.trans (by decide +kernel : numericMixedCheck b720 = true)

def b721 : Bucket := ([761, 150, 317], [[6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs721 : b721.2.all (fun w => decide (numericShortKey w = b721.1)) = true := by decide +kernel

private theorem pass721 : mixedCheck b721 = true :=
  (numericMixedCheck_eq b721).symm.trans (by decide +kernel : numericMixedCheck b721 = true)

def b722 : Bucket := ([761, 155, 325], [[7, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs722 : b722.2.all (fun w => decide (numericShortKey w = b722.1)) = true := by decide +kernel

private theorem pass722 : mixedCheck b722 = true :=
  (numericMixedCheck_eq b722).symm.trans (by decide +kernel : numericMixedCheck b722 = true)

def b723 : Bucket := ([762, 158, 338], [[8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs723 : b723.2.all (fun w => decide (numericShortKey w = b723.1)) = true := by decide +kernel

private theorem pass723 : mixedCheck b723 = true :=
  (numericMixedCheck_eq b723).symm.trans (by decide +kernel : numericMixedCheck b723 = true)

def b724 : Bucket := ([763, 147, 307], [[6, 6, 4, 3, 2, 1, 1, 1]])

private theorem hs724 : b724.2.all (fun w => decide (numericShortKey w = b724.1)) = true := by decide +kernel

private theorem pass724 : mixedCheck b724 = true :=
  (numericMixedCheck_eq b724).symm.trans (by decide +kernel : numericMixedCheck b724 = true)

def b725 : Bucket := ([765, 147, 313], [[7, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs725 : b725.2.all (fun w => decide (numericShortKey w = b725.1)) = true := by decide +kernel

private theorem pass725 : mixedCheck b725 = true :=
  (numericMixedCheck_eq b725).symm.trans (by decide +kernel : numericMixedCheck b725 = true)

def b726 : Bucket := ([767, 155, 334], [[7, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs726 : b726.2.all (fun w => decide (numericShortKey w = b726.1)) = true := by decide +kernel

private theorem pass726 : mixedCheck b726 = true :=
  (numericMixedCheck_eq b726).symm.trans (by decide +kernel : numericMixedCheck b726 = true)

def b727 : Bucket := ([768, 148, 314], [[7, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs727 : b727.2.all (fun w => decide (numericShortKey w = b727.1)) = true := by decide +kernel

private theorem pass727 : mixedCheck b727 = true :=
  (numericMixedCheck_eq b727).symm.trans (by decide +kernel : numericMixedCheck b727 = true)

def b728 : Bucket := ([768, 156, 330], [[7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs728 : b728.2.all (fun w => decide (numericShortKey w = b728.1)) = true := by decide +kernel

private theorem pass728 : mixedCheck b728 = true :=
  (numericMixedCheck_eq b728).symm.trans (by decide +kernel : numericMixedCheck b728 = true)

def b729 : Bucket := ([769, 151, 325], [[8, 4, 3, 3, 3, 1, 1, 1], [8, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs729 : b729.2.all (fun w => decide (numericShortKey w = b729.1)) = true := by decide +kernel

private theorem pass729 : mixedCheck b729 = true :=
  (numericMixedCheck_eq b729).symm.trans (by decide +kernel : numericMixedCheck b729 = true)

def b730 : Bucket := ([770, 158, 346], [[9, 4, 3, 3, 1, 1, 1, 1, 1], [9, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs730 : b730.2.all (fun w => decide (numericShortKey w = b730.1)) = true := by decide +kernel

private theorem pass730 : mixedCheck b730 = true :=
  (numericMixedCheck_eq b730).symm.trans (by decide +kernel : numericMixedCheck b730 = true)

def b731 : Bucket := ([771, 152, 323], [[8, 4, 3, 2, 2, 2, 2, 1], [8, 7, 3, 2, 1, 1, 1, 1]])

private theorem hs731 : b731.2.all (fun w => decide (numericShortKey w = b731.1)) = true := by decide +kernel

private theorem pass731 : mixedCheck b731 = true :=
  (numericMixedCheck_eq b731).symm.trans (by decide +kernel : numericMixedCheck b731 = true)

def b732 : Bucket := ([772, 148, 310], [[7, 6, 3, 3, 2, 2, 1], [7, 6, 4, 2, 2, 2, 1]])

private theorem hs732 : b732.2.all (fun w => decide (numericShortKey w = b732.1)) = true := by decide +kernel

private theorem pass732 : mixedCheck b732 = true :=
  (numericMixedCheck_eq b732).symm.trans (by decide +kernel : numericMixedCheck b732 = true)

def b733 : Bucket := ([775, 152, 322], [[6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs733 : b733.2.all (fun w => decide (numericShortKey w = b733.1)) = true := by decide +kernel

private theorem pass733 : mixedCheck b733 = true :=
  (numericMixedCheck_eq b733).symm.trans (by decide +kernel : numericMixedCheck b733 = true)

def b734 : Bucket := ([783, 149, 319], [[7, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs734 : b734.2.all (fun w => decide (numericShortKey w = b734.1)) = true := by decide +kernel

private theorem pass734 : mixedCheck b734 = true :=
  (numericMixedCheck_eq b734).symm.trans (by decide +kernel : numericMixedCheck b734 = true)

def b735 : Bucket := ([783, 150, 318], [[7, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs735 : b735.2.all (fun w => decide (numericShortKey w = b735.1)) = true := by decide +kernel

private theorem pass735 : mixedCheck b735 = true :=
  (numericMixedCheck_eq b735).symm.trans (by decide +kernel : numericMixedCheck b735 = true)

def b736 : Bucket := ([783, 150, 320], [[6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs736 : b736.2.all (fun w => decide (numericShortKey w = b736.1)) = true := by decide +kernel

private theorem pass736 : mixedCheck b736 = true :=
  (numericMixedCheck_eq b736).symm.trans (by decide +kernel : numericMixedCheck b736 = true)

def b737 : Bucket := ([783, 153, 327], [[7, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs737 : b737.2.all (fun w => decide (numericShortKey w = b737.1)) = true := by decide +kernel

private theorem pass737 : mixedCheck b737 = true :=
  (numericMixedCheck_eq b737).symm.trans (by decide +kernel : numericMixedCheck b737 = true)

def b738 : Bucket := ([784, 144, 305], [[7, 5, 4, 4, 2, 1, 1]])

private theorem hs738 : b738.2.all (fun w => decide (numericShortKey w = b738.1)) = true := by decide +kernel

private theorem pass738 : mixedCheck b738 = true :=
  (numericMixedCheck_eq b738).symm.trans (by decide +kernel : numericMixedCheck b738 = true)

def b739 : Bucket := ([784, 151, 326], [[7, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs739 : b739.2.all (fun w => decide (numericShortKey w = b739.1)) = true := by decide +kernel

private theorem pass739 : mixedCheck b739 = true :=
  (numericMixedCheck_eq b739).symm.trans (by decide +kernel : numericMixedCheck b739 = true)

def b740 : Bucket := ([785, 148, 317], [[6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs740 : b740.2.all (fun w => decide (numericShortKey w = b740.1)) = true := by decide +kernel

private theorem pass740 : mixedCheck b740 = true :=
  (numericMixedCheck_eq b740).symm.trans (by decide +kernel : numericMixedCheck b740 = true)

def b741 : Bucket := ([785, 150, 323], [[7, 6, 4, 3, 1, 1, 1, 1]])

private theorem hs741 : b741.2.all (fun w => decide (numericShortKey w = b741.1)) = true := by decide +kernel

private theorem pass741 : mixedCheck b741 = true :=
  (numericMixedCheck_eq b741).symm.trans (by decide +kernel : numericMixedCheck b741 = true)

def b742 : Bucket := ([785, 152, 326], [[6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs742 : b742.2.all (fun w => decide (numericShortKey w = b742.1)) = true := by decide +kernel

private theorem pass742 : mixedCheck b742 = true :=
  (numericMixedCheck_eq b742).symm.trans (by decide +kernel : numericMixedCheck b742 = true)

def b743 : Bucket := ([787, 152, 326], [[6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs743 : b743.2.all (fun w => decide (numericShortKey w = b743.1)) = true := by decide +kernel

private theorem pass743 : mixedCheck b743 = true :=
  (numericMixedCheck_eq b743).symm.trans (by decide +kernel : numericMixedCheck b743 = true)

def b744 : Bucket := ([788, 155, 333], [[7, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs744 : b744.2.all (fun w => decide (numericShortKey w = b744.1)) = true := by decide +kernel

private theorem pass744 : mixedCheck b744 = true :=
  (numericMixedCheck_eq b744).symm.trans (by decide +kernel : numericMixedCheck b744 = true)

def b745 : Bucket := ([789, 149, 322], [[7, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs745 : b745.2.all (fun w => decide (numericShortKey w = b745.1)) = true := by decide +kernel

private theorem pass745 : mixedCheck b745 = true :=
  (numericMixedCheck_eq b745).symm.trans (by decide +kernel : numericMixedCheck b745 = true)

def b746 : Bucket := ([789, 150, 324], [[6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs746 : b746.2.all (fun w => decide (numericShortKey w = b746.1)) = true := by decide +kernel

private theorem pass746 : mixedCheck b746 = true :=
  (numericMixedCheck_eq b746).symm.trans (by decide +kernel : numericMixedCheck b746 = true)

def b747 : Bucket := ([790, 160, 350], [[9, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs747 : b747.2.all (fun w => decide (numericShortKey w = b747.1)) = true := by decide +kernel

private theorem pass747 : mixedCheck b747 = true :=
  (numericMixedCheck_eq b747).symm.trans (by decide +kernel : numericMixedCheck b747 = true)

def b748 : Bucket := ([792, 145, 308], [[7, 5, 4, 3, 3, 1, 1], [7, 5, 5, 3, 2, 1, 1]])

private theorem hs748 : b748.2.all (fun w => decide (numericShortKey w = b748.1)) = true := by decide +kernel

private theorem pass748 : mixedCheck b748 = true :=
  (numericMixedCheck_eq b748).symm.trans (by decide +kernel : numericMixedCheck b748 = true)

def b749 : Bucket := ([794, 155, 340], [[7, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs749 : b749.2.all (fun w => decide (numericShortKey w = b749.1)) = true := by decide +kernel

private theorem pass749 : mixedCheck b749 = true :=
  (numericMixedCheck_eq b749).symm.trans (by decide +kernel : numericMixedCheck b749 = true)

def b750 : Bucket := ([800, 153, 337], [[7, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs750 : b750.2.all (fun w => decide (numericShortKey w = b750.1)) = true := by decide +kernel

private theorem pass750 : mixedCheck b750 = true :=
  (numericMixedCheck_eq b750).symm.trans (by decide +kernel : numericMixedCheck b750 = true)

def b751 : Bucket := ([803, 153, 335], [[7, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs751 : b751.2.all (fun w => decide (numericShortKey w = b751.1)) = true := by decide +kernel

private theorem pass751 : mixedCheck b751 = true :=
  (numericMixedCheck_eq b751).symm.trans (by decide +kernel : numericMixedCheck b751 = true)

def b752 : Bucket := ([803, 154, 340], [[8, 4, 4, 2, 2, 2, 1, 1], [8, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs752 : b752.2.all (fun w => decide (numericShortKey w = b752.1)) = true := by decide +kernel

private theorem pass752 : mixedCheck b752 = true :=
  (numericMixedCheck_eq b752).symm.trans (by decide +kernel : numericMixedCheck b752 = true)

def b753 : Bucket := ([804, 156, 342], [[7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs753 : b753.2.all (fun w => decide (numericShortKey w = b753.1)) = true := by decide +kernel

private theorem pass753 : mixedCheck b753 = true :=
  (numericMixedCheck_eq b753).symm.trans (by decide +kernel : numericMixedCheck b753 = true)

def b754 : Bucket := ([808, 150, 325], [[6, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs754 : b754.2.all (fun w => decide (numericShortKey w = b754.1)) = true := by decide +kernel

private theorem pass754 : mixedCheck b754 = true :=
  (numericMixedCheck_eq b754).symm.trans (by decide +kernel : numericMixedCheck b754 = true)

def b755 : Bucket := ([809, 152, 327], [[7, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs755 : b755.2.all (fun w => decide (numericShortKey w = b755.1)) = true := by decide +kernel

private theorem pass755 : mixedCheck b755 = true :=
  (numericMixedCheck_eq b755).symm.trans (by decide +kernel : numericMixedCheck b755 = true)

def b756 : Bucket := ([819, 147, 315], [[6, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs756 : b756.2.all (fun w => decide (numericShortKey w = b756.1)) = true := by decide +kernel

private theorem pass756 : mixedCheck b756 = true :=
  (numericMixedCheck_eq b756).symm.trans (by decide +kernel : numericMixedCheck b756 = true)

def b757 : Bucket := ([820, 157, 352], [[8, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs757 : b757.2.all (fun w => decide (numericShortKey w = b757.1)) = true := by decide +kernel

private theorem pass757 : mixedCheck b757 = true :=
  (numericMixedCheck_eq b757).symm.trans (by decide +kernel : numericMixedCheck b757 = true)

def b758 : Bucket := ([822, 150, 330], [[7, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs758 : b758.2.all (fun w => decide (numericShortKey w = b758.1)) = true := by decide +kernel

private theorem pass758 : mixedCheck b758 = true :=
  (numericMixedCheck_eq b758).symm.trans (by decide +kernel : numericMixedCheck b758 = true)

def b759 : Bucket := ([825, 150, 325], [[6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs759 : b759.2.all (fun w => decide (numericShortKey w = b759.1)) = true := by decide +kernel

private theorem pass759 : mixedCheck b759 = true :=
  (numericMixedCheck_eq b759).symm.trans (by decide +kernel : numericMixedCheck b759 = true)

def b760 : Bucket := ([827, 155, 345], [[7, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs760 : b760.2.all (fun w => decide (numericShortKey w = b760.1)) = true := by decide +kernel

private theorem pass760 : mixedCheck b760 = true :=
  (numericMixedCheck_eq b760).symm.trans (by decide +kernel : numericMixedCheck b760 = true)

def b761 : Bucket := ([829, 157, 354], [[8, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs761 : b761.2.all (fun w => decide (numericShortKey w = b761.1)) = true := by decide +kernel

private theorem pass761 : mixedCheck b761 = true :=
  (numericMixedCheck_eq b761).symm.trans (by decide +kernel : numericMixedCheck b761 = true)

def b762 : Bucket := ([830, 155, 346], [[7, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs762 : b762.2.all (fun w => decide (numericShortKey w = b762.1)) = true := by decide +kernel

private theorem pass762 : mixedCheck b762 = true :=
  (numericMixedCheck_eq b762).symm.trans (by decide +kernel : numericMixedCheck b762 = true)

def b763 : Bucket := ([831, 153, 341], [[7, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs763 : b763.2.all (fun w => decide (numericShortKey w = b763.1)) = true := by decide +kernel

private theorem pass763 : mixedCheck b763 = true :=
  (numericMixedCheck_eq b763).symm.trans (by decide +kernel : numericMixedCheck b763 = true)

def b764 : Bucket := ([832, 157, 348], [[8, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs764 : b764.2.all (fun w => decide (numericShortKey w = b764.1)) = true := by decide +kernel

private theorem pass764 : mixedCheck b764 = true :=
  (numericMixedCheck_eq b764).symm.trans (by decide +kernel : numericMixedCheck b764 = true)

def b765 : Bucket := ([833, 152, 334], [[7, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs765 : b765.2.all (fun w => decide (numericShortKey w = b765.1)) = true := by decide +kernel

private theorem pass765 : mixedCheck b765 = true :=
  (numericMixedCheck_eq b765).symm.trans (by decide +kernel : numericMixedCheck b765 = true)

def b766 : Bucket := ([834, 159, 354], [[8, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs766 : b766.2.all (fun w => decide (numericShortKey w = b766.1)) = true := by decide +kernel

private theorem pass766 : mixedCheck b766 = true :=
  (numericMixedCheck_eq b766).symm.trans (by decide +kernel : numericMixedCheck b766 = true)

def b767 : Bucket := ([836, 155, 341], [[7, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs767 : b767.2.all (fun w => decide (numericShortKey w = b767.1)) = true := by decide +kernel

private theorem pass767 : mixedCheck b767 = true :=
  (numericMixedCheck_eq b767).symm.trans (by decide +kernel : numericMixedCheck b767 = true)

def b768 : Bucket := ([842, 152, 335], [[7, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs768 : b768.2.all (fun w => decide (numericShortKey w = b768.1)) = true := by decide +kernel

private theorem pass768 : mixedCheck b768 = true :=
  (numericMixedCheck_eq b768).symm.trans (by decide +kernel : numericMixedCheck b768 = true)

def b769 : Bucket := ([845, 154, 344], [[8, 4, 3, 3, 2, 2, 1, 1], [8, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs769 : b769.2.all (fun w => decide (numericShortKey w = b769.1)) = true := by decide +kernel

private theorem pass769 : mixedCheck b769 = true :=
  (numericMixedCheck_eq b769).symm.trans (by decide +kernel : numericMixedCheck b769 = true)

def b770 : Bucket := ([845, 154, 347], [[8, 4, 4, 3, 2, 1, 1, 1], [8, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs770 : b770.2.all (fun w => decide (numericShortKey w = b770.1)) = true := by decide +kernel

private theorem pass770 : mixedCheck b770 = true :=
  (numericMixedCheck_eq b770).symm.trans (by decide +kernel : numericMixedCheck b770 = true)

def b771 : Bucket := ([847, 148, 322], [[7, 5, 4, 3, 2, 2, 1], [7, 6, 4, 3, 2, 1, 1]])

private theorem hs771 : b771.2.all (fun w => decide (numericShortKey w = b771.1)) = true := by decide +kernel

private theorem pass771 : mixedCheck b771 = true :=
  (numericMixedCheck_eq b771).symm.trans (by decide +kernel : numericMixedCheck b771 = true)

def b772 : Bucket := ([847, 153, 343], [[7, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs772 : b772.2.all (fun w => decide (numericShortKey w = b772.1)) = true := by decide +kernel

private theorem pass772 : mixedCheck b772 = true :=
  (numericMixedCheck_eq b772).symm.trans (by decide +kernel : numericMixedCheck b772 = true)

def b773 : Bucket := ([847, 157, 353], [[8, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs773 : b773.2.all (fun w => decide (numericShortKey w = b773.1)) = true := by decide +kernel

private theorem pass773 : mixedCheck b773 = true :=
  (numericMixedCheck_eq b773).symm.trans (by decide +kernel : numericMixedCheck b773 = true)

def b774 : Bucket := ([849, 152, 337], [[7, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs774 : b774.2.all (fun w => decide (numericShortKey w = b774.1)) = true := by decide +kernel

private theorem pass774 : mixedCheck b774 = true :=
  (numericMixedCheck_eq b774).symm.trans (by decide +kernel : numericMixedCheck b774 = true)

def b775 : Bucket := ([852, 159, 360], [[8, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs775 : b775.2.all (fun w => decide (numericShortKey w = b775.1)) = true := by decide +kernel

private theorem pass775 : mixedCheck b775 = true :=
  (numericMixedCheck_eq b775).symm.trans (by decide +kernel : numericMixedCheck b775 = true)

def b776 : Bucket := ([855, 157, 355], [[8, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs776 : b776.2.all (fun w => decide (numericShortKey w = b776.1)) = true := by decide +kernel

private theorem pass776 : mixedCheck b776 = true :=
  (numericMixedCheck_eq b776).symm.trans (by decide +kernel : numericMixedCheck b776 = true)

def b777 : Bucket := ([860, 157, 357], [[8, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs777 : b777.2.all (fun w => decide (numericShortKey w = b777.1)) = true := by decide +kernel

private theorem pass777 : mixedCheck b777 = true :=
  (numericMixedCheck_eq b777).symm.trans (by decide +kernel : numericMixedCheck b777 = true)

def b778 : Bucket := ([862, 160, 364], [[9, 4, 3, 2, 2, 1, 1, 1, 1], [9, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs778 : b778.2.all (fun w => decide (numericShortKey w = b778.1)) = true := by decide +kernel

private theorem pass778 : mixedCheck b778 = true :=
  (numericMixedCheck_eq b778).symm.trans (by decide +kernel : numericMixedCheck b778 = true)

def b779 : Bucket := ([863, 157, 353], [[7, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs779 : b779.2.all (fun w => decide (numericShortKey w = b779.1)) = true := by decide +kernel

private theorem pass779 : mixedCheck b779 = true :=
  (numericMixedCheck_eq b779).symm.trans (by decide +kernel : numericMixedCheck b779 = true)

def b780 : Bucket := ([867, 152, 340], [[7, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs780 : b780.2.all (fun w => decide (numericShortKey w = b780.1)) = true := by decide +kernel

private theorem pass780 : mixedCheck b780 = true :=
  (numericMixedCheck_eq b780).symm.trans (by decide +kernel : numericMixedCheck b780 = true)

def b781 : Bucket := ([868, 155, 349], [[7, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs781 : b781.2.all (fun w => decide (numericShortKey w = b781.1)) = true := by decide +kernel

private theorem pass781 : mixedCheck b781 = true :=
  (numericMixedCheck_eq b781).symm.trans (by decide +kernel : numericMixedCheck b781 = true)

def b782 : Bucket := ([874, 155, 350], [[7, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs782 : b782.2.all (fun w => decide (numericShortKey w = b782.1)) = true := by decide +kernel

private theorem pass782 : mixedCheck b782 = true :=
  (numericMixedCheck_eq b782).symm.trans (by decide +kernel : numericMixedCheck b782 = true)

def b783 : Bucket := ([880, 155, 352], [[7, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs783 : b783.2.all (fun w => decide (numericShortKey w = b783.1)) = true := by decide +kernel

private theorem pass783 : mixedCheck b783 = true :=
  (numericMixedCheck_eq b783).symm.trans (by decide +kernel : numericMixedCheck b783 = true)

def b784 : Bucket := ([885, 156, 354], [[8, 5, 3, 2, 2, 2, 1, 1], [8, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs784 : b784.2.all (fun w => decide (numericShortKey w = b784.1)) = true := by decide +kernel

private theorem pass784 : mixedCheck b784 = true :=
  (numericMixedCheck_eq b784).symm.trans (by decide +kernel : numericMixedCheck b784 = true)

def b785 : Bucket := ([909, 152, 345], [[7, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs785 : b785.2.all (fun w => decide (numericShortKey w = b785.1)) = true := by decide +kernel

private theorem pass785 : mixedCheck b785 = true :=
  (numericMixedCheck_eq b785).symm.trans (by decide +kernel : numericMixedCheck b785 = true)

def b786 : Bucket := ([909, 156, 360], [[8, 5, 3, 3, 2, 1, 1, 1], [8, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs786 : b786.2.all (fun w => decide (numericShortKey w = b786.1)) = true := by decide +kernel

private theorem pass786 : mixedCheck b786 = true :=
  (numericMixedCheck_eq b786).symm.trans (by decide +kernel : numericMixedCheck b786 = true)

def b787 : Bucket := ([915, 159, 369], [[8, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs787 : b787.2.all (fun w => decide (numericShortKey w = b787.1)) = true := by decide +kernel

private theorem pass787 : mixedCheck b787 = true :=
  (numericMixedCheck_eq b787).symm.trans (by decide +kernel : numericMixedCheck b787 = true)

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255, b256, b257, b258, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279, b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319, b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339, b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359, b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379, b380, b381, b382, b383, b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398, b399, b400, b401, b402, b403, b404, b405, b406, b407, b408, b409, b410, b411, b412, b413, b414, b415, b416, b417, b418, b419, b420, b421, b422, b423, b424, b425, b426, b427, b428, b429, b430, b431, b432, b433, b434, b435, b436, b437, b438, b439, b440, b441, b442, b443, b444, b445, b446, b447, b448, b449, b450, b451, b452, b453, b454, b455, b456, b457, b458, b459, b460, b461, b462, b463, b464, b465, b466, b467, b468, b469, b470, b471, b472, b473, b474, b475, b476, b477, b478, b479, b480, b481, b482, b483, b484, b485, b486, b487, b488, b489, b490, b491, b492, b493, b494, b495, b496, b497, b498, b499, b500, b501, b502, b503, b504, b505, b506, b507, b508, b509, b510, b511, b512, b513, b514, b515, b516, b517, b518, b519, b520, b521, b522, b523, b524, b525, b526, b527, b528, b529, b530, b531, b532, b533, b534, b535, b536, b537, b538, b539, b540, b541, b542, b543, b544, b545, b546, b547, b548, b549, b550, b551, b552, b553, b554, b555, b556, b557, b558, b559, b560, b561, b562, b563, b564, b565, b566, b567, b568, b569, b570, b571, b572, b573, b574, b575, b576, b577, b578, b579, b580, b581, b582, b583, b584, b585, b586, b587, b588, b589, b590, b591, b592, b593, b594, b595, b596, b597, b598, b599, b600, b601, b602, b603, b604, b605, b606, b607, b608, b609, b610, b611, b612, b613, b614, b615, b616, b617, b618, b619, b620, b621, b622, b623, b624, b625, b626, b627, b628, b629, b630, b631, b632, b633, b634, b635, b636, b637, b638, b639, b640, b641, b642, b643, b644, b645, b646, b647, b648, b649, b650, b651, b652, b653, b654, b655, b656, b657, b658, b659, b660, b661, b662, b663, b664, b665, b666, b667, b668, b669, b670, b671, b672, b673, b674, b675, b676, b677, b678, b679, b680, b681, b682, b683, b684, b685, b686, b687, b688, b689, b690, b691, b692, b693, b694, b695, b696, b697, b698, b699, b700, b701, b702, b703, b704, b705, b706, b707, b708, b709, b710, b711, b712, b713, b714, b715, b716, b717, b718, b719, b720, b721, b722, b723, b724, b725, b726, b727, b728, b729, b730, b731, b732, b733, b734, b735, b736, b737, b738, b739, b740, b741, b742, b743, b744, b745, b746, b747, b748, b749, b750, b751, b752, b753, b754, b755, b756, b757, b758, b759, b760, b761, b762, b763, b764, b765, b766, b767, b768, b769, b770, b771, b772, b773, b774, b775, b776, b777, b778, b779, b780, b781, b782, b783, b784, b785, b786, b787]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 24).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264, pass265, pass266, pass267, pass268, pass269, pass270, pass271, pass272, pass273, pass274, pass275, pass276, pass277, pass278, pass279, pass280, pass281, pass282, pass283, pass284, pass285, pass286, pass287, pass288, pass289, pass290, pass291, pass292, pass293, pass294, pass295, pass296, pass297, pass298, pass299, pass300, pass301, pass302, pass303, pass304, pass305, pass306, pass307, pass308, pass309, pass310, pass311, pass312, pass313, pass314, pass315, pass316, pass317, pass318, pass319, pass320, pass321, pass322, pass323, pass324, pass325, pass326, pass327, pass328, pass329, pass330, pass331, pass332, pass333, pass334, pass335, pass336, pass337, pass338, pass339, pass340, pass341, pass342, pass343, pass344, pass345, pass346, pass347, pass348, pass349, pass350, pass351, pass352, pass353, pass354, pass355, pass356, pass357, pass358, pass359, pass360, pass361, pass362, pass363, pass364, pass365, pass366, pass367, pass368, pass369, pass370, pass371, pass372, pass373, pass374, pass375, pass376, pass377, pass378, pass379, pass380, pass381, pass382, pass383, pass384, pass385, pass386, pass387, pass388, pass389, pass390, pass391, pass392, pass393, pass394, pass395, pass396, pass397, pass398, pass399, pass400, pass401, pass402, pass403, pass404, pass405, pass406, pass407, pass408, pass409, pass410, pass411, pass412, pass413, pass414, pass415, pass416, pass417, pass418, pass419, pass420, pass421, pass422, pass423, pass424, pass425, pass426, pass427, pass428, pass429, pass430, pass431, pass432, pass433, pass434, pass435, pass436, pass437, pass438, pass439, pass440, pass441, pass442, pass443, pass444, pass445, pass446, pass447, pass448, pass449, pass450, pass451, pass452, pass453, pass454, pass455, pass456, pass457, pass458, pass459, pass460, pass461, pass462, pass463, pass464, pass465, pass466, pass467, pass468, pass469, pass470, pass471, pass472, pass473, pass474, pass475, pass476, pass477, pass478, pass479, pass480, pass481, pass482, pass483, pass484, pass485, pass486, pass487, pass488, pass489, pass490, pass491, pass492, pass493, pass494, pass495, pass496, pass497, pass498, pass499, pass500, pass501, pass502, pass503, pass504, pass505, pass506, pass507, pass508, pass509, pass510, pass511, pass512, pass513, pass514, pass515, pass516, pass517, pass518, pass519, pass520, pass521, pass522, pass523, pass524, pass525, pass526, pass527, pass528, pass529, pass530, pass531, pass532, pass533, pass534, pass535, pass536, pass537, pass538, pass539, pass540, pass541, pass542, pass543, pass544, pass545, pass546, pass547, pass548, pass549, pass550, pass551, pass552, pass553, pass554, pass555, pass556, pass557, pass558, pass559, pass560, pass561, pass562, pass563, pass564, pass565, pass566, pass567, pass568, pass569, pass570, pass571, pass572, pass573, pass574, pass575, pass576, pass577, pass578, pass579, pass580, pass581, pass582, pass583, pass584, pass585, pass586, pass587, pass588, pass589, pass590, pass591, pass592, pass593, pass594, pass595, pass596, pass597, pass598, pass599, pass600, pass601, pass602, pass603, pass604, pass605, pass606, pass607, pass608, pass609, pass610, pass611, pass612, pass613, pass614, pass615, pass616, pass617, pass618, pass619, pass620, pass621, pass622, pass623, pass624, pass625, pass626, pass627, pass628, pass629, pass630, pass631, pass632, pass633, pass634, pass635, pass636, pass637, pass638, pass639, pass640, pass641, pass642, pass643, pass644, pass645, pass646, pass647, pass648, pass649, pass650, pass651, pass652, pass653, pass654, pass655, pass656, pass657, pass658, pass659, pass660, pass661, pass662, pass663, pass664, pass665, pass666, pass667, pass668, pass669, pass670, pass671, pass672, pass673, pass674, pass675, pass676, pass677, pass678, pass679, pass680, pass681, pass682, pass683, pass684, pass685, pass686, pass687, pass688, pass689, pass690, pass691, pass692, pass693, pass694, pass695, pass696, pass697, pass698, pass699, pass700, pass701, pass702, pass703, pass704, pass705, pass706, pass707, pass708, pass709, pass710, pass711, pass712, pass713, pass714, pass715, pass716, pass717, pass718, pass719, pass720, pass721, pass722, pass723, pass724, pass725, pass726, pass727, pass728, pass729, pass730, pass731, pass732, pass733, pass734, pass735, pass736, pass737, pass738, pass739, pass740, pass741, pass742, pass743, pass744, pass745, pass746, pass747, pass748, pass749, pass750, pass751, pass752, pass753, pass754, pass755, pass756, pass757, pass758, pass759, pass760, pass761, pass762, pass763, pass764, pass765, pass766, pass767, pass768, pass769, pass770, pass771, pass772, pass773, pass774, pass775, pass776, pass777, pass778, pass779, pass780, pass781, pass782, pass783, pass784, pass785, pass786, pass787]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264, hs265, hs266, hs267, hs268, hs269, hs270, hs271, hs272, hs273, hs274, hs275, hs276, hs277, hs278, hs279, hs280, hs281, hs282, hs283, hs284, hs285, hs286, hs287, hs288, hs289, hs290, hs291, hs292, hs293, hs294, hs295, hs296, hs297, hs298, hs299, hs300, hs301, hs302, hs303, hs304, hs305, hs306, hs307, hs308, hs309, hs310, hs311, hs312, hs313, hs314, hs315, hs316, hs317, hs318, hs319, hs320, hs321, hs322, hs323, hs324, hs325, hs326, hs327, hs328, hs329, hs330, hs331, hs332, hs333, hs334, hs335, hs336, hs337, hs338, hs339, hs340, hs341, hs342, hs343, hs344, hs345, hs346, hs347, hs348, hs349, hs350, hs351, hs352, hs353, hs354, hs355, hs356, hs357, hs358, hs359, hs360, hs361, hs362, hs363, hs364, hs365, hs366, hs367, hs368, hs369, hs370, hs371, hs372, hs373, hs374, hs375, hs376, hs377, hs378, hs379, hs380, hs381, hs382, hs383, hs384, hs385, hs386, hs387, hs388, hs389, hs390, hs391, hs392, hs393, hs394, hs395, hs396, hs397, hs398, hs399, hs400, hs401, hs402, hs403, hs404, hs405, hs406, hs407, hs408, hs409, hs410, hs411, hs412, hs413, hs414, hs415, hs416, hs417, hs418, hs419, hs420, hs421, hs422, hs423, hs424, hs425, hs426, hs427, hs428, hs429, hs430, hs431, hs432, hs433, hs434, hs435, hs436, hs437, hs438, hs439, hs440, hs441, hs442, hs443, hs444, hs445, hs446, hs447, hs448, hs449, hs450, hs451, hs452, hs453, hs454, hs455, hs456, hs457, hs458, hs459, hs460, hs461, hs462, hs463, hs464, hs465, hs466, hs467, hs468, hs469, hs470, hs471, hs472, hs473, hs474, hs475, hs476, hs477, hs478, hs479, hs480, hs481, hs482, hs483, hs484, hs485, hs486, hs487, hs488, hs489, hs490, hs491, hs492, hs493, hs494, hs495, hs496, hs497, hs498, hs499, hs500, hs501, hs502, hs503, hs504, hs505, hs506, hs507, hs508, hs509, hs510, hs511, hs512, hs513, hs514, hs515, hs516, hs517, hs518, hs519, hs520, hs521, hs522, hs523, hs524, hs525, hs526, hs527, hs528, hs529, hs530, hs531, hs532, hs533, hs534, hs535, hs536, hs537, hs538, hs539, hs540, hs541, hs542, hs543, hs544, hs545, hs546, hs547, hs548, hs549, hs550, hs551, hs552, hs553, hs554, hs555, hs556, hs557, hs558, hs559, hs560, hs561, hs562, hs563, hs564, hs565, hs566, hs567, hs568, hs569, hs570, hs571, hs572, hs573, hs574, hs575, hs576, hs577, hs578, hs579, hs580, hs581, hs582, hs583, hs584, hs585, hs586, hs587, hs588, hs589, hs590, hs591, hs592, hs593, hs594, hs595, hs596, hs597, hs598, hs599, hs600, hs601, hs602, hs603, hs604, hs605, hs606, hs607, hs608, hs609, hs610, hs611, hs612, hs613, hs614, hs615, hs616, hs617, hs618, hs619, hs620, hs621, hs622, hs623, hs624, hs625, hs626, hs627, hs628, hs629, hs630, hs631, hs632, hs633, hs634, hs635, hs636, hs637, hs638, hs639, hs640, hs641, hs642, hs643, hs644, hs645, hs646, hs647, hs648, hs649, hs650, hs651, hs652, hs653, hs654, hs655, hs656, hs657, hs658, hs659, hs660, hs661, hs662, hs663, hs664, hs665, hs666, hs667, hs668, hs669, hs670, hs671, hs672, hs673, hs674, hs675, hs676, hs677, hs678, hs679, hs680, hs681, hs682, hs683, hs684, hs685, hs686, hs687, hs688, hs689, hs690, hs691, hs692, hs693, hs694, hs695, hs696, hs697, hs698, hs699, hs700, hs701, hs702, hs703, hs704, hs705, hs706, hs707, hs708, hs709, hs710, hs711, hs712, hs713, hs714, hs715, hs716, hs717, hs718, hs719, hs720, hs721, hs722, hs723, hs724, hs725, hs726, hs727, hs728, hs729, hs730, hs731, hs732, hs733, hs734, hs735, hs736, hs737, hs738, hs739, hs740, hs741, hs742, hs743, hs744, hs745, hs746, hs747, hs748, hs749, hs750, hs751, hs752, hs753, hs754, hs755, hs756, hs757, hs758, hs759, hs760, hs761, hs762, hs763, hs764, hs765, hs766, hs767, hs768, hs769, hs770, hs771, hs772, hs773, hs774, hs775, hs776, hs777, hs778, hs779, hs780, hs781, hs782, hs783, hs784, hs785, hs786, hs787]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 24) (he : E.card = 24)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 24 (fun D E => exact_bucket_mixed_sound 24 table
    (narrow_covers_from_rows cover) (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.NumericCompact24

#print axioms AllDiagrams.NumericCompact24.no_collision
