import NumericPairChecks

namespace AllDiagrams.NumericCompact21

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([22, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by decide +kernel

private theorem pass0 : mixedCheck b0 = true :=
  (numericMixedCheck_eq b0).symm.trans (by decide +kernel : numericMixedCheck b0 = true)

def b1 : Bucket := ([41, 19, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by decide +kernel

private theorem pass1 : mixedCheck b1 = true :=
  (numericMixedCheck_eq b1).symm.trans (by decide +kernel : numericMixedCheck b1 = true)

def b2 : Bucket := ([57, 35, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by decide +kernel

private theorem pass2 : mixedCheck b2 = true :=
  (numericMixedCheck_eq b2).symm.trans (by decide +kernel : numericMixedCheck b2 = true)

def b3 : Bucket := ([58, 36, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by decide +kernel

private theorem pass3 : mixedCheck b3 = true :=
  (numericMixedCheck_eq b3).symm.trans (by decide +kernel : numericMixedCheck b3 = true)

def b4 : Bucket := ([70, 48, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by decide +kernel

private theorem pass4 : mixedCheck b4 = true :=
  (numericMixedCheck_eq b4).symm.trans (by decide +kernel : numericMixedCheck b4 = true)

def b5 : Bucket := ([73, 51, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by decide +kernel

private theorem pass5 : mixedCheck b5 = true :=
  (numericMixedCheck_eq b5).symm.trans (by decide +kernel : numericMixedCheck b5 = true)

def b6 : Bucket := ([77, 55, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by decide +kernel

private theorem pass6 : mixedCheck b6 = true :=
  (numericMixedCheck_eq b6).symm.trans (by decide +kernel : numericMixedCheck b6 = true)

def b7 : Bucket := ([80, 58, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by decide +kernel

private theorem pass7 : mixedCheck b7 = true :=
  (numericMixedCheck_eq b7).symm.trans (by decide +kernel : numericMixedCheck b7 = true)

def b8 : Bucket := ([85, 63, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by decide +kernel

private theorem pass8 : mixedCheck b8 = true :=
  (numericMixedCheck_eq b8).symm.trans (by decide +kernel : numericMixedCheck b8 = true)

def b9 : Bucket := ([86, 64, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by decide +kernel

private theorem pass9 : mixedCheck b9 = true :=
  (numericMixedCheck_eq b9).symm.trans (by decide +kernel : numericMixedCheck b9 = true)

def b10 : Bucket := ([87, 65, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by decide +kernel

private theorem pass10 : mixedCheck b10 = true :=
  (numericMixedCheck_eq b10).symm.trans (by decide +kernel : numericMixedCheck b10 = true)

def b11 : Bucket := ([89, 51, 16], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by decide +kernel

private theorem pass11 : mixedCheck b11 = true :=
  (numericMixedCheck_eq b11).symm.trans (by decide +kernel : numericMixedCheck b11 = true)

def b12 : Bucket := ([90, 68, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by decide +kernel

private theorem pass12 : mixedCheck b12 = true :=
  (numericMixedCheck_eq b12).symm.trans (by decide +kernel : numericMixedCheck b12 = true)

def b13 : Bucket := ([91, 69, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by decide +kernel

private theorem pass13 : mixedCheck b13 = true :=
  (numericMixedCheck_eq b13).symm.trans (by decide +kernel : numericMixedCheck b13 = true)

def b14 : Bucket := ([92, 70, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by decide +kernel

private theorem pass14 : mixedCheck b14 = true :=
  (numericMixedCheck_eq b14).symm.trans (by decide +kernel : numericMixedCheck b14 = true)

def b15 : Bucket := ([97, 75, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by decide +kernel

private theorem pass15 : mixedCheck b15 = true :=
  (numericMixedCheck_eq b15).symm.trans (by decide +kernel : numericMixedCheck b15 = true)

def b16 : Bucket := ([100, 63, 15], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by decide +kernel

private theorem pass16 : mixedCheck b16 = true :=
  (numericMixedCheck_eq b16).symm.trans (by decide +kernel : numericMixedCheck b16 = true)

def b17 : Bucket := ([106, 84, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by decide +kernel

private theorem pass17 : mixedCheck b17 = true :=
  (numericMixedCheck_eq b17).symm.trans (by decide +kernel : numericMixedCheck b17 = true)

def b18 : Bucket := ([113, 91, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by decide +kernel

private theorem pass18 : mixedCheck b18 = true :=
  (numericMixedCheck_eq b18).symm.trans (by decide +kernel : numericMixedCheck b18 = true)

def b19 : Bucket := ([114, 63, 29], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by decide +kernel

private theorem pass19 : mixedCheck b19 = true :=
  (numericMixedCheck_eq b19).symm.trans (by decide +kernel : numericMixedCheck b19 = true)

def b20 : Bucket := ([117, 65, 30], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by decide +kernel

private theorem pass20 : mixedCheck b20 = true :=
  (numericMixedCheck_eq b20).symm.trans (by decide +kernel : numericMixedCheck b20 = true)

def b21 : Bucket := ([118, 96, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by decide +kernel

private theorem pass21 : mixedCheck b21 = true :=
  (numericMixedCheck_eq b21).symm.trans (by decide +kernel : numericMixedCheck b21 = true)

def b22 : Bucket := ([120, 63, 35], [[3, 3, 3, 3, 3, 3, 3]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by decide +kernel

private theorem pass22 : mixedCheck b22 = true :=
  (numericMixedCheck_eq b22).symm.trans (by decide +kernel : numericMixedCheck b22 = true)

def b23 : Bucket := ([121, 63, 36], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by decide +kernel

private theorem pass23 : mixedCheck b23 = true :=
  (numericMixedCheck_eq b23).symm.trans (by decide +kernel : numericMixedCheck b23 = true)

def b24 : Bucket := ([121, 99, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by decide +kernel

private theorem pass24 : mixedCheck b24 = true :=
  (numericMixedCheck_eq b24).symm.trans (by decide +kernel : numericMixedCheck b24 = true)

def b25 : Bucket := ([122, 100, 0], [[11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by decide +kernel

private theorem pass25 : mixedCheck b25 = true :=
  (numericMixedCheck_eq b25).symm.trans (by decide +kernel : numericMixedCheck b25 = true)

def b26 : Bucket := ([133, 72, 39], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by decide +kernel

private theorem pass26 : mixedCheck b26 = true :=
  (numericMixedCheck_eq b26).symm.trans (by decide +kernel : numericMixedCheck b26 = true)

def b27 : Bucket := ([136, 74, 40], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by decide +kernel

private theorem pass27 : mixedCheck b27 = true :=
  (numericMixedCheck_eq b27).symm.trans (by decide +kernel : numericMixedCheck b27 = true)

def b28 : Bucket := ([138, 72, 44], [[3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by decide +kernel

private theorem pass28 : mixedCheck b28 = true :=
  (numericMixedCheck_eq b28).symm.trans (by decide +kernel : numericMixedCheck b28 = true)

def b29 : Bucket := ([140, 76, 42], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by decide +kernel

private theorem pass29 : mixedCheck b29 = true :=
  (numericMixedCheck_eq b29).symm.trans (by decide +kernel : numericMixedCheck b29 = true)

def b30 : Bucket := ([140, 81, 37], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by decide +kernel

private theorem pass30 : mixedCheck b30 = true :=
  (numericMixedCheck_eq b30).symm.trans (by decide +kernel : numericMixedCheck b30 = true)

def b31 : Bucket := ([141, 77, 42], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by decide +kernel

private theorem pass31 : mixedCheck b31 = true :=
  (numericMixedCheck_eq b31).symm.trans (by decide +kernel : numericMixedCheck b31 = true)

def b32 : Bucket := ([145, 84, 39], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by decide +kernel

private theorem pass32 : mixedCheck b32 = true :=
  (numericMixedCheck_eq b32).symm.trans (by decide +kernel : numericMixedCheck b32 = true)

def b33 : Bucket := ([146, 78, 46], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by decide +kernel

private theorem pass33 : mixedCheck b33 = true :=
  (numericMixedCheck_eq b33).symm.trans (by decide +kernel : numericMixedCheck b33 = true)

def b34 : Bucket := ([149, 78, 49], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by decide +kernel

private theorem pass34 : mixedCheck b34 = true :=
  (numericMixedCheck_eq b34).symm.trans (by decide +kernel : numericMixedCheck b34 = true)

def b35 : Bucket := ([152, 76, 54], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by decide +kernel

private theorem pass35 : mixedCheck b35 = true :=
  (numericMixedCheck_eq b35).symm.trans (by decide +kernel : numericMixedCheck b35 = true)

def b36 : Bucket := ([153, 81, 50], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by decide +kernel

private theorem pass36 : mixedCheck b36 = true :=
  (numericMixedCheck_eq b36).symm.trans (by decide +kernel : numericMixedCheck b36 = true)

def b37 : Bucket := ([154, 76, 56], [[3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by decide +kernel

private theorem pass37 : mixedCheck b37 = true :=
  (numericMixedCheck_eq b37).symm.trans (by decide +kernel : numericMixedCheck b37 = true)

def b38 : Bucket := ([154, 81, 51], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by decide +kernel

private theorem pass38 : mixedCheck b38 = true :=
  (numericMixedCheck_eq b38).symm.trans (by decide +kernel : numericMixedCheck b38 = true)

def b39 : Bucket := ([155, 78, 55], [[3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by decide +kernel

private theorem pass39 : mixedCheck b39 = true :=
  (numericMixedCheck_eq b39).symm.trans (by decide +kernel : numericMixedCheck b39 = true)

def b40 : Bucket := ([161, 87, 52], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by decide +kernel

private theorem pass40 : mixedCheck b40 = true :=
  (numericMixedCheck_eq b40).symm.trans (by decide +kernel : numericMixedCheck b40 = true)

def b41 : Bucket := ([163, 77, 64], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by decide +kernel

private theorem pass41 : mixedCheck b41 = true :=
  (numericMixedCheck_eq b41).symm.trans (by decide +kernel : numericMixedCheck b41 = true)

def b42 : Bucket := ([163, 82, 59], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by decide +kernel

private theorem pass42 : mixedCheck b42 = true :=
  (numericMixedCheck_eq b42).symm.trans (by decide +kernel : numericMixedCheck b42 = true)

def b43 : Bucket := ([164, 78, 64], [[3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by decide +kernel

private theorem pass43 : mixedCheck b43 = true :=
  (numericMixedCheck_eq b43).symm.trans (by decide +kernel : numericMixedCheck b43 = true)

def b44 : Bucket := ([168, 81, 65], [[3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by decide +kernel

private theorem pass44 : mixedCheck b44 = true :=
  (numericMixedCheck_eq b44).symm.trans (by decide +kernel : numericMixedCheck b44 = true)

def b45 : Bucket := ([170, 90, 58], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by decide +kernel

private theorem pass45 : mixedCheck b45 = true :=
  (numericMixedCheck_eq b45).symm.trans (by decide +kernel : numericMixedCheck b45 = true)

def b46 : Bucket := ([173, 79, 72], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by decide +kernel

private theorem pass46 : mixedCheck b46 = true :=
  (numericMixedCheck_eq b46).symm.trans (by decide +kernel : numericMixedCheck b46 = true)

def b47 : Bucket := ([174, 87, 65], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by decide +kernel

private theorem pass47 : mixedCheck b47 = true :=
  (numericMixedCheck_eq b47).symm.trans (by decide +kernel : numericMixedCheck b47 = true)

def b48 : Bucket := ([174, 88, 64], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by decide +kernel

private theorem pass48 : mixedCheck b48 = true :=
  (numericMixedCheck_eq b48).symm.trans (by decide +kernel : numericMixedCheck b48 = true)

def b49 : Bucket := ([177, 95, 60], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by decide +kernel

private theorem pass49 : mixedCheck b49 = true :=
  (numericMixedCheck_eq b49).symm.trans (by decide +kernel : numericMixedCheck b49 = true)

def b50 : Bucket := ([178, 84, 72], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by decide +kernel

private theorem pass50 : mixedCheck b50 = true :=
  (numericMixedCheck_eq b50).symm.trans (by decide +kernel : numericMixedCheck b50 = true)

def b51 : Bucket := ([180, 84, 74], [[3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by decide +kernel

private theorem pass51 : mixedCheck b51 = true :=
  (numericMixedCheck_eq b51).symm.trans (by decide +kernel : numericMixedCheck b51 = true)

def b52 : Bucket := ([181, 84, 75], [[3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by decide +kernel

private theorem pass52 : mixedCheck b52 = true :=
  (numericMixedCheck_eq b52).symm.trans (by decide +kernel : numericMixedCheck b52 = true)

def b53 : Bucket := ([181, 87, 72], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by decide +kernel

private theorem pass53 : mixedCheck b53 = true :=
  (numericMixedCheck_eq b53).symm.trans (by decide +kernel : numericMixedCheck b53 = true)

def b54 : Bucket := ([182, 75, 70], [[4, 4, 4, 4, 4, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by decide +kernel

private theorem pass54 : mixedCheck b54 = true :=
  (numericMixedCheck_eq b54).symm.trans (by decide +kernel : numericMixedCheck b54 = true)

def b55 : Bucket := ([182, 85, 75], [[3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by decide +kernel

private theorem pass55 : mixedCheck b55 = true :=
  (numericMixedCheck_eq b55).symm.trans (by decide +kernel : numericMixedCheck b55 = true)

def b56 : Bucket := ([182, 90, 70], [[3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by decide +kernel

private theorem pass56 : mixedCheck b56 = true :=
  (numericMixedCheck_eq b56).symm.trans (by decide +kernel : numericMixedCheck b56 = true)

def b57 : Bucket := ([184, 87, 75], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by decide +kernel

private theorem pass57 : mixedCheck b57 = true :=
  (numericMixedCheck_eq b57).symm.trans (by decide +kernel : numericMixedCheck b57 = true)

def b58 : Bucket := ([186, 98, 66], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by decide +kernel

private theorem pass58 : mixedCheck b58 = true :=
  (numericMixedCheck_eq b58).symm.trans (by decide +kernel : numericMixedCheck b58 = true)

def b59 : Bucket := ([188, 94, 72], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by decide +kernel

private theorem pass59 : mixedCheck b59 = true :=
  (numericMixedCheck_eq b59).symm.trans (by decide +kernel : numericMixedCheck b59 = true)

def b60 : Bucket := ([189, 101, 66], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by decide +kernel

private theorem pass60 : mixedCheck b60 = true :=
  (numericMixedCheck_eq b60).symm.trans (by decide +kernel : numericMixedCheck b60 = true)

def b61 : Bucket := ([190, 84, 84], [[5, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by decide +kernel

private theorem pass61 : mixedCheck b61 = true :=
  (numericMixedCheck_eq b61).symm.trans (by decide +kernel : numericMixedCheck b61 = true)

def b62 : Bucket := ([190, 86, 82], [[3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by decide +kernel

private theorem pass62 : mixedCheck b62 = true :=
  (numericMixedCheck_eq b62).symm.trans (by decide +kernel : numericMixedCheck b62 = true)

def b63 : Bucket := ([190, 88, 80], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by decide +kernel

private theorem pass63 : mixedCheck b63 = true :=
  (numericMixedCheck_eq b63).symm.trans (by decide +kernel : numericMixedCheck b63 = true)

def b64 : Bucket := ([190, 89, 79], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by decide +kernel

private theorem pass64 : mixedCheck b64 = true :=
  (numericMixedCheck_eq b64).symm.trans (by decide +kernel : numericMixedCheck b64 = true)

def b65 : Bucket := ([191, 89, 80], [[3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by decide +kernel

private theorem pass65 : mixedCheck b65 = true :=
  (numericMixedCheck_eq b65).symm.trans (by decide +kernel : numericMixedCheck b65 = true)

def b66 : Bucket := ([192, 86, 84], [[4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by decide +kernel

private theorem pass66 : mixedCheck b66 = true :=
  (numericMixedCheck_eq b66).symm.trans (by decide +kernel : numericMixedCheck b66 = true)

def b67 : Bucket := ([195, 81, 77], [[4, 4, 4, 3, 3, 3]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by decide +kernel

private theorem pass67 : mixedCheck b67 = true :=
  (numericMixedCheck_eq b67).symm.trans (by decide +kernel : numericMixedCheck b67 = true)

def b68 : Bucket := ([195, 89, 84], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by decide +kernel

private theorem pass68 : mixedCheck b68 = true :=
  (numericMixedCheck_eq b68).symm.trans (by decide +kernel : numericMixedCheck b68 = true)

def b69 : Bucket := ([195, 93, 80], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by decide +kernel

private theorem pass69 : mixedCheck b69 = true :=
  (numericMixedCheck_eq b69).symm.trans (by decide +kernel : numericMixedCheck b69 = true)

def b70 : Bucket := ([196, 76, 76], [[5, 4, 4, 4, 4], [5, 5, 5, 5, 1]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by decide +kernel

private theorem pass70 : mixedCheck b70 = true :=
  (numericMixedCheck_eq b70).symm.trans (by decide +kernel : numericMixedCheck b70 = true)

def b71 : Bucket := ([196, 86, 76], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by decide +kernel

private theorem pass71 : mixedCheck b71 = true :=
  (numericMixedCheck_eq b71).symm.trans (by decide +kernel : numericMixedCheck b71 = true)

def b72 : Bucket := ([196, 92, 82], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by decide +kernel

private theorem pass72 : mixedCheck b72 = true :=
  (numericMixedCheck_eq b72).symm.trans (by decide +kernel : numericMixedCheck b72 = true)

def b73 : Bucket := ([197, 105, 70], [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by decide +kernel

private theorem pass73 : mixedCheck b73 = true :=
  (numericMixedCheck_eq b73).symm.trans (by decide +kernel : numericMixedCheck b73 = true)

def b74 : Bucket := ([200, 83, 80], [[4, 4, 4, 4, 3, 2]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by decide +kernel

private theorem pass74 : mixedCheck b74 = true :=
  (numericMixedCheck_eq b74).symm.trans (by decide +kernel : numericMixedCheck b74 = true)

def b75 : Bucket := ([200, 90, 88], [[3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by decide +kernel

private theorem pass75 : mixedCheck b75 = true :=
  (numericMixedCheck_eq b75).symm.trans (by decide +kernel : numericMixedCheck b75 = true)

def b76 : Bucket := ([201, 107, 72], [[10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by decide +kernel

private theorem pass76 : mixedCheck b76 = true :=
  (numericMixedCheck_eq b76).symm.trans (by decide +kernel : numericMixedCheck b76 = true)

def b77 : Bucket := ([202, 80, 80], [[4, 3, 3, 3, 3, 3, 2]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by decide +kernel

private theorem pass77 : mixedCheck b77 = true :=
  (numericMixedCheck_eq b77).symm.trans (by decide +kernel : numericMixedCheck b77 = true)

def b78 : Bucket := ([202, 90, 90], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by decide +kernel

private theorem pass78 : mixedCheck b78 = true :=
  (numericMixedCheck_eq b78).symm.trans (by decide +kernel : numericMixedCheck b78 = true)

def b79 : Bucket := ([202, 96, 84], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by decide +kernel

private theorem pass79 : mixedCheck b79 = true :=
  (numericMixedCheck_eq b79).symm.trans (by decide +kernel : numericMixedCheck b79 = true)

def b80 : Bucket := ([203, 91, 90], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by decide +kernel

private theorem pass80 : mixedCheck b80 = true :=
  (numericMixedCheck_eq b80).symm.trans (by decide +kernel : numericMixedCheck b80 = true)

def b81 : Bucket := ([204, 91, 91], [[3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by decide +kernel

private theorem pass81 : mixedCheck b81 = true :=
  (numericMixedCheck_eq b81).symm.trans (by decide +kernel : numericMixedCheck b81 = true)

def b82 : Bucket := ([205, 93, 90], [[3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by decide +kernel

private theorem pass82 : mixedCheck b82 = true :=
  (numericMixedCheck_eq b82).symm.trans (by decide +kernel : numericMixedCheck b82 = true)

def b83 : Bucket := ([206, 92, 81], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by decide +kernel

private theorem pass83 : mixedCheck b83 = true :=
  (numericMixedCheck_eq b83).symm.trans (by decide +kernel : numericMixedCheck b83 = true)

def b84 : Bucket := ([206, 93, 91], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by decide +kernel

private theorem pass84 : mixedCheck b84 = true :=
  (numericMixedCheck_eq b84).symm.trans (by decide +kernel : numericMixedCheck b84 = true)

def b85 : Bucket := ([207, 93, 81], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by decide +kernel

private theorem pass85 : mixedCheck b85 = true :=
  (numericMixedCheck_eq b85).symm.trans (by decide +kernel : numericMixedCheck b85 = true)

def b86 : Bucket := ([210, 96, 92], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by decide +kernel

private theorem pass86 : mixedCheck b86 = true :=
  (numericMixedCheck_eq b86).symm.trans (by decide +kernel : numericMixedCheck b86 = true)

def b87 : Bucket := ([215, 94, 99], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by decide +kernel

private theorem pass87 : mixedCheck b87 = true :=
  (numericMixedCheck_eq b87).symm.trans (by decide +kernel : numericMixedCheck b87 = true)

def b88 : Bucket := ([215, 99, 85], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by decide +kernel

private theorem pass88 : mixedCheck b88 = true :=
  (numericMixedCheck_eq b88).symm.trans (by decide +kernel : numericMixedCheck b88 = true)

def b89 : Bucket := ([217, 83, 91], [[4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by decide +kernel

private theorem pass89 : mixedCheck b89 = true :=
  (numericMixedCheck_eq b89).symm.trans (by decide +kernel : numericMixedCheck b89 = true)

def b90 : Bucket := ([217, 105, 90], [[6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by decide +kernel

private theorem pass90 : mixedCheck b90 = true :=
  (numericMixedCheck_eq b90).symm.trans (by decide +kernel : numericMixedCheck b90 = true)

def b91 : Bucket := ([219, 92, 105], [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by decide +kernel

private theorem pass91 : mixedCheck b91 = true :=
  (numericMixedCheck_eq b91).symm.trans (by decide +kernel : numericMixedCheck b91 = true)

def b92 : Bucket := ([223, 102, 99], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by decide +kernel

private theorem pass92 : mixedCheck b92 = true :=
  (numericMixedCheck_eq b92).symm.trans (by decide +kernel : numericMixedCheck b92 = true)

def b93 : Bucket := ([224, 98, 94], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by decide +kernel

private theorem pass93 : mixedCheck b93 = true :=
  (numericMixedCheck_eq b93).symm.trans (by decide +kernel : numericMixedCheck b93 = true)

def b94 : Bucket := ([224, 103, 99], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by decide +kernel

private theorem pass94 : mixedCheck b94 = true :=
  (numericMixedCheck_eq b94).symm.trans (by decide +kernel : numericMixedCheck b94 = true)

def b95 : Bucket := ([225, 98, 105], [[7, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by decide +kernel

private theorem pass95 : mixedCheck b95 = true :=
  (numericMixedCheck_eq b95).symm.trans (by decide +kernel : numericMixedCheck b95 = true)

def b96 : Bucket := ([226, 87, 91], [[5, 5, 5, 3, 3]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by decide +kernel

private theorem pass96 : mixedCheck b96 = true :=
  (numericMixedCheck_eq b96).symm.trans (by decide +kernel : numericMixedCheck b96 = true)

def b97 : Bucket := ([227, 105, 100], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by decide +kernel

private theorem pass97 : mixedCheck b97 = true :=
  (numericMixedCheck_eq b97).symm.trans (by decide +kernel : numericMixedCheck b97 = true)

def b98 : Bucket := ([228, 86, 94], [[5, 5, 4, 4, 3], [5, 5, 5, 4, 2]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by decide +kernel

private theorem pass98 : mixedCheck b98 = true :=
  (numericMixedCheck_eq b98).symm.trans (by decide +kernel : numericMixedCheck b98 = true)

def b99 : Bucket := ([230, 96, 112], [[6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by decide +kernel

private theorem pass99 : mixedCheck b99 = true :=
  (numericMixedCheck_eq b99).symm.trans (by decide +kernel : numericMixedCheck b99 = true)

def b100 : Bucket := ([230, 103, 105], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by decide +kernel

private theorem pass100 : mixedCheck b100 = true :=
  (numericMixedCheck_eq b100).symm.trans (by decide +kernel : numericMixedCheck b100 = true)

def b101 : Bucket := ([232, 105, 105], [[7, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by decide +kernel

private theorem pass101 : mixedCheck b101 = true :=
  (numericMixedCheck_eq b101).symm.trans (by decide +kernel : numericMixedCheck b101 = true)

def b102 : Bucket := ([234, 98, 114], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by decide +kernel

private theorem pass102 : mixedCheck b102 = true :=
  (numericMixedCheck_eq b102).symm.trans (by decide +kernel : numericMixedCheck b102 = true)

def b103 : Bucket := ([235, 88, 100], [[4, 4, 4, 4, 3, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by decide +kernel

private theorem pass103 : mixedCheck b103 = true :=
  (numericMixedCheck_eq b103).symm.trans (by decide +kernel : numericMixedCheck b103 = true)

def b104 : Bucket := ([236, 97, 117], [[5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by decide +kernel

private theorem pass104 : mixedCheck b104 = true :=
  (numericMixedCheck_eq b104).symm.trans (by decide +kernel : numericMixedCheck b104 = true)

def b105 : Bucket := ([237, 93, 101], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by decide +kernel

private theorem pass105 : mixedCheck b105 = true :=
  (numericMixedCheck_eq b105).symm.trans (by decide +kernel : numericMixedCheck b105 = true)

def b106 : Bucket := ([238, 86, 100], [[4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by decide +kernel

private theorem pass106 : mixedCheck b106 = true :=
  (numericMixedCheck_eq b106).symm.trans (by decide +kernel : numericMixedCheck b106 = true)

def b107 : Bucket := ([239, 86, 101], [[4, 4, 3, 3, 3, 3, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by decide +kernel

private theorem pass107 : mixedCheck b107 = true :=
  (numericMixedCheck_eq b107).symm.trans (by decide +kernel : numericMixedCheck b107 = true)

def b108 : Bucket := ([240, 108, 110], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by decide +kernel

private theorem pass108 : mixedCheck b108 = true :=
  (numericMixedCheck_eq b108).symm.trans (by decide +kernel : numericMixedCheck b108 = true)

def b109 : Bucket := ([241, 99, 120], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by decide +kernel

private theorem pass109 : mixedCheck b109 = true :=
  (numericMixedCheck_eq b109).symm.trans (by decide +kernel : numericMixedCheck b109 = true)

def b110 : Bucket := ([244, 102, 120], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by decide +kernel

private theorem pass110 : mixedCheck b110 = true :=
  (numericMixedCheck_eq b110).symm.trans (by decide +kernel : numericMixedCheck b110 = true)

def b111 : Bucket := ([244, 108, 114], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by decide +kernel

private theorem pass111 : mixedCheck b111 = true :=
  (numericMixedCheck_eq b111).symm.trans (by decide +kernel : numericMixedCheck b111 = true)

def b112 : Bucket := ([245, 89, 103], [[4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by decide +kernel

private theorem pass112 : mixedCheck b112 = true :=
  (numericMixedCheck_eq b112).symm.trans (by decide +kernel : numericMixedCheck b112 = true)

def b113 : Bucket := ([245, 96, 106], [[4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by decide +kernel

private theorem pass113 : mixedCheck b113 = true :=
  (numericMixedCheck_eq b113).symm.trans (by decide +kernel : numericMixedCheck b113 = true)

def b114 : Bucket := ([246, 96, 106], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by decide +kernel

private theorem pass114 : mixedCheck b114 = true :=
  (numericMixedCheck_eq b114).symm.trans (by decide +kernel : numericMixedCheck b114 = true)

def b115 : Bucket := ([247, 93, 111], [[4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by decide +kernel

private theorem pass115 : mixedCheck b115 = true :=
  (numericMixedCheck_eq b115).symm.trans (by decide +kernel : numericMixedCheck b115 = true)

def b116 : Bucket := ([248, 90, 106], [[4, 4, 3, 3, 3, 2, 2]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by decide +kernel

private theorem pass116 : mixedCheck b116 = true :=
  (numericMixedCheck_eq b116).symm.trans (by decide +kernel : numericMixedCheck b116 = true)

def b117 : Bucket := ([250, 91, 106], [[4, 4, 4, 4, 2, 2, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by decide +kernel

private theorem pass117 : mixedCheck b117 = true :=
  (numericMixedCheck_eq b117).symm.trans (by decide +kernel : numericMixedCheck b117 = true)

def b118 : Bucket := ([250, 108, 120], [[7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by decide +kernel

private theorem pass118 : mixedCheck b118 = true :=
  (numericMixedCheck_eq b118).symm.trans (by decide +kernel : numericMixedCheck b118 = true)

def b119 : Bucket := ([250, 111, 117], [[9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by decide +kernel

private theorem pass119 : mixedCheck b119 = true :=
  (numericMixedCheck_eq b119).symm.trans (by decide +kernel : numericMixedCheck b119 = true)

def b120 : Bucket := ([251, 91, 111], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by decide +kernel

private theorem pass120 : mixedCheck b120 = true :=
  (numericMixedCheck_eq b120).symm.trans (by decide +kernel : numericMixedCheck b120 = true)

def b121 : Bucket := ([251, 99, 111], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by decide +kernel

private theorem pass121 : mixedCheck b121 = true :=
  (numericMixedCheck_eq b121).symm.trans (by decide +kernel : numericMixedCheck b121 = true)

def b122 : Bucket := ([251, 109, 120], [[7, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by decide +kernel

private theorem pass122 : mixedCheck b122 = true :=
  (numericMixedCheck_eq b122).symm.trans (by decide +kernel : numericMixedCheck b122 = true)

def b123 : Bucket := ([252, 90, 110], [[6, 3, 3, 3, 3, 3], [6, 6, 6, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by decide +kernel

private theorem pass123 : mixedCheck b123 = true :=
  (numericMixedCheck_eq b123).symm.trans (by decide +kernel : numericMixedCheck b123 = true)

def b124 : Bucket := ([252, 111, 119], [[9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by decide +kernel

private theorem pass124 : mixedCheck b124 = true :=
  (numericMixedCheck_eq b124).symm.trans (by decide +kernel : numericMixedCheck b124 = true)

def b125 : Bucket := ([254, 90, 108], [[4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by decide +kernel

private theorem pass125 : mixedCheck b125 = true :=
  (numericMixedCheck_eq b125).symm.trans (by decide +kernel : numericMixedCheck b125 = true)

def b126 : Bucket := ([254, 106, 126], [[8, 2, 2, 2, 2, 2, 2, 1], [8, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by decide +kernel

private theorem pass126 : mixedCheck b126 = true :=
  (numericMixedCheck_eq b126).symm.trans (by decide +kernel : numericMixedCheck b126 = true)

def b127 : Bucket := ([254, 112, 120], [[10, 2, 2, 1, 1, 1, 1, 1, 1, 1], [10, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by decide +kernel

private theorem pass127 : mixedCheck b127 = true :=
  (numericMixedCheck_eq b127).symm.trans (by decide +kernel : numericMixedCheck b127 = true)

def b128 : Bucket := ([255, 93, 109], [[4, 4, 4, 3, 2, 2, 2]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by decide +kernel

private theorem pass128 : mixedCheck b128 = true :=
  (numericMixedCheck_eq b128).symm.trans (by decide +kernel : numericMixedCheck b128 = true)

def b129 : Bucket := ([255, 99, 109], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by decide +kernel

private theorem pass129 : mixedCheck b129 = true :=
  (numericMixedCheck_eq b129).symm.trans (by decide +kernel : numericMixedCheck b129 = true)

def b130 : Bucket := ([256, 102, 132], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by decide +kernel

private theorem pass130 : mixedCheck b130 = true :=
  (numericMixedCheck_eq b130).symm.trans (by decide +kernel : numericMixedCheck b130 = true)

def b131 : Bucket := ([258, 110, 126], [[7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by decide +kernel

private theorem pass131 : mixedCheck b131 = true :=
  (numericMixedCheck_eq b131).symm.trans (by decide +kernel : numericMixedCheck b131 = true)

def b132 : Bucket := ([260, 98, 112], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by decide +kernel

private theorem pass132 : mixedCheck b132 = true :=
  (numericMixedCheck_eq b132).symm.trans (by decide +kernel : numericMixedCheck b132 = true)

def b133 : Bucket := ([260, 101, 117], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by decide +kernel

private theorem pass133 : mixedCheck b133 = true :=
  (numericMixedCheck_eq b133).symm.trans (by decide +kernel : numericMixedCheck b133 = true)

def b134 : Bucket := ([261, 92, 113], [[4, 4, 4, 3, 3, 2, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by decide +kernel

private theorem pass134 : mixedCheck b134 = true :=
  (numericMixedCheck_eq b134).symm.trans (by decide +kernel : numericMixedCheck b134 = true)

def b135 : Bucket := ([262, 105, 135], [[7, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by decide +kernel

private theorem pass135 : mixedCheck b135 = true :=
  (numericMixedCheck_eq b135).symm.trans (by decide +kernel : numericMixedCheck b135 = true)

def b136 : Bucket := ([263, 90, 112], [[5, 5, 5, 4, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by decide +kernel

private theorem pass136 : mixedCheck b136 = true :=
  (numericMixedCheck_eq b136).symm.trans (by decide +kernel : numericMixedCheck b136 = true)

def b137 : Bucket := ([263, 97, 117], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by decide +kernel

private theorem pass137 : mixedCheck b137 = true :=
  (numericMixedCheck_eq b137).symm.trans (by decide +kernel : numericMixedCheck b137 = true)

def b138 : Bucket := ([263, 105, 136], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by decide +kernel

private theorem pass138 : mixedCheck b138 = true :=
  (numericMixedCheck_eq b138).symm.trans (by decide +kernel : numericMixedCheck b138 = true)

def b139 : Bucket := ([264, 93, 114], [[4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by decide +kernel

private theorem pass139 : mixedCheck b139 = true :=
  (numericMixedCheck_eq b139).symm.trans (by decide +kernel : numericMixedCheck b139 = true)

def b140 : Bucket := ([265, 108, 135], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by decide +kernel

private theorem pass140 : mixedCheck b140 = true :=
  (numericMixedCheck_eq b140).symm.trans (by decide +kernel : numericMixedCheck b140 = true)

def b141 : Bucket := ([266, 88, 110], [[5, 4, 3, 3, 3, 3]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by decide +kernel

private theorem pass141 : mixedCheck b141 = true :=
  (numericMixedCheck_eq b141).symm.trans (by decide +kernel : numericMixedCheck b141 = true)

def b142 : Bucket := ([266, 89, 115], [[5, 3, 3, 3, 3, 3, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by decide +kernel

private theorem pass142 : mixedCheck b142 = true :=
  (numericMixedCheck_eq b142).symm.trans (by decide +kernel : numericMixedCheck b142 = true)

def b143 : Bucket := ([266, 92, 116], [[4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by decide +kernel

private theorem pass143 : mixedCheck b143 = true :=
  (numericMixedCheck_eq b143).symm.trans (by decide +kernel : numericMixedCheck b143 = true)

def b144 : Bucket := ([266, 102, 118], [[5, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by decide +kernel

private theorem pass144 : mixedCheck b144 = true :=
  (numericMixedCheck_eq b144).symm.trans (by decide +kernel : numericMixedCheck b144 = true)

def b145 : Bucket := ([267, 105, 140], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by decide +kernel

private theorem pass145 : mixedCheck b145 = true :=
  (numericMixedCheck_eq b145).symm.trans (by decide +kernel : numericMixedCheck b145 = true)

def b146 : Bucket := ([269, 112, 135], [[8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by decide +kernel

private theorem pass146 : mixedCheck b146 = true :=
  (numericMixedCheck_eq b146).symm.trans (by decide +kernel : numericMixedCheck b146 = true)

def b147 : Bucket := ([270, 95, 118], [[4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by decide +kernel

private theorem pass147 : mixedCheck b147 = true :=
  (numericMixedCheck_eq b147).symm.trans (by decide +kernel : numericMixedCheck b147 = true)

def b148 : Bucket := ([270, 96, 122], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by decide +kernel

private theorem pass148 : mixedCheck b148 = true :=
  (numericMixedCheck_eq b148).symm.trans (by decide +kernel : numericMixedCheck b148 = true)

def b149 : Bucket := ([271, 97, 118], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by decide +kernel

private theorem pass149 : mixedCheck b149 = true :=
  (numericMixedCheck_eq b149).symm.trans (by decide +kernel : numericMixedCheck b149 = true)

def b150 : Bucket := ([271, 105, 117], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by decide +kernel

private theorem pass150 : mixedCheck b150 = true :=
  (numericMixedCheck_eq b150).symm.trans (by decide +kernel : numericMixedCheck b150 = true)

def b151 : Bucket := ([273, 102, 119], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by decide +kernel

private theorem pass151 : mixedCheck b151 = true :=
  (numericMixedCheck_eq b151).symm.trans (by decide +kernel : numericMixedCheck b151 = true)

def b152 : Bucket := ([273, 102, 124], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by decide +kernel

private theorem pass152 : mixedCheck b152 = true :=
  (numericMixedCheck_eq b152).symm.trans (by decide +kernel : numericMixedCheck b152 = true)

def b153 : Bucket := ([273, 111, 140], [[8, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by decide +kernel

private theorem pass153 : mixedCheck b153 = true :=
  (numericMixedCheck_eq b153).symm.trans (by decide +kernel : numericMixedCheck b153 = true)

def b154 : Bucket := ([274, 98, 124], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by decide +kernel

private theorem pass154 : mixedCheck b154 = true :=
  (numericMixedCheck_eq b154).symm.trans (by decide +kernel : numericMixedCheck b154 = true)

def b155 : Bucket := ([275, 97, 121], [[4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by decide +kernel

private theorem pass155 : mixedCheck b155 = true :=
  (numericMixedCheck_eq b155).symm.trans (by decide +kernel : numericMixedCheck b155 = true)

def b156 : Bucket := ([275, 99, 129], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by decide +kernel

private theorem pass156 : mixedCheck b156 = true :=
  (numericMixedCheck_eq b156).symm.trans (by decide +kernel : numericMixedCheck b156 = true)

def b157 : Bucket := ([275, 103, 121], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by decide +kernel

private theorem pass157 : mixedCheck b157 = true :=
  (numericMixedCheck_eq b157).symm.trans (by decide +kernel : numericMixedCheck b157 = true)

def b158 : Bucket := ([276, 93, 121], [[5, 3, 3, 3, 3, 2, 2]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by decide +kernel

private theorem pass158 : mixedCheck b158 = true :=
  (numericMixedCheck_eq b158).symm.trans (by decide +kernel : numericMixedCheck b158 = true)

def b159 : Bucket := ([277, 96, 124], [[4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by decide +kernel

private theorem pass159 : mixedCheck b159 = true :=
  (numericMixedCheck_eq b159).symm.trans (by decide +kernel : numericMixedCheck b159 = true)

def b160 : Bucket := ([277, 102, 129], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by decide +kernel

private theorem pass160 : mixedCheck b160 = true :=
  (numericMixedCheck_eq b160).symm.trans (by decide +kernel : numericMixedCheck b160 = true)

def b161 : Bucket := ([278, 112, 144], [[8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by decide +kernel

private theorem pass161 : mixedCheck b161 = true :=
  (numericMixedCheck_eq b161).symm.trans (by decide +kernel : numericMixedCheck b161 = true)

def b162 : Bucket := ([279, 95, 122], [[4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by decide +kernel

private theorem pass162 : mixedCheck b162 = true :=
  (numericMixedCheck_eq b162).symm.trans (by decide +kernel : numericMixedCheck b162 = true)

def b163 : Bucket := ([279, 113, 144], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by decide +kernel

private theorem pass163 : mixedCheck b163 = true :=
  (numericMixedCheck_eq b163).symm.trans (by decide +kernel : numericMixedCheck b163 = true)

def b164 : Bucket := ([280, 114, 144], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by decide +kernel

private theorem pass164 : mixedCheck b164 = true :=
  (numericMixedCheck_eq b164).symm.trans (by decide +kernel : numericMixedCheck b164 = true)

def b165 : Bucket := ([281, 96, 118], [[5, 5, 5, 2, 2, 2]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by decide +kernel

private theorem pass165 : mixedCheck b165 = true :=
  (numericMixedCheck_eq b165).symm.trans (by decide +kernel : numericMixedCheck b165 = true)

def b166 : Bucket := ([281, 109, 150], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by decide +kernel

private theorem pass166 : mixedCheck b166 = true :=
  (numericMixedCheck_eq b166).symm.trans (by decide +kernel : numericMixedCheck b166 = true)

def b167 : Bucket := ([282, 103, 128], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by decide +kernel

private theorem pass167 : mixedCheck b167 = true :=
  (numericMixedCheck_eq b167).symm.trans (by decide +kernel : numericMixedCheck b167 = true)

def b168 : Bucket := ([282, 110, 150], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by decide +kernel

private theorem pass168 : mixedCheck b168 = true :=
  (numericMixedCheck_eq b168).symm.trans (by decide +kernel : numericMixedCheck b168 = true)

def b169 : Bucket := ([283, 90, 117], [[5, 4, 4, 4, 3, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by decide +kernel

private theorem pass169 : mixedCheck b169 = true :=
  (numericMixedCheck_eq b169).symm.trans (by decide +kernel : numericMixedCheck b169 = true)

def b170 : Bucket := ([283, 111, 150], [[8, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by decide +kernel

private theorem pass170 : mixedCheck b170 = true :=
  (numericMixedCheck_eq b170).symm.trans (by decide +kernel : numericMixedCheck b170 = true)

def b171 : Bucket := ([283, 114, 147], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by decide +kernel

private theorem pass171 : mixedCheck b171 = true :=
  (numericMixedCheck_eq b171).symm.trans (by decide +kernel : numericMixedCheck b171 = true)

def b172 : Bucket := ([285, 102, 135], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by decide +kernel

private theorem pass172 : mixedCheck b172 = true :=
  (numericMixedCheck_eq b172).symm.trans (by decide +kernel : numericMixedCheck b172 = true)

def b173 : Bucket := ([286, 103, 128], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by decide +kernel

private theorem pass173 : mixedCheck b173 = true :=
  (numericMixedCheck_eq b173).symm.trans (by decide +kernel : numericMixedCheck b173 = true)

def b174 : Bucket := ([286, 104, 130], [[6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by decide +kernel

private theorem pass174 : mixedCheck b174 = true :=
  (numericMixedCheck_eq b174).symm.trans (by decide +kernel : numericMixedCheck b174 = true)

def b175 : Bucket := ([288, 96, 127], [[4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by decide +kernel

private theorem pass175 : mixedCheck b175 = true :=
  (numericMixedCheck_eq b175).symm.trans (by decide +kernel : numericMixedCheck b175 = true)

def b176 : Bucket := ([290, 93, 121], [[5, 4, 4, 4, 2, 2]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by decide +kernel

private theorem pass176 : mixedCheck b176 = true :=
  (numericMixedCheck_eq b176).symm.trans (by decide +kernel : numericMixedCheck b176 = true)

def b177 : Bucket := ([290, 106, 130], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by decide +kernel

private theorem pass177 : mixedCheck b177 = true :=
  (numericMixedCheck_eq b177).symm.trans (by decide +kernel : numericMixedCheck b177 = true)

def b178 : Bucket := ([290, 114, 154], [[9, 2, 2, 2, 2, 1, 1, 1, 1], [9, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by decide +kernel

private theorem pass178 : mixedCheck b178 = true :=
  (numericMixedCheck_eq b178).symm.trans (by decide +kernel : numericMixedCheck b178 = true)

def b179 : Bucket := ([291, 96, 131], [[5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by decide +kernel

private theorem pass179 : mixedCheck b179 = true :=
  (numericMixedCheck_eq b179).symm.trans (by decide +kernel : numericMixedCheck b179 = true)

def b180 : Bucket := ([291, 113, 156], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by decide +kernel

private theorem pass180 : mixedCheck b180 = true :=
  (numericMixedCheck_eq b180).symm.trans (by decide +kernel : numericMixedCheck b180 = true)

def b181 : Bucket := ([293, 97, 129], [[5, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by decide +kernel

private theorem pass181 : mixedCheck b181 = true :=
  (numericMixedCheck_eq b181).symm.trans (by decide +kernel : numericMixedCheck b181 = true)

def b182 : Bucket := ([293, 101, 130], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by decide +kernel

private theorem pass182 : mixedCheck b182 = true :=
  (numericMixedCheck_eq b182).symm.trans (by decide +kernel : numericMixedCheck b182 = true)

def b183 : Bucket := ([293, 101, 131], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by decide +kernel

private theorem pass183 : mixedCheck b183 = true :=
  (numericMixedCheck_eq b183).symm.trans (by decide +kernel : numericMixedCheck b183 = true)

def b184 : Bucket := ([293, 107, 136], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by decide +kernel

private theorem pass184 : mixedCheck b184 = true :=
  (numericMixedCheck_eq b184).symm.trans (by decide +kernel : numericMixedCheck b184 = true)

def b185 : Bucket := ([294, 96, 130], [[4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by decide +kernel

private theorem pass185 : mixedCheck b185 = true :=
  (numericMixedCheck_eq b185).symm.trans (by decide +kernel : numericMixedCheck b185 = true)

def b186 : Bucket := ([295, 96, 127], [[5, 5, 3, 3, 3, 2]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by decide +kernel

private theorem pass186 : mixedCheck b186 = true :=
  (numericMixedCheck_eq b186).symm.trans (by decide +kernel : numericMixedCheck b186 = true)

def b187 : Bucket := ([295, 99, 133], [[4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by decide +kernel

private theorem pass187 : mixedCheck b187 = true :=
  (numericMixedCheck_eq b187).symm.trans (by decide +kernel : numericMixedCheck b187 = true)

def b188 : Bucket := ([296, 98, 133], [[4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by decide +kernel

private theorem pass188 : mixedCheck b188 = true :=
  (numericMixedCheck_eq b188).symm.trans (by decide +kernel : numericMixedCheck b188 = true)

def b189 : Bucket := ([297, 97, 131], [[4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by decide +kernel

private theorem pass189 : mixedCheck b189 = true :=
  (numericMixedCheck_eq b189).symm.trans (by decide +kernel : numericMixedCheck b189 = true)

def b190 : Bucket := ([297, 102, 135], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by decide +kernel

private theorem pass190 : mixedCheck b190 = true :=
  (numericMixedCheck_eq b190).symm.trans (by decide +kernel : numericMixedCheck b190 = true)

def b191 : Bucket := ([299, 94, 126], [[5, 4, 4, 3, 3, 2]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by decide +kernel

private theorem pass191 : mixedCheck b191 = true :=
  (numericMixedCheck_eq b191).symm.trans (by decide +kernel : numericMixedCheck b191 = true)

def b192 : Bucket := ([300, 96, 132], [[5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem pass192 : mixedCheck b192 = true :=
  (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true)

def b193 : Bucket := ([300, 106, 136], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem pass193 : mixedCheck b193 = true :=
  (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true)

def b194 : Bucket := ([300, 108, 138], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem pass194 : mixedCheck b194 = true :=
  (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true)

def b195 : Bucket := ([301, 99, 135], [[6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem pass195 : mixedCheck b195 = true :=
  (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true)

def b196 : Bucket := ([302, 108, 145], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem pass196 : mixedCheck b196 = true :=
  (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true)

def b197 : Bucket := ([303, 99, 135], [[4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem pass197 : mixedCheck b197 = true :=
  (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true)

def b198 : Bucket := ([303, 101, 140], [[6, 6, 5, 1, 1, 1, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem pass198 : mixedCheck b198 = true :=
  (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true)

def b199 : Bucket := ([304, 100, 136], [[4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem pass199 : mixedCheck b199 = true :=
  (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true)

def b200 : Bucket := ([305, 101, 138], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem pass200 : mixedCheck b200 = true :=
  (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true)

def b201 : Bucket := ([305, 102, 139], [[4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem pass201 : mixedCheck b201 = true :=
  (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true)

def b202 : Bucket := ([305, 104, 139], [[4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem pass202 : mixedCheck b202 = true :=
  (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true)

def b203 : Bucket := ([309, 102, 140], [[4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem pass203 : mixedCheck b203 = true :=
  (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true)

def b204 : Bucket := ([310, 100, 140], [[4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem pass204 : mixedCheck b204 = true :=
  (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true)

def b205 : Bucket := ([311, 96, 131], [[5, 5, 5, 3, 2, 1]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem pass205 : mixedCheck b205 = true :=
  (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true)

def b206 : Bucket := ([311, 103, 141], [[5, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem pass206 : mixedCheck b206 = true :=
  (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true)

def b207 : Bucket := ([312, 95, 132], [[5, 5, 4, 4, 2, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem pass207 : mixedCheck b207 = true :=
  (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true)

def b208 : Bucket := ([315, 96, 133], [[5, 5, 4, 3, 3, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem pass208 : mixedCheck b208 = true :=
  (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true)

def b209 : Bucket := ([315, 98, 139], [[5, 5, 4, 4, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem pass209 : mixedCheck b209 = true :=
  (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true)

def b210 : Bucket := ([316, 99, 139], [[5, 5, 5, 3, 1, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem pass210 : mixedCheck b210 = true :=
  (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true)

def b211 : Bucket := ([316, 110, 142], [[6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem pass211 : mixedCheck b211 = true :=
  (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true)

def b212 : Bucket := ([316, 110, 148], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem pass212 : mixedCheck b212 = true :=
  (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true)

def b213 : Bucket := ([320, 106, 148], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem pass213 : mixedCheck b213 = true :=
  (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true)

def b214 : Bucket := ([321, 105, 147], [[4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem pass214 : mixedCheck b214 = true :=
  (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true)

def b215 : Bucket := ([323, 104, 147], [[4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem pass215 : mixedCheck b215 = true :=
  (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true)

def b216 : Bucket := ([324, 102, 150], [[5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem pass216 : mixedCheck b216 = true :=
  (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true)

def b217 : Bucket := ([325, 99, 139], [[5, 5, 4, 3, 2, 2]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem pass217 : mixedCheck b217 = true :=
  (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true)

def b218 : Bucket := ([325, 100, 142], [[5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem pass218 : mixedCheck b218 = true :=
  (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true)

def b219 : Bucket := ([325, 109, 149], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem pass219 : mixedCheck b219 = true :=
  (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true)

def b220 : Bucket := ([326, 109, 150], [[5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem pass220 : mixedCheck b220 = true :=
  (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true)

def b221 : Bucket := ([327, 99, 146], [[5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem pass221 : mixedCheck b221 = true :=
  (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true)

def b222 : Bucket := ([327, 105, 150], [[6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem pass222 : mixedCheck b222 = true :=
  (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true)

def b223 : Bucket := ([327, 105, 152], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem pass223 : mixedCheck b223 = true :=
  (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true)

def b224 : Bucket := ([328, 102, 148], [[4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem pass224 : mixedCheck b224 = true :=
  (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true)

def b225 : Bucket := ([328, 106, 150], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem pass225 : mixedCheck b225 = true :=
  (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true)

def b226 : Bucket := ([329, 104, 151], [[4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem pass226 : mixedCheck b226 = true :=
  (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true)

def b227 : Bucket := ([330, 100, 140], [[5, 4, 4, 2, 2, 2, 2]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem pass227 : mixedCheck b227 = true :=
  (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true)

def b228 : Bucket := ([330, 102, 150], [[5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem pass228 : mixedCheck b228 = true :=
  (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true)

def b229 : Bucket := ([330, 108, 150], [[7, 7, 2, 1, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem pass229 : mixedCheck b229 = true :=
  (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true)

def b230 : Bucket := ([331, 103, 145], [[5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem pass230 : mixedCheck b230 = true :=
  (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true)

def b231 : Bucket := ([331, 107, 151], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem pass231 : mixedCheck b231 = true :=
  (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true)

def b232 : Bucket := ([332, 100, 148], [[5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem pass232 : mixedCheck b232 = true :=
  (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true)

def b233 : Bucket := ([332, 102, 151], [[6, 3, 3, 3, 2, 2, 2]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem pass233 : mixedCheck b233 = true :=
  (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true)

def b234 : Bucket := ([332, 113, 165], [[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem pass234 : mixedCheck b234 = true :=
  (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true)

def b235 : Bucket := ([333, 111, 152], [[6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem pass235 : mixedCheck b235 = true :=
  (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true)

def b236 : Bucket := ([335, 101, 152], [[6, 3, 3, 3, 3, 2, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem pass236 : mixedCheck b236 = true :=
  (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true)

def b237 : Bucket := ([336, 101, 145], [[5, 5, 5, 2, 2, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem pass237 : mixedCheck b237 = true :=
  (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true)

def b238 : Bucket := ([336, 102, 144], [[5, 5, 3, 2, 2, 2, 2]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem pass238 : mixedCheck b238 = true :=
  (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true)

def b239 : Bucket := ([336, 105, 157], [[5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem pass239 : mixedCheck b239 = true :=
  (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true)

def b240 : Bucket := ([336, 114, 160], [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem pass240 : mixedCheck b240 = true :=
  (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true)

def b241 : Bucket := ([337, 105, 150], [[6, 5, 2, 2, 2, 2, 2]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem pass241 : mixedCheck b241 = true :=
  (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true)

def b242 : Bucket := ([340, 108, 160], [[6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem pass242 : mixedCheck b242 = true :=
  (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true)

def b243 : Bucket := ([343, 104, 157], [[5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by decide +kernel

private theorem pass243 : mixedCheck b243 = true :=
  (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true)

def b244 : Bucket := ([343, 107, 154], [[6, 6, 2, 2, 2, 2, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by decide +kernel

private theorem pass244 : mixedCheck b244 = true :=
  (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true)

def b245 : Bucket := ([343, 109, 161], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by decide +kernel

private theorem pass245 : mixedCheck b245 = true :=
  (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true)

def b246 : Bucket := ([345, 98, 145], [[5, 4, 4, 4, 2, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by decide +kernel

private theorem pass246 : mixedCheck b246 = true :=
  (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true)

def b247 : Bucket := ([345, 111, 163], [[6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by decide +kernel

private theorem pass247 : mixedCheck b247 = true :=
  (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true)

def b248 : Bucket := ([346, 108, 162], [[5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by decide +kernel

private theorem pass248 : mixedCheck b248 = true :=
  (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true)

def b249 : Bucket := ([346, 116, 166], [[9, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by decide +kernel

private theorem pass249 : mixedCheck b249 = true :=
  (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true)

def b250 : Bucket := ([348, 101, 151], [[5, 5, 3, 3, 3, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by decide +kernel

private theorem pass250 : mixedCheck b250 = true :=
  (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true)

def b251 : Bucket := ([350, 100, 148], [[5, 4, 3, 3, 2, 2, 2]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by decide +kernel

private theorem pass251 : mixedCheck b251 = true :=
  (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true)

def b252 : Bucket := ([350, 100, 150], [[6, 4, 3, 3, 3, 2], [6, 6, 5, 2, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by decide +kernel

private theorem pass252 : mixedCheck b252 = true :=
  (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true)

def b253 : Bucket := ([350, 111, 163], [[6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by decide +kernel

private theorem pass253 : mixedCheck b253 = true :=
  (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true)

def b254 : Bucket := ([350, 116, 177], [[8, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by decide +kernel

private theorem pass254 : mixedCheck b254 = true :=
  (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true)

def b255 : Bucket := ([351, 110, 165], [[5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by decide +kernel

private theorem pass255 : mixedCheck b255 = true :=
  (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true)

def b256 : Bucket := ([352, 99, 149], [[5, 4, 4, 3, 3, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (numericShortKey w = b256.1)) = true := by decide +kernel

private theorem pass256 : mixedCheck b256 = true :=
  (numericMixedCheck_eq b256).symm.trans (by decide +kernel : numericMixedCheck b256 = true)

def b257 : Bucket := ([352, 103, 159], [[5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs257 : b257.2.all (fun w => decide (numericShortKey w = b257.1)) = true := by decide +kernel

private theorem pass257 : mixedCheck b257 = true :=
  (numericMixedCheck_eq b257).symm.trans (by decide +kernel : numericMixedCheck b257 = true)

def b258 : Bucket := ([352, 106, 164], [[6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs258 : b258.2.all (fun w => decide (numericShortKey w = b258.1)) = true := by decide +kernel

private theorem pass258 : mixedCheck b258 = true :=
  (numericMixedCheck_eq b258).symm.trans (by decide +kernel : numericMixedCheck b258 = true)

def b259 : Bucket := ([354, 108, 164], [[7, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs259 : b259.2.all (fun w => decide (numericShortKey w = b259.1)) = true := by decide +kernel

private theorem pass259 : mixedCheck b259 = true :=
  (numericMixedCheck_eq b259).symm.trans (by decide +kernel : numericMixedCheck b259 = true)

def b260 : Bucket := ([356, 99, 150], [[5, 4, 3, 3, 3, 2, 1]])

private theorem hs260 : b260.2.all (fun w => decide (numericShortKey w = b260.1)) = true := by decide +kernel

private theorem pass260 : mixedCheck b260 = true :=
  (numericMixedCheck_eq b260).symm.trans (by decide +kernel : numericMixedCheck b260 = true)

def b261 : Bucket := ([356, 107, 163], [[7, 3, 3, 2, 2, 2, 2], [7, 7, 3, 1, 1, 1, 1]])

private theorem hs261 : b261.2.all (fun w => decide (numericShortKey w = b261.1)) = true := by decide +kernel

private theorem pass261 : mixedCheck b261 = true :=
  (numericMixedCheck_eq b261).symm.trans (by decide +kernel : numericMixedCheck b261 = true)

def b262 : Bucket := ([356, 117, 181], [[9, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs262 : b262.2.all (fun w => decide (numericShortKey w = b262.1)) = true := by decide +kernel

private theorem pass262 : mixedCheck b262 = true :=
  (numericMixedCheck_eq b262).symm.trans (by decide +kernel : numericMixedCheck b262 = true)

def b263 : Bucket := ([358, 106, 166], [[7, 3, 3, 3, 3, 1, 1], [7, 5, 5, 1, 1, 1, 1]])

private theorem hs263 : b263.2.all (fun w => decide (numericShortKey w = b263.1)) = true := by decide +kernel

private theorem pass263 : mixedCheck b263 = true :=
  (numericMixedCheck_eq b263).symm.trans (by decide +kernel : numericMixedCheck b263 = true)

def b264 : Bucket := ([358, 112, 168], [[6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (numericShortKey w = b264.1)) = true := by decide +kernel

private theorem pass264 : mixedCheck b264 = true :=
  (numericMixedCheck_eq b264).symm.trans (by decide +kernel : numericMixedCheck b264 = true)

def b265 : Bucket := ([359, 105, 166], [[6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs265 : b265.2.all (fun w => decide (numericShortKey w = b265.1)) = true := by decide +kernel

private theorem pass265 : mixedCheck b265 = true :=
  (numericMixedCheck_eq b265).symm.trans (by decide +kernel : numericMixedCheck b265 = true)

def b266 : Bucket := ([360, 99, 152], [[6, 4, 4, 4, 2, 1], [6, 5, 4, 4, 1, 1]])

private theorem hs266 : b266.2.all (fun w => decide (numericShortKey w = b266.1)) = true := by decide +kernel

private theorem pass266 : mixedCheck b266 = true :=
  (numericMixedCheck_eq b266).symm.trans (by decide +kernel : numericMixedCheck b266 = true)

def b267 : Bucket := ([362, 104, 157], [[5, 5, 4, 2, 2, 2, 1]])

private theorem hs267 : b267.2.all (fun w => decide (numericShortKey w = b267.1)) = true := by decide +kernel

private theorem pass267 : mixedCheck b267 = true :=
  (numericMixedCheck_eq b267).symm.trans (by decide +kernel : numericMixedCheck b267 = true)

def b268 : Bucket := ([362, 105, 154], [[6, 6, 3, 2, 2, 2]])

private theorem hs268 : b268.2.all (fun w => decide (numericShortKey w = b268.1)) = true := by decide +kernel

private theorem pass268 : mixedCheck b268 = true :=
  (numericMixedCheck_eq b268).symm.trans (by decide +kernel : numericMixedCheck b268 = true)

def b269 : Bucket := ([362, 109, 168], [[5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs269 : b269.2.all (fun w => decide (numericShortKey w = b269.1)) = true := by decide +kernel

private theorem pass269 : mixedCheck b269 = true :=
  (numericMixedCheck_eq b269).symm.trans (by decide +kernel : numericMixedCheck b269 = true)

def b270 : Bucket := ([363, 107, 166], [[5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs270 : b270.2.all (fun w => decide (numericShortKey w = b270.1)) = true := by decide +kernel

private theorem pass270 : mixedCheck b270 = true :=
  (numericMixedCheck_eq b270).symm.trans (by decide +kernel : numericMixedCheck b270 = true)

def b271 : Bucket := ([363, 111, 170], [[6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs271 : b271.2.all (fun w => decide (numericShortKey w = b271.1)) = true := by decide +kernel

private theorem pass271 : mixedCheck b271 = true :=
  (numericMixedCheck_eq b271).symm.trans (by decide +kernel : numericMixedCheck b271 = true)

def b272 : Bucket := ([363, 114, 171], [[7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs272 : b272.2.all (fun w => decide (numericShortKey w = b272.1)) = true := by decide +kernel

private theorem pass272 : mixedCheck b272 = true :=
  (numericMixedCheck_eq b272).symm.trans (by decide +kernel : numericMixedCheck b272 = true)

def b273 : Bucket := ([364, 113, 169], [[7, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs273 : b273.2.all (fun w => decide (numericShortKey w = b273.1)) = true := by decide +kernel

private theorem pass273 : mixedCheck b273 = true :=
  (numericMixedCheck_eq b273).symm.trans (by decide +kernel : numericMixedCheck b273 = true)

def b274 : Bucket := ([365, 100, 154], [[6, 4, 4, 3, 3, 1], [6, 5, 5, 3, 1, 1]])

private theorem hs274 : b274.2.all (fun w => decide (numericShortKey w = b274.1)) = true := by decide +kernel

private theorem pass274 : mixedCheck b274 = true :=
  (numericMixedCheck_eq b274).symm.trans (by decide +kernel : numericMixedCheck b274 = true)

def b275 : Bucket := ([365, 102, 160], [[6, 4, 4, 4, 1, 1, 1]])

private theorem hs275 : b275.2.all (fun w => decide (numericShortKey w = b275.1)) = true := by decide +kernel

private theorem pass275 : mixedCheck b275 = true :=
  (numericMixedCheck_eq b275).symm.trans (by decide +kernel : numericMixedCheck b275 = true)

def b276 : Bucket := ([365, 106, 164], [[5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs276 : b276.2.all (fun w => decide (numericShortKey w = b276.1)) = true := by decide +kernel

private theorem pass276 : mixedCheck b276 = true :=
  (numericMixedCheck_eq b276).symm.trans (by decide +kernel : numericMixedCheck b276 = true)

def b277 : Bucket := ([365, 108, 165], [[7, 4, 2, 2, 2, 2, 2], [7, 7, 2, 2, 1, 1, 1]])

private theorem hs277 : b277.2.all (fun w => decide (numericShortKey w = b277.1)) = true := by decide +kernel

private theorem pass277 : mixedCheck b277 = true :=
  (numericMixedCheck_eq b277).symm.trans (by decide +kernel : numericMixedCheck b277 = true)

def b278 : Bucket := ([365, 111, 175], [[6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs278 : b278.2.all (fun w => decide (numericShortKey w = b278.1)) = true := by decide +kernel

private theorem pass278 : mixedCheck b278 = true :=
  (numericMixedCheck_eq b278).symm.trans (by decide +kernel : numericMixedCheck b278 = true)

def b279 : Bucket := ([366, 108, 168], [[5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs279 : b279.2.all (fun w => decide (numericShortKey w = b279.1)) = true := by decide +kernel

private theorem pass279 : mixedCheck b279 = true :=
  (numericMixedCheck_eq b279).symm.trans (by decide +kernel : numericMixedCheck b279 = true)

def b280 : Bucket := ([366, 108, 170], [[5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs280 : b280.2.all (fun w => decide (numericShortKey w = b280.1)) = true := by decide +kernel

private theorem pass280 : mixedCheck b280 = true :=
  (numericMixedCheck_eq b280).symm.trans (by decide +kernel : numericMixedCheck b280 = true)

def b281 : Bucket := ([367, 105, 166], [[5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs281 : b281.2.all (fun w => decide (numericShortKey w = b281.1)) = true := by decide +kernel

private theorem pass281 : mixedCheck b281 = true :=
  (numericMixedCheck_eq b281).symm.trans (by decide +kernel : numericMixedCheck b281 = true)

def b282 : Bucket := ([368, 107, 164], [[5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs282 : b282.2.all (fun w => decide (numericShortKey w = b282.1)) = true := by decide +kernel

private theorem pass282 : mixedCheck b282 = true :=
  (numericMixedCheck_eq b282).symm.trans (by decide +kernel : numericMixedCheck b282 = true)

def b283 : Bucket := ([370, 109, 169], [[5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs283 : b283.2.all (fun w => decide (numericShortKey w = b283.1)) = true := by decide +kernel

private theorem pass283 : mixedCheck b283 = true :=
  (numericMixedCheck_eq b283).symm.trans (by decide +kernel : numericMixedCheck b283 = true)

def b284 : Bucket := ([370, 112, 170], [[6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs284 : b284.2.all (fun w => decide (numericShortKey w = b284.1)) = true := by decide +kernel

private theorem pass284 : mixedCheck b284 = true :=
  (numericMixedCheck_eq b284).symm.trans (by decide +kernel : numericMixedCheck b284 = true)

def b285 : Bucket := ([371, 113, 173], [[6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs285 : b285.2.all (fun w => decide (numericShortKey w = b285.1)) = true := by decide +kernel

private theorem pass285 : mixedCheck b285 = true :=
  (numericMixedCheck_eq b285).symm.trans (by decide +kernel : numericMixedCheck b285 = true)

def b286 : Bucket := ([372, 106, 169], [[6, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs286 : b286.2.all (fun w => decide (numericShortKey w = b286.1)) = true := by decide +kernel

private theorem pass286 : mixedCheck b286 = true :=
  (numericMixedCheck_eq b286).symm.trans (by decide +kernel : numericMixedCheck b286 = true)

def b287 : Bucket := ([372, 109, 164], [[5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs287 : b287.2.all (fun w => decide (numericShortKey w = b287.1)) = true := by decide +kernel

private theorem pass287 : mixedCheck b287 = true :=
  (numericMixedCheck_eq b287).symm.trans (by decide +kernel : numericMixedCheck b287 = true)

def b288 : Bucket := ([373, 107, 169], [[6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs288 : b288.2.all (fun w => decide (numericShortKey w = b288.1)) = true := by decide +kernel

private theorem pass288 : mixedCheck b288 = true :=
  (numericMixedCheck_eq b288).symm.trans (by decide +kernel : numericMixedCheck b288 = true)

def b289 : Bucket := ([373, 109, 167], [[5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs289 : b289.2.all (fun w => decide (numericShortKey w = b289.1)) = true := by decide +kernel

private theorem pass289 : mixedCheck b289 = true :=
  (numericMixedCheck_eq b289).symm.trans (by decide +kernel : numericMixedCheck b289 = true)

def b290 : Bucket := ([373, 111, 177], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs290 : b290.2.all (fun w => decide (numericShortKey w = b290.1)) = true := by decide +kernel

private theorem pass290 : mixedCheck b290 = true :=
  (numericMixedCheck_eq b290).symm.trans (by decide +kernel : numericMixedCheck b290 = true)

def b291 : Bucket := ([374, 104, 161], [[5, 5, 3, 3, 2, 2, 1]])

private theorem hs291 : b291.2.all (fun w => decide (numericShortKey w = b291.1)) = true := by decide +kernel

private theorem pass291 : mixedCheck b291 = true :=
  (numericMixedCheck_eq b291).symm.trans (by decide +kernel : numericMixedCheck b291 = true)

def b292 : Bucket := ([374, 107, 171], [[5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs292 : b292.2.all (fun w => decide (numericShortKey w = b292.1)) = true := by decide +kernel

private theorem pass292 : mixedCheck b292 = true :=
  (numericMixedCheck_eq b292).symm.trans (by decide +kernel : numericMixedCheck b292 = true)

def b293 : Bucket := ([375, 114, 179], [[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs293 : b293.2.all (fun w => decide (numericShortKey w = b293.1)) = true := by decide +kernel

private theorem pass293 : mixedCheck b293 = true :=
  (numericMixedCheck_eq b293).symm.trans (by decide +kernel : numericMixedCheck b293 = true)

def b294 : Bucket := ([376, 110, 178], [[6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs294 : b294.2.all (fun w => decide (numericShortKey w = b294.1)) = true := by decide +kernel

private theorem pass294 : mixedCheck b294 = true :=
  (numericMixedCheck_eq b294).symm.trans (by decide +kernel : numericMixedCheck b294 = true)

def b295 : Bucket := ([377, 102, 158], [[5, 4, 4, 3, 2, 2, 1], [6, 5, 3, 3, 3, 1], [6, 5, 5, 2, 2, 1]])

private theorem hs295 : b295.2.all (fun w => decide (numericShortKey w = b295.1)) = true := by decide +kernel

private theorem pass295 : mixedCheck b295 = true :=
  (numericMixedCheck_eq b295).symm.trans (by decide +kernel : numericMixedCheck b295 = true)

def b296 : Bucket := ([377, 103, 161], [[6, 4, 4, 3, 2, 2], [6, 6, 4, 3, 1, 1]])

private theorem hs296 : b296.2.all (fun w => decide (numericShortKey w = b296.1)) = true := by decide +kernel

private theorem pass296 : mixedCheck b296 = true :=
  (numericMixedCheck_eq b296).symm.trans (by decide +kernel : numericMixedCheck b296 = true)

def b297 : Bucket := ([377, 109, 169], [[5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs297 : b297.2.all (fun w => decide (numericShortKey w = b297.1)) = true := by decide +kernel

private theorem pass297 : mixedCheck b297 = true :=
  (numericMixedCheck_eq b297).symm.trans (by decide +kernel : numericMixedCheck b297 = true)

def b298 : Bucket := ([377, 115, 177], [[7, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs298 : b298.2.all (fun w => decide (numericShortKey w = b298.1)) = true := by decide +kernel

private theorem pass298 : mixedCheck b298 = true :=
  (numericMixedCheck_eq b298).symm.trans (by decide +kernel : numericMixedCheck b298 = true)

def b299 : Bucket := ([378, 112, 178], [[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs299 : b299.2.all (fun w => decide (numericShortKey w = b299.1)) = true := by decide +kernel

private theorem pass299 : mixedCheck b299 = true :=
  (numericMixedCheck_eq b299).symm.trans (by decide +kernel : numericMixedCheck b299 = true)

def b300 : Bucket := ([379, 103, 163], [[5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs300 : b300.2.all (fun w => decide (numericShortKey w = b300.1)) = true := by decide +kernel

private theorem pass300 : mixedCheck b300 = true :=
  (numericMixedCheck_eq b300).symm.trans (by decide +kernel : numericMixedCheck b300 = true)

def b301 : Bucket := ([379, 111, 174], [[6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs301 : b301.2.all (fun w => decide (numericShortKey w = b301.1)) = true := by decide +kernel

private theorem pass301 : mixedCheck b301 = true :=
  (numericMixedCheck_eq b301).symm.trans (by decide +kernel : numericMixedCheck b301 = true)

def b302 : Bucket := ([380, 114, 184], [[7, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs302 : b302.2.all (fun w => decide (numericShortKey w = b302.1)) = true := by decide +kernel

private theorem pass302 : mixedCheck b302 = true :=
  (numericMixedCheck_eq b302).symm.trans (by decide +kernel : numericMixedCheck b302 = true)

def b303 : Bucket := ([381, 111, 171], [[5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs303 : b303.2.all (fun w => decide (numericShortKey w = b303.1)) = true := by decide +kernel

private theorem pass303 : mixedCheck b303 = true :=
  (numericMixedCheck_eq b303).symm.trans (by decide +kernel : numericMixedCheck b303 = true)

def b304 : Bucket := ([384, 104, 164], [[5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs304 : b304.2.all (fun w => decide (numericShortKey w = b304.1)) = true := by decide +kernel

private theorem pass304 : mixedCheck b304 = true :=
  (numericMixedCheck_eq b304).symm.trans (by decide +kernel : numericMixedCheck b304 = true)

def b305 : Bucket := ([384, 110, 170], [[5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs305 : b305.2.all (fun w => decide (numericShortKey w = b305.1)) = true := by decide +kernel

private theorem pass305 : mixedCheck b305 = true :=
  (numericMixedCheck_eq b305).symm.trans (by decide +kernel : numericMixedCheck b305 = true)

def b306 : Bucket := ([385, 109, 178], [[7, 3, 3, 3, 2, 2, 1], [7, 6, 4, 1, 1, 1, 1]])

private theorem hs306 : b306.2.all (fun w => decide (numericShortKey w = b306.1)) = true := by decide +kernel

private theorem pass306 : mixedCheck b306 = true :=
  (numericMixedCheck_eq b306).symm.trans (by decide +kernel : numericMixedCheck b306 = true)

def b307 : Bucket := ([387, 104, 165], [[5, 5, 4, 3, 2, 1, 1]])

private theorem hs307 : b307.2.all (fun w => decide (numericShortKey w = b307.1)) = true := by decide +kernel

private theorem pass307 : mixedCheck b307 = true :=
  (numericMixedCheck_eq b307).symm.trans (by decide +kernel : numericMixedCheck b307 = true)

def b308 : Bucket := ([387, 105, 164], [[6, 5, 4, 2, 2, 2], [6, 6, 3, 3, 2, 1]])

private theorem hs308 : b308.2.all (fun w => decide (numericShortKey w = b308.1)) = true := by decide +kernel

private theorem pass308 : mixedCheck b308 = true :=
  (numericMixedCheck_eq b308).symm.trans (by decide +kernel : numericMixedCheck b308 = true)

def b309 : Bucket := ([387, 117, 185], [[8, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs309 : b309.2.all (fun w => decide (numericShortKey w = b309.1)) = true := by decide +kernel

private theorem pass309 : mixedCheck b309 = true :=
  (numericMixedCheck_eq b309).symm.trans (by decide +kernel : numericMixedCheck b309 = true)

def b310 : Bucket := ([390, 114, 184], [[8, 3, 2, 2, 2, 2, 1, 1], [8, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs310 : b310.2.all (fun w => decide (numericShortKey w = b310.1)) = true := by decide +kernel

private theorem pass310 : mixedCheck b310 = true :=
  (numericMixedCheck_eq b310).symm.trans (by decide +kernel : numericMixedCheck b310 = true)

def b311 : Bucket := ([390, 114, 190], [[7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs311 : b311.2.all (fun w => decide (numericShortKey w = b311.1)) = true := by decide +kernel

private theorem pass311 : mixedCheck b311 = true :=
  (numericMixedCheck_eq b311).symm.trans (by decide +kernel : numericMixedCheck b311 = true)

def b312 : Bucket := ([391, 105, 166], [[6, 5, 3, 3, 2, 2], [6, 6, 4, 2, 2, 1]])

private theorem hs312 : b312.2.all (fun w => decide (numericShortKey w = b312.1)) = true := by decide +kernel

private theorem pass312 : mixedCheck b312 = true :=
  (numericMixedCheck_eq b312).symm.trans (by decide +kernel : numericMixedCheck b312 = true)

def b313 : Bucket := ([391, 113, 181], [[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs313 : b313.2.all (fun w => decide (numericShortKey w = b313.1)) = true := by decide +kernel

private theorem pass313 : mixedCheck b313 = true :=
  (numericMixedCheck_eq b313).symm.trans (by decide +kernel : numericMixedCheck b313 = true)

def b314 : Bucket := ([392, 106, 169], [[5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs314 : b314.2.all (fun w => decide (numericShortKey w = b314.1)) = true := by decide +kernel

private theorem pass314 : mixedCheck b314 = true :=
  (numericMixedCheck_eq b314).symm.trans (by decide +kernel : numericMixedCheck b314 = true)

def b315 : Bucket := ([393, 117, 189], [[8, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs315 : b315.2.all (fun w => decide (numericShortKey w = b315.1)) = true := by decide +kernel

private theorem pass315 : mixedCheck b315 = true :=
  (numericMixedCheck_eq b315).symm.trans (by decide +kernel : numericMixedCheck b315 = true)

def b316 : Bucket := ([394, 108, 180], [[6, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs316 : b316.2.all (fun w => decide (numericShortKey w = b316.1)) = true := by decide +kernel

private theorem pass316 : mixedCheck b316 = true :=
  (numericMixedCheck_eq b316).symm.trans (by decide +kernel : numericMixedCheck b316 = true)

def b317 : Bucket := ([394, 113, 187], [[7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs317 : b317.2.all (fun w => decide (numericShortKey w = b317.1)) = true := by decide +kernel

private theorem pass317 : mixedCheck b317 = true :=
  (numericMixedCheck_eq b317).symm.trans (by decide +kernel : numericMixedCheck b317 = true)

def b318 : Bucket := ([395, 115, 193], [[8, 3, 3, 3, 1, 1, 1, 1], [8, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs318 : b318.2.all (fun w => decide (numericShortKey w = b318.1)) = true := by decide +kernel

private theorem pass318 : mixedCheck b318 = true :=
  (numericMixedCheck_eq b318).symm.trans (by decide +kernel : numericMixedCheck b318 = true)

def b319 : Bucket := ([396, 108, 174], [[5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs319 : b319.2.all (fun w => decide (numericShortKey w = b319.1)) = true := by decide +kernel

private theorem pass319 : mixedCheck b319 = true :=
  (numericMixedCheck_eq b319).symm.trans (by decide +kernel : numericMixedCheck b319 = true)

def b320 : Bucket := ([397, 105, 169], [[6, 5, 5, 2, 1, 1, 1]])

private theorem hs320 : b320.2.all (fun w => decide (numericShortKey w = b320.1)) = true := by decide +kernel

private theorem pass320 : mixedCheck b320 = true :=
  (numericMixedCheck_eq b320).symm.trans (by decide +kernel : numericMixedCheck b320 = true)

def b321 : Bucket := ([397, 114, 183], [[6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs321 : b321.2.all (fun w => decide (numericShortKey w = b321.1)) = true := by decide +kernel

private theorem pass321 : mixedCheck b321 = true :=
  (numericMixedCheck_eq b321).symm.trans (by decide +kernel : numericMixedCheck b321 = true)

def b322 : Bucket := ([397, 118, 191], [[9, 3, 2, 2, 1, 1, 1, 1, 1], [9, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs322 : b322.2.all (fun w => decide (numericShortKey w = b322.1)) = true := by decide +kernel

private theorem pass322 : mixedCheck b322 = true :=
  (numericMixedCheck_eq b322).symm.trans (by decide +kernel : numericMixedCheck b322 = true)

def b323 : Bucket := ([398, 108, 175], [[6, 6, 3, 3, 1, 1, 1]])

private theorem hs323 : b323.2.all (fun w => decide (numericShortKey w = b323.1)) = true := by decide +kernel

private theorem pass323 : mixedCheck b323 = true :=
  (numericMixedCheck_eq b323).symm.trans (by decide +kernel : numericMixedCheck b323 = true)

def b324 : Bucket := ([398, 116, 190], [[7, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs324 : b324.2.all (fun w => decide (numericShortKey w = b324.1)) = true := by decide +kernel

private theorem pass324 : mixedCheck b324 = true :=
  (numericMixedCheck_eq b324).symm.trans (by decide +kernel : numericMixedCheck b324 = true)

def b325 : Bucket := ([399, 108, 174], [[5, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs325 : b325.2.all (fun w => decide (numericShortKey w = b325.1)) = true := by decide +kernel

private theorem pass325 : mixedCheck b325 = true :=
  (numericMixedCheck_eq b325).symm.trans (by decide +kernel : numericMixedCheck b325 = true)

def b326 : Bucket := ([399, 111, 182], [[6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs326 : b326.2.all (fun w => decide (numericShortKey w = b326.1)) = true := by decide +kernel

private theorem pass326 : mixedCheck b326 = true :=
  (numericMixedCheck_eq b326).symm.trans (by decide +kernel : numericMixedCheck b326 = true)

def b327 : Bucket := ([400, 106, 170], [[6, 4, 3, 2, 2, 2, 2]])

private theorem hs327 : b327.2.all (fun w => decide (numericShortKey w = b327.1)) = true := by decide +kernel

private theorem pass327 : mixedCheck b327 = true :=
  (numericMixedCheck_eq b327).symm.trans (by decide +kernel : numericMixedCheck b327 = true)

def b328 : Bucket := ([401, 113, 186], [[7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs328 : b328.2.all (fun w => decide (numericShortKey w = b328.1)) = true := by decide +kernel

private theorem pass328 : mixedCheck b328 = true :=
  (numericMixedCheck_eq b328).symm.trans (by decide +kernel : numericMixedCheck b328 = true)

def b329 : Bucket := ([401, 115, 192], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs329 : b329.2.all (fun w => decide (numericShortKey w = b329.1)) = true := by decide +kernel

private theorem pass329 : mixedCheck b329 = true :=
  (numericMixedCheck_eq b329).symm.trans (by decide +kernel : numericMixedCheck b329 = true)

def b330 : Bucket := ([403, 117, 192], [[8, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs330 : b330.2.all (fun w => decide (numericShortKey w = b330.1)) = true := by decide +kernel

private theorem pass330 : mixedCheck b330 = true :=
  (numericMixedCheck_eq b330).symm.trans (by decide +kernel : numericMixedCheck b330 = true)

def b331 : Bucket := ([405, 108, 177], [[5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs331 : b331.2.all (fun w => decide (numericShortKey w = b331.1)) = true := by decide +kernel

private theorem pass331 : mixedCheck b331 = true :=
  (numericMixedCheck_eq b331).symm.trans (by decide +kernel : numericMixedCheck b331 = true)

def b332 : Bucket := ([405, 111, 188], [[6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs332 : b332.2.all (fun w => decide (numericShortKey w = b332.1)) = true := by decide +kernel

private theorem pass332 : mixedCheck b332 = true :=
  (numericMixedCheck_eq b332).symm.trans (by decide +kernel : numericMixedCheck b332 = true)

def b333 : Bucket := ([405, 113, 190], [[7, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs333 : b333.2.all (fun w => decide (numericShortKey w = b333.1)) = true := by decide +kernel

private theorem pass333 : mixedCheck b333 = true :=
  (numericMixedCheck_eq b333).symm.trans (by decide +kernel : numericMixedCheck b333 = true)

def b334 : Bucket := ([406, 109, 177], [[5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs334 : b334.2.all (fun w => decide (numericShortKey w = b334.1)) = true := by decide +kernel

private theorem pass334 : mixedCheck b334 = true :=
  (numericMixedCheck_eq b334).symm.trans (by decide +kernel : numericMixedCheck b334 = true)

def b335 : Bucket := ([407, 106, 173], [[5, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs335 : b335.2.all (fun w => decide (numericShortKey w = b335.1)) = true := by decide +kernel

private theorem pass335 : mixedCheck b335 = true :=
  (numericMixedCheck_eq b335).symm.trans (by decide +kernel : numericMixedCheck b335 = true)

def b336 : Bucket := ([410, 112, 186], [[7, 5, 2, 2, 2, 2, 1], [7, 6, 2, 2, 2, 1, 1]])

private theorem hs336 : b336.2.all (fun w => decide (numericShortKey w = b336.1)) = true := by decide +kernel

private theorem pass336 : mixedCheck b336 = true :=
  (numericMixedCheck_eq b336).symm.trans (by decide +kernel : numericMixedCheck b336 = true)

def b337 : Bucket := ([410, 116, 196], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs337 : b337.2.all (fun w => decide (numericShortKey w = b337.1)) = true := by decide +kernel

private theorem pass337 : mixedCheck b337 = true :=
  (numericMixedCheck_eq b337).symm.trans (by decide +kernel : numericMixedCheck b337 = true)

def b338 : Bucket := ([411, 117, 197], [[8, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs338 : b338.2.all (fun w => decide (numericShortKey w = b338.1)) = true := by decide +kernel

private theorem pass338 : mixedCheck b338 = true :=
  (numericMixedCheck_eq b338).symm.trans (by decide +kernel : numericMixedCheck b338 = true)

def b339 : Bucket := ([412, 108, 178], [[6, 6, 4, 2, 1, 1, 1]])

private theorem hs339 : b339.2.all (fun w => decide (numericShortKey w = b339.1)) = true := by decide +kernel

private theorem pass339 : mixedCheck b339 = true :=
  (numericMixedCheck_eq b339).symm.trans (by decide +kernel : numericMixedCheck b339 = true)

def b340 : Bucket := ([413, 105, 175], [[6, 4, 3, 3, 3, 1, 1]])

private theorem hs340 : b340.2.all (fun w => decide (numericShortKey w = b340.1)) = true := by decide +kernel

private theorem pass340 : mixedCheck b340 = true :=
  (numericMixedCheck_eq b340).symm.trans (by decide +kernel : numericMixedCheck b340 = true)

def b341 : Bucket := ([413, 111, 190], [[6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs341 : b341.2.all (fun w => decide (numericShortKey w = b341.1)) = true := by decide +kernel

private theorem pass341 : mixedCheck b341 = true :=
  (numericMixedCheck_eq b341).symm.trans (by decide +kernel : numericMixedCheck b341 = true)

def b342 : Bucket := ([414, 111, 183], [[5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs342 : b342.2.all (fun w => decide (numericShortKey w = b342.1)) = true := by decide +kernel

private theorem pass342 : mixedCheck b342 = true :=
  (numericMixedCheck_eq b342).symm.trans (by decide +kernel : numericMixedCheck b342 = true)

def b343 : Bucket := ([415, 112, 191], [[6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs343 : b343.2.all (fun w => decide (numericShortKey w = b343.1)) = true := by decide +kernel

private theorem pass343 : mixedCheck b343 = true :=
  (numericMixedCheck_eq b343).symm.trans (by decide +kernel : numericMixedCheck b343 = true)

def b344 : Bucket := ([415, 113, 193], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs344 : b344.2.all (fun w => decide (numericShortKey w = b344.1)) = true := by decide +kernel

private theorem pass344 : mixedCheck b344 = true :=
  (numericMixedCheck_eq b344).symm.trans (by decide +kernel : numericMixedCheck b344 = true)

def b345 : Bucket := ([416, 106, 176], [[5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs345 : b345.2.all (fun w => decide (numericShortKey w = b345.1)) = true := by decide +kernel

private theorem pass345 : mixedCheck b345 = true :=
  (numericMixedCheck_eq b345).symm.trans (by decide +kernel : numericMixedCheck b345 = true)

def b346 : Bucket := ([417, 114, 191], [[7, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs346 : b346.2.all (fun w => decide (numericShortKey w = b346.1)) = true := by decide +kernel

private theorem pass346 : mixedCheck b346 = true :=
  (numericMixedCheck_eq b346).symm.trans (by decide +kernel : numericMixedCheck b346 = true)

def b347 : Bucket := ([418, 116, 196], [[7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs347 : b347.2.all (fun w => decide (numericShortKey w = b347.1)) = true := by decide +kernel

private theorem pass347 : mixedCheck b347 = true :=
  (numericMixedCheck_eq b347).symm.trans (by decide +kernel : numericMixedCheck b347 = true)

def b348 : Bucket := ([419, 113, 196], [[7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs348 : b348.2.all (fun w => decide (numericShortKey w = b348.1)) = true := by decide +kernel

private theorem pass348 : mixedCheck b348 = true :=
  (numericMixedCheck_eq b348).symm.trans (by decide +kernel : numericMixedCheck b348 = true)

def b349 : Bucket := ([419, 114, 193], [[6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs349 : b349.2.all (fun w => decide (numericShortKey w = b349.1)) = true := by decide +kernel

private theorem pass349 : mixedCheck b349 = true :=
  (numericMixedCheck_eq b349).symm.trans (by decide +kernel : numericMixedCheck b349 = true)

def b350 : Bucket := ([420, 118, 202], [[8, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs350 : b350.2.all (fun w => decide (numericShortKey w = b350.1)) = true := by decide +kernel

private theorem pass350 : mixedCheck b350 = true :=
  (numericMixedCheck_eq b350).symm.trans (by decide +kernel : numericMixedCheck b350 = true)

def b351 : Bucket := ([421, 114, 195], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs351 : b351.2.all (fun w => decide (numericShortKey w = b351.1)) = true := by decide +kernel

private theorem pass351 : mixedCheck b351 = true :=
  (numericMixedCheck_eq b351).symm.trans (by decide +kernel : numericMixedCheck b351 = true)

def b352 : Bucket := ([422, 113, 195], [[7, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs352 : b352.2.all (fun w => decide (numericShortKey w = b352.1)) = true := by decide +kernel

private theorem pass352 : mixedCheck b352 = true :=
  (numericMixedCheck_eq b352).symm.trans (by decide +kernel : numericMixedCheck b352 = true)

def b353 : Bucket := ([423, 108, 181], [[6, 4, 4, 2, 2, 2, 1]])

private theorem hs353 : b353.2.all (fun w => decide (numericShortKey w = b353.1)) = true := by decide +kernel

private theorem pass353 : mixedCheck b353 = true :=
  (numericMixedCheck_eq b353).symm.trans (by decide +kernel : numericMixedCheck b353 = true)

def b354 : Bucket := ([424, 118, 204], [[8, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs354 : b354.2.all (fun w => decide (numericShortKey w = b354.1)) = true := by decide +kernel

private theorem pass354 : mixedCheck b354 = true :=
  (numericMixedCheck_eq b354).symm.trans (by decide +kernel : numericMixedCheck b354 = true)

def b355 : Bucket := ([425, 109, 183], [[5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs355 : b355.2.all (fun w => decide (numericShortKey w = b355.1)) = true := by decide +kernel

private theorem pass355 : mixedCheck b355 = true :=
  (numericMixedCheck_eq b355).symm.trans (by decide +kernel : numericMixedCheck b355 = true)

def b356 : Bucket := ([425, 110, 188], [[6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs356 : b356.2.all (fun w => decide (numericShortKey w = b356.1)) = true := by decide +kernel

private theorem pass356 : mixedCheck b356 = true :=
  (numericMixedCheck_eq b356).symm.trans (by decide +kernel : numericMixedCheck b356 = true)

def b357 : Bucket := ([426, 109, 184], [[5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs357 : b357.2.all (fun w => decide (numericShortKey w = b357.1)) = true := by decide +kernel

private theorem pass357 : mixedCheck b357 = true :=
  (numericMixedCheck_eq b357).symm.trans (by decide +kernel : numericMixedCheck b357 = true)

def b358 : Bucket := ([426, 111, 186], [[5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs358 : b358.2.all (fun w => decide (numericShortKey w = b358.1)) = true := by decide +kernel

private theorem pass358 : mixedCheck b358 = true :=
  (numericMixedCheck_eq b358).symm.trans (by decide +kernel : numericMixedCheck b358 = true)

def b359 : Bucket := ([429, 105, 175], [[6, 5, 4, 3, 2, 1]])

private theorem hs359 : b359.2.all (fun w => decide (numericShortKey w = b359.1)) = true := by decide +kernel

private theorem pass359 : mixedCheck b359 = true :=
  (numericMixedCheck_eq b359).symm.trans (by decide +kernel : numericMixedCheck b359 = true)

def b360 : Bucket := ([429, 112, 187], [[6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs360 : b360.2.all (fun w => decide (numericShortKey w = b360.1)) = true := by decide +kernel

private theorem pass360 : mixedCheck b360 = true :=
  (numericMixedCheck_eq b360).symm.trans (by decide +kernel : numericMixedCheck b360 = true)

def b361 : Bucket := ([431, 117, 201], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs361 : b361.2.all (fun w => decide (numericShortKey w = b361.1)) = true := by decide +kernel

private theorem pass361 : mixedCheck b361 = true :=
  (numericMixedCheck_eq b361).symm.trans (by decide +kernel : numericMixedCheck b361 = true)

def b362 : Bucket := ([432, 114, 198], [[7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs362 : b362.2.all (fun w => decide (numericShortKey w = b362.1)) = true := by decide +kernel

private theorem pass362 : mixedCheck b362 = true :=
  (numericMixedCheck_eq b362).symm.trans (by decide +kernel : numericMixedCheck b362 = true)

def b363 : Bucket := ([433, 110, 184], [[6, 6, 3, 2, 2, 1, 1]])

private theorem hs363 : b363.2.all (fun w => decide (numericShortKey w = b363.1)) = true := by decide +kernel

private theorem pass363 : mixedCheck b363 = true :=
  (numericMixedCheck_eq b363).symm.trans (by decide +kernel : numericMixedCheck b363 = true)

def b364 : Bucket := ([435, 108, 185], [[6, 5, 4, 3, 1, 1, 1]])

private theorem hs364 : b364.2.all (fun w => decide (numericShortKey w = b364.1)) = true := by decide +kernel

private theorem pass364 : mixedCheck b364 = true :=
  (numericMixedCheck_eq b364).symm.trans (by decide +kernel : numericMixedCheck b364 = true)

def b365 : Bucket := ([437, 113, 193], [[6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs365 : b365.2.all (fun w => decide (numericShortKey w = b365.1)) = true := by decide +kernel

private theorem pass365 : mixedCheck b365 = true :=
  (numericMixedCheck_eq b365).symm.trans (by decide +kernel : numericMixedCheck b365 = true)

def b366 : Bucket := ([440, 113, 196], [[6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs366 : b366.2.all (fun w => decide (numericShortKey w = b366.1)) = true := by decide +kernel

private theorem pass366 : mixedCheck b366 = true :=
  (numericMixedCheck_eq b366).symm.trans (by decide +kernel : numericMixedCheck b366 = true)

def b367 : Bucket := ([440, 116, 206], [[7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs367 : b367.2.all (fun w => decide (numericShortKey w = b367.1)) = true := by decide +kernel

private theorem pass367 : mixedCheck b367 = true :=
  (numericMixedCheck_eq b367).symm.trans (by decide +kernel : numericMixedCheck b367 = true)

def b368 : Bucket := ([441, 117, 207], [[8, 3, 3, 2, 2, 1, 1, 1], [8, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs368 : b368.2.all (fun w => decide (numericShortKey w = b368.1)) = true := by decide +kernel

private theorem pass368 : mixedCheck b368 = true :=
  (numericMixedCheck_eq b368).symm.trans (by decide +kernel : numericMixedCheck b368 = true)

def b369 : Bucket := ([442, 117, 204], [[7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs369 : b369.2.all (fun w => decide (numericShortKey w = b369.1)) = true := by decide +kernel

private theorem pass369 : mixedCheck b369 = true :=
  (numericMixedCheck_eq b369).symm.trans (by decide +kernel : numericMixedCheck b369 = true)

def b370 : Bucket := ([444, 108, 186], [[6, 4, 3, 3, 2, 2, 1]])

private theorem hs370 : b370.2.all (fun w => decide (numericShortKey w = b370.1)) = true := by decide +kernel

private theorem pass370 : mixedCheck b370 = true :=
  (numericMixedCheck_eq b370).symm.trans (by decide +kernel : numericMixedCheck b370 = true)

def b371 : Bucket := ([444, 111, 196], [[7, 4, 4, 3, 1, 1, 1]])

private theorem hs371 : b371.2.all (fun w => decide (numericShortKey w = b371.1)) = true := by decide +kernel

private theorem pass371 : mixedCheck b371 = true :=
  (numericMixedCheck_eq b371).symm.trans (by decide +kernel : numericMixedCheck b371 = true)

def b372 : Bucket := ([445, 112, 195], [[6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs372 : b372.2.all (fun w => decide (numericShortKey w = b372.1)) = true := by decide +kernel

private theorem pass372 : mixedCheck b372 = true :=
  (numericMixedCheck_eq b372).symm.trans (by decide +kernel : numericMixedCheck b372 = true)

def b373 : Bucket := ([449, 108, 188], [[6, 4, 4, 3, 2, 1, 1]])

private theorem hs373 : b373.2.all (fun w => decide (numericShortKey w = b373.1)) = true := by decide +kernel

private theorem pass373 : mixedCheck b373 = true :=
  (numericMixedCheck_eq b373).symm.trans (by decide +kernel : numericMixedCheck b373 = true)

def b374 : Bucket := ([449, 110, 188], [[6, 5, 3, 2, 2, 2, 1]])

private theorem hs374 : b374.2.all (fun w => decide (numericShortKey w = b374.1)) = true := by decide +kernel

private theorem pass374 : mixedCheck b374 = true :=
  (numericMixedCheck_eq b374).symm.trans (by decide +kernel : numericMixedCheck b374 = true)

def b375 : Bucket := ([451, 119, 211], [[8, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs375 : b375.2.all (fun w => decide (numericShortKey w = b375.1)) = true := by decide +kernel

private theorem pass375 : mixedCheck b375 = true :=
  (numericMixedCheck_eq b375).symm.trans (by decide +kernel : numericMixedCheck b375 = true)

def b376 : Bucket := ([453, 116, 207], [[7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs376 : b376.2.all (fun w => decide (numericShortKey w = b376.1)) = true := by decide +kernel

private theorem pass376 : mixedCheck b376 = true :=
  (numericMixedCheck_eq b376).symm.trans (by decide +kernel : numericMixedCheck b376 = true)

def b377 : Bucket := ([454, 115, 200], [[6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs377 : b377.2.all (fun w => decide (numericShortKey w = b377.1)) = true := by decide +kernel

private theorem pass377 : mixedCheck b377 = true :=
  (numericMixedCheck_eq b377).symm.trans (by decide +kernel : numericMixedCheck b377 = true)

def b378 : Bucket := ([454, 117, 210], [[7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs378 : b378.2.all (fun w => decide (numericShortKey w = b378.1)) = true := by decide +kernel

private theorem pass378 : mixedCheck b378 = true :=
  (numericMixedCheck_eq b378).symm.trans (by decide +kernel : numericMixedCheck b378 = true)

def b379 : Bucket := ([455, 112, 195], [[6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs379 : b379.2.all (fun w => decide (numericShortKey w = b379.1)) = true := by decide +kernel

private theorem pass379 : mixedCheck b379 = true :=
  (numericMixedCheck_eq b379).symm.trans (by decide +kernel : numericMixedCheck b379 = true)

def b380 : Bucket := ([461, 118, 213], [[8, 4, 2, 2, 2, 1, 1, 1], [8, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs380 : b380.2.all (fun w => decide (numericShortKey w = b380.1)) = true := by decide +kernel

private theorem pass380 : mixedCheck b380 = true :=
  (numericMixedCheck_eq b380).symm.trans (by decide +kernel : numericMixedCheck b380 = true)

def b381 : Bucket := ([463, 110, 193], [[6, 5, 4, 2, 2, 1, 1]])

private theorem hs381 : b381.2.all (fun w => decide (numericShortKey w = b381.1)) = true := by decide +kernel

private theorem pass381 : mixedCheck b381 = true :=
  (numericMixedCheck_eq b381).symm.trans (by decide +kernel : numericMixedCheck b381 = true)

def b382 : Bucket := ([463, 112, 199], [[6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs382 : b382.2.all (fun w => decide (numericShortKey w = b382.1)) = true := by decide +kernel

private theorem pass382 : mixedCheck b382 = true :=
  (numericMixedCheck_eq b382).symm.trans (by decide +kernel : numericMixedCheck b382 = true)

def b383 : Bucket := ([466, 110, 194], [[6, 5, 3, 3, 2, 1, 1]])

private theorem hs383 : b383.2.all (fun w => decide (numericShortKey w = b383.1)) = true := by decide +kernel

private theorem pass383 : mixedCheck b383 = true :=
  (numericMixedCheck_eq b383).symm.trans (by decide +kernel : numericMixedCheck b383 = true)

def b384 : Bucket := ([466, 115, 202], [[6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs384 : b384.2.all (fun w => decide (numericShortKey w = b384.1)) = true := by decide +kernel

private theorem pass384 : mixedCheck b384 = true :=
  (numericMixedCheck_eq b384).symm.trans (by decide +kernel : numericMixedCheck b384 = true)

def b385 : Bucket := ([470, 115, 208], [[7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs385 : b385.2.all (fun w => decide (numericShortKey w = b385.1)) = true := by decide +kernel

private theorem pass385 : mixedCheck b385 = true :=
  (numericMixedCheck_eq b385).symm.trans (by decide +kernel : numericMixedCheck b385 = true)

def b386 : Bucket := ([471, 115, 209], [[7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs386 : b386.2.all (fun w => decide (numericShortKey w = b386.1)) = true := by decide +kernel

private theorem pass386 : mixedCheck b386 = true :=
  (numericMixedCheck_eq b386).symm.trans (by decide +kernel : numericMixedCheck b386 = true)

def b387 : Bucket := ([475, 112, 201], [[6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs387 : b387.2.all (fun w => decide (numericShortKey w = b387.1)) = true := by decide +kernel

private theorem pass387 : mixedCheck b387 = true :=
  (numericMixedCheck_eq b387).symm.trans (by decide +kernel : numericMixedCheck b387 = true)

def b388 : Bucket := ([476, 113, 202], [[7, 4, 3, 2, 2, 2, 1], [7, 6, 3, 2, 1, 1, 1]])

private theorem hs388 : b388.2.all (fun w => decide (numericShortKey w = b388.1)) = true := by decide +kernel

private theorem pass388 : mixedCheck b388 = true :=
  (numericMixedCheck_eq b388).symm.trans (by decide +kernel : numericMixedCheck b388 = true)

def b389 : Bucket := ([476, 113, 205], [[7, 4, 4, 2, 2, 1, 1], [7, 5, 3, 3, 1, 1, 1]])

private theorem hs389 : b389.2.all (fun w => decide (numericShortKey w = b389.1)) = true := by decide +kernel

private theorem pass389 : mixedCheck b389 = true :=
  (numericMixedCheck_eq b389).symm.trans (by decide +kernel : numericMixedCheck b389 = true)

def b390 : Bucket := ([481, 112, 203], [[6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs390 : b390.2.all (fun w => decide (numericShortKey w = b390.1)) = true := by decide +kernel

private theorem pass390 : mixedCheck b390 = true :=
  (numericMixedCheck_eq b390).symm.trans (by decide +kernel : numericMixedCheck b390 = true)

def b391 : Bucket := ([491, 113, 207], [[7, 4, 3, 3, 2, 1, 1], [7, 5, 4, 2, 1, 1, 1]])

private theorem hs391 : b391.2.all (fun w => decide (numericShortKey w = b391.1)) = true := by decide +kernel

private theorem pass391 : mixedCheck b391 = true :=
  (numericMixedCheck_eq b391).symm.trans (by decide +kernel : numericMixedCheck b391 = true)

def b392 : Bucket := ([492, 114, 207], [[6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs392 : b392.2.all (fun w => decide (numericShortKey w = b392.1)) = true := by decide +kernel

private theorem pass392 : mixedCheck b392 = true :=
  (numericMixedCheck_eq b392).symm.trans (by decide +kernel : numericMixedCheck b392 = true)

def b393 : Bucket := ([493, 115, 211], [[6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs393 : b393.2.all (fun w => decide (numericShortKey w = b393.1)) = true := by decide +kernel

private theorem pass393 : mixedCheck b393 = true :=
  (numericMixedCheck_eq b393).symm.trans (by decide +kernel : numericMixedCheck b393 = true)

def b394 : Bucket := ([496, 118, 218], [[7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs394 : b394.2.all (fun w => decide (numericShortKey w = b394.1)) = true := by decide +kernel

private theorem pass394 : mixedCheck b394 = true :=
  (numericMixedCheck_eq b394).symm.trans (by decide +kernel : numericMixedCheck b394 = true)

def b395 : Bucket := ([510, 119, 224], [[8, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs395 : b395.2.all (fun w => decide (numericShortKey w = b395.1)) = true := by decide +kernel

private theorem pass395 : mixedCheck b395 = true :=
  (numericMixedCheck_eq b395).symm.trans (by decide +kernel : numericMixedCheck b395 = true)

def b396 : Bucket := ([513, 117, 219], [[7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs396 : b396.2.all (fun w => decide (numericShortKey w = b396.1)) = true := by decide +kernel

private theorem pass396 : mixedCheck b396 = true :=
  (numericMixedCheck_eq b396).symm.trans (by decide +kernel : numericMixedCheck b396 = true)

def b397 : Bucket := ([518, 115, 215], [[7, 5, 3, 2, 2, 1, 1]])

private theorem hs397 : b397.2.all (fun w => decide (numericShortKey w = b397.1)) = true := by decide +kernel

private theorem pass397 : mixedCheck b397 = true :=
  (numericMixedCheck_eq b397).symm.trans (by decide +kernel : numericMixedCheck b397 = true)

def b398 : Bucket := ([522, 117, 222], [[7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs398 : b398.2.all (fun w => decide (numericShortKey w = b398.1)) = true := by decide +kernel

private theorem pass398 : mixedCheck b398 = true :=
  (numericMixedCheck_eq b398).symm.trans (by decide +kernel : numericMixedCheck b398 = true)

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255, b256, b257, b258, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279, b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319, b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339, b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359, b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379, b380, b381, b382, b383, b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 21).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264, pass265, pass266, pass267, pass268, pass269, pass270, pass271, pass272, pass273, pass274, pass275, pass276, pass277, pass278, pass279, pass280, pass281, pass282, pass283, pass284, pass285, pass286, pass287, pass288, pass289, pass290, pass291, pass292, pass293, pass294, pass295, pass296, pass297, pass298, pass299, pass300, pass301, pass302, pass303, pass304, pass305, pass306, pass307, pass308, pass309, pass310, pass311, pass312, pass313, pass314, pass315, pass316, pass317, pass318, pass319, pass320, pass321, pass322, pass323, pass324, pass325, pass326, pass327, pass328, pass329, pass330, pass331, pass332, pass333, pass334, pass335, pass336, pass337, pass338, pass339, pass340, pass341, pass342, pass343, pass344, pass345, pass346, pass347, pass348, pass349, pass350, pass351, pass352, pass353, pass354, pass355, pass356, pass357, pass358, pass359, pass360, pass361, pass362, pass363, pass364, pass365, pass366, pass367, pass368, pass369, pass370, pass371, pass372, pass373, pass374, pass375, pass376, pass377, pass378, pass379, pass380, pass381, pass382, pass383, pass384, pass385, pass386, pass387, pass388, pass389, pass390, pass391, pass392, pass393, pass394, pass395, pass396, pass397, pass398]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264, hs265, hs266, hs267, hs268, hs269, hs270, hs271, hs272, hs273, hs274, hs275, hs276, hs277, hs278, hs279, hs280, hs281, hs282, hs283, hs284, hs285, hs286, hs287, hs288, hs289, hs290, hs291, hs292, hs293, hs294, hs295, hs296, hs297, hs298, hs299, hs300, hs301, hs302, hs303, hs304, hs305, hs306, hs307, hs308, hs309, hs310, hs311, hs312, hs313, hs314, hs315, hs316, hs317, hs318, hs319, hs320, hs321, hs322, hs323, hs324, hs325, hs326, hs327, hs328, hs329, hs330, hs331, hs332, hs333, hs334, hs335, hs336, hs337, hs338, hs339, hs340, hs341, hs342, hs343, hs344, hs345, hs346, hs347, hs348, hs349, hs350, hs351, hs352, hs353, hs354, hs355, hs356, hs357, hs358, hs359, hs360, hs361, hs362, hs363, hs364, hs365, hs366, hs367, hs368, hs369, hs370, hs371, hs372, hs373, hs374, hs375, hs376, hs377, hs378, hs379, hs380, hs381, hs382, hs383, hs384, hs385, hs386, hs387, hs388, hs389, hs390, hs391, hs392, hs393, hs394, hs395, hs396, hs397, hs398]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 21) (he : E.card = 21)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 21 (fun D E => exact_bucket_mixed_sound 21 table
    (narrow_covers_from_rows cover) (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.NumericCompact21

#print axioms AllDiagrams.NumericCompact21.no_collision
