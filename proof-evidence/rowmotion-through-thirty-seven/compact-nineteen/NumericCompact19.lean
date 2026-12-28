import FastOrbit

namespace AllDiagrams.NumericCompact19

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([20, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (numericShortKey w = b0.1)) = true := by decide +kernel

private theorem hc0 : preflight b0 = true := by decide +kernel

private theorem pass0 : (preflight b0 || distinguishes emptyRows b0 || distinguishes emptyOnes b0) = true := by simp only [hc0, Bool.true_or]

def b1 : Bucket := ([37, 17, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (numericShortKey w = b1.1)) = true := by decide +kernel

private theorem hc1 : preflight b1 = true := by decide +kernel

private theorem pass1 : (preflight b1 || distinguishes emptyRows b1 || distinguishes emptyOnes b1) = true := by simp only [hc1, Bool.true_or]

def b2 : Bucket := ([51, 31, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (numericShortKey w = b2.1)) = true := by decide +kernel

private theorem hc2 : preflight b2 = true := by decide +kernel

private theorem pass2 : (preflight b2 || distinguishes emptyRows b2 || distinguishes emptyOnes b2) = true := by simp only [hc2, Bool.true_or]

def b3 : Bucket := ([52, 32, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (numericShortKey w = b3.1)) = true := by decide +kernel

private theorem hc3 : preflight b3 = true := by decide +kernel

private theorem pass3 : (preflight b3 || distinguishes emptyRows b3 || distinguishes emptyOnes b3) = true := by simp only [hc3, Bool.true_or]

def b4 : Bucket := ([62, 42, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4 : b4.2.all (fun w => decide (numericShortKey w = b4.1)) = true := by decide +kernel

private theorem hc4 : preflight b4 = true := by decide +kernel

private theorem pass4 : (preflight b4 || distinguishes emptyRows b4 || distinguishes emptyOnes b4) = true := by simp only [hc4, Bool.true_or]

def b5 : Bucket := ([65, 45, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (numericShortKey w = b5.1)) = true := by decide +kernel

private theorem hc5 : distinguishes emptyRows b5 = true :=
  (numeric_distinguishes_rows b5).symm.trans
    (by decide +kernel : distinguishes numericEmptyRows b5 = true)

private theorem pass5 : (preflight b5 || distinguishes emptyRows b5 || distinguishes emptyOnes b5) = true := by simp only [hc5, Bool.or_true, Bool.true_or]

def b6 : Bucket := ([70, 50, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6 : b6.2.all (fun w => decide (numericShortKey w = b6.1)) = true := by decide +kernel

private theorem hc6 : preflight b6 = true := by decide +kernel

private theorem pass6 : (preflight b6 || distinguishes emptyRows b6 || distinguishes emptyOnes b6) = true := by simp only [hc6, Bool.true_or]

def b7 : Bucket := ([72, 52, 0], [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (numericShortKey w = b7.1)) = true := by decide +kernel

private theorem hc7 : preflight b7 = true := by decide +kernel

private theorem pass7 : (preflight b7 || distinguishes emptyRows b7 || distinguishes emptyOnes b7) = true := by simp only [hc7, Bool.true_or]

def b8 : Bucket := ([75, 55, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (numericShortKey w = b8.1)) = true := by decide +kernel

private theorem hc8 : preflight b8 = true := by decide +kernel

private theorem pass8 : (preflight b8 || distinguishes emptyRows b8 || distinguishes emptyOnes b8) = true := by simp only [hc8, Bool.true_or]

def b9 : Bucket := ([76, 56, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (numericShortKey w = b9.1)) = true := by decide +kernel

private theorem hc9 : distinguishes emptyRows b9 = true :=
  (numeric_distinguishes_rows b9).symm.trans
    (by decide +kernel : distinguishes numericEmptyRows b9 = true)

private theorem pass9 : (preflight b9 || distinguishes emptyRows b9 || distinguishes emptyOnes b9) = true := by simp only [hc9, Bool.or_true, Bool.true_or]

def b10 : Bucket := ([77, 57, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (numericShortKey w = b10.1)) = true := by decide +kernel

private theorem hc10 : preflight b10 = true := by decide +kernel

private theorem pass10 : (preflight b10 || distinguishes emptyRows b10 || distinguishes emptyOnes b10) = true := by simp only [hc10, Bool.true_or]

def b11 : Bucket := ([79, 45, 14], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (numericShortKey w = b11.1)) = true := by decide +kernel

private theorem hc11 : preflight b11 = true := by decide +kernel

private theorem pass11 : (preflight b11 || distinguishes emptyRows b11 || distinguishes emptyOnes b11) = true := by simp only [hc11, Bool.true_or]

def b12 : Bucket := ([85, 65, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (numericShortKey w = b12.1)) = true := by decide +kernel

private theorem hc12 : preflight b12 = true := by decide +kernel

private theorem pass12 : (preflight b12 || distinguishes emptyRows b12 || distinguishes emptyOnes b12) = true := by simp only [hc12, Bool.true_or]

def b13 : Bucket := ([88, 55, 13], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (numericShortKey w = b13.1)) = true := by decide +kernel

private theorem hc13 : preflight b13 = true := by decide +kernel

private theorem pass13 : (preflight b13 || distinguishes emptyRows b13 || distinguishes emptyOnes b13) = true := by simp only [hc13, Bool.true_or]

def b14 : Bucket := ([92, 72, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (numericShortKey w = b14.1)) = true := by decide +kernel

private theorem hc14 : preflight b14 = true := by decide +kernel

private theorem pass14 : (preflight b14 || distinguishes emptyRows b14 || distinguishes emptyOnes b14) = true := by simp only [hc14, Bool.true_or]

def b15 : Bucket := ([97, 77, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (numericShortKey w = b15.1)) = true := by decide +kernel

private theorem hc15 : preflight b15 = true := by decide +kernel

private theorem pass15 : (preflight b15 || distinguishes emptyRows b15 || distinguishes emptyOnes b15) = true := by simp only [hc15, Bool.true_or]

def b16 : Bucket := ([100, 52, 28], [[3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs16 : b16.2.all (fun w => decide (numericShortKey w = b16.1)) = true := by decide +kernel

private theorem hc16 : preflight b16 = true := by decide +kernel

private theorem pass16 : (preflight b16 || distinguishes emptyRows b16 || distinguishes emptyOnes b16) = true := by simp only [hc16, Bool.true_or]

def b17 : Bucket := ([100, 55, 25], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (numericShortKey w = b17.1)) = true := by decide +kernel

private theorem hc17 : preflight b17 = true := by decide +kernel

private theorem pass17 : (preflight b17 || distinguishes emptyRows b17 || distinguishes emptyOnes b17) = true := by simp only [hc17, Bool.true_or]

def b18 : Bucket := ([100, 80, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (numericShortKey w = b18.1)) = true := by decide +kernel

private theorem hc18 : preflight b18 = true := by decide +kernel

private theorem pass18 : (preflight b18 || distinguishes emptyRows b18 || distinguishes emptyOnes b18) = true := by simp only [hc18, Bool.true_or]

def b19 : Bucket := ([101, 81, 0], [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (numericShortKey w = b19.1)) = true := by decide +kernel

private theorem hc19 : preflight b19 = true := by decide +kernel

private theorem pass19 : (preflight b19 || distinguishes emptyRows b19 || distinguishes emptyOnes b19) = true := by simp only [hc19, Bool.true_or]

def b20 : Bucket := ([103, 57, 26], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (numericShortKey w = b20.1)) = true := by decide +kernel

private theorem hc20 : preflight b20 = true := by decide +kernel

private theorem pass20 : (preflight b20 || distinguishes emptyRows b20 || distinguishes emptyOnes b20) = true := by simp only [hc20, Bool.true_or]

def b21 : Bucket := ([112, 57, 35], [[3, 3, 3, 3, 3, 3, 1]])

private theorem hs21 : b21.2.all (fun w => decide (numericShortKey w = b21.1)) = true := by decide +kernel

private theorem hc21 : preflight b21 = true := by decide +kernel

private theorem pass21 : (preflight b21 || distinguishes emptyRows b21 || distinguishes emptyOnes b21) = true := by simp only [hc21, Bool.true_or]

def b22 : Bucket := ([115, 60, 35], [[3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (numericShortKey w = b22.1)) = true := by decide +kernel

private theorem hc22 : preflight b22 = true := by decide +kernel

private theorem pass22 : (preflight b22 || distinguishes emptyRows b22 || distinguishes emptyOnes b22) = true := by simp only [hc22, Bool.true_or]

def b23 : Bucket := ([115, 62, 33], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (numericShortKey w = b23.1)) = true := by decide +kernel

private theorem hc23 : preflight b23 = true := by decide +kernel

private theorem pass23 : (preflight b23 || distinguishes emptyRows b23 || distinguishes emptyOnes b23) = true := by simp only [hc23, Bool.true_or]

def b24 : Bucket := ([116, 61, 35], [[3, 3, 3, 3, 3, 2, 2]])

private theorem hs24 : b24.2.all (fun w => decide (numericShortKey w = b24.1)) = true := by decide +kernel

private theorem hc24 : preflight b24 = true := by decide +kernel

private theorem pass24 : (preflight b24 || distinguishes emptyRows b24 || distinguishes emptyOnes b24) = true := by simp only [hc24, Bool.true_or]

def b25 : Bucket := ([118, 64, 34], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (numericShortKey w = b25.1)) = true := by decide +kernel

private theorem hc25 : preflight b25 = true := by decide +kernel

private theorem pass25 : (preflight b25 || distinguishes emptyRows b25 || distinguishes emptyOnes b25) = true := by simp only [hc25, Bool.true_or]

def b26 : Bucket := ([120, 69, 31], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (numericShortKey w = b26.1)) = true := by decide +kernel

private theorem hc26 : preflight b26 = true := by decide +kernel

private theorem pass26 : (preflight b26 || distinguishes emptyRows b26 || distinguishes emptyOnes b26) = true := by simp only [hc26, Bool.true_or]

def b27 : Bucket := ([122, 66, 36], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (numericShortKey w = b27.1)) = true := by decide +kernel

private theorem hc27 : preflight b27 = true := by decide +kernel

private theorem pass27 : (preflight b27 || distinguishes emptyRows b27 || distinguishes emptyOnes b27) = true := by simp only [hc27, Bool.true_or]

def b28 : Bucket := ([123, 67, 36], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (numericShortKey w = b28.1)) = true := by decide +kernel

private theorem hc28 : preflight b28 = true := by decide +kernel

private theorem pass28 : (preflight b28 || distinguishes emptyRows b28 || distinguishes emptyOnes b28) = true := by simp only [hc28, Bool.true_or]

def b29 : Bucket := ([124, 65, 39], [[3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs29 : b29.2.all (fun w => decide (numericShortKey w = b29.1)) = true := by decide +kernel

private theorem hc29 : preflight b29 = true := by decide +kernel

private theorem pass29 : (preflight b29 || distinguishes emptyRows b29 || distinguishes emptyOnes b29) = true := by simp only [hc29, Bool.true_or]

def b30 : Bucket := ([124, 66, 38], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (numericShortKey w = b30.1)) = true := by decide +kernel

private theorem hc30 : preflight b30 = true := by decide +kernel

private theorem pass30 : (preflight b30 || distinguishes emptyRows b30 || distinguishes emptyOnes b30) = true := by simp only [hc30, Bool.true_or]

def b31 : Bucket := ([125, 60, 40], [[4, 4, 4, 4, 3]])

private theorem hs31 : b31.2.all (fun w => decide (numericShortKey w = b31.1)) = true := by decide +kernel

private theorem hc31 : preflight b31 = true := by decide +kernel

private theorem pass31 : (preflight b31 || distinguishes emptyRows b31 || distinguishes emptyOnes b31) = true := by simp only [hc31, Bool.true_or]

def b32 : Bucket := ([125, 72, 33], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (numericShortKey w = b32.1)) = true := by decide +kernel

private theorem hc32 : preflight b32 = true := by decide +kernel

private theorem pass32 : (preflight b32 || distinguishes emptyRows b32 || distinguishes emptyOnes b32) = true := by simp only [hc32, Bool.true_or]

def b33 : Bucket := ([127, 67, 40], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (numericShortKey w = b33.1)) = true := by decide +kernel

private theorem hc33 : preflight b33 = true := by decide +kernel

private theorem pass33 : (preflight b33 || distinguishes emptyRows b33 || distinguishes emptyOnes b33) = true := by simp only [hc33, Bool.true_or]

def b34 : Bucket := ([130, 64, 46], [[3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs34 : b34.2.all (fun w => decide (numericShortKey w = b34.1)) = true := by decide +kernel

private theorem hc34 : preflight b34 = true := by decide +kernel

private theorem pass34 : (preflight b34 || distinguishes emptyRows b34 || distinguishes emptyOnes b34) = true := by simp only [hc34, Bool.true_or]

def b35 : Bucket := ([132, 66, 46], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (numericShortKey w = b35.1)) = true := by decide +kernel

private theorem hc35 : preflight b35 = true := by decide +kernel

private theorem pass35 : (preflight b35 || distinguishes emptyRows b35 || distinguishes emptyOnes b35) = true := by simp only [hc35, Bool.true_or]

def b36 : Bucket := ([133, 64, 49], [[3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs36 : b36.2.all (fun w => decide (numericShortKey w = b36.1)) = true := by decide +kernel

private theorem hc36 : preflight b36 = true := by decide +kernel

private theorem pass36 : (preflight b36 || distinguishes emptyRows b36 || distinguishes emptyOnes b36) = true := by simp only [hc36, Bool.true_or]

def b37 : Bucket := ([137, 67, 50], [[3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (numericShortKey w = b37.1)) = true := by decide +kernel

private theorem hc37 : preflight b37 = true := by decide +kernel

private theorem pass37 : (preflight b37 || distinguishes emptyRows b37 || distinguishes emptyOnes b37) = true := by simp only [hc37, Bool.true_or]

def b38 : Bucket := ([139, 70, 49], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (numericShortKey w = b38.1)) = true := by decide +kernel

private theorem hc38 : preflight b38 = true := by decide +kernel

private theorem pass38 : (preflight b38 || distinguishes emptyRows b38 || distinguishes emptyOnes b38) = true := by simp only [hc38, Bool.true_or]

def b39 : Bucket := ([139, 75, 44], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs39 : b39.2.all (fun w => decide (numericShortKey w = b39.1)) = true := by decide +kernel

private theorem hc39 : preflight b39 = true := by decide +kernel

private theorem pass39 : (preflight b39 || distinguishes emptyRows b39 || distinguishes emptyOnes b39) = true := by simp only [hc39, Bool.true_or]

def b40 : Bucket := ([140, 60, 50], [[4, 3, 3, 3, 3, 3]])

private theorem hs40 : b40.2.all (fun w => decide (numericShortKey w = b40.1)) = true := by decide +kernel

private theorem hc40 : preflight b40 = true := by decide +kernel

private theorem pass40 : (preflight b40 || distinguishes emptyRows b40 || distinguishes emptyOnes b40) = true := by simp only [hc40, Bool.true_or]

def b41 : Bucket := ([140, 68, 52], [[3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs41 : b41.2.all (fun w => decide (numericShortKey w = b41.1)) = true := by decide +kernel

private theorem hc41 : preflight b41 = true := by decide +kernel

private theorem pass41 : (preflight b41 || distinguishes emptyRows b41 || distinguishes emptyOnes b41) = true := by simp only [hc41, Bool.true_or]

def b42 : Bucket := ([140, 70, 50], [[3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (numericShortKey w = b42.1)) = true := by decide +kernel

private theorem hc42 : preflight b42 = true := by decide +kernel

private theorem pass42 : (preflight b42 || distinguishes emptyRows b42 || distinguishes emptyOnes b42) = true := by simp only [hc42, Bool.true_or]

def b43 : Bucket := ([140, 74, 46], [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (numericShortKey w = b43.1)) = true := by decide +kernel

private theorem hc43 : preflight b43 = true := by decide +kernel

private theorem pass43 : (preflight b43 || distinguishes emptyRows b43 || distinguishes emptyOnes b43) = true := by simp only [hc43, Bool.true_or]

def b44 : Bucket := ([142, 66, 56], [[4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs44 : b44.2.all (fun w => decide (numericShortKey w = b44.1)) = true := by decide +kernel

private theorem hc44 : preflight b44 = true := by decide +kernel

private theorem pass44 : (preflight b44 || distinguishes emptyRows b44 || distinguishes emptyOnes b44) = true := by simp only [hc44, Bool.true_or]

def b45 : Bucket := ([146, 74, 52], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (numericShortKey w = b45.1)) = true := by decide +kernel

private theorem hc45 : preflight b45 = true := by decide +kernel

private theorem pass45 : (preflight b45 || distinguishes emptyRows b45 || distinguishes emptyOnes b45) = true := by simp only [hc45, Bool.true_or]

def b46 : Bucket := ([148, 70, 58], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs46 : b46.2.all (fun w => decide (numericShortKey w = b46.1)) = true := by decide +kernel

private theorem hc46 : preflight b46 = true := by decide +kernel

private theorem pass46 : (preflight b46 || distinguishes emptyRows b46 || distinguishes emptyOnes b46) = true := by simp only [hc46, Bool.true_or]

def b47 : Bucket := ([150, 75, 55], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (numericShortKey w = b47.1)) = true := by decide +kernel

private theorem hc47 : preflight b47 = true := by decide +kernel

private theorem pass47 : (preflight b47 || distinguishes emptyRows b47 || distinguishes emptyOnes b47) = true := by simp only [hc47, Bool.true_or]

def b48 : Bucket := ([151, 73, 58], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (numericShortKey w = b48.1)) = true := by decide +kernel

private theorem hc48 : preflight b48 = true := by decide +kernel

private theorem pass48 : (preflight b48 || distinguishes emptyRows b48 || distinguishes emptyOnes b48) = true := by simp only [hc48, Bool.true_or]

def b49 : Bucket := ([151, 81, 50], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (numericShortKey w = b49.1)) = true := by decide +kernel

private theorem hc49 : preflight b49 = true := by decide +kernel

private theorem pass49 : (preflight b49 || distinguishes emptyRows b49 || distinguishes emptyOnes b49) = true := by simp only [hc49, Bool.true_or]

def b50 : Bucket := ([152, 71, 61], [[3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (numericShortKey w = b50.1)) = true := by decide +kernel

private theorem hc50 : preflight b50 = true := by decide +kernel

private theorem pass50 : (preflight b50 || distinguishes emptyRows b50 || distinguishes emptyOnes b50) = true := by simp only [hc50, Bool.true_or]

def b51 : Bucket := ([152, 72, 60], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (numericShortKey w = b51.1)) = true := by decide +kernel

private theorem hc51 : preflight b51 = true := by decide +kernel

private theorem pass51 : (preflight b51 || distinguishes emptyRows b51 || distinguishes emptyOnes b51) = true := by simp only [hc51, Bool.true_or]

def b52 : Bucket := ([153, 70, 63], [[5, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs52 : b52.2.all (fun w => decide (numericShortKey w = b52.1)) = true := by decide +kernel

private theorem hc52 : preflight b52 = true := by decide +kernel

private theorem pass52 : (preflight b52 || distinguishes emptyRows b52 || distinguishes emptyOnes b52) = true := by simp only [hc52, Bool.true_or]

def b53 : Bucket := ([154, 73, 61], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (numericShortKey w = b53.1)) = true := by decide +kernel

private theorem hc53 : preflight b53 = true := by decide +kernel

private theorem pass53 : (preflight b53 || distinguishes emptyRows b53 || distinguishes emptyOnes b53) = true := by simp only [hc53, Bool.true_or]

def b54 : Bucket := ([155, 73, 62], [[3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (numericShortKey w = b54.1)) = true := by decide +kernel

private theorem hc54 : preflight b54 = true := by decide +kernel

private theorem pass54 : (preflight b54 || distinguishes emptyRows b54 || distinguishes emptyOnes b54) = true := by simp only [hc54, Bool.true_or]

def b55 : Bucket := ([155, 75, 60], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (numericShortKey w = b55.1)) = true := by decide +kernel

private theorem hc55 : preflight b55 = true := by decide +kernel

private theorem pass55 : (preflight b55 || distinguishes emptyRows b55 || distinguishes emptyOnes b55) = true := by simp only [hc55, Bool.true_or]

def b56 : Bucket := ([156, 82, 54], [[5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (numericShortKey w = b56.1)) = true := by decide +kernel

private theorem hc56 : preflight b56 = true := by decide +kernel

private theorem pass56 : (preflight b56 || distinguishes emptyRows b56 || distinguishes emptyOnes b56) = true := by simp only [hc56, Bool.true_or]

def b57 : Bucket := ([158, 72, 66], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (numericShortKey w = b57.1)) = true := by decide +kernel

private theorem hc57 : preflight b57 = true := by decide +kernel

private theorem pass57 : (preflight b57 || distinguishes emptyRows b57 || distinguishes emptyOnes b57) = true := by simp only [hc57, Bool.true_or]

def b58 : Bucket := ([158, 75, 63], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (numericShortKey w = b58.1)) = true := by decide +kernel

private theorem hc58 : preflight b58 = true := by decide +kernel

private theorem pass58 : (preflight b58 || distinguishes emptyRows b58 || distinguishes emptyOnes b58) = true := by simp only [hc58, Bool.true_or]

def b59 : Bucket := ([159, 85, 54], [[8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs59 : b59.2.all (fun w => decide (numericShortKey w = b59.1)) = true := by decide +kernel

private theorem hc59 : preflight b59 = true := by decide +kernel

private theorem pass59 : (preflight b59 || distinguishes emptyRows b59 || distinguishes emptyOnes b59) = true := by simp only [hc59, Bool.true_or]

def b60 : Bucket := ([160, 76, 64], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (numericShortKey w = b60.1)) = true := by decide +kernel

private theorem hc60 : preflight b60 = true := by decide +kernel

private theorem pass60 : (preflight b60 || distinguishes emptyRows b60 || distinguishes emptyOnes b60) = true := by simp only [hc60, Bool.true_or]

def b61 : Bucket := ([160, 80, 60], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (numericShortKey w = b61.1)) = true := by decide +kernel

private theorem hc61 : preflight b61 = true := by decide +kernel

private theorem pass61 : (preflight b61 || distinguishes emptyRows b61 || distinguishes emptyOnes b61) = true := by simp only [hc61, Bool.true_or]

def b62 : Bucket := ([162, 75, 67], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (numericShortKey w = b62.1)) = true := by decide +kernel

private theorem hc62 : preflight b62 = true := by decide +kernel

private theorem pass62 : (preflight b62 || distinguishes emptyRows b62 || distinguishes emptyOnes b62) = true := by simp only [hc62, Bool.true_or]

def b63 : Bucket := ([163, 75, 68], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (numericShortKey w = b63.1)) = true := by decide +kernel

private theorem hc63 : preflight b63 = true := by decide +kernel

private theorem pass63 : (preflight b63 || distinguishes emptyRows b63 || distinguishes emptyOnes b63) = true := by simp only [hc63, Bool.true_or]

def b64 : Bucket := ([163, 87, 56], [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by decide +kernel

private theorem hc64 : preflight b64 = true := by decide +kernel

private theorem pass64 : (preflight b64 || distinguishes emptyRows b64 || distinguishes emptyOnes b64) = true := by simp only [hc64, Bool.true_or]

def b65 : Bucket := ([165, 75, 70], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by decide +kernel

private theorem hc65 : preflight b65 = true := by decide +kernel

private theorem pass65 : (preflight b65 || distinguishes emptyRows b65 || distinguishes emptyOnes b65) = true := by simp only [hc65, Bool.true_or]

def b66 : Bucket := ([168, 74, 64], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by decide +kernel

private theorem hc66 : preflight b66 = true := by decide +kernel

private theorem pass66 : (preflight b66 || distinguishes emptyRows b66 || distinguishes emptyOnes b66) = true := by simp only [hc66, Bool.true_or]

def b67 : Bucket := ([170, 69, 66], [[4, 4, 4, 4, 2, 1]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by decide +kernel

private theorem hc67 : preflight b67 = true := by decide +kernel

private theorem pass67 : (preflight b67 || distinguishes emptyRows b67 || distinguishes emptyOnes b67) = true := by simp only [hc67, Bool.true_or]

def b68 : Bucket := ([172, 70, 68], [[4, 4, 3, 3, 3, 2]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by decide +kernel

private theorem hc68 : preflight b68 = true := by decide +kernel

private theorem pass68 : (preflight b68 || distinguishes emptyRows b68 || distinguishes emptyOnes b68) = true := by simp only [hc68, Bool.true_or]

def b69 : Bucket := ([172, 82, 70], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by decide +kernel

private theorem hc69 : preflight b69 = true := by decide +kernel

private theorem pass69 : (preflight b69 || distinguishes emptyRows b69 || distinguishes emptyOnes b69) = true := by simp only [hc69, Bool.true_or]

def b70 : Bucket := ([173, 69, 69], [[4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by decide +kernel

private theorem hc70 : preflight b70 = true := by decide +kernel

private theorem pass70 : (preflight b70 || distinguishes emptyRows b70 || distinguishes emptyOnes b70) = true := by simp only [hc70, Bool.true_or]

def b71 : Bucket := ([173, 70, 68], [[4, 4, 4, 3, 3, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by decide +kernel

private theorem hc71 : preflight b71 = true := by decide +kernel

private theorem pass71 : (preflight b71 || distinguishes emptyRows b71 || distinguishes emptyOnes b71) = true := by simp only [hc71, Bool.true_or]

def b72 : Bucket := ([174, 78, 67], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by decide +kernel

private theorem hc72 : preflight b72 = true := by decide +kernel

private theorem pass72 : (preflight b72 || distinguishes emptyRows b72 || distinguishes emptyOnes b72) = true := by simp only [hc72, Bool.true_or]

def b73 : Bucket := ([175, 72, 70], [[4, 4, 4, 4, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by decide +kernel

private theorem hc73 : preflight b73 = true := by decide +kernel

private theorem pass73 : (preflight b73 || distinguishes emptyRows b73 || distinguishes emptyOnes b73) = true := by simp only [hc73, Bool.true_or]

def b74 : Bucket := ([175, 79, 67], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by decide +kernel

private theorem hc74 : preflight b74 = true := by decide +kernel

private theorem pass74 : (preflight b74 || distinguishes emptyRows b74 || distinguishes emptyOnes b74) = true := by simp only [hc74, Bool.true_or]

def b75 : Bucket := ([175, 81, 67], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by decide +kernel

private theorem hc75 : preflight b75 = true := by decide +kernel

private theorem pass75 : (preflight b75 || distinguishes emptyRows b75 || distinguishes emptyOnes b75) = true := by simp only [hc75, Bool.true_or]

def b76 : Bucket := ([175, 85, 70], [[6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by decide +kernel

private theorem hc76 : preflight b76 = true := by decide +kernel

private theorem pass76 : (preflight b76 || distinguishes emptyRows b76 || distinguishes emptyOnes b76) = true := by simp only [hc76, Bool.true_or]

def b77 : Bucket := ([176, 81, 75], [[7, 2, 2, 2, 2, 2, 2], [7, 7, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by decide +kernel

private theorem hc77 : preflight b77 = true := by decide +kernel

private theorem pass77 : (preflight b77 || distinguishes emptyRows b77 || distinguishes emptyOnes b77) = true := by simp only [hc77, Bool.true_or]

def b78 : Bucket := ([178, 77, 81], [[5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by decide +kernel

private theorem hc78 : preflight b78 = true := by decide +kernel

private theorem pass78 : (preflight b78 || distinguishes emptyRows b78 || distinguishes emptyOnes b78) = true := by simp only [hc78, Bool.true_or]

def b79 : Bucket := ([178, 82, 76], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by decide +kernel

private theorem hc79 : preflight b79 = true := by decide +kernel

private theorem pass79 : (preflight b79 || distinguishes emptyRows b79 || distinguishes emptyOnes b79) = true := by simp only [hc79, Bool.true_or]

def b80 : Bucket := ([179, 73, 71], [[4, 4, 4, 3, 2, 2]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by decide +kernel

private theorem hc80 : preflight b80 = true := by decide +kernel

private theorem pass80 : (preflight b80 || distinguishes emptyRows b80 || distinguishes emptyOnes b80) = true := by simp only [hc80, Bool.true_or]

def b81 : Bucket := ([181, 80, 81], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by decide +kernel

private theorem hc81 : preflight b81 = true := by decide +kernel

private theorem pass81 : (preflight b81 || distinguishes emptyRows b81 || distinguishes emptyOnes b81) = true := by simp only [hc81, Bool.true_or]

def b82 : Bucket := ([184, 72, 73], [[4, 3, 3, 3, 2, 2, 2]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by decide +kernel

private theorem hc82 : preflight b82 = true := by decide +kernel

private theorem pass82 : (preflight b82 || distinguishes emptyRows b82 || distinguishes emptyOnes b82) = true := by simp only [hc82, Bool.true_or]

def b83 : Bucket := ([184, 80, 84], [[6, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by decide +kernel

private theorem hc83 : preflight b83 = true := by decide +kernel

private theorem pass83 : (preflight b83 || distinguishes emptyRows b83 || distinguishes emptyOnes b83) = true := by simp only [hc83, Bool.true_or]

def b84 : Bucket := ([185, 70, 73], [[5, 4, 4, 4, 2], [5, 5, 4, 4, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by decide +kernel

private theorem hc84 : preflight b84 = true := by decide +kernel

private theorem pass84 : (preflight b84 || distinguishes emptyRows b84 || distinguishes emptyOnes b84) = true := by simp only [hc84, Bool.true_or]

def b85 : Bucket := ([185, 71, 74], [[4, 3, 3, 3, 3, 2, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by decide +kernel

private theorem hc85 : preflight b85 = true := by decide +kernel

private theorem pass85 : (preflight b85 || distinguishes emptyRows b85 || distinguishes emptyOnes b85) = true := by simp only [hc85, Bool.true_or]

def b86 : Bucket := ([186, 71, 73], [[5, 4, 4, 3, 3], [5, 5, 5, 3, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by decide +kernel

private theorem hc86 : preflight b86 = true := by decide +kernel

private theorem pass86 : (preflight b86 || distinguishes emptyRows b86 || distinguishes emptyOnes b86) = true := by simp only [hc86, Bool.true_or]

def b87 : Bucket := ([186, 73, 73], [[5, 5, 3, 3, 3], [5, 5, 5, 2, 2]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by decide +kernel

private theorem hc87 : preflight b87 = true := by decide +kernel

private theorem pass87 : (preflight b87 || distinguishes emptyRows b87 || distinguishes emptyOnes b87) = true := by simp only [hc87, Bool.true_or]

def b88 : Bucket := ([186, 82, 76], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by decide +kernel

private theorem hc88 : preflight b88 = true := by decide +kernel

private theorem pass88 : (preflight b88 || distinguishes emptyRows b88 || distinguishes emptyOnes b88) = true := by simp only [hc88, Bool.true_or]

def b89 : Bucket := ([187, 86, 81], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by decide +kernel

private theorem hc89 : preflight b89 = true := by decide +kernel

private theorem pass89 : (preflight b89 || distinguishes emptyRows b89 || distinguishes emptyOnes b89) = true := by simp only [hc89, Bool.true_or]

def b90 : Bucket := ([187, 87, 80], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by decide +kernel

private theorem hc90 : preflight b90 = true := by decide +kernel

private theorem pass90 : (preflight b90 || distinguishes emptyRows b90 || distinguishes emptyOnes b90) = true := by simp only [hc90, Bool.true_or]

def b91 : Bucket := ([188, 87, 81], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by decide +kernel

private theorem hc91 : preflight b91 = true := by decide +kernel

private theorem pass91 : (preflight b91 || distinguishes emptyRows b91 || distinguishes emptyOnes b91) = true := by simp only [hc91, Bool.true_or]

def b92 : Bucket := ([191, 81, 90], [[5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by decide +kernel

private theorem hc92 : preflight b92 = true := by decide +kernel

private theorem pass92 : (preflight b92 || distinguishes emptyRows b92 || distinguishes emptyOnes b92) = true := by simp only [hc92, Bool.true_or]

def b93 : Bucket := ([192, 82, 90], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by decide +kernel

private theorem hc93 : preflight b93 = true := by decide +kernel

private theorem pass93 : (preflight b93 || distinguishes emptyRows b93 || distinguishes emptyOnes b93) = true := by simp only [hc93, Bool.true_or]

def b94 : Bucket := ([192, 87, 85], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by decide +kernel

private theorem hc94 : preflight b94 = true := by decide +kernel

private theorem pass94 : (preflight b94 || distinguishes emptyRows b94 || distinguishes emptyOnes b94) = true := by simp only [hc94, Bool.true_or]

def b95 : Bucket := ([193, 73, 80], [[5, 3, 3, 3, 3, 2]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by decide +kernel

private theorem hc95 : preflight b95 = true := by decide +kernel

private theorem pass95 : (preflight b95 || distinguishes emptyRows b95 || distinguishes emptyOnes b95) = true := by simp only [hc95, Bool.true_or]

def b96 : Bucket := ([195, 77, 83], [[4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by decide +kernel

private theorem hc96 : preflight b96 = true := by decide +kernel

private theorem pass96 : (preflight b96 || distinguishes emptyRows b96 || distinguishes emptyOnes b96) = true := by simp only [hc96, Bool.true_or]

def b97 : Bucket := ([196, 78, 82], [[5, 5, 5, 1, 1, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by decide +kernel

private theorem hc97 : preflight b97 = true := by decide +kernel

private theorem pass97 : (preflight b97 || distinguishes emptyRows b97 || distinguishes emptyOnes b97) = true := by simp only [hc97, Bool.true_or]

def b98 : Bucket := ([197, 87, 90], [[7, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by decide +kernel

private theorem hc98 : preflight b98 = true := by decide +kernel

private theorem pass98 : (preflight b98 || distinguishes emptyRows b98 || distinguishes emptyOnes b98) = true := by simp only [hc98, Bool.true_or]

def b99 : Bucket := ([198, 90, 88], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by decide +kernel

private theorem hc99 : preflight b99 = true := by decide +kernel

private theorem pass99 : (preflight b99 || distinguishes emptyRows b99 || distinguishes emptyOnes b99) = true := by simp only [hc99, Bool.true_or]

def b100 : Bucket := ([199, 75, 82], [[4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by decide +kernel

private theorem hc100 : preflight b100 = true := by decide +kernel

private theorem pass100 : (preflight b100 || distinguishes emptyRows b100 || distinguishes emptyOnes b100) = true := by simp only [hc100, Bool.true_or]

def b101 : Bucket := ([199, 79, 83], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by decide +kernel

private theorem hc101 : preflight b101 = true := by decide +kernel

private theorem pass101 : (preflight b101 || distinguishes emptyRows b101 || distinguishes emptyOnes b101) = true := by simp only [hc101, Bool.true_or]

def b102 : Bucket := ([200, 76, 82], [[4, 4, 3, 2, 2, 2, 2]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by decide +kernel

private theorem hc102 : preflight b102 = true := by decide +kernel

private theorem pass102 : (preflight b102 || distinguishes emptyRows b102 || distinguishes emptyOnes b102) = true := by simp only [hc102, Bool.true_or]

def b103 : Bucket := ([200, 90, 90], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by decide +kernel

private theorem hc103 : preflight b103 = true := by decide +kernel

private theorem pass103 : (preflight b103 || distinguishes emptyRows b103 || distinguishes emptyOnes b103) = true := by simp only [hc103, Bool.true_or]

def b104 : Bucket := ([202, 76, 86], [[4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by decide +kernel

private theorem hc104 : preflight b104 = true := by decide +kernel

private theorem pass104 : (preflight b104 || distinguishes emptyRows b104 || distinguishes emptyOnes b104) = true := by simp only [hc104, Bool.true_or]

def b105 : Bucket := ([202, 86, 96], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by decide +kernel

private theorem hc105 : preflight b105 = true := by decide +kernel

private theorem pass105 : (preflight b105 || distinguishes emptyRows b105 || distinguishes emptyOnes b105) = true := by simp only [hc105, Bool.true_or]

def b106 : Bucket := ([202, 91, 91], [[9, 2, 2, 1, 1, 1, 1, 1, 1], [9, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by decide +kernel

private theorem hc106 : preflight b106 = true := by decide +kernel

private theorem pass106 : (preflight b106 || distinguishes emptyRows b106 || distinguishes emptyOnes b106) = true := by simp only [hc106, Bool.true_or]

def b107 : Bucket := ([203, 75, 85], [[4, 4, 3, 3, 3, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by decide +kernel

private theorem hc107 : preflight b107 = true := by decide +kernel

private theorem pass107 : (preflight b107 || distinguishes emptyRows b107 || distinguishes emptyOnes b107) = true := by simp only [hc107, Bool.true_or]

def b108 : Bucket := ([205, 78, 85], [[4, 4, 4, 2, 2, 2, 1]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by decide +kernel

private theorem hc108 : preflight b108 = true := by decide +kernel

private theorem pass108 : (preflight b108 || distinguishes emptyRows b108 || distinguishes emptyOnes b108) = true := by simp only [hc108, Bool.true_or]

def b109 : Bucket := ([205, 80, 88], [[4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by decide +kernel

private theorem hc109 : preflight b109 = true := by decide +kernel

private theorem pass109 : (preflight b109 || distinguishes emptyRows b109 || distinguishes emptyOnes b109) = true := by simp only [hc109, Bool.true_or]

def b110 : Bucket := ([205, 81, 85], [[4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by decide +kernel

private theorem hc110 : preflight b110 = true := by decide +kernel

private theorem pass110 : (preflight b110 || distinguishes emptyRows b110 || distinguishes emptyOnes b110) = true := by simp only [hc110, Bool.true_or]

def b111 : Bucket := ([205, 85, 100], [[6, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by decide +kernel

private theorem hc111 : preflight b111 = true := by decide +kernel

private theorem pass111 : (preflight b111 || distinguishes emptyRows b111 || distinguishes emptyOnes b111) = true := by simp only [hc111, Bool.true_or]

def b112 : Bucket := ([206, 90, 96], [[7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by decide +kernel

private theorem hc112 : preflight b112 = true := by decide +kernel

private theorem pass112 : (preflight b112 || distinguishes emptyRows b112 || distinguishes emptyOnes b112) = true := by simp only [hc112, Bool.true_or]

def b113 : Bucket := ([207, 76, 85], [[5, 5, 4, 3, 2]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by decide +kernel

private theorem hc113 : preflight b113 = true := by decide +kernel

private theorem pass113 : (preflight b113 || distinguishes emptyRows b113 || distinguishes emptyOnes b113) = true := by simp only [hc113, Bool.true_or]

def b114 : Bucket := ([207, 83, 89], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by decide +kernel

private theorem hc114 : preflight b114 = true := by decide +kernel

private theorem pass114 : (preflight b114 || distinguishes emptyRows b114 || distinguishes emptyOnes b114) = true := by simp only [hc114, Bool.true_or]

def b115 : Bucket := ([207, 87, 100], [[7, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by decide +kernel

private theorem hc115 : preflight b115 = true := by decide +kernel

private theorem pass115 : (preflight b115 || distinguishes emptyRows b115 || distinguishes emptyOnes b115) = true := by simp only [hc115, Bool.true_or]

def b116 : Bucket := ([208, 76, 87], [[4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by decide +kernel

private theorem hc116 : preflight b116 = true := by decide +kernel

private theorem pass116 : (preflight b116 || distinguishes emptyRows b116 || distinguishes emptyOnes b116) = true := by simp only [hc116, Bool.true_or]

def b117 : Bucket := ([208, 82, 88], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by decide +kernel

private theorem hc117 : preflight b117 = true := by decide +kernel

private theorem pass117 : (preflight b117 || distinguishes emptyRows b117 || distinguishes emptyOnes b117) = true := by simp only [hc117, Bool.true_or]

def b118 : Bucket := ([208, 90, 98], [[7, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by decide +kernel

private theorem hc118 : preflight b118 = true := by decide +kernel

private theorem pass118 : (preflight b118 || distinguishes emptyRows b118 || distinguishes emptyOnes b118) = true := by simp only [hc118, Bool.true_or]

def b119 : Bucket := ([211, 87, 104], [[6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by decide +kernel

private theorem hc119 : preflight b119 = true := by decide +kernel

private theorem pass119 : (preflight b119 || distinguishes emptyRows b119 || distinguishes emptyOnes b119) = true := by simp only [hc119, Bool.true_or]

def b120 : Bucket := ([213, 78, 90], [[4, 4, 4, 3, 2, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by decide +kernel

private theorem hc120 : preflight b120 = true := by decide +kernel

private theorem pass120 : (preflight b120 || distinguishes emptyRows b120 || distinguishes emptyOnes b120) = true := by simp only [hc120, Bool.true_or]

def b121 : Bucket := ([214, 82, 90], [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by decide +kernel

private theorem hc121 : preflight b121 = true := by decide +kernel

private theorem pass121 : (preflight b121 || distinguishes emptyRows b121 || distinguishes emptyOnes b121) = true := by simp only [hc121, Bool.true_or]

def b122 : Bucket := ([215, 74, 88], [[5, 4, 4, 4, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by decide +kernel

private theorem hc122 : preflight b122 = true := by decide +kernel

private theorem pass122 : (preflight b122 || distinguishes emptyRows b122 || distinguishes emptyOnes b122) = true := by simp only [hc122, Bool.true_or]

def b123 : Bucket := ([215, 81, 93], [[4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by decide +kernel

private theorem hc123 : preflight b123 = true := by decide +kernel

private theorem pass123 : (preflight b123 || distinguishes emptyRows b123 || distinguishes emptyOnes b123) = true := by simp only [hc123, Bool.true_or]

def b124 : Bucket := ([215, 83, 91], [[4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by decide +kernel

private theorem hc124 : preflight b124 = true := by decide +kernel

private theorem pass124 : (preflight b124 || distinguishes emptyRows b124 || distinguishes emptyOnes b124) = true := by simp only [hc124, Bool.true_or]

def b125 : Bucket := ([215, 90, 105], [[7, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by decide +kernel

private theorem hc125 : preflight b125 = true := by decide +kernel

private theorem pass125 : (preflight b125 || distinguishes emptyRows b125 || distinguishes emptyOnes b125) = true := by simp only [hc125, Bool.true_or]

def b126 : Bucket := ([216, 80, 94], [[4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by decide +kernel

private theorem hc126 : preflight b126 = true := by decide +kernel

private theorem pass126 : (preflight b126 || distinguishes emptyRows b126 || distinguishes emptyOnes b126) = true := by simp only [hc126, Bool.true_or]

def b127 : Bucket := ([216, 85, 95], [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by decide +kernel

private theorem hc127 : preflight b127 = true := by decide +kernel

private theorem pass127 : (preflight b127 || distinguishes emptyRows b127 || distinguishes emptyOnes b127) = true := by simp only [hc127, Bool.true_or]

def b128 : Bucket := ([217, 82, 97], [[4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (numericShortKey w = b128.1)) = true := by decide +kernel

private theorem hc128 : preflight b128 = true := by decide +kernel

private theorem pass128 : (preflight b128 || distinguishes emptyRows b128 || distinguishes emptyOnes b128) = true := by simp only [hc128, Bool.true_or]

def b129 : Bucket := ([217, 92, 105], [[8, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (numericShortKey w = b129.1)) = true := by decide +kernel

private theorem hc129 : preflight b129 = true := by decide +kernel

private theorem pass129 : (preflight b129 || distinguishes emptyRows b129 || distinguishes emptyOnes b129) = true := by simp only [hc129, Bool.true_or]

def b130 : Bucket := ([218, 78, 92], [[4, 3, 3, 3, 2, 2, 1, 1], [4, 4, 3, 3, 2, 2, 1]])

private theorem hs130 : b130.2.all (fun w => decide (numericShortKey w = b130.1)) = true := by decide +kernel

private theorem hc130 : distinguishes emptyOnes b130 = true :=
  (numeric_distinguishes_ones b130).symm.trans
    (by decide +kernel : distinguishes numericEmptyOnes b130 = true)

private theorem pass130 : (preflight b130 || distinguishes emptyRows b130 || distinguishes emptyOnes b130) = true := by rw [hc130, Bool.or_true]

def b131 : Bucket := ([219, 91, 108], [[8, 2, 2, 2, 2, 1, 1, 1], [8, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs131 : b131.2.all (fun w => decide (numericShortKey w = b131.1)) = true := by decide +kernel

private theorem hc131 : preflight b131 = true := by decide +kernel

private theorem pass131 : (preflight b131 || distinguishes emptyRows b131 || distinguishes emptyOnes b131) = true := by simp only [hc131, Bool.true_or]

def b132 : Bucket := ([220, 83, 96], [[4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (numericShortKey w = b132.1)) = true := by decide +kernel

private theorem hc132 : preflight b132 = true := by decide +kernel

private theorem pass132 : (preflight b132 || distinguishes emptyRows b132 || distinguishes emptyOnes b132) = true := by simp only [hc132, Bool.true_or]

def b133 : Bucket := ([220, 90, 110], [[7, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (numericShortKey w = b133.1)) = true := by decide +kernel

private theorem hc133 : preflight b133 = true := by decide +kernel

private theorem pass133 : (preflight b133 || distinguishes emptyRows b133 || distinguishes emptyOnes b133) = true := by simp only [hc133, Bool.true_or]

def b134 : Bucket := ([220, 92, 108], [[8, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (numericShortKey w = b134.1)) = true := by decide +kernel

private theorem hc134 : preflight b134 = true := by decide +kernel

private theorem pass134 : (preflight b134 || distinguishes emptyRows b134 || distinguishes emptyOnes b134) = true := by simp only [hc134, Bool.true_or]

def b135 : Bucket := ([221, 77, 91], [[5, 5, 5, 2, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (numericShortKey w = b135.1)) = true := by decide +kernel

private theorem hc135 : preflight b135 = true := by decide +kernel

private theorem pass135 : (preflight b135 || distinguishes emptyRows b135 || distinguishes emptyOnes b135) = true := by simp only [hc135, Bool.true_or]

def b136 : Bucket := ([221, 84, 99], [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (numericShortKey w = b136.1)) = true := by decide +kernel

private theorem hc136 : preflight b136 = true := by decide +kernel

private theorem pass136 : (preflight b136 || distinguishes emptyRows b136 || distinguishes emptyOnes b136) = true := by simp only [hc136, Bool.true_or]

def b137 : Bucket := ([221, 87, 93], [[5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (numericShortKey w = b137.1)) = true := by decide +kernel

private theorem hc137 : preflight b137 = true := by decide +kernel

private theorem pass137 : (preflight b137 || distinguishes emptyRows b137 || distinguishes emptyOnes b137) = true := by simp only [hc137, Bool.true_or]

def b138 : Bucket := ([225, 80, 95], [[5, 4, 2, 2, 2, 2, 2]])

private theorem hs138 : b138.2.all (fun w => decide (numericShortKey w = b138.1)) = true := by decide +kernel

private theorem hc138 : preflight b138 = true := by decide +kernel

private theorem pass138 : (preflight b138 || distinguishes emptyRows b138 || distinguishes emptyOnes b138) = true := by simp only [hc138, Bool.true_or]

def b139 : Bucket := ([225, 81, 96], [[4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs139 : b139.2.all (fun w => decide (numericShortKey w = b139.1)) = true := by decide +kernel

private theorem hc139 : preflight b139 = true := by decide +kernel

private theorem pass139 : (preflight b139 || distinguishes emptyRows b139 || distinguishes emptyOnes b139) = true := by simp only [hc139, Bool.true_or]

def b140 : Bucket := ([225, 82, 97], [[4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (numericShortKey w = b140.1)) = true := by decide +kernel

private theorem hc140 : preflight b140 = true := by decide +kernel

private theorem pass140 : (preflight b140 || distinguishes emptyRows b140 || distinguishes emptyOnes b140) = true := by simp only [hc140, Bool.true_or]

def b141 : Bucket := ([225, 85, 100], [[5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (numericShortKey w = b141.1)) = true := by decide +kernel

private theorem hc141 : preflight b141 = true := by decide +kernel

private theorem pass141 : (preflight b141 || distinguishes emptyRows b141 || distinguishes emptyOnes b141) = true := by simp only [hc141, Bool.true_or]

def b142 : Bucket := ([227, 79, 98], [[6, 3, 3, 3, 3, 1], [6, 5, 5, 1, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (numericShortKey w = b142.1)) = true := by decide +kernel

private theorem hc142 : preflight b142 = true := by decide +kernel

private theorem pass142 : (preflight b142 || distinguishes emptyRows b142 || distinguishes emptyOnes b142) = true := by simp only [hc142, Bool.true_or]

def b143 : Bucket := ([227, 86, 97], [[5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs143 : b143.2.all (fun w => decide (numericShortKey w = b143.1)) = true := by decide +kernel

private theorem hc143 : preflight b143 = true := by decide +kernel

private theorem pass143 : (preflight b143 || distinguishes emptyRows b143 || distinguishes emptyOnes b143) = true := by simp only [hc143, Bool.true_or]

def b144 : Bucket := ([228, 78, 98], [[5, 3, 3, 3, 3, 1, 1]])

private theorem hs144 : b144.2.all (fun w => decide (numericShortKey w = b144.1)) = true := by decide +kernel

private theorem hc144 : preflight b144 = true := by decide +kernel

private theorem pass144 : (preflight b144 || distinguishes emptyRows b144 || distinguishes emptyOnes b144) = true := by simp only [hc144, Bool.true_or]

def b145 : Bucket := ([228, 79, 97], [[5, 3, 3, 2, 2, 2, 2]])

private theorem hs145 : b145.2.all (fun w => decide (numericShortKey w = b145.1)) = true := by decide +kernel

private theorem hc145 : preflight b145 = true := by decide +kernel

private theorem pass145 : (preflight b145 || distinguishes emptyRows b145 || distinguishes emptyOnes b145) = true := by simp only [hc145, Bool.true_or]

def b146 : Bucket := ([230, 80, 100], [[5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs146 : b146.2.all (fun w => decide (numericShortKey w = b146.1)) = true := by decide +kernel

private theorem hc146 : preflight b146 = true := by decide +kernel

private theorem pass146 : (preflight b146 || distinguishes emptyRows b146 || distinguishes emptyOnes b146) = true := by simp only [hc146, Bool.true_or]

def b147 : Bucket := ([230, 85, 100], [[4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs147 : b147.2.all (fun w => decide (numericShortKey w = b147.1)) = true := by decide +kernel

private theorem hc147 : preflight b147 = true := by decide +kernel

private theorem pass147 : (preflight b147 || distinguishes emptyRows b147 || distinguishes emptyOnes b147) = true := by simp only [hc147, Bool.true_or]

def b148 : Bucket := ([230, 86, 100], [[5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs148 : b148.2.all (fun w => decide (numericShortKey w = b148.1)) = true := by decide +kernel

private theorem hc148 : preflight b148 = true := by decide +kernel

private theorem pass148 : (preflight b148 || distinguishes emptyRows b148 || distinguishes emptyOnes b148) = true := by simp only [hc148, Bool.true_or]

def b149 : Bucket := ([231, 81, 100], [[4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs149 : b149.2.all (fun w => decide (numericShortKey w = b149.1)) = true := by decide +kernel

private theorem hc149 : preflight b149 = true := by decide +kernel

private theorem pass149 : (preflight b149 || distinguishes emptyRows b149 || distinguishes emptyOnes b149) = true := by simp only [hc149, Bool.true_or]

def b150 : Bucket := ([232, 82, 100], [[6, 3, 2, 2, 2, 2, 2]])

private theorem hs150 : b150.2.all (fun w => decide (numericShortKey w = b150.1)) = true := by decide +kernel

private theorem hc150 : preflight b150 = true := by decide +kernel

private theorem pass150 : (preflight b150 || distinguishes emptyRows b150 || distinguishes emptyOnes b150) = true := by simp only [hc150, Bool.true_or]

def b151 : Bucket := ([233, 83, 101], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (numericShortKey w = b151.1)) = true := by decide +kernel

private theorem hc151 : preflight b151 = true := by decide +kernel

private theorem pass151 : (preflight b151 || distinguishes emptyRows b151 || distinguishes emptyOnes b151) = true := by simp only [hc151, Bool.true_or]

def b152 : Bucket := ([236, 80, 97], [[5, 4, 4, 2, 2, 2]])

private theorem hs152 : b152.2.all (fun w => decide (numericShortKey w = b152.1)) = true := by decide +kernel

private theorem hc152 : preflight b152 = true := by decide +kernel

private theorem pass152 : (preflight b152 || distinguishes emptyRows b152 || distinguishes emptyOnes b152) = true := by simp only [hc152, Bool.true_or]

def b153 : Bucket := ([236, 82, 104], [[6, 3, 3, 3, 2, 2], [6, 6, 4, 1, 1, 1]])

private theorem hs153 : b153.2.all (fun w => decide (numericShortKey w = b153.1)) = true := by decide +kernel

private theorem hc153 : preflight b153 = true := by decide +kernel

private theorem pass153 : (preflight b153 || distinguishes emptyRows b153 || distinguishes emptyOnes b153) = true := by simp only [hc153, Bool.true_or]

def b154 : Bucket := ([236, 84, 102], [[5, 5, 2, 2, 2, 2, 1]])

private theorem hs154 : b154.2.all (fun w => decide (numericShortKey w = b154.1)) = true := by decide +kernel

private theorem hc154 : preflight b154 = true := by decide +kernel

private theorem pass154 : (preflight b154 || distinguishes emptyRows b154 || distinguishes emptyOnes b154) = true := by simp only [hc154, Bool.true_or]

def b155 : Bucket := ([237, 77, 97], [[5, 4, 3, 3, 3, 1]])

private theorem hs155 : b155.2.all (fun w => decide (numericShortKey w = b155.1)) = true := by decide +kernel

private theorem hc155 : preflight b155 = true := by decide +kernel

private theorem pass155 : (preflight b155 || distinguishes emptyRows b155 || distinguishes emptyOnes b155) = true := by simp only [hc155, Bool.true_or]

def b156 : Bucket := ([237, 82, 103], [[4, 4, 3, 2, 2, 2, 1, 1], [4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs156 : b156.2.all (fun w => decide (numericShortKey w = b156.1)) = true := by decide +kernel

private theorem hc156 : distinguishes emptyRows b156 = true :=
  (numeric_distinguishes_rows b156).symm.trans
    (by decide +kernel : distinguishes numericEmptyRows b156 = true)

private theorem pass156 : (preflight b156 || distinguishes emptyRows b156 || distinguishes emptyOnes b156) = true := by simp only [hc156, Bool.or_true, Bool.true_or]

def b157 : Bucket := ([238, 88, 106], [[5, 5, 3, 1, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs157 : b157.2.all (fun w => decide (numericShortKey w = b157.1)) = true := by decide +kernel

private theorem hc157 : distinguishes emptyRows b157 = true :=
  (numeric_distinguishes_rows b157).symm.trans
    (by decide +kernel : distinguishes numericEmptyRows b157 = true)

private theorem pass157 : (preflight b157 || distinguishes emptyRows b157 || distinguishes emptyOnes b157) = true := by simp only [hc157, Bool.or_true, Bool.true_or]

def b158 : Bucket := ([241, 80, 102], [[5, 5, 4, 3, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (numericShortKey w = b158.1)) = true := by decide +kernel

private theorem hc158 : preflight b158 = true := by decide +kernel

private theorem pass158 : (preflight b158 || distinguishes emptyRows b158 || distinguishes emptyOnes b158) = true := by simp only [hc158, Bool.true_or]

def b159 : Bucket := ([241, 82, 100], [[5, 5, 3, 2, 2, 2]])

private theorem hs159 : b159.2.all (fun w => decide (numericShortKey w = b159.1)) = true := by decide +kernel

private theorem hc159 : preflight b159 = true := by decide +kernel

private theorem pass159 : (preflight b159 || distinguishes emptyRows b159 || distinguishes emptyOnes b159) = true := by simp only [hc159, Bool.true_or]

def b160 : Bucket := ([244, 88, 106], [[6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs160 : b160.2.all (fun w => decide (numericShortKey w = b160.1)) = true := by decide +kernel

private theorem hc160 : preflight b160 = true := by decide +kernel

private theorem pass160 : (preflight b160 || distinguishes emptyRows b160 || distinguishes emptyOnes b160) = true := by simp only [hc160, Bool.true_or]

def b161 : Bucket := ([244, 88, 108], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs161 : b161.2.all (fun w => decide (numericShortKey w = b161.1)) = true := by decide +kernel

private theorem hc161 : preflight b161 = true := by decide +kernel

private theorem pass161 : (preflight b161 || distinguishes emptyRows b161 || distinguishes emptyOnes b161) = true := by simp only [hc161, Bool.true_or]

def b162 : Bucket := ([245, 81, 106], [[5, 3, 3, 3, 2, 2, 1]])

private theorem hs162 : b162.2.all (fun w => decide (numericShortKey w = b162.1)) = true := by decide +kernel

private theorem hc162 : preflight b162 = true := by decide +kernel

private theorem pass162 : (preflight b162 || distinguishes emptyRows b162 || distinguishes emptyOnes b162) = true := by simp only [hc162, Bool.true_or]

def b163 : Bucket := ([245, 86, 109], [[5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs163 : b163.2.all (fun w => decide (numericShortKey w = b163.1)) = true := by decide +kernel

private theorem hc163 : preflight b163 = true := by decide +kernel

private theorem pass163 : (preflight b163 || distinguishes emptyRows b163 || distinguishes emptyOnes b163) = true := by simp only [hc163, Bool.true_or]

def b164 : Bucket := ([246, 80, 102], [[5, 4, 3, 3, 2, 2]])

private theorem hs164 : b164.2.all (fun w => decide (numericShortKey w = b164.1)) = true := by decide +kernel

private theorem hc164 : preflight b164 = true := by decide +kernel

private theorem pass164 : (preflight b164 || distinguishes emptyRows b164 || distinguishes emptyOnes b164) = true := by simp only [hc164, Bool.true_or]

def b165 : Bucket := ([246, 90, 115], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs165 : b165.2.all (fun w => decide (numericShortKey w = b165.1)) = true := by decide +kernel

private theorem hc165 : preflight b165 = true := by decide +kernel

private theorem pass165 : (preflight b165 || distinguishes emptyRows b165 || distinguishes emptyOnes b165) = true := by simp only [hc165, Bool.true_or]

def b166 : Bucket := ([247, 85, 106], [[6, 5, 2, 2, 2, 2], [6, 6, 2, 2, 2, 1]])

private theorem hs166 : b166.2.all (fun w => decide (numericShortKey w = b166.1)) = true := by decide +kernel

private theorem hc166 : preflight b166 = true := by decide +kernel

private theorem pass166 : (preflight b166 || distinguishes emptyRows b166 || distinguishes emptyOnes b166) = true := by simp only [hc166, Bool.true_or]

def b167 : Bucket := ([247, 85, 109], [[4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs167 : b167.2.all (fun w => decide (numericShortKey w = b167.1)) = true := by decide +kernel

private theorem hc167 : preflight b167 = true := by decide +kernel

private theorem pass167 : (preflight b167 || distinguishes emptyRows b167 || distinguishes emptyOnes b167) = true := by simp only [hc167, Bool.true_or]

def b168 : Bucket := ([250, 86, 112], [[5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs168 : b168.2.all (fun w => decide (numericShortKey w = b168.1)) = true := by decide +kernel

private theorem hc168 : preflight b168 = true := by decide +kernel

private theorem pass168 : (preflight b168 || distinguishes emptyRows b168 || distinguishes emptyOnes b168) = true := by simp only [hc168, Bool.true_or]

def b169 : Bucket := ([252, 82, 106], [[5, 5, 4, 2, 2, 1]])

private theorem hs169 : b169.2.all (fun w => decide (numericShortKey w = b169.1)) = true := by decide +kernel

private theorem hc169 : preflight b169 = true := by decide +kernel

private theorem pass169 : (preflight b169 || distinguishes emptyRows b169 || distinguishes emptyOnes b169) = true := by simp only [hc169, Bool.true_or]

def b170 : Bucket := ([255, 80, 105], [[5, 4, 4, 3, 2, 1]])

private theorem hs170 : b170.2.all (fun w => decide (numericShortKey w = b170.1)) = true := by decide +kernel

private theorem hc170 : preflight b170 = true := by decide +kernel

private theorem pass170 : (preflight b170 || distinguishes emptyRows b170 || distinguishes emptyOnes b170) = true := by simp only [hc170, Bool.true_or]

def b171 : Bucket := ([255, 82, 107], [[5, 5, 3, 3, 2, 1]])

private theorem hs171 : b171.2.all (fun w => decide (numericShortKey w = b171.1)) = true := by decide +kernel

private theorem hc171 : preflight b171 = true := by decide +kernel

private theorem pass171 : (preflight b171 || distinguishes emptyRows b171 || distinguishes emptyOnes b171) = true := by simp only [hc171, Bool.true_or]

def b172 : Bucket := ([256, 85, 115], [[5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (numericShortKey w = b172.1)) = true := by decide +kernel

private theorem hc172 : preflight b172 = true := by decide +kernel

private theorem pass172 : (preflight b172 || distinguishes emptyRows b172 || distinguishes emptyOnes b172) = true := by simp only [hc172, Bool.true_or]

def b173 : Bucket := ([256, 89, 114], [[5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs173 : b173.2.all (fun w => decide (numericShortKey w = b173.1)) = true := by decide +kernel

private theorem hc173 : preflight b173 = true := by decide +kernel

private theorem pass173 : (preflight b173 || distinguishes emptyRows b173 || distinguishes emptyOnes b173) = true := by simp only [hc173, Bool.true_or]

def b174 : Bucket := ([258, 87, 115], [[6, 6, 3, 1, 1, 1, 1]])

private theorem hs174 : b174.2.all (fun w => decide (numericShortKey w = b174.1)) = true := by decide +kernel

private theorem hc174 : preflight b174 = true := by decide +kernel

private theorem pass174 : (preflight b174 || distinguishes emptyRows b174 || distinguishes emptyOnes b174) = true := by simp only [hc174, Bool.true_or]

def b175 : Bucket := ([258, 92, 118], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (numericShortKey w = b175.1)) = true := by decide +kernel

private theorem hc175 : preflight b175 = true := by decide +kernel

private theorem pass175 : (preflight b175 || distinguishes emptyRows b175 || distinguishes emptyOnes b175) = true := by simp only [hc175, Bool.true_or]

def b176 : Bucket := ([261, 87, 118], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (numericShortKey w = b176.1)) = true := by decide +kernel

private theorem hc176 : preflight b176 = true := by decide +kernel

private theorem pass176 : (preflight b176 || distinguishes emptyRows b176 || distinguishes emptyOnes b176) = true := by simp only [hc176, Bool.true_or]

def b177 : Bucket := ([261, 88, 117], [[5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs177 : b177.2.all (fun w => decide (numericShortKey w = b177.1)) = true := by decide +kernel

private theorem hc177 : preflight b177 = true := by decide +kernel

private theorem pass177 : (preflight b177 || distinguishes emptyRows b177 || distinguishes emptyOnes b177) = true := by simp only [hc177, Bool.true_or]

def b178 : Bucket := ([262, 83, 112], [[5, 4, 4, 3, 1, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (numericShortKey w = b178.1)) = true := by decide +kernel

private theorem hc178 : preflight b178 = true := by decide +kernel

private theorem pass178 : (preflight b178 || distinguishes emptyRows b178 || distinguishes emptyOnes b178) = true := by simp only [hc178, Bool.true_or]

def b179 : Bucket := ([264, 85, 115], [[5, 5, 3, 3, 1, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (numericShortKey w = b179.1)) = true := by decide +kernel

private theorem hc179 : preflight b179 = true := by decide +kernel

private theorem pass179 : (preflight b179 || distinguishes emptyRows b179 || distinguishes emptyOnes b179) = true := by simp only [hc179, Bool.true_or]

def b180 : Bucket := ([264, 88, 118], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs180 : b180.2.all (fun w => decide (numericShortKey w = b180.1)) = true := by decide +kernel

private theorem hc180 : preflight b180 = true := by decide +kernel

private theorem pass180 : (preflight b180 || distinguishes emptyRows b180 || distinguishes emptyOnes b180) = true := by simp only [hc180, Bool.true_or]

def b181 : Bucket := ([264, 93, 127], [[7, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs181 : b181.2.all (fun w => decide (numericShortKey w = b181.1)) = true := by decide +kernel

private theorem hc181 : preflight b181 = true := by decide +kernel

private theorem pass181 : (preflight b181 || distinguishes emptyRows b181 || distinguishes emptyOnes b181) = true := by simp only [hc181, Bool.true_or]

def b182 : Bucket := ([265, 89, 121], [[6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (numericShortKey w = b182.1)) = true := by decide +kernel

private theorem hc182 : preflight b182 = true := by decide +kernel

private theorem pass182 : (preflight b182 || distinguishes emptyRows b182 || distinguishes emptyOnes b182) = true := by simp only [hc182, Bool.true_or]

def b183 : Bucket := ([265, 91, 118], [[6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs183 : b183.2.all (fun w => decide (numericShortKey w = b183.1)) = true := by decide +kernel

private theorem hc183 : preflight b183 = true := by decide +kernel

private theorem pass183 : (preflight b183 || distinguishes emptyRows b183 || distinguishes emptyOnes b183) = true := by simp only [hc183, Bool.true_or]

def b184 : Bucket := ([265, 91, 119], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (numericShortKey w = b184.1)) = true := by decide +kernel

private theorem hc184 : preflight b184 = true := by decide +kernel

private theorem pass184 : (preflight b184 || distinguishes emptyRows b184 || distinguishes emptyOnes b184) = true := by simp only [hc184, Bool.true_or]

def b185 : Bucket := ([266, 86, 118], [[5, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs185 : b185.2.all (fun w => decide (numericShortKey w = b185.1)) = true := by decide +kernel

private theorem hc185 : preflight b185 = true := by decide +kernel

private theorem pass185 : (preflight b185 || distinguishes emptyRows b185 || distinguishes emptyOnes b185) = true := by simp only [hc185, Bool.true_or]

def b186 : Bucket := ([267, 85, 115], [[5, 5, 4, 2, 1, 1, 1]])

private theorem hs186 : b186.2.all (fun w => decide (numericShortKey w = b186.1)) = true := by decide +kernel

private theorem hc186 : preflight b186 = true := by decide +kernel

private theorem pass186 : (preflight b186 || distinguishes emptyRows b186 || distinguishes emptyOnes b186) = true := by simp only [hc186, Bool.true_or]

def b187 : Bucket := ([267, 85, 118], [[5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs187 : b187.2.all (fun w => decide (numericShortKey w = b187.1)) = true := by decide +kernel

private theorem hc187 : preflight b187 = true := by decide +kernel

private theorem pass187 : (preflight b187 || distinguishes emptyRows b187 || distinguishes emptyOnes b187) = true := by simp only [hc187, Bool.true_or]

def b188 : Bucket := ([267, 87, 120], [[6, 5, 4, 1, 1, 1, 1]])

private theorem hs188 : b188.2.all (fun w => decide (numericShortKey w = b188.1)) = true := by decide +kernel

private theorem hc188 : preflight b188 = true := by decide +kernel

private theorem pass188 : (preflight b188 || distinguishes emptyRows b188 || distinguishes emptyOnes b188) = true := by simp only [hc188, Bool.true_or]

def b189 : Bucket := ([267, 89, 119], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs189 : b189.2.all (fun w => decide (numericShortKey w = b189.1)) = true := by decide +kernel

private theorem hc189 : preflight b189 = true := by decide +kernel

private theorem pass189 : (preflight b189 || distinguishes emptyRows b189 || distinguishes emptyOnes b189) = true := by simp only [hc189, Bool.true_or]

def b190 : Bucket := ([268, 88, 118], [[6, 6, 2, 2, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (numericShortKey w = b190.1)) = true := by decide +kernel

private theorem hc190 : preflight b190 = true := by decide +kernel

private theorem pass190 : (preflight b190 || distinguishes emptyRows b190 || distinguishes emptyOnes b190) = true := by simp only [hc190, Bool.true_or]

def b191 : Bucket := ([268, 94, 124], [[8, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs191 : b191.2.all (fun w => decide (numericShortKey w = b191.1)) = true := by decide +kernel

private theorem hc191 : preflight b191 = true := by decide +kernel

private theorem pass191 : (preflight b191 || distinguishes emptyRows b191 || distinguishes emptyOnes b191) = true := by simp only [hc191, Bool.true_or]

def b192 : Bucket := ([270, 85, 119], [[5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem hc192 : preflight b192 = true := by decide +kernel

private theorem pass192 : (preflight b192 || distinguishes emptyRows b192 || distinguishes emptyOnes b192) = true := by simp only [hc192, Bool.true_or]

def b193 : Bucket := ([270, 89, 121], [[7, 3, 2, 2, 2, 2, 1], [7, 6, 2, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem hc193 : preflight b193 = true := by decide +kernel

private theorem pass193 : (preflight b193 || distinguishes emptyRows b193 || distinguishes emptyOnes b193) = true := by simp only [hc193, Bool.true_or]

def b194 : Bucket := ([270, 94, 131], [[8, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem hc194 : preflight b194 = true := by decide +kernel

private theorem pass194 : (preflight b194 || distinguishes emptyRows b194 || distinguishes emptyOnes b194) = true := by simp only [hc194, Bool.true_or]

def b195 : Bucket := ([274, 88, 124], [[6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem hc195 : preflight b195 = true := by decide +kernel

private theorem pass195 : (preflight b195 || distinguishes emptyRows b195 || distinguishes emptyOnes b195) = true := by simp only [hc195, Bool.true_or]

def b196 : Bucket := ([275, 89, 127], [[6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem hc196 : preflight b196 = true := by decide +kernel

private theorem pass196 : (preflight b196 || distinguishes emptyRows b196 || distinguishes emptyOnes b196) = true := by simp only [hc196, Bool.true_or]

def b197 : Bucket := ([277, 91, 127], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem hc197 : preflight b197 = true := by decide +kernel

private theorem pass197 : (preflight b197 || distinguishes emptyRows b197 || distinguishes emptyOnes b197) = true := by simp only [hc197, Bool.true_or]

def b198 : Bucket := ([279, 87, 124], [[6, 3, 3, 2, 2, 2, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem hc198 : preflight b198 = true := by decide +kernel

private theorem pass198 : (preflight b198 || distinguishes emptyRows b198 || distinguishes emptyOnes b198) = true := by simp only [hc198, Bool.true_or]

def b199 : Bucket := ([280, 87, 120], [[5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem hc199 : preflight b199 = true := by decide +kernel

private theorem pass199 : (preflight b199 || distinguishes emptyRows b199 || distinguishes emptyOnes b199) = true := by simp only [hc199, Bool.true_or]

def b200 : Bucket := ([280, 89, 126], [[5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem hc200 : preflight b200 = true := by decide +kernel

private theorem pass200 : (preflight b200 || distinguishes emptyRows b200 || distinguishes emptyOnes b200) = true := by simp only [hc200, Bool.true_or]

def b201 : Bucket := ([280, 90, 130], [[7, 3, 3, 3, 1, 1, 1], [7, 4, 4, 1, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem hc201 : preflight b201 = true := by decide +kernel

private theorem pass201 : (preflight b201 || distinguishes emptyRows b201 || distinguishes emptyOnes b201) = true := by simp only [hc201, Bool.true_or]

def b202 : Bucket := ([281, 84, 120], [[6, 4, 4, 3, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem hc202 : preflight b202 = true := by decide +kernel

private theorem pass202 : (preflight b202 || distinguishes emptyRows b202 || distinguishes emptyOnes b202) = true := by simp only [hc202, Bool.true_or]

def b203 : Bucket := ([281, 87, 126], [[6, 3, 3, 3, 2, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem hc203 : preflight b203 = true := by decide +kernel

private theorem pass203 : (preflight b203 || distinguishes emptyRows b203 || distinguishes emptyOnes b203) = true := by simp only [hc203, Bool.true_or]

def b204 : Bucket := ([282, 85, 119], [[5, 4, 4, 2, 2, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem hc204 : preflight b204 = true := by decide +kernel

private theorem pass204 : (preflight b204 || distinguishes emptyRows b204 || distinguishes emptyOnes b204) = true := by simp only [hc204, Bool.true_or]

def b205 : Bucket := ([282, 88, 126], [[5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem hc205 : preflight b205 = true := by decide +kernel

private theorem pass205 : (preflight b205 || distinguishes emptyRows b205 || distinguishes emptyOnes b205) = true := by simp only [hc205, Bool.true_or]

def b206 : Bucket := ([283, 87, 123], [[5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem hc206 : preflight b206 = true := by decide +kernel

private theorem pass206 : (preflight b206 || distinguishes emptyRows b206 || distinguishes emptyOnes b206) = true := by simp only [hc206, Bool.true_or]

def b207 : Bucket := ([283, 88, 125], [[6, 4, 2, 2, 2, 2, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem hc207 : preflight b207 = true := by decide +kernel

private theorem pass207 : (preflight b207 || distinguishes emptyRows b207 || distinguishes emptyOnes b207) = true := by simp only [hc207, Bool.true_or]

def b208 : Bucket := ([284, 92, 130], [[6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem hc208 : preflight b208 = true := by decide +kernel

private theorem pass208 : (preflight b208 || distinguishes emptyRows b208 || distinguishes emptyOnes b208) = true := by simp only [hc208, Bool.true_or]

def b209 : Bucket := ([285, 91, 129], [[6, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem hc209 : preflight b209 = true := by decide +kernel

private theorem pass209 : (preflight b209 || distinguishes emptyRows b209 || distinguishes emptyOnes b209) = true := by simp only [hc209, Bool.true_or]

def b210 : Bucket := ([286, 85, 120], [[5, 4, 3, 2, 2, 2, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem hc210 : preflight b210 = true := by decide +kernel

private theorem pass210 : (preflight b210 || distinguishes emptyRows b210 || distinguishes emptyOnes b210) = true := by simp only [hc210, Bool.true_or]

def b211 : Bucket := ([287, 86, 121], [[6, 4, 3, 2, 2, 2], [6, 6, 3, 2, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem hc211 : preflight b211 = true := by decide +kernel

private theorem pass211 : (preflight b211 || distinguishes emptyRows b211 || distinguishes emptyOnes b211) = true := by simp only [hc211, Bool.true_or]

def b212 : Bucket := ([287, 89, 125], [[5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem hc212 : preflight b212 = true := by decide +kernel

private theorem pass212 : (preflight b212 || distinguishes emptyRows b212 || distinguishes emptyOnes b212) = true := by simp only [hc212, Bool.true_or]

def b213 : Bucket := ([288, 87, 123], [[5, 5, 3, 2, 2, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem hc213 : preflight b213 = true := by decide +kernel

private theorem pass213 : (preflight b213 || distinguishes emptyRows b213 || distinguishes emptyOnes b213) = true := by simp only [hc213, Bool.true_or]

def b214 : Bucket := ([289, 91, 133], [[6, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem hc214 : preflight b214 = true := by decide +kernel

private theorem pass214 : (preflight b214 || distinguishes emptyRows b214 || distinguishes emptyOnes b214) = true := by simp only [hc214, Bool.true_or]

def b215 : Bucket := ([289, 94, 133], [[7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem hc215 : preflight b215 = true := by decide +kernel

private theorem pass215 : (preflight b215 || distinguishes emptyRows b215 || distinguishes emptyOnes b215) = true := by simp only [hc215, Bool.true_or]

def b216 : Bucket := ([291, 93, 133], [[7, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem hc216 : preflight b216 = true := by decide +kernel

private theorem pass216 : (preflight b216 || distinguishes emptyRows b216 || distinguishes emptyOnes b216) = true := by simp only [hc216, Bool.true_or]

def b217 : Bucket := ([293, 85, 123], [[5, 4, 3, 3, 2, 1, 1]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem hc217 : preflight b217 = true := by decide +kernel

private theorem pass217 : (preflight b217 || distinguishes emptyRows b217 || distinguishes emptyOnes b217) = true := by simp only [hc217, Bool.true_or]

def b218 : Bucket := ([295, 86, 125], [[6, 4, 4, 2, 2, 1], [6, 5, 3, 3, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem hc218 : preflight b218 = true := by decide +kernel

private theorem pass218 : (preflight b218 || distinguishes emptyRows b218 || distinguishes emptyOnes b218) = true := by simp only [hc218, Bool.true_or]

def b219 : Bucket := ([295, 90, 131], [[6, 5, 2, 2, 2, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem hc219 : preflight b219 = true := by decide +kernel

private theorem pass219 : (preflight b219 || distinguishes emptyRows b219 || distinguishes emptyOnes b219) = true := by simp only [hc219, Bool.true_or]

def b220 : Bucket := ([295, 94, 137], [[7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem hc220 : preflight b220 = true := by decide +kernel

private theorem pass220 : (preflight b220 || distinguishes emptyRows b220 || distinguishes emptyOnes b220) = true := by simp only [hc220, Bool.true_or]

def b221 : Bucket := ([296, 92, 136], [[6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem hc221 : preflight b221 = true := by decide +kernel

private theorem pass221 : (preflight b221 || distinguishes emptyRows b221 || distinguishes emptyOnes b221) = true := by simp only [hc221, Bool.true_or]

def b222 : Bucket := ([299, 93, 138], [[7, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem hc222 : preflight b222 = true := by decide +kernel

private theorem pass222 : (preflight b222 || distinguishes emptyRows b222 || distinguishes emptyOnes b222) = true := by simp only [hc222, Bool.true_or]

def b223 : Bucket := ([299, 95, 139], [[8, 3, 2, 2, 1, 1, 1, 1], [8, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem hc223 : preflight b223 = true := by decide +kernel

private theorem pass223 : (preflight b223 || distinguishes emptyRows b223 || distinguishes emptyOnes b223) = true := by simp only [hc223, Bool.true_or]

def b224 : Bucket := ([300, 90, 130], [[5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem hc224 : preflight b224 = true := by decide +kernel

private theorem pass224 : (preflight b224 || distinguishes emptyRows b224 || distinguishes emptyOnes b224) = true := by simp only [hc224, Bool.true_or]

def b225 : Bucket := ([301, 92, 135], [[6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem hc225 : preflight b225 = true := by decide +kernel

private theorem pass225 : (preflight b225 || distinguishes emptyRows b225 || distinguishes emptyOnes b225) = true := by simp only [hc225, Bool.true_or]

def b226 : Bucket := ([303, 86, 127], [[6, 4, 3, 3, 2, 1], [6, 5, 4, 2, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem hc226 : preflight b226 = true := by decide +kernel

private theorem pass226 : (preflight b226 || distinguishes emptyRows b226 || distinguishes emptyOnes b226) = true := by simp only [hc226, Bool.true_or]

def b227 : Bucket := ([306, 94, 142], [[7, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem hc227 : preflight b227 = true := by decide +kernel

private theorem pass227 : (preflight b227 || distinguishes emptyRows b227 || distinguishes emptyOnes b227) = true := by simp only [hc227, Bool.true_or]

def b228 : Bucket := ([307, 91, 139], [[6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem hc228 : preflight b228 = true := by decide +kernel

private theorem pass228 : (preflight b228 || distinguishes emptyRows b228 || distinguishes emptyOnes b228) = true := by simp only [hc228, Bool.true_or]

def b229 : Bucket := ([307, 93, 139], [[6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem hc229 : preflight b229 = true := by decide +kernel

private theorem pass229 : (preflight b229 || distinguishes emptyRows b229 || distinguishes emptyOnes b229) = true := by simp only [hc229, Bool.true_or]

def b230 : Bucket := ([308, 92, 140], [[7, 3, 3, 2, 2, 1, 1], [7, 5, 3, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem hc230 : preflight b230 = true := by decide +kernel

private theorem pass230 : (preflight b230 || distinguishes emptyRows b230 || distinguishes emptyOnes b230) = true := by simp only [hc230, Bool.true_or]

def b231 : Bucket := ([310, 94, 144], [[7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem hc231 : preflight b231 = true := by decide +kernel

private theorem pass231 : (preflight b231 || distinguishes emptyRows b231 || distinguishes emptyOnes b231) = true := by simp only [hc231, Bool.true_or]

def b232 : Bucket := ([313, 89, 135], [[6, 4, 4, 2, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem hc232 : preflight b232 = true := by decide +kernel

private theorem pass232 : (preflight b232 || distinguishes emptyRows b232 || distinguishes emptyOnes b232) = true := by simp only [hc232, Bool.true_or]

def b233 : Bucket := ([313, 92, 141], [[6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem hc233 : preflight b233 = true := by decide +kernel

private theorem pass233 : (preflight b233 || distinguishes emptyRows b233 || distinguishes emptyOnes b233) = true := by simp only [hc233, Bool.true_or]

def b234 : Bucket := ([314, 88, 131], [[6, 5, 3, 2, 2, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem hc234 : preflight b234 = true := by decide +kernel

private theorem pass234 : (preflight b234 || distinguishes emptyRows b234 || distinguishes emptyOnes b234) = true := by simp only [hc234, Bool.true_or]

def b235 : Bucket := ([314, 89, 134], [[5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem hc235 : preflight b235 = true := by decide +kernel

private theorem pass235 : (preflight b235 || distinguishes emptyRows b235 || distinguishes emptyOnes b235) = true := by simp only [hc235, Bool.true_or]

def b236 : Bucket := ([314, 89, 136], [[6, 4, 3, 3, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem hc236 : preflight b236 = true := by decide +kernel

private theorem pass236 : (preflight b236 || distinguishes emptyRows b236 || distinguishes emptyOnes b236) = true := by simp only [hc236, Bool.true_or]

def b237 : Bucket := ([320, 93, 144], [[7, 4, 2, 2, 2, 1, 1], [7, 5, 2, 2, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem hc237 : preflight b237 = true := by decide +kernel

private theorem pass237 : (preflight b237 || distinguishes emptyRows b237 || distinguishes emptyOnes b237) = true := by simp only [hc237, Bool.true_or]

def b238 : Bucket := ([327, 95, 149], [[7, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem hc238 : preflight b238 = true := by decide +kernel

private theorem pass238 : (preflight b238 || distinguishes emptyRows b238 || distinguishes emptyOnes b238) = true := by simp only [hc238, Bool.true_or]

def b239 : Bucket := ([334, 91, 142], [[6, 5, 3, 2, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem hc239 : preflight b239 = true := by decide +kernel

private theorem pass239 : (preflight b239 || distinguishes emptyRows b239 || distinguishes emptyOnes b239) = true := by simp only [hc239, Bool.true_or]

def b240 : Bucket := ([342, 93, 148], [[6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem hc240 : preflight b240 = true := by decide +kernel

private theorem pass240 : (preflight b240 || distinguishes emptyRows b240 || distinguishes emptyOnes b240) = true := by simp only [hc240, Bool.true_or]

def b241 : Bucket := ([343, 91, 145], [[6, 4, 3, 2, 2, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem hc241 : preflight b241 = true := by decide +kernel

private theorem pass241 : (preflight b241 || distinguishes emptyRows b241 || distinguishes emptyOnes b241) = true := by simp only [hc241, Bool.true_or]

def b242 : Bucket := ([356, 94, 154], [[7, 4, 3, 2, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem hc242 : preflight b242 = true := by decide +kernel

private theorem pass242 : (preflight b242 || distinguishes emptyRows b242 || distinguishes emptyOnes b242) = true := by simp only [hc242, Bool.true_or]

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 19).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => preflight g || distinguishes emptyRows g || distinguishes emptyOnes g) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 19) (he : E.card = 19)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 19 (fun D E => exact_bucket_sound 19 table (narrow_covers_from_rows cover)
    (keys_sorted sorted) (fun g hg w hw =>
      (numericShortKey_eq w).symm.trans
        (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.NumericCompact19

#print axioms AllDiagrams.NumericCompact19.no_collision
