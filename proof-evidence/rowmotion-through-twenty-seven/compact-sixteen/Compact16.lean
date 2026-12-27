import CompactRows

namespace AllDiagrams.Compact16

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([17, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (shortKey w = b0.1)) = true := by decide +kernel

private theorem hc0 : preflight b0 = true := by decide +kernel

private theorem pass0 : (preflight b0 || distinguishes emptyRows b0 || distinguishes emptyOnes b0) = true := by simp only [hc0, Bool.true_or]

def b1 : Bucket := ([31, 14, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (shortKey w = b1.1)) = true := by decide +kernel

private theorem hc1 : preflight b1 = true := by decide +kernel

private theorem pass1 : (preflight b1 || distinguishes emptyRows b1 || distinguishes emptyOnes b1) = true := by simp only [hc1, Bool.true_or]

def b2 : Bucket := ([42, 25, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (shortKey w = b2.1)) = true := by decide +kernel

private theorem hc2 : preflight b2 = true := by decide +kernel

private theorem pass2 : (preflight b2 || distinguishes emptyRows b2 || distinguishes emptyOnes b2) = true := by simp only [hc2, Bool.true_or]

def b3 : Bucket := ([43, 26, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (shortKey w = b3.1)) = true := by decide +kernel

private theorem hc3 : preflight b3 = true := by decide +kernel

private theorem pass3 : (preflight b3 || distinguishes emptyRows b3 || distinguishes emptyOnes b3) = true := by simp only [hc3, Bool.true_or]

def b4 : Bucket := ([45, 28, 0], [[2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4 : b4.2.all (fun w => decide (shortKey w = b4.1)) = true := by decide +kernel

private theorem hc4 : preflight b4 = true := by decide +kernel

private theorem pass4 : (preflight b4 || distinguishes emptyRows b4 || distinguishes emptyOnes b4) = true := by simp only [hc4, Bool.true_or]

def b5 : Bucket := ([50, 33, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (shortKey w = b5.1)) = true := by decide +kernel

private theorem hc5 : preflight b5 = true := by decide +kernel

private theorem pass5 : (preflight b5 || distinguishes emptyRows b5 || distinguishes emptyOnes b5) = true := by simp only [hc5, Bool.true_or]

def b6 : Bucket := ([52, 35, 0], [[2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6 : b6.2.all (fun w => decide (shortKey w = b6.1)) = true := by decide +kernel

private theorem hc6 : preflight b6 = true := by decide +kernel

private theorem pass6 : (preflight b6 || distinguishes emptyRows b6 || distinguishes emptyOnes b6) = true := by simp only [hc6, Bool.true_or]

def b7 : Bucket := ([53, 36, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (shortKey w = b7.1)) = true := by decide +kernel

private theorem hc7 : preflight b7 = true := by decide +kernel

private theorem pass7 : (preflight b7 || distinguishes emptyRows b7 || distinguishes emptyOnes b7) = true := by simp only [hc7, Bool.true_or]

def b8 : Bucket := ([55, 38, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (shortKey w = b8.1)) = true := by decide +kernel

private theorem hc8 : preflight b8 = true := by decide +kernel

private theorem pass8 : (preflight b8 || distinguishes emptyRows b8 || distinguishes emptyOnes b8) = true := by simp only [hc8, Bool.true_or]

def b9 : Bucket := ([56, 39, 0], [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (shortKey w = b9.1)) = true := by decide +kernel

private theorem hc9 : preflight b9 = true := by decide +kernel

private theorem pass9 : (preflight b9 || distinguishes emptyRows b9 || distinguishes emptyOnes b9) = true := by simp only [hc9, Bool.true_or]

def b10 : Bucket := ([57, 40, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (shortKey w = b10.1)) = true := by decide +kernel

private theorem hc10 : preflight b10 = true := by decide +kernel

private theorem pass10 : (preflight b10 || distinguishes emptyRows b10 || distinguishes emptyOnes b10) = true := by simp only [hc10, Bool.true_or]

def b11 : Bucket := ([61, 44, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (shortKey w = b11.1)) = true := by decide +kernel

private theorem hc11 : preflight b11 = true := by decide +kernel

private theorem pass11 : (preflight b11 || distinguishes emptyRows b11 || distinguishes emptyOnes b11) = true := by simp only [hc11, Bool.true_or]

def b12 : Bucket := ([64, 36, 11], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (shortKey w = b12.1)) = true := by decide +kernel

private theorem hc12 : preflight b12 = true := by decide +kernel

private theorem pass12 : (preflight b12 || distinguishes emptyRows b12 || distinguishes emptyOnes b12) = true := by simp only [hc12, Bool.true_or]

def b13 : Bucket := ([67, 50, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs13 : b13.2.all (fun w => decide (shortKey w = b13.1)) = true := by decide +kernel

private theorem hc13 : preflight b13 = true := by decide +kernel

private theorem pass13 : (preflight b13 || distinguishes emptyRows b13 || distinguishes emptyOnes b13) = true := by simp only [hc13, Bool.true_or]

def b14 : Bucket := ([70, 36, 16], [[4, 4, 4, 4]])

private theorem hs14 : b14.2.all (fun w => decide (shortKey w = b14.1)) = true := by decide +kernel

private theorem hc14 : preflight b14 = true := by decide +kernel

private theorem pass14 : (preflight b14 || distinguishes emptyRows b14 || distinguishes emptyOnes b14) = true := by simp only [hc14, Bool.true_or]

def b15 : Bucket := ([70, 43, 10], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (shortKey w = b15.1)) = true := by decide +kernel

private theorem hc15 : preflight b15 = true := by decide +kernel

private theorem pass15 : (preflight b15 || distinguishes emptyRows b15 || distinguishes emptyOnes b15) = true := by simp only [hc15, Bool.true_or]

def b16 : Bucket := ([71, 54, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (shortKey w = b16.1)) = true := by decide +kernel

private theorem hc16 : preflight b16 = true := by decide +kernel

private theorem pass16 : (preflight b16 || distinguishes emptyRows b16 || distinguishes emptyOnes b16) = true := by simp only [hc16, Bool.true_or]

def b17 : Bucket := ([73, 56, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (shortKey w = b17.1)) = true := by decide +kernel

private theorem hc17 : preflight b17 = true := by decide +kernel

private theorem pass17 : (preflight b17 || distinguishes emptyRows b17 || distinguishes emptyOnes b17) = true := by simp only [hc17, Bool.true_or]

def b18 : Bucket := ([77, 40, 20], [[3, 3, 3, 3, 3, 1]])

private theorem hs18 : b18.2.all (fun w => decide (shortKey w = b18.1)) = true := by decide +kernel

private theorem hc18 : preflight b18 = true := by decide +kernel

private theorem pass18 : (preflight b18 || distinguishes emptyRows b18 || distinguishes emptyOnes b18) = true := by simp only [hc18, Bool.true_or]

def b19 : Bucket := ([79, 41, 21], [[3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs19 : b19.2.all (fun w => decide (shortKey w = b19.1)) = true := by decide +kernel

private theorem hc19 : preflight b19 = true := by decide +kernel

private theorem pass19 : (preflight b19 || distinguishes emptyRows b19 || distinguishes emptyOnes b19) = true := by simp only [hc19, Bool.true_or]

def b20 : Bucket := ([79, 43, 19], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (shortKey w = b20.1)) = true := by decide +kernel

private theorem hc20 : preflight b20 = true := by decide +kernel

private theorem pass20 : (preflight b20 || distinguishes emptyRows b20 || distinguishes emptyOnes b20) = true := by simp only [hc20, Bool.true_or]

def b21 : Bucket := ([80, 43, 20], [[3, 3, 3, 3, 2, 2]])

private theorem hs21 : b21.2.all (fun w => decide (shortKey w = b21.1)) = true := by decide +kernel

private theorem hc21 : preflight b21 = true := by decide +kernel

private theorem pass21 : (preflight b21 || distinguishes emptyRows b21 || distinguishes emptyOnes b21) = true := by simp only [hc21, Bool.true_or]

def b22 : Bucket := ([82, 45, 20], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs22 : b22.2.all (fun w => decide (shortKey w = b22.1)) = true := by decide +kernel

private theorem hc22 : preflight b22 = true := by decide +kernel

private theorem pass22 : (preflight b22 || distinguishes emptyRows b22 || distinguishes emptyOnes b22) = true := by simp only [hc22, Bool.true_or]

def b23 : Bucket := ([85, 43, 25], [[3, 3, 2, 2, 2, 2, 2]])

private theorem hs23 : b23.2.all (fun w => decide (shortKey w = b23.1)) = true := by decide +kernel

private theorem hc23 : preflight b23 = true := by decide +kernel

private theorem pass23 : (preflight b23 || distinguishes emptyRows b23 || distinguishes emptyOnes b23) = true := by simp only [hc23, Bool.true_or]

def b24 : Bucket := ([88, 46, 25], [[3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (shortKey w = b24.1)) = true := by decide +kernel

private theorem hc24 : preflight b24 = true := by decide +kernel

private theorem pass24 : (preflight b24 || distinguishes emptyRows b24 || distinguishes emptyOnes b24) = true := by simp only [hc24, Bool.true_or]

def b25 : Bucket := ([88, 47, 24], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (shortKey w = b25.1)) = true := by decide +kernel

private theorem hc25 : preflight b25 = true := by decide +kernel

private theorem pass25 : (preflight b25 || distinguishes emptyRows b25 || distinguishes emptyOnes b25) = true := by simp only [hc25, Bool.true_or]

def b26 : Bucket := ([90, 51, 22], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (shortKey w = b26.1)) = true := by decide +kernel

private theorem hc26 : preflight b26 = true := by decide +kernel

private theorem pass26 : (preflight b26 || distinguishes emptyRows b26 || distinguishes emptyOnes b26) = true := by simp only [hc26, Bool.true_or]

def b27 : Bucket := ([91, 42, 28], [[4, 3, 3, 3, 3]])

private theorem hs27 : b27.2.all (fun w => decide (shortKey w = b27.1)) = true := by decide +kernel

private theorem hc27 : preflight b27 = true := by decide +kernel

private theorem pass27 : (preflight b27 || distinguishes emptyRows b27 || distinguishes emptyOnes b27) = true := by simp only [hc27, Bool.true_or]

def b28 : Bucket := ([91, 48, 26], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs28 : b28.2.all (fun w => decide (shortKey w = b28.1)) = true := by decide +kernel

private theorem hc28 : preflight b28 = true := by decide +kernel

private theorem pass28 : (preflight b28 || distinguishes emptyRows b28 || distinguishes emptyOnes b28) = true := by simp only [hc28, Bool.true_or]

def b29 : Bucket := ([91, 49, 25], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs29 : b29.2.all (fun w => decide (shortKey w = b29.1)) = true := by decide +kernel

private theorem hc29 : preflight b29 = true := by decide +kernel

private theorem pass29 : (preflight b29 || distinguishes emptyRows b29 || distinguishes emptyOnes b29) = true := by simp only [hc29, Bool.true_or]

def b30 : Bucket := ([92, 45, 30], [[4, 2, 2, 2, 2, 2, 2]])

private theorem hs30 : b30.2.all (fun w => decide (shortKey w = b30.1)) = true := by decide +kernel

private theorem hc30 : preflight b30 = true := by decide +kernel

private theorem pass30 : (preflight b30 || distinguishes emptyRows b30 || distinguishes emptyOnes b30) = true := by simp only [hc30, Bool.true_or]

def b31 : Bucket := ([95, 48, 30], [[3, 3, 3, 3, 2, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (shortKey w = b31.1)) = true := by decide +kernel

private theorem hc31 : preflight b31 = true := by decide +kernel

private theorem pass31 : (preflight b31 || distinguishes emptyRows b31 || distinguishes emptyOnes b31) = true := by simp only [hc31, Bool.true_or]

def b32 : Bucket := ([95, 50, 28], [[3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs32 : b32.2.all (fun w => decide (shortKey w = b32.1)) = true := by decide +kernel

private theorem hc32 : preflight b32 = true := by decide +kernel

private theorem pass32 : (preflight b32 || distinguishes emptyRows b32 || distinguishes emptyOnes b32) = true := by simp only [hc32, Bool.true_or]

def b33 : Bucket := ([95, 51, 27], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (shortKey w = b33.1)) = true := by decide +kernel

private theorem hc33 : preflight b33 = true := by decide +kernel

private theorem pass33 : (preflight b33 || distinguishes emptyRows b33 || distinguishes emptyOnes b33) = true := by simp only [hc33, Bool.true_or]

def b34 : Bucket := ([95, 54, 24], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs34 : b34.2.all (fun w => decide (shortKey w = b34.1)) = true := by decide +kernel

private theorem hc34 : preflight b34 = true := by decide +kernel

private theorem pass34 : (preflight b34 || distinguishes emptyRows b34 || distinguishes emptyOnes b34) = true := by simp only [hc34, Bool.true_or]

def b35 : Bucket := ([96, 48, 31], [[3, 3, 3, 2, 2, 2, 1]])

private theorem hs35 : b35.2.all (fun w => decide (shortKey w = b35.1)) = true := by decide +kernel

private theorem hc35 : preflight b35 = true := by decide +kernel

private theorem pass35 : (preflight b35 || distinguishes emptyRows b35 || distinguishes emptyOnes b35) = true := by simp only [hc35, Bool.true_or]

def b36 : Bucket := ([96, 52, 27], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (shortKey w = b36.1)) = true := by decide +kernel

private theorem hc36 : preflight b36 = true := by decide +kernel

private theorem pass36 : (preflight b36 || distinguishes emptyRows b36 || distinguishes emptyOnes b36) = true := by simp only [hc36, Bool.true_or]

def b37 : Bucket := ([100, 49, 34], [[3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (shortKey w = b37.1)) = true := by decide +kernel

private theorem hc37 : preflight b37 = true := by decide +kernel

private theorem pass37 : (preflight b37 || distinguishes emptyRows b37 || distinguishes emptyOnes b37) = true := by simp only [hc37, Bool.true_or]

def b38 : Bucket := ([102, 51, 34], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (shortKey w = b38.1)) = true := by decide +kernel

private theorem hc38 : preflight b38 = true := by decide +kernel

private theorem pass38 : (preflight b38 || distinguishes emptyRows b38 || distinguishes emptyOnes b38) = true := by simp only [hc38, Bool.true_or]

def b39 : Bucket := ([103, 47, 34], [[4, 4, 4, 3, 1]])

private theorem hs39 : b39.2.all (fun w => decide (shortKey w = b39.1)) = true := by decide +kernel

private theorem hc39 : preflight b39 = true := by decide +kernel

private theorem pass39 : (preflight b39 || distinguishes emptyRows b39 || distinguishes emptyOnes b39) = true := by simp only [hc39, Bool.true_or]

def b40 : Bucket := ([103, 52, 34], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs40 : b40.2.all (fun w => decide (shortKey w = b40.1)) = true := by decide +kernel

private theorem hc40 : preflight b40 = true := by decide +kernel

private theorem pass40 : (preflight b40 || distinguishes emptyRows b40 || distinguishes emptyOnes b40) = true := by simp only [hc40, Bool.true_or]

def b41 : Bucket := ([104, 53, 34], [[3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (shortKey w = b41.1)) = true := by decide +kernel

private theorem hc41 : preflight b41 = true := by decide +kernel

private theorem pass41 : (preflight b41 || distinguishes emptyRows b41 || distinguishes emptyOnes b41) = true := by simp only [hc41, Bool.true_or]

def b42 : Bucket := ([105, 49, 34], [[4, 4, 4, 2, 2]])

private theorem hs42 : b42.2.all (fun w => decide (shortKey w = b42.1)) = true := by decide +kernel

private theorem hc42 : preflight b42 = true := by decide +kernel

private theorem pass42 : (preflight b42 || distinguishes emptyRows b42 || distinguishes emptyOnes b42) = true := by simp only [hc42, Bool.true_or]

def b43 : Bucket := ([106, 52, 37], [[3, 3, 2, 2, 2, 1, 1, 1, 1], [3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs43 : b43.2.all (fun w => decide (shortKey w = b43.1)) = true := by decide +kernel

private theorem hc43 : distinguishes emptyOnes b43 = true := by decide +kernel

private theorem pass43 : (preflight b43 || distinguishes emptyRows b43 || distinguishes emptyOnes b43) = true := by rw [hc43, Bool.or_true]

def b44 : Bucket := ([106, 57, 32], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs44 : b44.2.all (fun w => decide (shortKey w = b44.1)) = true := by decide +kernel

private theorem hc44 : preflight b44 = true := by decide +kernel

private theorem pass44 : (preflight b44 || distinguishes emptyRows b44 || distinguishes emptyOnes b44) = true := by simp only [hc44, Bool.true_or]

def b45 : Bucket := ([108, 49, 37], [[4, 4, 3, 3, 2]])

private theorem hs45 : b45.2.all (fun w => decide (shortKey w = b45.1)) = true := by decide +kernel

private theorem hc45 : preflight b45 = true := by decide +kernel

private theorem pass45 : (preflight b45 || distinguishes emptyRows b45 || distinguishes emptyOnes b45) = true := by simp only [hc45, Bool.true_or]

def b46 : Bucket := ([108, 51, 40], [[4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs46 : b46.2.all (fun w => decide (shortKey w = b46.1)) = true := by decide +kernel

private theorem hc46 : preflight b46 = true := by decide +kernel

private theorem pass46 : (preflight b46 || distinguishes emptyRows b46 || distinguishes emptyOnes b46) = true := by simp only [hc46, Bool.true_or]

def b47 : Bucket := ([111, 58, 36], [[5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (shortKey w = b47.1)) = true := by decide +kernel

private theorem hc47 : preflight b47 = true := by decide +kernel

private theorem pass47 : (preflight b47 || distinguishes emptyRows b47 || distinguishes emptyOnes b47) = true := by simp only [hc47, Bool.true_or]

def b48 : Bucket := ([112, 55, 40], [[6, 2, 2, 2, 2, 2], [6, 6, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (shortKey w = b48.1)) = true := by decide +kernel

private theorem hc48 : preflight b48 = true := by decide +kernel

private theorem pass48 : (preflight b48 || distinguishes emptyRows b48 || distinguishes emptyOnes b48) = true := by simp only [hc48, Bool.true_or]

def b49 : Bucket := ([112, 60, 35], [[7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (shortKey w = b49.1)) = true := by decide +kernel

private theorem hc49 : preflight b49 = true := by decide +kernel

private theorem pass49 : (preflight b49 || distinguishes emptyRows b49 || distinguishes emptyOnes b49) = true := by simp only [hc49, Bool.true_or]

def b50 : Bucket := ([113, 54, 42], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (shortKey w = b50.1)) = true := by decide +kernel

private theorem hc50 : preflight b50 = true := by decide +kernel

private theorem pass50 : (preflight b50 || distinguishes emptyRows b50 || distinguishes emptyOnes b50) = true := by simp only [hc50, Bool.true_or]

def b51 : Bucket := ([114, 57, 40], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (shortKey w = b51.1)) = true := by decide +kernel

private theorem hc51 : preflight b51 = true := by decide +kernel

private theorem pass51 : (preflight b51 || distinguishes emptyRows b51 || distinguishes emptyOnes b51) = true := by simp only [hc51, Bool.true_or]

def b52 : Bucket := ([114, 61, 36], [[8, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (shortKey w = b52.1)) = true := by decide +kernel

private theorem hc52 : preflight b52 = true := by decide +kernel

private theorem pass52 : (preflight b52 || distinguishes emptyRows b52 || distinguishes emptyOnes b52) = true := by simp only [hc52, Bool.true_or]

def b53 : Bucket := ([115, 52, 40], [[4, 4, 2, 2, 2, 2]])

private theorem hs53 : b53.2.all (fun w => decide (shortKey w = b53.1)) = true := by decide +kernel

private theorem hc53 : preflight b53 = true := by decide +kernel

private theorem pass53 : (preflight b53 || distinguishes emptyRows b53 || distinguishes emptyOnes b53) = true := by simp only [hc53, Bool.true_or]

def b54 : Bucket := ([115, 54, 40], [[4, 4, 4, 1, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (shortKey w = b54.1)) = true := by decide +kernel

private theorem hc54 : preflight b54 = true := by decide +kernel

private theorem pass54 : (preflight b54 || distinguishes emptyRows b54 || distinguishes emptyOnes b54) = true := by simp only [hc54, Bool.true_or]

def b55 : Bucket := ([115, 54, 44], [[4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (shortKey w = b55.1)) = true := by decide +kernel

private theorem hc55 : preflight b55 = true := by decide +kernel

private theorem pass55 : (preflight b55 || distinguishes emptyRows b55 || distinguishes emptyOnes b55) = true := by simp only [hc55, Bool.true_or]

def b56 : Bucket := ([116, 54, 45], [[5, 2, 2, 2, 2, 2, 1]])

private theorem hs56 : b56.2.all (fun w => decide (shortKey w = b56.1)) = true := by decide +kernel

private theorem hc56 : preflight b56 = true := by decide +kernel

private theorem pass56 : (preflight b56 || distinguishes emptyRows b56 || distinguishes emptyOnes b56) = true := by simp only [hc56, Bool.true_or]

def b57 : Bucket := ([118, 59, 42], [[5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (shortKey w = b57.1)) = true := by decide +kernel

private theorem hc57 : preflight b57 = true := by decide +kernel

private theorem pass57 : (preflight b57 || distinguishes emptyRows b57 || distinguishes emptyOnes b57) = true := by simp only [hc57, Bool.true_or]

def b58 : Bucket := ([119, 57, 45], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (shortKey w = b58.1)) = true := by decide +kernel

private theorem hc58 : preflight b58 = true := by decide +kernel

private theorem pass58 : (preflight b58 || distinguishes emptyRows b58 || distinguishes emptyOnes b58) = true := by simp only [hc58, Bool.true_or]

def b59 : Bucket := ([120, 51, 43], [[4, 3, 3, 2, 2, 2]])

private theorem hs59 : b59.2.all (fun w => decide (shortKey w = b59.1)) = true := by decide +kernel

private theorem hc59 : preflight b59 = true := by decide +kernel

private theorem pass59 : (preflight b59 || distinguishes emptyRows b59 || distinguishes emptyOnes b59) = true := by simp only [hc59, Bool.true_or]

def b60 : Bucket := ([123, 51, 45], [[4, 3, 3, 3, 2, 1]])

private theorem hs60 : b60.2.all (fun w => decide (shortKey w = b60.1)) = true := by decide +kernel

private theorem hc60 : preflight b60 = true := by decide +kernel

private theorem pass60 : (preflight b60 || distinguishes emptyRows b60 || distinguishes emptyOnes b60) = true := by simp only [hc60, Bool.true_or]

def b61 : Bucket := ([123, 52, 46], [[5, 3, 3, 3, 2], [5, 5, 4, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (shortKey w = b61.1)) = true := by decide +kernel

private theorem hc61 : preflight b61 = true := by decide +kernel

private theorem pass61 : (preflight b61 || distinguishes emptyRows b61 || distinguishes emptyOnes b61) = true := by simp only [hc61, Bool.true_or]

def b62 : Bucket := ([125, 53, 46], [[4, 4, 4, 2, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (shortKey w = b62.1)) = true := by decide +kernel

private theorem hc62 : preflight b62 = true := by decide +kernel

private theorem pass62 : (preflight b62 || distinguishes emptyRows b62 || distinguishes emptyOnes b62) = true := by simp only [hc62, Bool.true_or]

def b63 : Bucket := ([126, 55, 45], [[5, 5, 2, 2, 2]])

private theorem hs63 : b63.2.all (fun w => decide (shortKey w = b63.1)) = true := by decide +kernel

private theorem hc63 : preflight b63 = true := by decide +kernel

private theorem pass63 : (preflight b63 || distinguishes emptyRows b63 || distinguishes emptyOnes b63) = true := by simp only [hc63, Bool.true_or]

def b64 : Bucket := ([126, 56, 46], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (shortKey w = b64.1)) = true := by decide +kernel

private theorem hc64 : preflight b64 = true := by decide +kernel

private theorem pass64 : (preflight b64 || distinguishes emptyRows b64 || distinguishes emptyOnes b64) = true := by simp only [hc64, Bool.true_or]

def b65 : Bucket := ([126, 57, 46], [[4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (shortKey w = b65.1)) = true := by decide +kernel

private theorem hc65 : preflight b65 = true := by decide +kernel

private theorem pass65 : (preflight b65 || distinguishes emptyRows b65 || distinguishes emptyOnes b65) = true := by simp only [hc65, Bool.true_or]

def b66 : Bucket := ([127, 53, 48], [[4, 4, 3, 3, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (shortKey w = b66.1)) = true := by decide +kernel

private theorem hc66 : preflight b66 = true := by decide +kernel

private theorem pass66 : (preflight b66 || distinguishes emptyRows b66 || distinguishes emptyOnes b66) = true := by simp only [hc66, Bool.true_or]

def b67 : Bucket := ([127, 58, 46], [[4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs67 : b67.2.all (fun w => decide (shortKey w = b67.1)) = true := by decide +kernel

private theorem hc67 : preflight b67 = true := by decide +kernel

private theorem pass67 : (preflight b67 || distinguishes emptyRows b67 || distinguishes emptyOnes b67) = true := by simp only [hc67, Bool.true_or]

def b68 : Bucket := ([127, 60, 50], [[6, 5, 1, 1, 1, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (shortKey w = b68.1)) = true := by decide +kernel

private theorem hc68 : preflight b68 = true := by decide +kernel

private theorem pass68 : (preflight b68 || distinguishes emptyRows b68 || distinguishes emptyOnes b68) = true := by simp only [hc68, Bool.true_or]

def b69 : Bucket := ([127, 61, 49], [[6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (shortKey w = b69.1)) = true := by decide +kernel

private theorem hc69 : preflight b69 = true := by decide +kernel

private theorem pass69 : (preflight b69 || distinguishes emptyRows b69 || distinguishes emptyOnes b69) = true := by simp only [hc69, Bool.true_or]

def b70 : Bucket := ([129, 53, 49], [[4, 3, 2, 2, 2, 2, 1]])

private theorem hs70 : b70.2.all (fun w => decide (shortKey w = b70.1)) = true := by decide +kernel

private theorem hc70 : preflight b70 = true := by decide +kernel

private theorem pass70 : (preflight b70 || distinguishes emptyRows b70 || distinguishes emptyOnes b70) = true := by simp only [hc70, Bool.true_or]

def b71 : Bucket := ([129, 58, 49], [[4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (shortKey w = b71.1)) = true := by decide +kernel

private theorem hc71 : preflight b71 = true := by decide +kernel

private theorem pass71 : (preflight b71 || distinguishes emptyRows b71 || distinguishes emptyOnes b71) = true := by simp only [hc71, Bool.true_or]

def b72 : Bucket := ([129, 58, 54], [[5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (shortKey w = b72.1)) = true := by decide +kernel

private theorem hc72 : preflight b72 = true := by decide +kernel

private theorem pass72 : (preflight b72 || distinguishes emptyRows b72 || distinguishes emptyOnes b72) = true := by simp only [hc72, Bool.true_or]

def b73 : Bucket := ([130, 54, 49], [[4, 3, 3, 3, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (shortKey w = b73.1)) = true := by decide +kernel

private theorem hc73 : preflight b73 = true := by decide +kernel

private theorem pass73 : (preflight b73 || distinguishes emptyRows b73 || distinguishes emptyOnes b73) = true := by simp only [hc73, Bool.true_or]

def b74 : Bucket := ([130, 59, 54], [[5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (shortKey w = b74.1)) = true := by decide +kernel

private theorem hc74 : preflight b74 = true := by decide +kernel

private theorem pass74 : (preflight b74 || distinguishes emptyRows b74 || distinguishes emptyOnes b74) = true := by simp only [hc74, Bool.true_or]

def b75 : Bucket := ([130, 61, 52], [[6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (shortKey w = b75.1)) = true := by decide +kernel

private theorem hc75 : preflight b75 = true := by decide +kernel

private theorem pass75 : (preflight b75 || distinguishes emptyRows b75 || distinguishes emptyOnes b75) = true := by simp only [hc75, Bool.true_or]

def b76 : Bucket := ([133, 60, 56], [[6, 2, 2, 2, 2, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (shortKey w = b76.1)) = true := by decide +kernel

private theorem hc76 : preflight b76 = true := by decide +kernel

private theorem pass76 : (preflight b76 || distinguishes emptyRows b76 || distinguishes emptyOnes b76) = true := by simp only [hc76, Bool.true_or]

def b77 : Bucket := ([133, 62, 54], [[6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (shortKey w = b77.1)) = true := by decide +kernel

private theorem hc77 : preflight b77 = true := by decide +kernel

private theorem pass77 : (preflight b77 || distinguishes emptyRows b77 || distinguishes emptyOnes b77) = true := by simp only [hc77, Bool.true_or]

def b78 : Bucket := ([134, 63, 54], [[7, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (shortKey w = b78.1)) = true := by decide +kernel

private theorem hc78 : preflight b78 = true := by decide +kernel

private theorem pass78 : (preflight b78 || distinguishes emptyRows b78 || distinguishes emptyOnes b78) = true := by simp only [hc78, Bool.true_or]

def b79 : Bucket := ([135, 63, 55], [[7, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (shortKey w = b79.1)) = true := by decide +kernel

private theorem hc79 : preflight b79 = true := by decide +kernel

private theorem pass79 : (preflight b79 || distinguishes emptyRows b79 || distinguishes emptyOnes b79) = true := by simp only [hc79, Bool.true_or]

def b80 : Bucket := ([136, 55, 52], [[4, 4, 3, 2, 2, 1], [5, 3, 2, 2, 2, 2]])

private theorem hs80 : b80.2.all (fun w => decide (shortKey w = b80.1)) = true := by decide +kernel

private theorem hc80 : distinguishes emptyRows b80 = true := by decide +kernel

private theorem pass80 : (preflight b80 || distinguishes emptyRows b80 || distinguishes emptyOnes b80) = true := by simp only [hc80, Bool.or_true, Bool.true_or]

def b81 : Bucket := ([137, 57, 54], [[4, 4, 2, 2, 2, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (shortKey w = b81.1)) = true := by decide +kernel

private theorem hc81 : preflight b81 = true := by decide +kernel

private theorem pass81 : (preflight b81 || distinguishes emptyRows b81 || distinguishes emptyOnes b81) = true := by simp only [hc81, Bool.true_or]

def b82 : Bucket := ([139, 62, 60], [[6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (shortKey w = b82.1)) = true := by decide +kernel

private theorem hc82 : preflight b82 = true := by decide +kernel

private theorem pass82 : (preflight b82 || distinguishes emptyRows b82 || distinguishes emptyOnes b82) = true := by simp only [hc82, Bool.true_or]

def b83 : Bucket := ([140, 56, 55], [[5, 4, 4, 1, 1, 1]])

private theorem hs83 : b83.2.all (fun w => decide (shortKey w = b83.1)) = true := by decide +kernel

private theorem hc83 : preflight b83 = true := by decide +kernel

private theorem pass83 : (preflight b83 || distinguishes emptyRows b83 || distinguishes emptyOnes b83) = true := by simp only [hc83, Bool.true_or]

def b84 : Bucket := ([140, 63, 60], [[7, 2, 2, 2, 1, 1, 1], [7, 4, 1, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (shortKey w = b84.1)) = true := by decide +kernel

private theorem hc84 : preflight b84 = true := by decide +kernel

private theorem pass84 : (preflight b84 || distinguishes emptyRows b84 || distinguishes emptyOnes b84) = true := by simp only [hc84, Bool.true_or]

def b85 : Bucket := ([141, 59, 56], [[4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (shortKey w = b85.1)) = true := by decide +kernel

private theorem hc85 : preflight b85 = true := by decide +kernel

private theorem pass85 : (preflight b85 || distinguishes emptyRows b85 || distinguishes emptyOnes b85) = true := by simp only [hc85, Bool.true_or]

def b86 : Bucket := ([142, 54, 54], [[5, 4, 3, 3, 1], [5, 4, 4, 2, 1]])

private theorem hs86 : b86.2.all (fun w => decide (shortKey w = b86.1)) = true := by decide +kernel

private theorem hc86 : preflight b86 = true := by decide +kernel

private theorem pass86 : (preflight b86 || distinguishes emptyRows b86 || distinguishes emptyOnes b86) = true := by simp only [hc86, Bool.true_or]

def b87 : Bucket := ([142, 58, 56], [[4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (shortKey w = b87.1)) = true := by decide +kernel

private theorem hc87 : preflight b87 = true := by decide +kernel

private theorem pass87 : (preflight b87 || distinguishes emptyRows b87 || distinguishes emptyOnes b87) = true := by simp only [hc87, Bool.true_or]

def b88 : Bucket := ([143, 56, 56], [[4, 3, 3, 2, 2, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (shortKey w = b88.1)) = true := by decide +kernel

private theorem hc88 : preflight b88 = true := by decide +kernel

private theorem pass88 : (preflight b88 || distinguishes emptyRows b88 || distinguishes emptyOnes b88) = true := by simp only [hc88, Bool.true_or]

def b89 : Bucket := ([143, 57, 57], [[4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (shortKey w = b89.1)) = true := by decide +kernel

private theorem hc89 : preflight b89 = true := by decide +kernel

private theorem pass89 : (preflight b89 || distinguishes emptyRows b89 || distinguishes emptyOnes b89) = true := by simp only [hc89, Bool.true_or]

def b90 : Bucket := ([145, 56, 58], [[5, 3, 3, 3, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (shortKey w = b90.1)) = true := by decide +kernel

private theorem hc90 : preflight b90 = true := by decide +kernel

private theorem pass90 : (preflight b90 || distinguishes emptyRows b90 || distinguishes emptyOnes b90) = true := by simp only [hc90, Bool.true_or]

def b91 : Bucket := ([145, 58, 57], [[4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (shortKey w = b91.1)) = true := by decide +kernel

private theorem hc91 : preflight b91 = true := by decide +kernel

private theorem pass91 : (preflight b91 || distinguishes emptyRows b91 || distinguishes emptyOnes b91) = true := by simp only [hc91, Bool.true_or]

def b92 : Bucket := ([145, 58, 58], [[5, 5, 3, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (shortKey w = b92.1)) = true := by decide +kernel

private theorem hc92 : preflight b92 = true := by decide +kernel

private theorem pass92 : (preflight b92 || distinguishes emptyRows b92 || distinguishes emptyOnes b92) = true := by simp only [hc92, Bool.true_or]

def b93 : Bucket := ([146, 56, 56], [[5, 4, 3, 2, 2], [5, 5, 3, 2, 1]])

private theorem hs93 : b93.2.all (fun w => decide (shortKey w = b93.1)) = true := by decide +kernel

private theorem hc93 : preflight b93 = true := by decide +kernel

private theorem pass93 : (preflight b93 || distinguishes emptyRows b93 || distinguishes emptyOnes b93) = true := by simp only [hc93, Bool.true_or]

def b94 : Bucket := ([146, 58, 58], [[4, 4, 3, 2, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (shortKey w = b94.1)) = true := by decide +kernel

private theorem hc94 : preflight b94 = true := by decide +kernel

private theorem pass94 : (preflight b94 || distinguishes emptyRows b94 || distinguishes emptyOnes b94) = true := by simp only [hc94, Bool.true_or]

def b95 : Bucket := ([146, 60, 57], [[5, 5, 2, 1, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (shortKey w = b95.1)) = true := by decide +kernel

private theorem hc95 : preflight b95 = true := by decide +kernel

private theorem pass95 : (preflight b95 || distinguishes emptyRows b95 || distinguishes emptyOnes b95) = true := by simp only [hc95, Bool.true_or]

def b96 : Bucket := ([150, 61, 62], [[5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (shortKey w = b96.1)) = true := by decide +kernel

private theorem hc96 : preflight b96 = true := by decide +kernel

private theorem pass96 : (preflight b96 || distinguishes emptyRows b96 || distinguishes emptyOnes b96) = true := by simp only [hc96, Bool.true_or]

def b97 : Bucket := ([151, 59, 60], [[5, 5, 2, 2, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (shortKey w = b97.1)) = true := by decide +kernel

private theorem hc97 : preflight b97 = true := by decide +kernel

private theorem pass97 : (preflight b97 || distinguishes emptyRows b97 || distinguishes emptyOnes b97) = true := by simp only [hc97, Bool.true_or]

def b98 : Bucket := ([151, 61, 61], [[5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs98 : b98.2.all (fun w => decide (shortKey w = b98.1)) = true := by decide +kernel

private theorem hc98 : preflight b98 = true := by decide +kernel

private theorem pass98 : (preflight b98 || distinguishes emptyRows b98 || distinguishes emptyOnes b98) = true := by simp only [hc98, Bool.true_or]

def b99 : Bucket := ([156, 58, 63], [[5, 3, 3, 2, 2, 1]])

private theorem hs99 : b99.2.all (fun w => decide (shortKey w = b99.1)) = true := by decide +kernel

private theorem hc99 : preflight b99 = true := by decide +kernel

private theorem pass99 : (preflight b99 || distinguishes emptyRows b99 || distinguishes emptyOnes b99) = true := by simp only [hc99, Bool.true_or]

def b100 : Bucket := ([157, 59, 63], [[5, 4, 2, 2, 2, 1]])

private theorem hs100 : b100.2.all (fun w => decide (shortKey w = b100.1)) = true := by decide +kernel

private theorem hc100 : preflight b100 = true := by decide +kernel

private theorem pass100 : (preflight b100 || distinguishes emptyRows b100 || distinguishes emptyOnes b100) = true := by simp only [hc100, Bool.true_or]

def b101 : Bucket := ([158, 62, 64], [[5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (shortKey w = b101.1)) = true := by decide +kernel

private theorem hc101 : preflight b101 = true := by decide +kernel

private theorem pass101 : (preflight b101 || distinguishes emptyRows b101 || distinguishes emptyOnes b101) = true := by simp only [hc101, Bool.true_or]

def b102 : Bucket := ([160, 61, 66], [[5, 4, 3, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (shortKey w = b102.1)) = true := by decide +kernel

private theorem hc102 : preflight b102 = true := by decide +kernel

private theorem pass102 : (preflight b102 || distinguishes emptyRows b102 || distinguishes emptyOnes b102) = true := by simp only [hc102, Bool.true_or]

def b103 : Bucket := ([162, 60, 67], [[5, 3, 2, 2, 2, 1, 1]])

private theorem hs103 : b103.2.all (fun w => decide (shortKey w = b103.1)) = true := by decide +kernel

private theorem hc103 : preflight b103 = true := by decide +kernel

private theorem pass103 : (preflight b103 || distinguishes emptyRows b103 || distinguishes emptyOnes b103) = true := by simp only [hc103, Bool.true_or]

def b104 : Bucket := ([162, 63, 70], [[6, 3, 3, 1, 1, 1, 1]])

private theorem hs104 : b104.2.all (fun w => decide (shortKey w = b104.1)) = true := by decide +kernel

private theorem hc104 : preflight b104 = true := by decide +kernel

private theorem pass104 : (preflight b104 || distinguishes emptyRows b104 || distinguishes emptyOnes b104) = true := by simp only [hc104, Bool.true_or]

def b105 : Bucket := ([163, 61, 67], [[6, 3, 2, 2, 2, 1], [6, 5, 2, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (shortKey w = b105.1)) = true := by decide +kernel

private theorem hc105 : preflight b105 = true := by decide +kernel

private theorem pass105 : (preflight b105 || distinguishes emptyRows b105 || distinguishes emptyOnes b105) = true := by simp only [hc105, Bool.true_or]

def b106 : Bucket := ([166, 64, 70], [[6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs106 : b106.2.all (fun w => decide (shortKey w = b106.1)) = true := by decide +kernel

private theorem hc106 : preflight b106 = true := by decide +kernel

private theorem pass106 : (preflight b106 || distinguishes emptyRows b106 || distinguishes emptyOnes b106) = true := by simp only [hc106, Bool.true_or]

def b107 : Bucket := ([167, 62, 70], [[5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (shortKey w = b107.1)) = true := by decide +kernel

private theorem hc107 : preflight b107 = true := by decide +kernel

private theorem pass107 : (preflight b107 || distinguishes emptyRows b107 || distinguishes emptyOnes b107) = true := by simp only [hc107, Bool.true_or]

def b108 : Bucket := ([168, 61, 70], [[5, 3, 3, 2, 1, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (shortKey w = b108.1)) = true := by decide +kernel

private theorem hc108 : preflight b108 = true := by decide +kernel

private theorem pass108 : (preflight b108 || distinguishes emptyRows b108 || distinguishes emptyOnes b108) = true := by simp only [hc108, Bool.true_or]

def b109 : Bucket := ([171, 62, 71], [[5, 4, 2, 2, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (shortKey w = b109.1)) = true := by decide +kernel

private theorem hc109 : preflight b109 = true := by decide +kernel

private theorem pass109 : (preflight b109 || distinguishes emptyRows b109 || distinguishes emptyOnes b109) = true := by simp only [hc109, Bool.true_or]

def b110 : Bucket := ([171, 65, 73], [[7, 3, 2, 1, 1, 1, 1]])

private theorem hs110 : b110.2.all (fun w => decide (shortKey w = b110.1)) = true := by decide +kernel

private theorem hc110 : preflight b110 = true := by decide +kernel

private theorem pass110 : (preflight b110 || distinguishes emptyRows b110 || distinguishes emptyOnes b110) = true := by simp only [hc110, Bool.true_or]

def b111 : Bucket := ([173, 62, 73], [[6, 3, 3, 2, 1, 1], [6, 4, 3, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (shortKey w = b111.1)) = true := by decide +kernel

private theorem hc111 : preflight b111 = true := by decide +kernel

private theorem pass111 : (preflight b111 || distinguishes emptyRows b111 || distinguishes emptyOnes b111) = true := by simp only [hc111, Bool.true_or]

def b112 : Bucket := ([174, 60, 70], [[5, 4, 3, 2, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (shortKey w = b112.1)) = true := by decide +kernel

private theorem hc112 : preflight b112 = true := by decide +kernel

private theorem pass112 : (preflight b112 || distinguishes emptyRows b112 || distinguishes emptyOnes b112) = true := by simp only [hc112, Bool.true_or]

def b113 : Bucket := ([175, 64, 74], [[6, 4, 2, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (shortKey w = b113.1)) = true := by decide +kernel

private theorem hc113 : preflight b113 = true := by decide +kernel

private theorem pass113 : (preflight b113 || distinguishes emptyRows b113 || distinguishes emptyOnes b113) = true := by simp only [hc113, Bool.true_or]

def b114 : Bucket := ([178, 64, 76], [[6, 3, 2, 2, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (shortKey w = b114.1)) = true := by decide +kernel

private theorem hc114 : preflight b114 = true := by decide +kernel

private theorem pass114 : (preflight b114 || distinguishes emptyRows b114 || distinguishes emptyOnes b114) = true := by simp only [hc114, Bool.true_or]

def b115 : Bucket := ([181, 63, 76], [[6, 4, 2, 2, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (shortKey w = b115.1)) = true := by decide +kernel

private theorem hc115 : preflight b115 = true := by decide +kernel

private theorem pass115 : (preflight b115 || distinguishes emptyRows b115 || distinguishes emptyOnes b115) = true := by simp only [hc115, Bool.true_or]

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 16).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => preflight g || distinguishes emptyRows g || distinguishes emptyOnes g) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (shortKey w = g.1))) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 16) (he : E.card = 16)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 16 (fun D E => exact_bucket_sound 16 table (narrow_covers_from_rows cover)
    (keys_sorted sorted) (fun g hg w hw =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.Compact16

#print axioms AllDiagrams.Compact16.no_collision
