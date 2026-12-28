import EmptyPairs

namespace AllDiagrams.Compact17

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

def b0 : Bucket := ([18, 0, 0], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs0 : b0.2.all (fun w => decide (shortKey w = b0.1)) = true := by decide +kernel

private theorem hc0 : preflight b0 = true := by decide +kernel

private theorem pass0 : (preflight b0 || distinguishes emptyRows b0 || distinguishes emptyOnes b0 || distinguishes emptyPairs b0) = true := by simp only [hc0, Bool.true_or]

def b1 : Bucket := ([33, 15, 0], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1 : b1.2.all (fun w => decide (shortKey w = b1.1)) = true := by decide +kernel

private theorem hc1 : preflight b1 = true := by decide +kernel

private theorem pass1 : (preflight b1 || distinguishes emptyRows b1 || distinguishes emptyOnes b1 || distinguishes emptyPairs b1) = true := by simp only [hc1, Bool.true_or]

def b2 : Bucket := ([45, 27, 0], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2 : b2.2.all (fun w => decide (shortKey w = b2.1)) = true := by decide +kernel

private theorem hc2 : preflight b2 = true := by decide +kernel

private theorem pass2 : (preflight b2 || distinguishes emptyRows b2 || distinguishes emptyOnes b2 || distinguishes emptyPairs b2) = true := by simp only [hc2, Bool.true_or]

def b3 : Bucket := ([46, 28, 0], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3 : b3.2.all (fun w => decide (shortKey w = b3.1)) = true := by decide +kernel

private theorem hc3 : preflight b3 = true := by decide +kernel

private theorem pass3 : (preflight b3 || distinguishes emptyRows b3 || distinguishes emptyOnes b3 || distinguishes emptyPairs b3) = true := by simp only [hc3, Bool.true_or]

def b4 : Bucket := ([54, 36, 0], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4 : b4.2.all (fun w => decide (shortKey w = b4.1)) = true := by decide +kernel

private theorem hc4 : distinguishes emptyRows b4 = true := by decide +kernel

private theorem pass4 : (preflight b4 || distinguishes emptyRows b4 || distinguishes emptyOnes b4 || distinguishes emptyPairs b4) = true := by simp only [hc4, Bool.or_true, Bool.true_or]

def b5 : Bucket := ([57, 39, 0], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5 : b5.2.all (fun w => decide (shortKey w = b5.1)) = true := by decide +kernel

private theorem hc5 : preflight b5 = true := by decide +kernel

private theorem pass5 : (preflight b5 || distinguishes emptyRows b5 || distinguishes emptyOnes b5 || distinguishes emptyPairs b5) = true := by simp only [hc5, Bool.true_or]

def b6 : Bucket := ([60, 42, 0], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6 : b6.2.all (fun w => decide (shortKey w = b6.1)) = true := by decide +kernel

private theorem hc6 : distinguishes emptyRows b6 = true := by decide +kernel

private theorem pass6 : (preflight b6 || distinguishes emptyRows b6 || distinguishes emptyOnes b6 || distinguishes emptyPairs b6) = true := by simp only [hc6, Bool.or_true, Bool.true_or]

def b7 : Bucket := ([63, 45, 0], [[2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (shortKey w = b7.1)) = true := by decide +kernel

private theorem hc7 : distinguishes emptyRows b7 = true := by decide +kernel

private theorem pass7 : (preflight b7 || distinguishes emptyRows b7 || distinguishes emptyOnes b7 || distinguishes emptyPairs b7) = true := by simp only [hc7, Bool.or_true, Bool.true_or]

def b8 : Bucket := ([66, 48, 0], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8 : b8.2.all (fun w => decide (shortKey w = b8.1)) = true := by decide +kernel

private theorem hc8 : preflight b8 = true := by decide +kernel

private theorem pass8 : (preflight b8 || distinguishes emptyRows b8 || distinguishes emptyOnes b8 || distinguishes emptyPairs b8) = true := by simp only [hc8, Bool.true_or]

def b9 : Bucket := ([69, 39, 12], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9 : b9.2.all (fun w => decide (shortKey w = b9.1)) = true := by decide +kernel

private theorem hc9 : preflight b9 = true := by decide +kernel

private theorem pass9 : (preflight b9 || distinguishes emptyRows b9 || distinguishes emptyOnes b9 || distinguishes emptyPairs b9) = true := by simp only [hc9, Bool.true_or]

def b10 : Bucket := ([73, 55, 0], [[6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10 : b10.2.all (fun w => decide (shortKey w = b10.1)) = true := by decide +kernel

private theorem hc10 : preflight b10 = true := by decide +kernel

private theorem pass10 : (preflight b10 || distinguishes emptyRows b10 || distinguishes emptyOnes b10 || distinguishes emptyPairs b10) = true := by simp only [hc10, Bool.true_or]

def b11 : Bucket := ([76, 47, 11], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (shortKey w = b11.1)) = true := by decide +kernel

private theorem hc11 : preflight b11 = true := by decide +kernel

private theorem pass11 : (preflight b11 || distinguishes emptyRows b11 || distinguishes emptyOnes b11 || distinguishes emptyPairs b11) = true := by simp only [hc11, Bool.true_or]

def b12 : Bucket := ([78, 60, 0], [[7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12 : b12.2.all (fun w => decide (shortKey w = b12.1)) = true := by decide +kernel

private theorem hc12 : preflight b12 = true := by decide +kernel

private theorem pass12 : (preflight b12 || distinguishes emptyRows b12 || distinguishes emptyOnes b12 || distinguishes emptyPairs b12) = true := by simp only [hc12, Bool.true_or]

def b13 : Bucket := ([81, 42, 21], [[3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs13 : b13.2.all (fun w => decide (shortKey w = b13.1)) = true := by decide +kernel

private theorem hc13 : preflight b13 = true := by decide +kernel

private theorem pass13 : (preflight b13 || distinguishes emptyRows b13 || distinguishes emptyOnes b13 || distinguishes emptyPairs b13) = true := by simp only [hc13, Bool.true_or]

def b14 : Bucket := ([81, 63, 0], [[8, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs14 : b14.2.all (fun w => decide (shortKey w = b14.1)) = true := by decide +kernel

private theorem hc14 : preflight b14 = true := by decide +kernel

private theorem pass14 : (preflight b14 || distinguishes emptyRows b14 || distinguishes emptyOnes b14 || distinguishes emptyPairs b14) = true := by simp only [hc14, Bool.true_or]

def b15 : Bucket := ([82, 64, 0], [[9, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs15 : b15.2.all (fun w => decide (shortKey w = b15.1)) = true := by decide +kernel

private theorem hc15 : preflight b15 = true := by decide +kernel

private theorem pass15 : (preflight b15 || distinguishes emptyRows b15 || distinguishes emptyOnes b15 || distinguishes emptyPairs b15) = true := by simp only [hc15, Bool.true_or]

def b16 : Bucket := ([83, 45, 20], [[3, 3, 3, 3, 3, 2]])

private theorem hs16 : b16.2.all (fun w => decide (shortKey w = b16.1)) = true := by decide +kernel

private theorem hc16 : preflight b16 = true := by decide +kernel

private theorem pass16 : (preflight b16 || distinguishes emptyRows b16 || distinguishes emptyOnes b16 || distinguishes emptyPairs b16) = true := by simp only [hc16, Bool.true_or]

def b17 : Bucket := ([86, 47, 21], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs17 : b17.2.all (fun w => decide (shortKey w = b17.1)) = true := by decide +kernel

private theorem hc17 : preflight b17 = true := by decide +kernel

private theorem pass17 : (preflight b17 || distinguishes emptyRows b17 || distinguishes emptyOnes b17 || distinguishes emptyPairs b17) = true := by simp only [hc17, Bool.true_or]

def b18 : Bucket := ([89, 49, 22], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs18 : b18.2.all (fun w => decide (shortKey w = b18.1)) = true := by decide +kernel

private theorem hc18 : preflight b18 = true := by decide +kernel

private theorem pass18 : (preflight b18 || distinguishes emptyRows b18 || distinguishes emptyOnes b18 || distinguishes emptyPairs b18) = true := by simp only [hc18, Bool.true_or]

def b19 : Bucket := ([94, 49, 27], [[3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs19 : b19.2.all (fun w => decide (shortKey w = b19.1)) = true := by decide +kernel

private theorem hc19 : preflight b19 = true := by decide +kernel

private theorem pass19 : (preflight b19 || distinguishes emptyRows b19 || distinguishes emptyOnes b19 || distinguishes emptyPairs b19) = true := by simp only [hc19, Bool.true_or]

def b20 : Bucket := ([97, 52, 27], [[3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs20 : b20.2.all (fun w => decide (shortKey w = b20.1)) = true := by decide +kernel

private theorem hc20 : preflight b20 = true := by decide +kernel

private theorem pass20 : (preflight b20 || distinguishes emptyRows b20 || distinguishes emptyOnes b20 || distinguishes emptyPairs b20) = true := by simp only [hc20, Bool.true_or]

def b21 : Bucket := ([98, 50, 30], [[3, 3, 3, 3, 3, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (shortKey w = b21.1)) = true := by decide +kernel

private theorem hc21 : preflight b21 = true := by decide +kernel

private theorem pass21 : (preflight b21 || distinguishes emptyRows b21 || distinguishes emptyOnes b21 || distinguishes emptyPairs b21) = true := by simp only [hc21, Bool.true_or]

def b22 : Bucket := ([100, 51, 31], [[3, 3, 3, 2, 2, 2, 2]])

private theorem hs22 : b22.2.all (fun w => decide (shortKey w = b22.1)) = true := by decide +kernel

private theorem hc22 : preflight b22 = true := by decide +kernel

private theorem pass22 : (preflight b22 || distinguishes emptyRows b22 || distinguishes emptyOnes b22 || distinguishes emptyPairs b22) = true := by simp only [hc22, Bool.true_or]

def b23 : Bucket := ([100, 54, 28], [[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (shortKey w = b23.1)) = true := by decide +kernel

private theorem hc23 : preflight b23 = true := by decide +kernel

private theorem pass23 : (preflight b23 || distinguishes emptyRows b23 || distinguishes emptyOnes b23 || distinguishes emptyPairs b23) = true := by simp only [hc23, Bool.true_or]

def b24 : Bucket := ([100, 57, 25], [[3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs24 : b24.2.all (fun w => decide (shortKey w = b24.1)) = true := by decide +kernel

private theorem hc24 : preflight b24 = true := by decide +kernel

private theorem pass24 : (preflight b24 || distinguishes emptyRows b24 || distinguishes emptyOnes b24 || distinguishes emptyPairs b24) = true := by simp only [hc24, Bool.true_or]

def b25 : Bucket := ([101, 53, 30], [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs25 : b25.2.all (fun w => decide (shortKey w = b25.1)) = true := by decide +kernel

private theorem hc25 : preflight b25 = true := by decide +kernel

private theorem pass25 : (preflight b25 || distinguishes emptyRows b25 || distinguishes emptyOnes b25 || distinguishes emptyPairs b25) = true := by simp only [hc25, Bool.true_or]

def b26 : Bucket := ([102, 54, 30], [[3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs26 : b26.2.all (fun w => decide (shortKey w = b26.1)) = true := by decide +kernel

private theorem hc26 : preflight b26 = true := by decide +kernel

private theorem pass26 : (preflight b26 || distinguishes emptyRows b26 || distinguishes emptyOnes b26 || distinguishes emptyPairs b26) = true := by simp only [hc26, Bool.true_or]

def b27 : Bucket := ([104, 56, 30], [[4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (shortKey w = b27.1)) = true := by decide +kernel

private theorem hc27 : preflight b27 = true := by decide +kernel

private theorem pass27 : (preflight b27 || distinguishes emptyRows b27 || distinguishes emptyOnes b27 || distinguishes emptyPairs b27) = true := by simp only [hc27, Bool.true_or]

def b28 : Bucket := ([105, 48, 34], [[4, 4, 4, 4, 1]])

private theorem hs28 : b28.2.all (fun w => decide (shortKey w = b28.1)) = true := by decide +kernel

private theorem hc28 : preflight b28 = true := by decide +kernel

private theorem pass28 : (preflight b28 || distinguishes emptyRows b28 || distinguishes emptyOnes b28 || distinguishes emptyPairs b28) = true := by simp only [hc28, Bool.true_or]

def b29 : Bucket := ([105, 53, 34], [[3, 3, 3, 3, 2, 2, 1]])

private theorem hs29 : b29.2.all (fun w => decide (shortKey w = b29.1)) = true := by decide +kernel

private theorem hc29 : preflight b29 = true := by decide +kernel

private theorem pass29 : (preflight b29 || distinguishes emptyRows b29 || distinguishes emptyOnes b29 || distinguishes emptyPairs b29) = true := by simp only [hc29, Bool.true_or]

def b30 : Bucket := ([105, 57, 30], [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs30 : b30.2.all (fun w => decide (shortKey w = b30.1)) = true := by decide +kernel

private theorem hc30 : preflight b30 = true := by decide +kernel

private theorem pass30 : (preflight b30 || distinguishes emptyRows b30 || distinguishes emptyOnes b30 || distinguishes emptyPairs b30) = true := by simp only [hc30, Bool.true_or]

def b31 : Bucket := ([105, 60, 27], [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs31 : b31.2.all (fun w => decide (shortKey w = b31.1)) = true := by decide +kernel

private theorem hc31 : preflight b31 = true := by decide +kernel

private theorem pass31 : (preflight b31 || distinguishes emptyRows b31 || distinguishes emptyOnes b31 || distinguishes emptyPairs b31) = true := by simp only [hc31, Bool.true_or]

def b32 : Bucket := ([106, 52, 36], [[3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs32 : b32.2.all (fun w => decide (shortKey w = b32.1)) = true := by decide +kernel

private theorem hc32 : preflight b32 = true := by decide +kernel

private theorem pass32 : (preflight b32 || distinguishes emptyRows b32 || distinguishes emptyOnes b32 || distinguishes emptyPairs b32) = true := by simp only [hc32, Bool.true_or]

def b33 : Bucket := ([110, 58, 34], [[3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (shortKey w = b33.1)) = true := by decide +kernel

private theorem hc33 : preflight b33 = true := by decide +kernel

private theorem pass33 : (preflight b33 || distinguishes emptyRows b33 || distinguishes emptyOnes b33 || distinguishes emptyPairs b33) = true := by simp only [hc33, Bool.true_or]

def b34 : Bucket := ([111, 51, 37], [[4, 4, 3, 3, 3]])

private theorem hs34 : b34.2.all (fun w => decide (shortKey w = b34.1)) = true := by decide +kernel

private theorem hc34 : preflight b34 = true := by decide +kernel

private theorem pass34 : (preflight b34 || distinguishes emptyRows b34 || distinguishes emptyOnes b34 || distinguishes emptyPairs b34) = true := by simp only [hc34, Bool.true_or]

def b35 : Bucket := ([112, 56, 38], [[4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs35 : b35.2.all (fun w => decide (shortKey w = b35.1)) = true := by decide +kernel

private theorem hc35 : preflight b35 = true := by decide +kernel

private theorem pass35 : (preflight b35 || distinguishes emptyRows b35 || distinguishes emptyOnes b35 || distinguishes emptyPairs b35) = true := by simp only [hc35, Bool.true_or]

def b36 : Bucket := ([114, 54, 42], [[4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs36 : b36.2.all (fun w => decide (shortKey w = b36.1)) = true := by decide +kernel

private theorem hc36 : preflight b36 = true := by decide +kernel

private theorem pass36 : (preflight b36 || distinguishes emptyRows b36 || distinguishes emptyOnes b36 || distinguishes emptyPairs b36) = true := by simp only [hc36, Bool.true_or]

def b37 : Bucket := ([115, 57, 40], [[3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs37 : b37.2.all (fun w => decide (shortKey w = b37.1)) = true := by decide +kernel

private theorem hc37 : preflight b37 = true := by decide +kernel

private theorem pass37 : (preflight b37 || distinguishes emptyRows b37 || distinguishes emptyOnes b37 || distinguishes emptyPairs b37) = true := by simp only [hc37, Bool.true_or]

def b38 : Bucket := ([115, 58, 39], [[3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs38 : b38.2.all (fun w => decide (shortKey w = b38.1)) = true := by decide +kernel

private theorem hc38 : preflight b38 = true := by decide +kernel

private theorem pass38 : (preflight b38 || distinguishes emptyRows b38 || distinguishes emptyOnes b38 || distinguishes emptyPairs b38) = true := by simp only [hc38, Bool.true_or]

def b39 : Bucket := ([117, 54, 40], [[4, 4, 4, 3, 2]])

private theorem hs39 : b39.2.all (fun w => decide (shortKey w = b39.1)) = true := by decide +kernel

private theorem hc39 : preflight b39 = true := by decide +kernel

private theorem pass39 : (preflight b39 || distinguishes emptyRows b39 || distinguishes emptyOnes b39 || distinguishes emptyPairs b39) = true := by simp only [hc39, Bool.true_or]

def b40 : Bucket := ([117, 63, 36], [[6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs40 : b40.2.all (fun w => decide (shortKey w = b40.1)) = true := by decide +kernel

private theorem hc40 : preflight b40 = true := by decide +kernel

private theorem pass40 : (preflight b40 || distinguishes emptyRows b40 || distinguishes emptyOnes b40 || distinguishes emptyPairs b40) = true := by simp only [hc40, Bool.true_or]

def b41 : Bucket := ([118, 57, 43], [[3, 3, 2, 2, 2, 2, 1, 1, 1], [3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs41 : b41.2.all (fun w => decide (shortKey w = b41.1)) = true := by decide +kernel

private theorem hc41 : distinguishes emptyRows b41 = true := by decide +kernel

private theorem pass41 : (preflight b41 || distinguishes emptyRows b41 || distinguishes emptyOnes b41 || distinguishes emptyPairs b41) = true := by simp only [hc41, Bool.or_true, Bool.true_or]

def b42 : Bucket := ([118, 60, 40], [[3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs42 : b42.2.all (fun w => decide (shortKey w = b42.1)) = true := by decide +kernel

private theorem hc42 : preflight b42 = true := by decide +kernel

private theorem pass42 : (preflight b42 || distinguishes emptyRows b42 || distinguishes emptyOnes b42 || distinguishes emptyPairs b42) = true := by simp only [hc42, Bool.true_or]

def b43 : Bucket := ([120, 57, 45], [[5, 2, 2, 2, 2, 2, 2]])

private theorem hs43 : b43.2.all (fun w => decide (shortKey w = b43.1)) = true := by decide +kernel

private theorem hc43 : preflight b43 = true := by decide +kernel

private theorem pass43 : (preflight b43 || distinguishes emptyRows b43 || distinguishes emptyOnes b43 || distinguishes emptyPairs b43) = true := by simp only [hc43, Bool.true_or]

def b44 : Bucket := ([121, 59, 44], [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs44 : b44.2.all (fun w => decide (shortKey w = b44.1)) = true := by decide +kernel

private theorem hc44 : preflight b44 = true := by decide +kernel

private theorem pass44 : (preflight b44 || distinguishes emptyRows b44 || distinguishes emptyOnes b44 || distinguishes emptyPairs b44) = true := by simp only [hc44, Bool.true_or]

def b45 : Bucket := ([124, 60, 46], [[3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs45 : b45.2.all (fun w => decide (shortKey w = b45.1)) = true := by decide +kernel

private theorem hc45 : preflight b45 = true := by decide +kernel

private theorem pass45 : (preflight b45 || distinguishes emptyRows b45 || distinguishes emptyOnes b45 || distinguishes emptyPairs b45) = true := by simp only [hc45, Bool.true_or]

def b46 : Bucket := ([125, 67, 40], [[7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs46 : b46.2.all (fun w => decide (shortKey w = b46.1)) = true := by decide +kernel

private theorem hc46 : preflight b46 = true := by decide +kernel

private theorem pass46 : (preflight b46 || distinguishes emptyRows b46 || distinguishes emptyOnes b46 || distinguishes emptyPairs b46) = true := by simp only [hc46, Bool.true_or]

def b47 : Bucket := ([126, 54, 46], [[5, 3, 3, 3, 3], [5, 5, 5, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (shortKey w = b47.1)) = true := by decide +kernel

private theorem hc47 : preflight b47 = true := by decide +kernel

private theorem pass47 : (preflight b47 || distinguishes emptyRows b47 || distinguishes emptyOnes b47 || distinguishes emptyPairs b47) = true := by simp only [hc47, Bool.true_or]

def b48 : Bucket := ([126, 60, 48], [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs48 : b48.2.all (fun w => decide (shortKey w = b48.1)) = true := by decide +kernel

private theorem hc48 : preflight b48 = true := by decide +kernel

private theorem pass48 : (preflight b48 || distinguishes emptyRows b48 || distinguishes emptyOnes b48 || distinguishes emptyPairs b48) = true := by simp only [hc48, Bool.true_or]

def b49 : Bucket := ([126, 63, 45], [[5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs49 : b49.2.all (fun w => decide (shortKey w = b49.1)) = true := by decide +kernel

private theorem hc49 : preflight b49 = true := by decide +kernel

private theorem pass49 : (preflight b49 || distinguishes emptyRows b49 || distinguishes emptyOnes b49 || distinguishes emptyPairs b49) = true := by simp only [hc49, Bool.true_or]

def b50 : Bucket := ([126, 66, 42], [[5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs50 : b50.2.all (fun w => decide (shortKey w = b50.1)) = true := by decide +kernel

private theorem hc50 : preflight b50 = true := by decide +kernel

private theorem pass50 : (preflight b50 || distinguishes emptyRows b50 || distinguishes emptyOnes b50 || distinguishes emptyPairs b50) = true := by simp only [hc50, Bool.true_or]

def b51 : Bucket := ([127, 53, 46], [[4, 3, 3, 3, 3, 1]])

private theorem hs51 : b51.2.all (fun w => decide (shortKey w = b51.1)) = true := by decide +kernel

private theorem hc51 : preflight b51 = true := by decide +kernel

private theorem pass51 : (preflight b51 || distinguishes emptyRows b51 || distinguishes emptyOnes b51 || distinguishes emptyPairs b51) = true := by simp only [hc51, Bool.true_or]

def b52 : Bucket := ([127, 59, 50], [[4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs52 : b52.2.all (fun w => decide (shortKey w = b52.1)) = true := by decide +kernel

private theorem hc52 : preflight b52 = true := by decide +kernel

private theorem pass52 : (preflight b52 || distinguishes emptyRows b52 || distinguishes emptyOnes b52 || distinguishes emptyPairs b52) = true := by simp only [hc52, Bool.true_or]

def b53 : Bucket := ([129, 69, 42], [[8, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs53 : b53.2.all (fun w => decide (shortKey w = b53.1)) = true := by decide +kernel

private theorem hc53 : preflight b53 = true := by decide +kernel

private theorem pass53 : (preflight b53 || distinguishes emptyRows b53 || distinguishes emptyOnes b53 || distinguishes emptyPairs b53) = true := by simp only [hc53, Bool.true_or]

def b54 : Bucket := ([131, 61, 52], [[4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs54 : b54.2.all (fun w => decide (shortKey w = b54.1)) = true := by decide +kernel

private theorem hc54 : preflight b54 = true := by decide +kernel

private theorem pass54 : (preflight b54 || distinguishes emptyRows b54 || distinguishes emptyOnes b54 || distinguishes emptyPairs b54) = true := by simp only [hc54, Bool.true_or]

def b55 : Bucket := ([132, 56, 48], [[4, 3, 3, 3, 2, 2]])

private theorem hs55 : b55.2.all (fun w => decide (shortKey w = b55.1)) = true := by decide +kernel

private theorem hc55 : preflight b55 = true := by decide +kernel

private theorem pass55 : (preflight b55 || distinguishes emptyRows b55 || distinguishes emptyOnes b55 || distinguishes emptyPairs b55) = true := by simp only [hc55, Bool.true_or]

def b56 : Bucket := ([132, 63, 51], [[5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (shortKey w = b56.1)) = true := by decide +kernel

private theorem hc56 : preflight b56 = true := by decide +kernel

private theorem pass56 : (preflight b56 || distinguishes emptyRows b56 || distinguishes emptyOnes b56 || distinguishes emptyPairs b56) = true := by simp only [hc56, Bool.true_or]

def b57 : Bucket := ([132, 66, 48], [[5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs57 : b57.2.all (fun w => decide (shortKey w = b57.1)) = true := by decide +kernel

private theorem hc57 : preflight b57 = true := by decide +kernel

private theorem pass57 : (preflight b57 || distinguishes emptyRows b57 || distinguishes emptyOnes b57 || distinguishes emptyPairs b57) = true := by simp only [hc57, Bool.true_or]

def b58 : Bucket := ([133, 65, 50], [[6, 6, 1, 1, 1, 1, 1]])

private theorem hs58 : b58.2.all (fun w => decide (shortKey w = b58.1)) = true := by decide +kernel

private theorem hc58 : preflight b58 = true := by decide +kernel

private theorem pass58 : (preflight b58 || distinguishes emptyRows b58 || distinguishes emptyOnes b58 || distinguishes emptyPairs b58) = true := by simp only [hc58, Bool.true_or]

def b59 : Bucket := ([134, 56, 50], [[4, 3, 2, 2, 2, 2, 2]])

private theorem hs59 : b59.2.all (fun w => decide (shortKey w = b59.1)) = true := by decide +kernel

private theorem hc59 : preflight b59 = true := by decide +kernel

private theorem pass59 : (preflight b59 || distinguishes emptyRows b59 || distinguishes emptyOnes b59 || distinguishes emptyPairs b59) = true := by simp only [hc59, Bool.true_or]

def b60 : Bucket := ([135, 63, 49], [[4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (shortKey w = b60.1)) = true := by decide +kernel

private theorem hc60 : preflight b60 = true := by decide +kernel

private theorem pass60 : (preflight b60 || distinguishes emptyRows b60 || distinguishes emptyOnes b60 || distinguishes emptyPairs b60) = true := by simp only [hc60, Bool.true_or]

def b61 : Bucket := ([137, 58, 52], [[4, 4, 4, 3, 1, 1]])

private theorem hs61 : b61.2.all (fun w => decide (shortKey w = b61.1)) = true := by decide +kernel

private theorem hc61 : preflight b61 = true := by decide +kernel

private theorem pass61 : (preflight b61 || distinguishes emptyRows b61 || distinguishes emptyOnes b61 || distinguishes emptyPairs b61) = true := by simp only [hc61, Bool.true_or]

def b62 : Bucket := ([140, 62, 52], [[4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs62 : b62.2.all (fun w => decide (shortKey w = b62.1)) = true := by decide +kernel

private theorem hc62 : preflight b62 = true := by decide +kernel

private theorem pass62 : (preflight b62 || distinguishes emptyRows b62 || distinguishes emptyOnes b62 || distinguishes emptyPairs b62) = true := by simp only [hc62, Bool.true_or]

def b63 : Bucket := ([141, 63, 60], [[5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (shortKey w = b63.1)) = true := by decide +kernel

private theorem hc63 : preflight b63 = true := by decide +kernel

private theorem pass63 : (preflight b63 || distinguishes emptyRows b63 || distinguishes emptyOnes b63 || distinguishes emptyPairs b63) = true := by simp only [hc63, Bool.true_or]

def b64 : Bucket := ([142, 64, 53], [[4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (shortKey w = b64.1)) = true := by decide +kernel

private theorem hc64 : preflight b64 = true := by decide +kernel

private theorem pass64 : (preflight b64 || distinguishes emptyRows b64 || distinguishes emptyOnes b64 || distinguishes emptyPairs b64) = true := by simp only [hc64, Bool.true_or]

def b65 : Bucket := ([142, 68, 56], [[6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (shortKey w = b65.1)) = true := by decide +kernel

private theorem hc65 : preflight b65 = true := by decide +kernel

private theorem pass65 : (preflight b65 || distinguishes emptyRows b65 || distinguishes emptyOnes b65 || distinguishes emptyPairs b65) = true := by simp only [hc65, Bool.true_or]

def b66 : Bucket := ([143, 65, 53], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (shortKey w = b66.1)) = true := by decide +kernel

private theorem hc66 : preflight b66 = true := by decide +kernel

private theorem pass66 : (preflight b66 || distinguishes emptyRows b66 || distinguishes emptyOnes b66 || distinguishes emptyPairs b66) = true := by simp only [hc66, Bool.true_or]

def b67 : Bucket := ([143, 65, 60], [[6, 2, 2, 2, 2, 2, 1]])

private theorem hs67 : b67.2.all (fun w => decide (shortKey w = b67.1)) = true := by decide +kernel

private theorem hc67 : preflight b67 = true := by decide +kernel

private theorem pass67 : (preflight b67 || distinguishes emptyRows b67 || distinguishes emptyOnes b67 || distinguishes emptyPairs b67) = true := by simp only [hc67, Bool.true_or]

def b68 : Bucket := ([145, 60, 55], [[4, 4, 3, 2, 2, 2], [4, 4, 4, 2, 2, 1]])

private theorem hs68 : b68.2.all (fun w => decide (shortKey w = b68.1)) = true := by decide +kernel

private theorem hc68 : distinguishes emptyRows b68 = true := by decide +kernel

private theorem pass68 : (preflight b68 || distinguishes emptyRows b68 || distinguishes emptyOnes b68 || distinguishes emptyPairs b68) = true := by simp only [hc68, Bool.or_true, Bool.true_or]

def b69 : Bucket := ([146, 68, 60], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (shortKey w = b69.1)) = true := by decide +kernel

private theorem hc69 : preflight b69 = true := by decide +kernel

private theorem pass69 : (preflight b69 || distinguishes emptyRows b69 || distinguishes emptyOnes b69 || distinguishes emptyPairs b69) = true := by simp only [hc69, Bool.true_or]

def b70 : Bucket := ([147, 66, 63], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs70 : b70.2.all (fun w => decide (shortKey w = b70.1)) = true := by decide +kernel

private theorem hc70 : preflight b70 = true := by decide +kernel

private theorem pass70 : (preflight b70 || distinguishes emptyRows b70 || distinguishes emptyOnes b70 || distinguishes emptyPairs b70) = true := by simp only [hc70, Bool.true_or]

def b71 : Bucket := ([147, 69, 60], [[6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs71 : b71.2.all (fun w => decide (shortKey w = b71.1)) = true := by decide +kernel

private theorem hc71 : preflight b71 = true := by decide +kernel

private theorem pass71 : (preflight b71 || distinguishes emptyRows b71 || distinguishes emptyOnes b71 || distinguishes emptyPairs b71) = true := by simp only [hc71, Bool.true_or]

def b72 : Bucket := ([148, 66, 58], [[4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (shortKey w = b72.1)) = true := by decide +kernel

private theorem hc72 : preflight b72 = true := by decide +kernel

private theorem pass72 : (preflight b72 || distinguishes emptyRows b72 || distinguishes emptyOnes b72 || distinguishes emptyPairs b72) = true := by simp only [hc72, Bool.true_or]

def b73 : Bucket := ([149, 62, 59], [[4, 4, 2, 2, 2, 2, 1]])

private theorem hs73 : b73.2.all (fun w => decide (shortKey w = b73.1)) = true := by decide +kernel

private theorem hc73 : preflight b73 = true := by decide +kernel

private theorem pass73 : (preflight b73 || distinguishes emptyRows b73 || distinguishes emptyOnes b73 || distinguishes emptyPairs b73) = true := by simp only [hc73, Bool.true_or]

def b74 : Bucket := ([150, 66, 66], [[5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (shortKey w = b74.1)) = true := by decide +kernel

private theorem hc74 : preflight b74 = true := by decide +kernel

private theorem pass74 : (preflight b74 || distinguishes emptyRows b74 || distinguishes emptyOnes b74 || distinguishes emptyPairs b74) = true := by simp only [hc74, Bool.true_or]

def b75 : Bucket := ([151, 60, 59], [[4, 4, 3, 3, 2, 1]])

private theorem hs75 : b75.2.all (fun w => decide (shortKey w = b75.1)) = true := by decide +kernel

private theorem hc75 : preflight b75 = true := by decide +kernel

private theorem pass75 : (preflight b75 || distinguishes emptyRows b75 || distinguishes emptyOnes b75 || distinguishes emptyPairs b75) = true := by simp only [hc75, Bool.true_or]

def b76 : Bucket := ([151, 70, 63], [[6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (shortKey w = b76.1)) = true := by decide +kernel

private theorem hc76 : preflight b76 = true := by decide +kernel

private theorem pass76 : (preflight b76 || distinguishes emptyRows b76 || distinguishes emptyOnes b76 || distinguishes emptyPairs b76) = true := by simp only [hc76, Bool.true_or]

def b77 : Bucket := ([152, 71, 63], [[7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (shortKey w = b77.1)) = true := by decide +kernel

private theorem hc77 : preflight b77 = true := by decide +kernel

private theorem pass77 : (preflight b77 || distinguishes emptyRows b77 || distinguishes emptyOnes b77 || distinguishes emptyPairs b77) = true := by simp only [hc77, Bool.true_or]

def b78 : Bucket := ([154, 71, 65], [[7, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (shortKey w = b78.1)) = true := by decide +kernel

private theorem hc78 : preflight b78 = true := by decide +kernel

private theorem pass78 : (preflight b78 || distinguishes emptyRows b78 || distinguishes emptyOnes b78 || distinguishes emptyPairs b78) = true := by simp only [hc78, Bool.true_or]

def b79 : Bucket := ([155, 63, 61], [[4, 3, 3, 3, 1, 1, 1, 1], [4, 4, 4, 2, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (shortKey w = b79.1)) = true := by decide +kernel

private theorem hc79 : distinguishes emptyRows b79 = true := by decide +kernel

private theorem pass79 : (preflight b79 || distinguishes emptyRows b79 || distinguishes emptyOnes b79 || distinguishes emptyPairs b79) = true := by simp only [hc79, Bool.or_true, Bool.true_or]

def b80 : Bucket := ([156, 59, 60], [[5, 4, 4, 3, 1]])

private theorem hs80 : b80.2.all (fun w => decide (shortKey w = b80.1)) = true := by decide +kernel

private theorem hc80 : preflight b80 = true := by decide +kernel

private theorem pass80 : (preflight b80 || distinguishes emptyRows b80 || distinguishes emptyOnes b80 || distinguishes emptyPairs b80) = true := by simp only [hc80, Bool.true_or]

def b81 : Bucket := ([156, 72, 66], [[8, 2, 2, 1, 1, 1, 1, 1], [8, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (shortKey w = b81.1)) = true := by decide +kernel

private theorem hc81 : preflight b81 = true := by decide +kernel

private theorem pass81 : (preflight b81 || distinguishes emptyRows b81 || distinguishes emptyOnes b81 || distinguishes emptyPairs b81) = true := by simp only [hc81, Bool.true_or]

def b82 : Bucket := ([157, 61, 62], [[4, 3, 3, 2, 2, 2, 1], [4, 3, 3, 3, 2, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (shortKey w = b82.1)) = true := by decide +kernel

private theorem hc82 : distinguishes emptyRows b82 = true := by decide +kernel

private theorem pass82 : (preflight b82 || distinguishes emptyRows b82 || distinguishes emptyOnes b82 || distinguishes emptyPairs b82) = true := by simp only [hc82, Bool.or_true, Bool.true_or]

def b83 : Bucket := ([157, 63, 64], [[5, 5, 4, 1, 1, 1]])

private theorem hs83 : b83.2.all (fun w => decide (shortKey w = b83.1)) = true := by decide +kernel

private theorem hc83 : preflight b83 = true := by decide +kernel

private theorem pass83 : (preflight b83 || distinguishes emptyRows b83 || distinguishes emptyOnes b83 || distinguishes emptyPairs b83) = true := by simp only [hc83, Bool.true_or]

def b84 : Bucket := ([158, 61, 61], [[5, 4, 4, 2, 2], [5, 5, 3, 3, 1]])

private theorem hs84 : b84.2.all (fun w => decide (shortKey w = b84.1)) = true := by decide +kernel

private theorem hc84 : preflight b84 = true := by decide +kernel

private theorem pass84 : (preflight b84 || distinguishes emptyRows b84 || distinguishes emptyOnes b84 || distinguishes emptyPairs b84) = true := by simp only [hc84, Bool.true_or]

def b85 : Bucket := ([158, 62, 64], [[4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (shortKey w = b85.1)) = true := by decide +kernel

private theorem hc85 : preflight b85 = true := by decide +kernel

private theorem pass85 : (preflight b85 || distinguishes emptyRows b85 || distinguishes emptyOnes b85 || distinguishes emptyPairs b85) = true := by simp only [hc85, Bool.true_or]

def b86 : Bucket := ([158, 63, 64], [[4, 4, 3, 3, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (shortKey w = b86.1)) = true := by decide +kernel

private theorem hc86 : preflight b86 = true := by decide +kernel

private theorem pass86 : (preflight b86 || distinguishes emptyRows b86 || distinguishes emptyOnes b86 || distinguishes emptyPairs b86) = true := by simp only [hc86, Bool.true_or]

def b87 : Bucket := ([158, 70, 70], [[7, 2, 2, 2, 2, 1, 1], [7, 5, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (shortKey w = b87.1)) = true := by decide +kernel

private theorem hc87 : preflight b87 = true := by decide +kernel

private theorem pass87 : (preflight b87 || distinguishes emptyRows b87 || distinguishes emptyOnes b87 || distinguishes emptyPairs b87) = true := by simp only [hc87, Bool.true_or]

def b88 : Bucket := ([159, 69, 72], [[6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (shortKey w = b88.1)) = true := by decide +kernel

private theorem hc88 : preflight b88 = true := by decide +kernel

private theorem pass88 : (preflight b88 || distinguishes emptyRows b88 || distinguishes emptyOnes b88 || distinguishes emptyPairs b88) = true := by simp only [hc88, Bool.true_or]

def b89 : Bucket := ([160, 70, 72], [[6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (shortKey w = b89.1)) = true := by decide +kernel

private theorem hc89 : preflight b89 = true := by decide +kernel

private theorem pass89 : (preflight b89 || distinguishes emptyRows b89 || distinguishes emptyOnes b89 || distinguishes emptyPairs b89) = true := by simp only [hc89, Bool.true_or]

def b90 : Bucket := ([161, 61, 63], [[5, 4, 3, 3, 2], [5, 5, 4, 2, 1]])

private theorem hs90 : b90.2.all (fun w => decide (shortKey w = b90.1)) = true := by decide +kernel

private theorem hc90 : preflight b90 = true := by decide +kernel

private theorem pass90 : (preflight b90 || distinguishes emptyRows b90 || distinguishes emptyOnes b90 || distinguishes emptyPairs b90) = true := by simp only [hc90, Bool.true_or]

def b91 : Bucket := ([161, 65, 65], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (shortKey w = b91.1)) = true := by decide +kernel

private theorem hc91 : preflight b91 = true := by decide +kernel

private theorem pass91 : (preflight b91 || distinguishes emptyRows b91 || distinguishes emptyOnes b91 || distinguishes emptyPairs b91) = true := by simp only [hc91, Bool.true_or]

def b92 : Bucket := ([162, 63, 63], [[5, 5, 3, 2, 2]])

private theorem hs92 : b92.2.all (fun w => decide (shortKey w = b92.1)) = true := by decide +kernel

private theorem hc92 : preflight b92 = true := by decide +kernel

private theorem pass92 : (preflight b92 || distinguishes emptyRows b92 || distinguishes emptyOnes b92 || distinguishes emptyPairs b92) = true := by simp only [hc92, Bool.true_or]

def b93 : Bucket := ([162, 72, 72], [[7, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (shortKey w = b93.1)) = true := by decide +kernel

private theorem hc93 : preflight b93 = true := by decide +kernel

private theorem pass93 : (preflight b93 || distinguishes emptyRows b93 || distinguishes emptyOnes b93 || distinguishes emptyPairs b93) = true := by simp only [hc93, Bool.true_or]

def b94 : Bucket := ([163, 67, 67], [[4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (shortKey w = b94.1)) = true := by decide +kernel

private theorem hc94 : preflight b94 = true := by decide +kernel

private theorem pass94 : (preflight b94 || distinguishes emptyRows b94 || distinguishes emptyOnes b94 || distinguishes emptyPairs b94) = true := by simp only [hc94, Bool.true_or]

def b95 : Bucket := ([165, 66, 69], [[4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (shortKey w = b95.1)) = true := by decide +kernel

private theorem hc95 : preflight b95 = true := by decide +kernel

private theorem pass95 : (preflight b95 || distinguishes emptyRows b95 || distinguishes emptyOnes b95 || distinguishes emptyPairs b95) = true := by simp only [hc95, Bool.true_or]

def b96 : Bucket := ([165, 72, 75], [[7, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (shortKey w = b96.1)) = true := by decide +kernel

private theorem hc96 : preflight b96 = true := by decide +kernel

private theorem pass96 : (preflight b96 || distinguishes emptyRows b96 || distinguishes emptyOnes b96 || distinguishes emptyPairs b96) = true := by simp only [hc96, Bool.true_or]

def b97 : Bucket := ([166, 63, 67], [[5, 3, 3, 2, 2, 2]])

private theorem hs97 : b97.2.all (fun w => decide (shortKey w = b97.1)) = true := by decide +kernel

private theorem hc97 : preflight b97 = true := by decide +kernel

private theorem pass97 : (preflight b97 || distinguishes emptyRows b97 || distinguishes emptyOnes b97 || distinguishes emptyPairs b97) = true := by simp only [hc97, Bool.true_or]

def b98 : Bucket := ([166, 64, 66], [[5, 4, 2, 2, 2, 2]])

private theorem hs98 : b98.2.all (fun w => decide (shortKey w = b98.1)) = true := by decide +kernel

private theorem hc98 : preflight b98 = true := by decide +kernel

private theorem pass98 : (preflight b98 || distinguishes emptyRows b98 || distinguishes emptyOnes b98 || distinguishes emptyPairs b98) = true := by simp only [hc98, Bool.true_or]

def b99 : Bucket := ([167, 65, 69], [[4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (shortKey w = b99.1)) = true := by decide +kernel

private theorem hc99 : preflight b99 = true := by decide +kernel

private theorem pass99 : (preflight b99 || distinguishes emptyRows b99 || distinguishes emptyOnes b99 || distinguishes emptyPairs b99) = true := by simp only [hc99, Bool.true_or]

def b100 : Bucket := ([168, 66, 68], [[4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (shortKey w = b100.1)) = true := by decide +kernel

private theorem hc100 : preflight b100 = true := by decide +kernel

private theorem pass100 : (preflight b100 || distinguishes emptyRows b100 || distinguishes emptyOnes b100 || distinguishes emptyPairs b100) = true := by simp only [hc100, Bool.true_or]

def b101 : Bucket := ([170, 66, 70], [[5, 4, 4, 1, 1, 1, 1]])

private theorem hs101 : b101.2.all (fun w => decide (shortKey w = b101.1)) = true := by decide +kernel

private theorem hc101 : preflight b101 = true := by decide +kernel

private theorem pass101 : (preflight b101 || distinguishes emptyRows b101 || distinguishes emptyOnes b101 || distinguishes emptyPairs b101) = true := by simp only [hc101, Bool.true_or]

def b102 : Bucket := ([170, 68, 70], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (shortKey w = b102.1)) = true := by decide +kernel

private theorem hc102 : preflight b102 = true := by decide +kernel

private theorem pass102 : (preflight b102 || distinguishes emptyRows b102 || distinguishes emptyOnes b102 || distinguishes emptyPairs b102) = true := by simp only [hc102, Bool.true_or]

def b103 : Bucket := ([171, 63, 70], [[5, 3, 3, 3, 2, 1]])

private theorem hs103 : b103.2.all (fun w => decide (shortKey w = b103.1)) = true := by decide +kernel

private theorem hc103 : preflight b103 = true := by decide +kernel

private theorem pass103 : (preflight b103 || distinguishes emptyRows b103 || distinguishes emptyOnes b103 || distinguishes emptyPairs b103) = true := by simp only [hc103, Bool.true_or]

def b104 : Bucket := ([171, 66, 69], [[5, 5, 2, 2, 2, 1]])

private theorem hs104 : b104.2.all (fun w => decide (shortKey w = b104.1)) = true := by decide +kernel

private theorem hc104 : preflight b104 = true := by decide +kernel

private theorem pass104 : (preflight b104 || distinguishes emptyRows b104 || distinguishes emptyOnes b104 || distinguishes emptyPairs b104) = true := by simp only [hc104, Bool.true_or]

def b105 : Bucket := ([171, 69, 69], [[5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (shortKey w = b105.1)) = true := by decide +kernel

private theorem hc105 : preflight b105 = true := by decide +kernel

private theorem pass105 : (preflight b105 || distinguishes emptyRows b105 || distinguishes emptyOnes b105 || distinguishes emptyPairs b105) = true := by simp only [hc105, Bool.true_or]

def b106 : Bucket := ([172, 66, 70], [[6, 3, 2, 2, 2, 2], [6, 6, 2, 1, 1, 1]])

private theorem hs106 : b106.2.all (fun w => decide (shortKey w = b106.1)) = true := by decide +kernel

private theorem hc106 : preflight b106 = true := by decide +kernel

private theorem pass106 : (preflight b106 || distinguishes emptyRows b106 || distinguishes emptyOnes b106 || distinguishes emptyPairs b106) = true := by simp only [hc106, Bool.true_or]

def b107 : Bucket := ([172, 69, 73], [[5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (shortKey w = b107.1)) = true := by decide +kernel

private theorem hc107 : preflight b107 = true := by decide +kernel

private theorem pass107 : (preflight b107 || distinguishes emptyRows b107 || distinguishes emptyOnes b107 || distinguishes emptyPairs b107) = true := by simp only [hc107, Bool.true_or]

def b108 : Bucket := ([173, 65, 71], [[4, 3, 3, 2, 2, 1, 1, 1], [4, 4, 3, 2, 2, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (shortKey w = b108.1)) = true := by decide +kernel

private theorem hc108 : distinguishes emptyPairs b108 = true := by decide +kernel

private theorem pass108 : (preflight b108 || distinguishes emptyRows b108 || distinguishes emptyOnes b108 || distinguishes emptyPairs b108) = true := by rw [hc108, Bool.or_true]

def b109 : Bucket := ([174, 67, 72], [[4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (shortKey w = b109.1)) = true := by decide +kernel

private theorem hc109 : preflight b109 = true := by decide +kernel

private theorem pass109 : (preflight b109 || distinguishes emptyRows b109 || distinguishes emptyOnes b109 || distinguishes emptyPairs b109) = true := by simp only [hc109, Bool.true_or]

def b110 : Bucket := ([176, 65, 73], [[5, 3, 2, 2, 2, 2, 1]])

private theorem hs110 : b110.2.all (fun w => decide (shortKey w = b110.1)) = true := by decide +kernel

private theorem hc110 : preflight b110 = true := by decide +kernel

private theorem pass110 : (preflight b110 || distinguishes emptyRows b110 || distinguishes emptyOnes b110 || distinguishes emptyPairs b110) = true := by simp only [hc110, Bool.true_or]

def b111 : Bucket := ([176, 68, 74], [[5, 5, 3, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (shortKey w = b111.1)) = true := by decide +kernel

private theorem hc111 : preflight b111 = true := by decide +kernel

private theorem pass111 : (preflight b111 || distinguishes emptyRows b111 || distinguishes emptyOnes b111 || distinguishes emptyPairs b111) = true := by simp only [hc111, Bool.true_or]

def b112 : Bucket := ([180, 66, 76], [[5, 3, 3, 3, 1, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (shortKey w = b112.1)) = true := by decide +kernel

private theorem hc112 : preflight b112 = true := by decide +kernel

private theorem pass112 : (preflight b112 || distinguishes emptyRows b112 || distinguishes emptyOnes b112 || distinguishes emptyPairs b112) = true := by simp only [hc112, Bool.true_or]

def b113 : Bucket := ([181, 70, 75], [[5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (shortKey w = b113.1)) = true := by decide +kernel

private theorem hc113 : preflight b113 = true := by decide +kernel

private theorem pass113 : (preflight b113 || distinguishes emptyRows b113 || distinguishes emptyOnes b113 || distinguishes emptyPairs b113) = true := by simp only [hc113, Bool.true_or]

def b114 : Bucket := ([185, 67, 79], [[6, 3, 3, 3, 1, 1], [6, 4, 4, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (shortKey w = b114.1)) = true := by decide +kernel

private theorem hc114 : preflight b114 = true := by decide +kernel

private theorem pass114 : (preflight b114 || distinguishes emptyRows b114 || distinguishes emptyOnes b114 || distinguishes emptyPairs b114) = true := by simp only [hc114, Bool.true_or]

def b115 : Bucket := ([186, 69, 78], [[5, 5, 2, 2, 1, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (shortKey w = b115.1)) = true := by decide +kernel

private theorem hc115 : preflight b115 = true := by decide +kernel

private theorem pass115 : (preflight b115 || distinguishes emptyRows b115 || distinguishes emptyOnes b115 || distinguishes emptyPairs b115) = true := by simp only [hc115, Bool.true_or]

def b116 : Bucket := ([188, 65, 76], [[5, 4, 4, 2, 1, 1]])

private theorem hs116 : b116.2.all (fun w => decide (shortKey w = b116.1)) = true := by decide +kernel

private theorem hc116 : preflight b116 = true := by decide +kernel

private theorem pass116 : (preflight b116 || distinguishes emptyRows b116 || distinguishes emptyOnes b116 || distinguishes emptyPairs b116) = true := by simp only [hc116, Bool.true_or]

def b117 : Bucket := ([188, 70, 80], [[5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs117 : b117.2.all (fun w => decide (shortKey w = b117.1)) = true := by decide +kernel

private theorem hc117 : preflight b117 = true := by decide +kernel

private theorem pass117 : (preflight b117 || distinguishes emptyRows b117 || distinguishes emptyOnes b117 || distinguishes emptyPairs b117) = true := by simp only [hc117, Bool.true_or]

def b118 : Bucket := ([189, 65, 77], [[5, 4, 3, 3, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (shortKey w = b118.1)) = true := by decide +kernel

private theorem hc118 : preflight b118 = true := by decide +kernel

private theorem pass118 : (preflight b118 || distinguishes emptyRows b118 || distinguishes emptyOnes b118 || distinguishes emptyPairs b118) = true := by simp only [hc118, Bool.true_or]

def b119 : Bucket := ([190, 72, 82], [[6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (shortKey w = b119.1)) = true := by decide +kernel

private theorem hc119 : preflight b119 = true := by decide +kernel

private theorem pass119 : (preflight b119 || distinguishes emptyRows b119 || distinguishes emptyOnes b119 || distinguishes emptyPairs b119) = true := by simp only [hc119, Bool.true_or]

def b120 : Bucket := ([190, 72, 85], [[6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (shortKey w = b120.1)) = true := by decide +kernel

private theorem hc120 : preflight b120 = true := by decide +kernel

private theorem pass120 : (preflight b120 || distinguishes emptyRows b120 || distinguishes emptyOnes b120 || distinguishes emptyPairs b120) = true := by simp only [hc120, Bool.true_or]

def b121 : Bucket := ([193, 67, 79], [[5, 5, 3, 2, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (shortKey w = b121.1)) = true := by decide +kernel

private theorem hc121 : preflight b121 = true := by decide +kernel

private theorem pass121 : (preflight b121 || distinguishes emptyRows b121 || distinguishes emptyOnes b121 || distinguishes emptyPairs b121) = true := by simp only [hc121, Bool.true_or]

def b122 : Bucket := ([193, 70, 83], [[5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (shortKey w = b122.1)) = true := by decide +kernel

private theorem hc122 : preflight b122 = true := by decide +kernel

private theorem pass122 : (preflight b122 || distinguishes emptyRows b122 || distinguishes emptyOnes b122 || distinguishes emptyPairs b122) = true := by simp only [hc122, Bool.true_or]

def b123 : Bucket := ([195, 69, 84], [[5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (shortKey w = b123.1)) = true := by decide +kernel

private theorem hc123 : preflight b123 = true := by decide +kernel

private theorem pass123 : (preflight b123 || distinguishes emptyRows b123 || distinguishes emptyOnes b123 || distinguishes emptyPairs b123) = true := by simp only [hc123, Bool.true_or]

def b124 : Bucket := ([196, 73, 89], [[7, 3, 3, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (shortKey w = b124.1)) = true := by decide +kernel

private theorem hc124 : preflight b124 = true := by decide +kernel

private theorem pass124 : (preflight b124 || distinguishes emptyRows b124 || distinguishes emptyOnes b124 || distinguishes emptyPairs b124) = true := by simp only [hc124, Bool.true_or]

def b125 : Bucket := ([197, 71, 84], [[6, 5, 2, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (shortKey w = b125.1)) = true := by decide +kernel

private theorem hc125 : preflight b125 = true := by decide +kernel

private theorem pass125 : (preflight b125 || distinguishes emptyRows b125 || distinguishes emptyOnes b125 || distinguishes emptyPairs b125) = true := by simp only [hc125, Bool.true_or]

def b126 : Bucket := ([198, 68, 84], [[5, 3, 3, 2, 2, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (shortKey w = b126.1)) = true := by decide +kernel

private theorem hc126 : preflight b126 = true := by decide +kernel

private theorem pass126 : (preflight b126 || distinguishes emptyRows b126 || distinguishes emptyOnes b126 || distinguishes emptyPairs b126) = true := by simp only [hc126, Bool.true_or]

def b127 : Bucket := ([198, 69, 84], [[5, 4, 2, 2, 2, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (shortKey w = b127.1)) = true := by decide +kernel

private theorem hc127 : preflight b127 = true := by decide +kernel

private theorem pass127 : (preflight b127 || distinguishes emptyRows b127 || distinguishes emptyOnes b127 || distinguishes emptyPairs b127) = true := by simp only [hc127, Bool.true_or]

def b128 : Bucket := ([199, 69, 85], [[6, 3, 3, 2, 2, 1], [6, 5, 3, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (shortKey w = b128.1)) = true := by decide +kernel

private theorem hc128 : preflight b128 = true := by decide +kernel

private theorem pass128 : (preflight b128 || distinguishes emptyRows b128 || distinguishes emptyOnes b128 || distinguishes emptyPairs b128) = true := by simp only [hc128, Bool.true_or]

def b129 : Bucket := ([200, 70, 86], [[5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs129 : b129.2.all (fun w => decide (shortKey w = b129.1)) = true := by decide +kernel

private theorem hc129 : preflight b129 = true := by decide +kernel

private theorem pass129 : (preflight b129 || distinguishes emptyRows b129 || distinguishes emptyOnes b129 || distinguishes emptyPairs b129) = true := by simp only [hc129, Bool.true_or]

def b130 : Bucket := ([200, 74, 88], [[7, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs130 : b130.2.all (fun w => decide (shortKey w = b130.1)) = true := by decide +kernel

private theorem hc130 : preflight b130 = true := by decide +kernel

private theorem pass130 : (preflight b130 || distinguishes emptyRows b130 || distinguishes emptyOnes b130 || distinguishes emptyPairs b130) = true := by simp only [hc130, Bool.true_or]

def b131 : Bucket := ([202, 67, 82], [[5, 4, 3, 2, 2, 1]])

private theorem hs131 : b131.2.all (fun w => decide (shortKey w = b131.1)) = true := by decide +kernel

private theorem hc131 : preflight b131 = true := by decide +kernel

private theorem pass131 : (preflight b131 || distinguishes emptyRows b131 || distinguishes emptyOnes b131 || distinguishes emptyPairs b131) = true := by simp only [hc131, Bool.true_or]

def b132 : Bucket := ([203, 71, 87], [[5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs132 : b132.2.all (fun w => decide (shortKey w = b132.1)) = true := by decide +kernel

private theorem hc132 : preflight b132 = true := by decide +kernel

private theorem pass132 : (preflight b132 || distinguishes emptyRows b132 || distinguishes emptyOnes b132 || distinguishes emptyPairs b132) = true := by simp only [hc132, Bool.true_or]

def b133 : Bucket := ([205, 70, 87], [[6, 4, 2, 2, 2, 1], [6, 5, 2, 2, 1, 1]])

private theorem hs133 : b133.2.all (fun w => decide (shortKey w = b133.1)) = true := by decide +kernel

private theorem hc133 : preflight b133 = true := by decide +kernel

private theorem pass133 : (preflight b133 || distinguishes emptyRows b133 || distinguishes emptyOnes b133 || distinguishes emptyPairs b133) = true := by simp only [hc133, Bool.true_or]

def b134 : Bucket := ([205, 71, 89], [[6, 3, 2, 2, 2, 1, 1]])

private theorem hs134 : b134.2.all (fun w => decide (shortKey w = b134.1)) = true := by decide +kernel

private theorem hc134 : preflight b134 = true := by decide +kernel

private theorem pass134 : (preflight b134 || distinguishes emptyRows b134 || distinguishes emptyOnes b134 || distinguishes emptyPairs b134) = true := by simp only [hc134, Bool.true_or]

def b135 : Bucket := ([205, 73, 89], [[6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs135 : b135.2.all (fun w => decide (shortKey w = b135.1)) = true := by decide +kernel

private theorem hc135 : preflight b135 = true := by decide +kernel

private theorem pass135 : (preflight b135 || distinguishes emptyRows b135 || distinguishes emptyOnes b135 || distinguishes emptyPairs b135) = true := by simp only [hc135, Bool.true_or]

def b136 : Bucket := ([210, 72, 92], [[6, 4, 3, 1, 1, 1, 1]])

private theorem hs136 : b136.2.all (fun w => decide (shortKey w = b136.1)) = true := by decide +kernel

private theorem hc136 : preflight b136 = true := by decide +kernel

private theorem pass136 : (preflight b136 || distinguishes emptyRows b136 || distinguishes emptyOnes b136 || distinguishes emptyPairs b136) = true := by simp only [hc136, Bool.true_or]

def b137 : Bucket := ([211, 73, 93], [[6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs137 : b137.2.all (fun w => decide (shortKey w = b137.1)) = true := by decide +kernel

private theorem hc137 : preflight b137 = true := by decide +kernel

private theorem pass137 : (preflight b137 || distinguishes emptyRows b137 || distinguishes emptyOnes b137 || distinguishes emptyPairs b137) = true := by simp only [hc137, Bool.true_or]

def b138 : Bucket := ([214, 72, 94], [[6, 3, 3, 2, 1, 1, 1]])

private theorem hs138 : b138.2.all (fun w => decide (shortKey w = b138.1)) = true := by decide +kernel

private theorem hc138 : preflight b138 = true := by decide +kernel

private theorem pass138 : (preflight b138 || distinguishes emptyRows b138 || distinguishes emptyOnes b138 || distinguishes emptyPairs b138) = true := by simp only [hc138, Bool.true_or]

def b139 : Bucket := ([215, 74, 95], [[7, 3, 2, 2, 1, 1, 1], [7, 4, 2, 1, 1, 1, 1]])

private theorem hs139 : b139.2.all (fun w => decide (shortKey w = b139.1)) = true := by decide +kernel

private theorem hc139 : preflight b139 = true := by decide +kernel

private theorem pass139 : (preflight b139 || distinguishes emptyRows b139 || distinguishes emptyOnes b139 || distinguishes emptyPairs b139) = true := by simp only [hc139, Bool.true_or]

def b140 : Bucket := ([216, 70, 90], [[5, 4, 3, 2, 1, 1, 1]])

private theorem hs140 : b140.2.all (fun w => decide (shortKey w = b140.1)) = true := by decide +kernel

private theorem hc140 : preflight b140 = true := by decide +kernel

private theorem pass140 : (preflight b140 || distinguishes emptyRows b140 || distinguishes emptyOnes b140 || distinguishes emptyPairs b140) = true := by simp only [hc140, Bool.true_or]

def b141 : Bucket := ([223, 73, 97], [[6, 4, 2, 2, 1, 1, 1]])

private theorem hs141 : b141.2.all (fun w => decide (shortKey w = b141.1)) = true := by decide +kernel

private theorem hc141 : preflight b141 = true := by decide +kernel

private theorem pass141 : (preflight b141 || distinguishes emptyRows b141 || distinguishes emptyOnes b141 || distinguishes emptyPairs b141) = true := by simp only [hc141, Bool.true_or]

def b142 : Bucket := ([230, 71, 96], [[6, 4, 3, 2, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (shortKey w = b142.1)) = true := by decide +kernel

private theorem hc142 : preflight b142 = true := by decide +kernel

private theorem pass142 : (preflight b142 || distinguishes emptyRows b142 || distinguishes emptyOnes b142 || distinguishes emptyPairs b142) = true := by simp only [hc142, Bool.true_or]

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142]

private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows 17).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => preflight g || distinguishes emptyRows g || distinguishes emptyOnes g || distinguishes emptyPairs g) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (shortKey w = g.1))) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 17) (he : E.card = 17)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 17 (fun D E => exact_bucket_pairs_sound 17 table (narrow_covers_from_rows cover)
    (keys_sorted sorted) (fun g hg w hw =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

end AllDiagrams.Compact17

#print axioms AllDiagrams.Compact17.no_collision
