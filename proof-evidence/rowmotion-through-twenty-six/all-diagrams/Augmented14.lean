import AugmentedBuckets

namespace AllDiagrams.Augmented14

set_option maxRecDepth 20000

set_option maxHeartbeats 10000000

def b0 : Bucket := ([1, 0], [[]])

private theorem hs0 : b0.2.all (fun w => decide (augmented w = b0.1)) = true := by decide +kernel

private theorem c0 : preflight b0 = true := by decide +kernel

private theorem pass0 : (preflight b0 || bucketOK (scores b0)) = true := by simp only [c0, Bool.true_or]

def b1 : Bucket := ([2, 0, 1], [[1]])

private theorem hs1 : b1.2.all (fun w => decide (augmented w = b1.1)) = true := by decide +kernel

private theorem c1 : preflight b1 = true := by decide +kernel

private theorem pass1 : (preflight b1 || bucketOK (scores b1)) = true := by simp only [c1, Bool.true_or]

def b2 : Bucket := ([3, 0, 1, 1], [[1, 1], [2]])

private theorem hs2 : b2.2.all (fun w => decide (augmented w = b2.1)) = true := by decide +kernel

private theorem c2 : preflight b2 = true := by decide +kernel

private theorem pass2 : (preflight b2 || bucketOK (scores b2)) = true := by simp only [c2, Bool.true_or]

def b3 : Bucket := ([3, 0, 1, 1, 1, 2], [[2, 1]])

private theorem hs3 : b3.2.all (fun w => decide (augmented w = b3.1)) = true := by decide +kernel

private theorem c3 : preflight b3 = true := by decide +kernel

private theorem pass3 : (preflight b3 || bucketOK (scores b3)) = true := by simp only [c3, Bool.true_or]

def b4 : Bucket := ([4, 0, 1, 1, 1], [[1, 1, 1], [3]])

private theorem hs4 : b4.2.all (fun w => decide (augmented w = b4.1)) = true := by decide +kernel

private theorem c4 : preflight b4 = true := by decide +kernel

private theorem pass4 : (preflight b4 || bucketOK (scores b4)) = true := by simp only [c4, Bool.true_or]

def b5 : Bucket := ([4, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3], [[3, 2, 1]])

private theorem hs5 : b5.2.all (fun w => decide (augmented w = b5.1)) = true := by decide +kernel

private theorem c5 : preflight b5 = true := by decide +kernel

private theorem pass5 : (preflight b5 || bucketOK (scores b5)) = true := by simp only [c5, Bool.true_or]

def b6 : Bucket := ([4, 0, 1, 1, 1, 1, 1, 2, 2, 2], [[2, 2, 1], [3, 2]])

private theorem hs6 : b6.2.all (fun w => decide (augmented w = b6.1)) = true := by decide +kernel

private theorem c6 : preflight b6 = true := by decide +kernel

private theorem pass6 : (preflight b6 || bucketOK (scores b6)) = true := by simp only [c6, Bool.true_or]

def b7 : Bucket := ([4, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2], [[3, 1, 1]])

private theorem hs7 : b7.2.all (fun w => decide (augmented w = b7.1)) = true := by decide +kernel

private theorem c7 : preflight b7 = true := by decide +kernel

private theorem pass7 : (preflight b7 || bucketOK (scores b7)) = true := by simp only [c7, Bool.true_or]

def b8 : Bucket := ([4, 0, 1, 1, 1, 1, 2], [[2, 2]])

private theorem hs8 : b8.2.all (fun w => decide (augmented w = b8.1)) = true := by decide +kernel

private theorem c8 : preflight b8 = true := by decide +kernel

private theorem pass8 : (preflight b8 || bucketOK (scores b8)) = true := by simp only [c8, Bool.true_or]

def b9 : Bucket := ([5, 0, 1, 1, 1, 1], [[1, 1, 1, 1], [4]])

private theorem hs9 : b9.2.all (fun w => decide (augmented w = b9.1)) = true := by decide +kernel

private theorem c9 : preflight b9 = true := by decide +kernel

private theorem pass9 : (preflight b9 || bucketOK (scores b9)) = true := by simp only [c9, Bool.true_or]

def b10 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 3, 2, 1]])

private theorem hs10 : b10.2.all (fun w => decide (augmented w = b10.1)) = true := by decide +kernel

private theorem c10 : preflight b10 = true := by decide +kernel

private theorem pass10 : (preflight b10 || bucketOK (scores b10)) = true := by simp only [c10, Bool.true_or]

def b11 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1], [4, 3, 1, 1]])

private theorem hs11 : b11.2.all (fun w => decide (augmented w = b11.1)) = true := by decide +kernel

private theorem c11 : preflight b11 = true := by decide +kernel

private theorem pass11 : (preflight b11 || bucketOK (scores b11)) = true := by simp only [c11, Bool.true_or]

def b12 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 2, 1], [4, 3, 2]])

private theorem hs12 : b12.2.all (fun w => decide (augmented w = b12.1)) = true := by decide +kernel

private theorem c12 : preflight b12 = true := by decide +kernel

private theorem pass12 : (preflight b12 || bucketOK (scores b12)) = true := by simp only [c12, Bool.true_or]

def b13 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [[3, 3, 1, 1], [4, 2, 2]])

private theorem hs13 : b13.2.all (fun w => decide (augmented w = b13.1)) = true := by decide +kernel

private theorem c13 : preflight b13 = true := by decide +kernel

private theorem pass13 : (preflight b13 || bucketOK (scores b13)) = true := by simp only [c13, Bool.true_or]

def b14 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [[3, 3, 2]])

private theorem hs14 : b14.2.all (fun w => decide (augmented w = b14.1)) = true := by decide +kernel

private theorem c14 : preflight b14 = true := by decide +kernel

private theorem pass14 : (preflight b14 || bucketOK (scores b14)) = true := by simp only [c14, Bool.true_or]

def b15 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1], [4, 3]])

private theorem hs15 : b15.2.all (fun w => decide (augmented w = b15.1)) = true := by decide +kernel

private theorem c15 : preflight b15 = true := by decide +kernel

private theorem pass15 : (preflight b15 || bucketOK (scores b15)) = true := by simp only [c15, Bool.true_or]

def b16 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1]])

private theorem hs16 : b16.2.all (fun w => decide (augmented w = b16.1)) = true := by decide +kernel

private theorem c16 : preflight b16 = true := by decide +kernel

private theorem pass16 : (preflight b16 || bucketOK (scores b16)) = true := by simp only [c16, Bool.true_or]

def b17 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [[2, 2, 2], [3, 3]])

private theorem hs17 : b17.2.all (fun w => decide (augmented w = b17.1)) = true := by decide +kernel

private theorem c17 : preflight b17 = true := by decide +kernel

private theorem pass17 : (preflight b17 || bucketOK (scores b17)) = true := by simp only [c17, Bool.true_or]

def b18 : Bucket := ([5, 0, 1, 1, 1, 1, 1, 2, 2, 2], [[2, 1, 1, 1], [4, 1]])

private theorem hs18 : b18.2.all (fun w => decide (augmented w = b18.1)) = true := by decide +kernel

private theorem c18 : preflight b18 = true := by decide +kernel

private theorem pass18 : (preflight b18 || bucketOK (scores b18)) = true := by simp only [c18, Bool.true_or]

def b19 : Bucket := ([6, 0, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1], [5]])

private theorem hs19 : b19.2.all (fun w => decide (augmented w = b19.1)) = true := by decide +kernel

private theorem c19 : preflight b19 = true := by decide +kernel

private theorem pass19 : (preflight b19 || bucketOK (scores b19)) = true := by simp only [c19, Bool.true_or]

def b20 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [[5, 4, 2, 2, 1]])

private theorem hs20 : b20.2.all (fun w => decide (augmented w = b20.1)) = true := by decide +kernel

private theorem c20 : preflight b20 = true := by decide +kernel

private theorem pass20 : (preflight b20 || bucketOK (scores b20)) = true := by simp only [c20, Bool.true_or]

def b21 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [[5, 3, 3, 2, 1], [5, 4, 3, 1, 1]])

private theorem hs21 : b21.2.all (fun w => decide (augmented w = b21.1)) = true := by decide +kernel

private theorem c21 : preflight b21 = true := by decide +kernel

private theorem pass21 : (preflight b21 || bucketOK (scores b21)) = true := by simp only [c21, Bool.true_or]

def b22 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [[4, 4, 3, 2, 1], [5, 4, 3, 2]])

private theorem hs22 : b22.2.all (fun w => decide (augmented w = b22.1)) = true := by decide +kernel

private theorem c22 : preflight b22 = true := by decide +kernel

private theorem pass22 : (preflight b22 || bucketOK (scores b22)) = true := by simp only [c22, Bool.true_or]

def b23 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[5, 3, 3, 1, 1]])

private theorem hs23 : b23.2.all (fun w => decide (augmented w = b23.1)) = true := by decide +kernel

private theorem c23 : preflight b23 = true := by decide +kernel

private theorem pass23 : (preflight b23 || bucketOK (scores b23)) = true := by simp only [c23, Bool.true_or]

def b24 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 4, 2, 2, 1], [5, 4, 2, 2]])

private theorem hs24 : b24.2.all (fun w => decide (augmented w = b24.1)) = true := by decide +kernel

private theorem c24 : preflight b24 = true := by decide +kernel

private theorem pass24 : (preflight b24 || bucketOK (scores b24)) = true := by simp only [c24, Bool.true_or]

def b25 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4], [[4, 4, 3, 1, 1], [5, 3, 3, 2]])

private theorem hs25 : b25.2.all (fun w => decide (augmented w = b25.1)) = true := by decide +kernel

private theorem c25 : preflight b25 = true := by decide +kernel

private theorem pass25 : (preflight b25 || bucketOK (scores b25)) = true := by simp only [c25, Bool.true_or]

def b26 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 4, 3, 2]])

private theorem hs26 : b26.2.all (fun w => decide (augmented w = b26.1)) = true := by decide +kernel

private theorem c26 : preflight b26 = true := by decide +kernel

private theorem pass26 : (preflight b26 || bucketOK (scores b26)) = true := by simp only [c26, Bool.true_or]

def b27 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 2, 1], [5, 4, 1, 1, 1]])

private theorem hs27 : b27.2.all (fun w => decide (augmented w = b27.1)) = true := by decide +kernel

private theorem c27 : preflight b27 = true := by decide +kernel

private theorem pass27 : (preflight b27 || bucketOK (scores b27)) = true := by simp only [c27, Bool.true_or]

def b28 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 4, 2, 2]])

private theorem hs28 : b28.2.all (fun w => decide (augmented w = b28.1)) = true := by decide +kernel

private theorem c28 : preflight b28 = true := by decide +kernel

private theorem pass28 : (preflight b28 || bucketOK (scores b28)) = true := by simp only [c28, Bool.true_or]

def b29 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 2, 1], [5, 4, 3]])

private theorem hs29 : b29.2.all (fun w => decide (augmented w = b29.1)) = true := by decide +kernel

private theorem c29 : preflight b29 = true := by decide +kernel

private theorem pass29 : (preflight b29 || bucketOK (scores b29)) = true := by simp only [c29, Bool.true_or]

def b30 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 4, 1, 1, 1], [5, 2, 2, 2]])

private theorem hs30 : b30.2.all (fun w => decide (augmented w = b30.1)) = true := by decide +kernel

private theorem c30 : preflight b30 = true := by decide +kernel

private theorem pass30 : (preflight b30 || bucketOK (scores b30)) = true := by simp only [c30, Bool.true_or]

def b31 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 1, 1], [5, 3, 3]])

private theorem hs31 : b31.2.all (fun w => decide (augmented w = b31.1)) = true := by decide +kernel

private theorem c31 : preflight b31 = true := by decide +kernel

private theorem pass31 : (preflight b31 || bucketOK (scores b31)) = true := by simp only [c31, Bool.true_or]

def b32 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 3, 2], [4, 4, 3]])

private theorem hs32 : b32.2.all (fun w => decide (augmented w = b32.1)) = true := by decide +kernel

private theorem c32 : preflight b32 = true := by decide +kernel

private theorem pass32 : (preflight b32 || bucketOK (scores b32)) = true := by simp only [c32, Bool.true_or]

def b33 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 1, 1, 1]])

private theorem hs33 : b33.2.all (fun w => decide (augmented w = b33.1)) = true := by decide +kernel

private theorem c33 : preflight b33 = true := by decide +kernel

private theorem pass33 : (preflight b33 || bucketOK (scores b33)) = true := by simp only [c33, Bool.true_or]

def b34 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 1], [5, 4, 1]])

private theorem hs34 : b34.2.all (fun w => decide (augmented w = b34.1)) = true := by decide +kernel

private theorem c34 : preflight b34 = true := by decide +kernel

private theorem pass34 : (preflight b34 || bucketOK (scores b34)) = true := by simp only [c34, Bool.true_or]

def b35 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1], [5, 4]])

private theorem hs35 : b35.2.all (fun w => decide (augmented w = b35.1)) = true := by decide +kernel

private theorem c35 : preflight b35 = true := by decide +kernel

private theorem pass35 : (preflight b35 || bucketOK (scores b35)) = true := by simp only [c35, Bool.true_or]

def b36 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1]])

private theorem hs36 : b36.2.all (fun w => decide (augmented w = b36.1)) = true := by decide +kernel

private theorem c36 : preflight b36 = true := by decide +kernel

private theorem pass36 : (preflight b36 || bucketOK (scores b36)) = true := by simp only [c36, Bool.true_or]

def b37 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [[3, 2, 2, 2], [4, 4, 1]])

private theorem hs37 : b37.2.all (fun w => decide (augmented w = b37.1)) = true := by decide +kernel

private theorem c37 : preflight b37 = true := by decide +kernel

private theorem pass37 : (preflight b37 || bucketOK (scores b37)) = true := by simp only [c37, Bool.true_or]

def b38 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [[3, 3, 3]])

private theorem hs38 : b38.2.all (fun w => decide (augmented w = b38.1)) = true := by decide +kernel

private theorem c38 : preflight b38 = true := by decide +kernel

private theorem pass38 : (preflight b38 || bucketOK (scores b38)) = true := by simp only [c38, Bool.true_or]

def b39 : Bucket := ([6, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2], [4, 4]])

private theorem hs39 : b39.2.all (fun w => decide (augmented w = b39.1)) = true := by decide +kernel

private theorem c39 : preflight b39 = true := by decide +kernel

private theorem pass39 : (preflight b39 || bucketOK (scores b39)) = true := by simp only [c39, Bool.true_or]

def b40 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1], [6]])

private theorem hs40 : b40.2.all (fun w => decide (augmented w = b40.1)) = true := by decide +kernel

private theorem c40 : preflight b40 = true := by decide +kernel

private theorem pass40 : (preflight b40 || bucketOK (scores b40)) = true := by simp only [c40, Bool.true_or]

def b41 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 5, 1, 1, 1, 1], [6, 2, 2, 2, 2]])

private theorem hs41 : b41.2.all (fun w => decide (augmented w = b41.1)) = true := by decide +kernel

private theorem c41 : preflight b41 = true := by decide +kernel

private theorem pass41 : (preflight b41 || bucketOK (scores b41)) = true := by simp only [c41, Bool.true_or]

def b42 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 3, 1, 1], [6, 4, 4]])

private theorem hs42 : b42.2.all (fun w => decide (augmented w = b42.1)) = true := by decide +kernel

private theorem c42 : preflight b42 = true := by decide +kernel

private theorem pass42 : (preflight b42 || bucketOK (scores b42)) = true := by simp only [c42, Bool.true_or]

def b43 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 3, 2], [5, 5, 4]])

private theorem hs43 : b43.2.all (fun w => decide (augmented w = b43.1)) = true := by decide +kernel

private theorem c43 : preflight b43 = true := by decide +kernel

private theorem pass43 : (preflight b43 || bucketOK (scores b43)) = true := by simp only [c43, Bool.true_or]

def b44 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 3, 3, 3], [4, 4, 4, 1]])

private theorem hs44 : b44.2.all (fun w => decide (augmented w = b44.1)) = true := by decide +kernel

private theorem c44 : preflight b44 = true := by decide +kernel

private theorem pass44 : (preflight b44 || bucketOK (scores b44)) = true := by simp only [c44, Bool.true_or]

def b45 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 3, 3], [4, 4, 4]])

private theorem hs45 : b45.2.all (fun w => decide (augmented w = b45.1)) = true := by decide +kernel

private theorem c45 : preflight b45 = true := by decide +kernel

private theorem pass45 : (preflight b45 || bucketOK (scores b45)) = true := by simp only [c45, Bool.true_or]

def b46 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 1], [6, 5]])

private theorem hs46 : b46.2.all (fun w => decide (augmented w = b46.1)) = true := by decide +kernel

private theorem c46 : preflight b46 = true := by decide +kernel

private theorem pass46 : (preflight b46 || bucketOK (scores b46)) = true := by simp only [c46, Bool.true_or]

def b47 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[6, 1, 1, 1, 1, 1]])

private theorem hs47 : b47.2.all (fun w => decide (augmented w = b47.1)) = true := by decide +kernel

private theorem c47 : preflight b47 = true := by decide +kernel

private theorem pass47 : (preflight b47 || bucketOK (scores b47)) = true := by simp only [c47, Bool.true_or]

def b48 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2], [5, 5]])

private theorem hs48 : b48.2.all (fun w => decide (augmented w = b48.1)) = true := by decide +kernel

private theorem c48 : preflight b48 = true := by decide +kernel

private theorem pass48 : (preflight b48 || bucketOK (scores b48)) = true := by simp only [c48, Bool.true_or]

def b49 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1], [6, 2, 1]])

private theorem hs49 : b49.2.all (fun w => decide (augmented w = b49.1)) = true := by decide +kernel

private theorem c49 : preflight b49 = true := by decide +kernel

private theorem pass49 : (preflight b49 || bucketOK (scores b49)) = true := by simp only [c49, Bool.true_or]

def b50 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1], [6, 2]])

private theorem hs50 : b50.2.all (fun w => decide (augmented w = b50.1)) = true := by decide +kernel

private theorem c50 : preflight b50 = true := by decide +kernel

private theorem pass50 : (preflight b50 || bucketOK (scores b50)) = true := by simp only [c50, Bool.true_or]

def b51 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1], [6, 1, 1]])

private theorem hs51 : b51.2.all (fun w => decide (augmented w = b51.1)) = true := by decide +kernel

private theorem c51 : preflight b51 = true := by decide +kernel

private theorem pass51 : (preflight b51 || bucketOK (scores b51)) = true := by simp only [c51, Bool.true_or]

def b52 : Bucket := ([7, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1], [6, 1]])

private theorem hs52 : b52.2.all (fun w => decide (augmented w = b52.1)) = true := by decide +kernel

private theorem c52 : preflight b52 = true := by decide +kernel

private theorem pass52 : (preflight b52 || bucketOK (scores b52)) = true := by simp only [c52, Bool.true_or]

def b53 : Bucket := ([7, 0, 1, 1, 1, 1, 2, 2], [[2, 1, 1], [3, 1]])

private theorem hs53 : b53.2.all (fun w => decide (augmented w = b53.1)) = true := by decide +kernel

private theorem c53 : preflight b53 = true := by decide +kernel

private theorem pass53 : (preflight b53 || bucketOK (scores b53)) = true := by simp only [c53, Bool.true_or]

def b54 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1], [7]])

private theorem hs54 : b54.2.all (fun w => decide (augmented w = b54.1)) = true := by decide +kernel

private theorem c54 : preflight b54 = true := by decide +kernel

private theorem pass54 : (preflight b54 || bucketOK (scores b54)) = true := by simp only [c54, Bool.true_or]

def b55 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[7, 2, 1, 1, 1, 1, 1]])

private theorem hs55 : b55.2.all (fun w => decide (augmented w = b55.1)) = true := by decide +kernel

private theorem c55 : preflight b55 = true := by decide +kernel

private theorem pass55 : (preflight b55 || bucketOK (scores b55)) = true := by simp only [c55, Bool.true_or]

def b56 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 2, 2], [6, 6, 1, 1]])

private theorem hs56 : b56.2.all (fun w => decide (augmented w = b56.1)) = true := by decide +kernel

private theorem c56 : preflight b56 = true := by decide +kernel

private theorem pass56 : (preflight b56 || bucketOK (scores b56)) = true := by simp only [c56, Bool.true_or]

def b57 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 2, 2], [6, 6, 2]])

private theorem hs57 : b57.2.all (fun w => decide (augmented w = b57.1)) = true := by decide +kernel

private theorem c57 : preflight b57 = true := by decide +kernel

private theorem pass57 : (preflight b57 || bucketOK (scores b57)) = true := by simp only [c57, Bool.true_or]

def b58 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2, 2, 1], [7, 6, 1]])

private theorem hs58 : b58.2.all (fun w => decide (augmented w = b58.1)) = true := by decide +kernel

private theorem c58 : preflight b58 = true := by decide +kernel

private theorem pass58 : (preflight b58 || bucketOK (scores b58)) = true := by simp only [c58, Bool.true_or]

def b59 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 2, 1], [7, 6]])

private theorem hs59 : b59.2.all (fun w => decide (augmented w = b59.1)) = true := by decide +kernel

private theorem c59 : preflight b59 = true := by decide +kernel

private theorem pass59 : (preflight b59 || bucketOK (scores b59)) = true := by simp only [c59, Bool.true_or]

def b60 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[7, 1, 1, 1, 1, 1, 1]])

private theorem hs60 : b60.2.all (fun w => decide (augmented w = b60.1)) = true := by decide +kernel

private theorem c60 : preflight b60 = true := by decide +kernel

private theorem pass60 : (preflight b60 || bucketOK (scores b60)) = true := by simp only [c60, Bool.true_or]

def b61 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2, 2], [6, 6, 1]])

private theorem hs61 : b61.2.all (fun w => decide (augmented w = b61.1)) = true := by decide +kernel

private theorem c61 : preflight b61 = true := by decide +kernel

private theorem pass61 : (preflight b61 || bucketOK (scores b61)) = true := by simp only [c61, Bool.true_or]

def b62 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 2], [6, 6]])

private theorem hs62 : b62.2.all (fun w => decide (augmented w = b62.1)) = true := by decide +kernel

private theorem c62 : preflight b62 = true := by decide +kernel

private theorem pass62 : (preflight b62 || bucketOK (scores b62)) = true := by simp only [c62, Bool.true_or]

def b63 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1, 1, 1], [7, 2, 1, 1]])

private theorem hs63 : b63.2.all (fun w => decide (augmented w = b63.1)) = true := by decide +kernel

private theorem c63 : preflight b63 = true := by decide +kernel

private theorem pass63 : (preflight b63 || bucketOK (scores b63)) = true := by simp only [c63, Bool.true_or]

def b64 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1, 1, 1], [7, 3, 1]])

private theorem hs64 : b64.2.all (fun w => decide (augmented w = b64.1)) = true := by decide +kernel

private theorem c64 : preflight b64 = true := by decide +kernel

private theorem pass64 : (preflight b64 || bucketOK (scores b64)) = true := by simp only [c64, Bool.true_or]

def b65 : Bucket := ([8, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[4, 2, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (augmented w = b65.1)) = true := by decide +kernel

private theorem c65 : preflight b65 = true := by decide +kernel

private theorem pass65 : (preflight b65 || bucketOK (scores b65)) = true := by simp only [c65, Bool.true_or]

def b66 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1], [8]])

private theorem hs66 : b66.2.all (fun w => decide (augmented w = b66.1)) = true := by decide +kernel

private theorem c66 : preflight b66 = true := by decide +kernel

private theorem pass66 : (preflight b66 || bucketOK (scores b66)) = true := by simp only [c66, Bool.true_or]

def b67 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 2, 2], [7, 7]])

private theorem hs67 : b67.2.all (fun w => decide (augmented w = b67.1)) = true := by decide +kernel

private theorem c67 : preflight b67 = true := by decide +kernel

private theorem pass67 : (preflight b67 || bucketOK (scores b67)) = true := by simp only [c67, Bool.true_or]

def b68 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [[4, 3, 2, 1, 1, 1, 1, 1], [8, 3, 2, 1]])

private theorem hs68 : b68.2.all (fun w => decide (augmented w = b68.1)) = true := by decide +kernel

private theorem c68 : preflight b68 = true := by decide +kernel

private theorem pass68 : (preflight b68 || bucketOK (scores b68)) = true := by simp only [c68, Bool.true_or]

def b69 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 3, 1, 1, 1, 1, 1, 1], [8, 2, 2, 1]])

private theorem hs69 : b69.2.all (fun w => decide (augmented w = b69.1)) = true := by decide +kernel

private theorem c69 : preflight b69 = true := by decide +kernel

private theorem pass69 : (preflight b69 || bucketOK (scores b69)) = true := by simp only [c69, Bool.true_or]

def b70 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1, 1, 1, 1, 1], [8, 3, 1, 1]])

private theorem hs70 : b70.2.all (fun w => decide (augmented w = b70.1)) = true := by decide +kernel

private theorem c70 : preflight b70 = true := by decide +kernel

private theorem pass70 : (preflight b70 || bucketOK (scores b70)) = true := by simp only [c70, Bool.true_or]

def b71 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 1, 1, 1, 1, 1], [8, 3, 2]])

private theorem hs71 : b71.2.all (fun w => decide (augmented w = b71.1)) = true := by decide +kernel

private theorem c71 : preflight b71 = true := by decide +kernel

private theorem pass71 : (preflight b71 || bucketOK (scores b71)) = true := by simp only [c71, Bool.true_or]

def b72 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[3, 3, 1, 1, 1, 1, 1, 1], [8, 2, 2]])

private theorem hs72 : b72.2.all (fun w => decide (augmented w = b72.1)) = true := by decide +kernel

private theorem c72 : preflight b72 = true := by decide +kernel

private theorem pass72 : (preflight b72 || bucketOK (scores b72)) = true := by simp only [c72, Bool.true_or]

def b73 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1, 1, 1], [8, 3]])

private theorem hs73 : b73.2.all (fun w => decide (augmented w = b73.1)) = true := by decide +kernel

private theorem c73 : preflight b73 = true := by decide +kernel

private theorem pass73 : (preflight b73 || bucketOK (scores b73)) = true := by simp only [c73, Bool.true_or]

def b74 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1, 1, 1], [8, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (augmented w = b74.1)) = true := by decide +kernel

private theorem c74 : preflight b74 = true := by decide +kernel

private theorem pass74 : (preflight b74 || bucketOK (scores b74)) = true := by simp only [c74, Bool.true_or]

def b75 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1], [8, 1]])

private theorem hs75 : b75.2.all (fun w => decide (augmented w = b75.1)) = true := by decide +kernel

private theorem c75 : preflight b75 = true := by decide +kernel

private theorem pass75 : (preflight b75 || bucketOK (scores b75)) = true := by simp only [c75, Bool.true_or]

def b76 : Bucket := ([9, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [[2, 2, 1, 1], [4, 2]])

private theorem hs76 : b76.2.all (fun w => decide (augmented w = b76.1)) = true := by decide +kernel

private theorem c76 : preflight b76 = true := by decide +kernel

private theorem pass76 : (preflight b76 || bucketOK (scores b76)) = true := by simp only [c76, Bool.true_or]

def b77 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1], [9]])

private theorem hs77 : b77.2.all (fun w => decide (augmented w = b77.1)) = true := by decide +kernel

private theorem c77 : preflight b77 = true := by decide +kernel

private theorem pass77 : (preflight b77 || bucketOK (scores b77)) = true := by simp only [c77, Bool.true_or]

def b78 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[5, 3, 2, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (augmented w = b78.1)) = true := by decide +kernel

private theorem c78 : preflight b78 = true := by decide +kernel

private theorem pass78 : (preflight b78 || bucketOK (scores b78)) = true := by simp only [c78, Bool.true_or]

def b79 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1, 1, 1, 1], [9, 2, 1]])

private theorem hs79 : b79.2.all (fun w => decide (augmented w = b79.1)) = true := by decide +kernel

private theorem c79 : preflight b79 = true := by decide +kernel

private theorem pass79 : (preflight b79 || bucketOK (scores b79)) = true := by simp only [c79, Bool.true_or]

def b80 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1, 1, 1], [9, 2]])

private theorem hs80 : b80.2.all (fun w => decide (augmented w = b80.1)) = true := by decide +kernel

private theorem c80 : preflight b80 = true := by decide +kernel

private theorem pass80 : (preflight b80 || bucketOK (scores b80)) = true := by simp only [c80, Bool.true_or]

def b81 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1, 1, 1], [9, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (augmented w = b81.1)) = true := by decide +kernel

private theorem c81 : preflight b81 = true := by decide +kernel

private theorem pass81 : (preflight b81 || bucketOK (scores b81)) = true := by simp only [c81, Bool.true_or]

def b82 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 1, 1], [5, 3, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (augmented w = b82.1)) = true := by decide +kernel

private theorem c82 : preflight b82 = true := by decide +kernel

private theorem pass82 : (preflight b82 || bucketOK (scores b82)) = true := by simp only [c82, Bool.true_or]

def b83 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1], [5, 3, 1]])

private theorem hs83 : b83.2.all (fun w => decide (augmented w = b83.1)) = true := by decide +kernel

private theorem c83 : preflight b83 = true := by decide +kernel

private theorem pass83 : (preflight b83 || bucketOK (scores b83)) = true := by simp only [c83, Bool.true_or]

def b84 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [[3, 2, 1, 1, 1], [5, 2, 1]])

private theorem hs84 : b84.2.all (fun w => decide (augmented w = b84.1)) = true := by decide +kernel

private theorem c84 : preflight b84 = true := by decide +kernel

private theorem pass84 : (preflight b84 || bucketOK (scores b84)) = true := by simp only [c84, Bool.true_or]

def b85 : Bucket := ([10, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1], [5, 2]])

private theorem hs85 : b85.2.all (fun w => decide (augmented w = b85.1)) = true := by decide +kernel

private theorem c85 : preflight b85 = true := by decide +kernel

private theorem pass85 : (preflight b85 || bucketOK (scores b85)) = true := by simp only [c85, Bool.true_or]

def b86 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10]])

private theorem hs86 : b86.2.all (fun w => decide (augmented w = b86.1)) = true := by decide +kernel

private theorem c86 : preflight b86 = true := by decide +kernel

private theorem pass86 : (preflight b86 || bucketOK (scores b86)) = true := by simp only [c86, Bool.true_or]

def b87 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [10, 4]])

private theorem hs87 : b87.2.all (fun w => decide (augmented w = b87.1)) = true := by decide +kernel

private theorem c87 : preflight b87 = true := by decide +kernel

private theorem pass87 : (preflight b87 || bucketOK (scores b87)) = true := by simp only [c87, Bool.true_or]

def b88 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 1, 1, 1, 1]])

private theorem hs88 : b88.2.all (fun w => decide (augmented w = b88.1)) = true := by decide +kernel

private theorem c88 : preflight b88 = true := by decide +kernel

private theorem pass88 : (preflight b88 || bucketOK (scores b88)) = true := by simp only [c88, Bool.true_or]

def b89 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [[6, 3, 2, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (augmented w = b89.1)) = true := by decide +kernel

private theorem c89 : preflight b89 = true := by decide +kernel

private theorem pass89 : (preflight b89 || bucketOK (scores b89)) = true := by simp only [c89, Bool.true_or]

def b90 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 3, 2, 2, 1], [5, 4, 2, 1]])

private theorem hs90 : b90.2.all (fun w => decide (augmented w = b90.1)) = true := by decide +kernel

private theorem c90 : preflight b90 = true := by decide +kernel

private theorem pass90 : (preflight b90 || bucketOK (scores b90)) = true := by simp only [c90, Bool.true_or]

def b91 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 1]])

private theorem hs91 : b91.2.all (fun w => decide (augmented w = b91.1)) = true := by decide +kernel

private theorem c91 : preflight b91 = true := by decide +kernel

private theorem pass91 : (preflight b91 || bucketOK (scores b91)) = true := by simp only [c91, Bool.true_or]

def b92 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 1], [5, 4, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (augmented w = b92.1)) = true := by decide +kernel

private theorem c92 : preflight b92 = true := by decide +kernel

private theorem pass92 : (preflight b92 || bucketOK (scores b92)) = true := by simp only [c92, Bool.true_or]

def b93 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 3, 2, 2], [4, 4, 2, 1]])

private theorem hs93 : b93.2.all (fun w => decide (augmented w = b93.1)) = true := by decide +kernel

private theorem c93 : preflight b93 = true := by decide +kernel

private theorem pass93 : (preflight b93 || bucketOK (scores b93)) = true := by simp only [c93, Bool.true_or]

def b94 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2], [4, 4, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (augmented w = b94.1)) = true := by decide +kernel

private theorem c94 : preflight b94 = true := by decide +kernel

private theorem pass94 : (preflight b94 || bucketOK (scores b94)) = true := by simp only [c94, Bool.true_or]

def b95 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1], [5, 2, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (augmented w = b95.1)) = true := by decide +kernel

private theorem c95 : preflight b95 = true := by decide +kernel

private theorem pass95 : (preflight b95 || bucketOK (scores b95)) = true := by simp only [c95, Bool.true_or]

def b96 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1], [5, 3]])

private theorem hs96 : b96.2.all (fun w => decide (augmented w = b96.1)) = true := by decide +kernel

private theorem c96 : preflight b96 = true := by decide +kernel

private theorem pass96 : (preflight b96 || bucketOK (scores b96)) = true := by simp only [c96, Bool.true_or]

def b97 : Bucket := ([11, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [[2, 1, 1, 1, 1], [5, 1]])

private theorem hs97 : b97.2.all (fun w => decide (augmented w = b97.1)) = true := by decide +kernel

private theorem c97 : preflight b97 = true := by decide +kernel

private theorem pass97 : (preflight b97 || bucketOK (scores b97)) = true := by simp only [c97, Bool.true_or]

def b98 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11]])

private theorem hs98 : b98.2.all (fun w => decide (augmented w = b98.1)) = true := by decide +kernel

private theorem c98 : preflight b98 = true := by decide +kernel

private theorem pass98 : (preflight b98 || bucketOK (scores b98)) = true := by simp only [c98, Bool.true_or]

def b99 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 2, 2, 1, 1], [6, 4, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (augmented w = b99.1)) = true := by decide +kernel

private theorem c99 : preflight b99 = true := by decide +kernel

private theorem pass99 : (preflight b99 || bucketOK (scores b99)) = true := by simp only [c99, Bool.true_or]

def b100 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [[4, 3, 3, 2, 1, 1], [6, 4, 3, 1]])

private theorem hs100 : b100.2.all (fun w => decide (augmented w = b100.1)) = true := by decide +kernel

private theorem c100 : preflight b100 = true := by decide +kernel

private theorem pass100 : (preflight b100 || bucketOK (scores b100)) = true := by simp only [c100, Bool.true_or]

def b101 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 3, 3, 1, 1, 1], [6, 3, 3, 1]])

private theorem hs101 : b101.2.all (fun w => decide (augmented w = b101.1)) = true := by decide +kernel

private theorem c101 : preflight b101 = true := by decide +kernel

private theorem pass101 : (preflight b101 || bucketOK (scores b101)) = true := by simp only [c101, Bool.true_or]

def b102 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (augmented w = b102.1)) = true := by decide +kernel

private theorem c102 : preflight b102 = true := by decide +kernel

private theorem pass102 : (preflight b102 || bucketOK (scores b102)) = true := by simp only [c102, Bool.true_or]

def b103 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 1, 1], [6, 4, 2]])

private theorem hs103 : b103.2.all (fun w => decide (augmented w = b103.1)) = true := by decide +kernel

private theorem c103 : preflight b103 = true := by decide +kernel

private theorem pass103 : (preflight b103 || bucketOK (scores b103)) = true := by simp only [c103, Bool.true_or]

def b104 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 3, 3, 1]])

private theorem hs104 : b104.2.all (fun w => decide (augmented w = b104.1)) = true := by decide +kernel

private theorem c104 : preflight b104 = true := by decide +kernel

private theorem pass104 : (preflight b104 || bucketOK (scores b104)) = true := by simp only [c104, Bool.true_or]

def b105 : Bucket := ([12, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1], [6, 3]])

private theorem hs105 : b105.2.all (fun w => decide (augmented w = b105.1)) = true := by decide +kernel

private theorem c105 : preflight b105 = true := by decide +kernel

private theorem pass105 : (preflight b105 || bucketOK (scores b105)) = true := by simp only [c105, Bool.true_or]

def b106 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12]])

private theorem hs106 : b106.2.all (fun w => decide (augmented w = b106.1)) = true := by decide +kernel

private theorem c106 : preflight b106 = true := by decide +kernel

private theorem pass106 : (preflight b106 || bucketOK (scores b106)) = true := by simp only [c106, Bool.true_or]

def b107 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 2]])

private theorem hs107 : b107.2.all (fun w => decide (augmented w = b107.1)) = true := by decide +kernel

private theorem c107 : preflight b107 = true := by decide +kernel

private theorem pass107 : (preflight b107 || bucketOK (scores b107)) = true := by simp only [c107, Bool.true_or]

def b108 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (augmented w = b108.1)) = true := by decide +kernel

private theorem c108 : preflight b108 = true := by decide +kernel

private theorem pass108 : (preflight b108 || bucketOK (scores b108)) = true := by simp only [c108, Bool.true_or]

def b109 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [[4, 3, 2, 2, 1, 1, 1], [7, 4, 2, 1]])

private theorem hs109 : b109.2.all (fun w => decide (augmented w = b109.1)) = true := by decide +kernel

private theorem c109 : preflight b109 = true := by decide +kernel

private theorem pass109 : (preflight b109 || bucketOK (scores b109)) = true := by simp only [c109, Bool.true_or]

def b110 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 4, 2, 2, 2], [5, 5, 2, 2]])

private theorem hs110 : b110.2.all (fun w => decide (augmented w = b110.1)) = true := by decide +kernel

private theorem c110 : preflight b110 = true := by decide +kernel

private theorem pass110 : (preflight b110 || bucketOK (scores b110)) = true := by simp only [c110, Bool.true_or]

def b111 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 1]])

private theorem hs111 : b111.2.all (fun w => decide (augmented w = b111.1)) = true := by decide +kernel

private theorem c111 : preflight b111 = true := by decide +kernel

private theorem pass111 : (preflight b111 || bucketOK (scores b111)) = true := by simp only [c111, Bool.true_or]

def b112 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 3, 2, 1, 1, 1, 1], [7, 3, 2, 1]])

private theorem hs112 : b112.2.all (fun w => decide (augmented w = b112.1)) = true := by decide +kernel

private theorem c112 : preflight b112 = true := by decide +kernel

private theorem pass112 : (preflight b112 || bucketOK (scores b112)) = true := by simp only [c112, Bool.true_or]

def b113 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 4, 2, 1, 1, 1], [6, 3, 2, 2]])

private theorem hs113 : b113.2.all (fun w => decide (augmented w = b113.1)) = true := by decide +kernel

private theorem c113 : preflight b113 = true := by decide +kernel

private theorem pass113 : (preflight b113 || bucketOK (scores b113)) = true := by simp only [c113, Bool.true_or]

def b114 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1, 1, 1, 1], [7, 3, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (augmented w = b114.1)) = true := by decide +kernel

private theorem c114 : preflight b114 = true := by decide +kernel

private theorem pass114 : (preflight b114 || bucketOK (scores b114)) = true := by simp only [c114, Bool.true_or]

def b115 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 1, 1, 1, 1], [7, 3, 2]])

private theorem hs115 : b115.2.all (fun w => decide (augmented w = b115.1)) = true := by decide +kernel

private theorem c115 : preflight b115 = true := by decide +kernel

private theorem pass115 : (preflight b115 || bucketOK (scores b115)) = true := by simp only [c115, Bool.true_or]

def b116 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1, 1], [6, 4]])

private theorem hs116 : b116.2.all (fun w => decide (augmented w = b116.1)) = true := by decide +kernel

private theorem c116 : preflight b116 = true := by decide +kernel

private theorem pass116 : (preflight b116 || bucketOK (scores b116)) = true := by simp only [c116, Bool.true_or]

def b117 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1, 1], [7, 3]])

private theorem hs117 : b117.2.all (fun w => decide (augmented w = b117.1)) = true := by decide +kernel

private theorem c117 : preflight b117 = true := by decide +kernel

private theorem pass117 : (preflight b117 || bucketOK (scores b117)) = true := by simp only [c117, Bool.true_or]

def b118 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1], [6, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (augmented w = b118.1)) = true := by decide +kernel

private theorem c118 : preflight b118 = true := by decide +kernel

private theorem pass118 : (preflight b118 || bucketOK (scores b118)) = true := by simp only [c118, Bool.true_or]

def b119 : Bucket := ([13, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1], [4, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (augmented w = b119.1)) = true := by decide +kernel

private theorem c119 : preflight b119 = true := by decide +kernel

private theorem pass119 : (preflight b119 || bucketOK (scores b119)) = true := by simp only [c119, Bool.true_or]

def b120 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [13]])

private theorem hs120 : b120.2.all (fun w => decide (augmented w = b120.1)) = true := by decide +kernel

private theorem c120 : preflight b120 = true := by decide +kernel

private theorem pass120 : (preflight b120 || bucketOK (scores b120)) = true := by simp only [c120, Bool.true_or]

def b121 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 1, 1, 1, 1], [8, 4, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (augmented w = b121.1)) = true := by decide +kernel

private theorem c121 : preflight b121 = true := by decide +kernel

private theorem pass121 : (preflight b121 || bucketOK (scores b121)) = true := by simp only [c121, Bool.true_or]

def b122 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 2, 1, 1], [7, 5, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (augmented w = b122.1)) = true := by decide +kernel

private theorem c122 : preflight b122 = true := by decide +kernel

private theorem pass122 : (preflight b122 || bucketOK (scores b122)) = true := by simp only [c122, Bool.true_or]

def b123 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2, 1, 1], [7, 5, 1]])

private theorem hs123 : b123.2.all (fun w => decide (augmented w = b123.1)) = true := by decide +kernel

private theorem c123 : preflight b123 = true := by decide +kernel

private theorem pass123 : (preflight b123 || bucketOK (scores b123)) = true := by simp only [c123, Bool.true_or]

def b124 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 1, 1, 1], [7, 4, 1]])

private theorem hs124 : b124.2.all (fun w => decide (augmented w = b124.1)) = true := by decide +kernel

private theorem c124 : preflight b124 = true := by decide +kernel

private theorem pass124 : (preflight b124 || bucketOK (scores b124)) = true := by simp only [c124, Bool.true_or]

def b125 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1, 1, 1], [7, 4]])

private theorem hs125 : b125.2.all (fun w => decide (augmented w = b125.1)) = true := by decide +kernel

private theorem c125 : preflight b125 = true := by decide +kernel

private theorem pass125 : (preflight b125 || bucketOK (scores b125)) = true := by simp only [c125, Bool.true_or]

def b126 : Bucket := ([14, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3], [[3, 2, 2], [3, 3, 1]])

private theorem hs126 : b126.2.all (fun w => decide (augmented w = b126.1)) = true := by decide +kernel

private theorem c126 : preflight b126 = true := by decide +kernel

private theorem pass126 : (preflight b126 || bucketOK (scores b126)) = true := by simp only [c126, Bool.true_or]

def b127 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14]])

private theorem hs127 : b127.2.all (fun w => decide (augmented w = b127.1)) = true := by decide +kernel

private theorem c127 : preflight b127 = true := by decide +kernel

private theorem pass127 : (preflight b127 || bucketOK (scores b127)) = true := by simp only [c127, Bool.true_or]

def b128 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 3, 1, 1, 1, 1, 1], [7, 2, 2, 1, 1, 1]])

private theorem hs128 : b128.2.all (fun w => decide (augmented w = b128.1)) = true := by decide +kernel

private theorem c128 : preflight b128 = true := by decide +kernel

private theorem pass128 : (preflight b128 || bucketOK (scores b128)) = true := by simp only [c128, Bool.true_or]

def b129 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 1, 1], [7, 5]])

private theorem hs129 : b129.2.all (fun w => decide (augmented w = b129.1)) = true := by decide +kernel

private theorem c129 : preflight b129 = true := by decide +kernel

private theorem pass129 : (preflight b129 || bucketOK (scores b129)) = true := by simp only [c129, Bool.true_or]

def b130 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1, 1, 1, 1], [8, 4]])

private theorem hs130 : b130.2.all (fun w => decide (augmented w = b130.1)) = true := by decide +kernel

private theorem c130 : preflight b130 = true := by decide +kernel

private theorem pass130 : (preflight b130 || bucketOK (scores b130)) = true := by simp only [c130, Bool.true_or]

def b131 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4], [[4, 4, 2, 1, 1], [5, 3, 2, 2]])

private theorem hs131 : b131.2.all (fun w => decide (augmented w = b131.1)) = true := by decide +kernel

private theorem c131 : preflight b131 = true := by decide +kernel

private theorem pass131 : (preflight b131 || bucketOK (scores b131)) = true := by simp only [c131, Bool.true_or]

def b132 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1, 1], [6, 3, 1]])

private theorem hs132 : b132.2.all (fun w => decide (augmented w = b132.1)) = true := by decide +kernel

private theorem c132 : preflight b132 = true := by decide +kernel

private theorem pass132 : (preflight b132 || bucketOK (scores b132)) = true := by simp only [c132, Bool.true_or]

def b133 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1], [7, 2]])

private theorem hs133 : b133.2.all (fun w => decide (augmented w = b133.1)) = true := by decide +kernel

private theorem c133 : preflight b133 = true := by decide +kernel

private theorem pass133 : (preflight b133 || bucketOK (scores b133)) = true := by simp only [c133, Bool.true_or]

def b134 : Bucket := ([15, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1], [7, 1]])

private theorem hs134 : b134.2.all (fun w => decide (augmented w = b134.1)) = true := by decide +kernel

private theorem c134 : preflight b134 = true := by decide +kernel

private theorem pass134 : (preflight b134 || bucketOK (scores b134)) = true := by simp only [c134, Bool.true_or]

def b135 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 4, 1, 1, 1, 1, 1, 1], [8, 2, 2, 2]])

private theorem hs135 : b135.2.all (fun w => decide (augmented w = b135.1)) = true := by decide +kernel

private theorem c135 : preflight b135 = true := by decide +kernel

private theorem pass135 : (preflight b135 || bucketOK (scores b135)) = true := by simp only [c135, Bool.true_or]

def b136 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 1, 1, 1, 1, 1], [9, 4, 1]])

private theorem hs136 : b136.2.all (fun w => decide (augmented w = b136.1)) = true := by decide +kernel

private theorem c136 : preflight b136 = true := by decide +kernel

private theorem pass136 : (preflight b136 || bucketOK (scores b136)) = true := by simp only [c136, Bool.true_or]

def b137 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 1, 1, 1], [8, 5]])

private theorem hs137 : b137.2.all (fun w => decide (augmented w = b137.1)) = true := by decide +kernel

private theorem c137 : preflight b137 = true := by decide +kernel

private theorem pass137 : (preflight b137 || bucketOK (scores b137)) = true := by simp only [c137, Bool.true_or]

def b138 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 1, 1, 1, 1, 1], [9, 4]])

private theorem hs138 : b138.2.all (fun w => decide (augmented w = b138.1)) = true := by decide +kernel

private theorem c138 : preflight b138 = true := by decide +kernel

private theorem pass138 : (preflight b138 || bucketOK (scores b138)) = true := by simp only [c138, Bool.true_or]

def b139 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1, 1, 1], [8, 2, 1]])

private theorem hs139 : b139.2.all (fun w => decide (augmented w = b139.1)) = true := by decide +kernel

private theorem c139 : preflight b139 = true := by decide +kernel

private theorem pass139 : (preflight b139 || bucketOK (scores b139)) = true := by simp only [c139, Bool.true_or]

def b140 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1, 1], [8, 2]])

private theorem hs140 : b140.2.all (fun w => decide (augmented w = b140.1)) = true := by decide +kernel

private theorem c140 : preflight b140 = true := by decide +kernel

private theorem pass140 : (preflight b140 || bucketOK (scores b140)) = true := by simp only [c140, Bool.true_or]

def b141 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [[3, 3, 1, 1, 1], [5, 2, 2]])

private theorem hs141 : b141.2.all (fun w => decide (augmented w = b141.1)) = true := by decide +kernel

private theorem c141 : preflight b141 = true := by decide +kernel

private theorem pass141 : (preflight b141 || bucketOK (scores b141)) = true := by simp only [c141, Bool.true_or]

def b142 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1], [5, 1, 1]])

private theorem hs142 : b142.2.all (fun w => decide (augmented w = b142.1)) = true := by decide +kernel

private theorem c142 : preflight b142 = true := by decide +kernel

private theorem pass142 : (preflight b142 || bucketOK (scores b142)) = true := by simp only [c142, Bool.true_or]

def b143 : Bucket := ([16, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [[3, 2, 1, 1], [4, 2, 1]])

private theorem hs143 : b143.2.all (fun w => decide (augmented w = b143.1)) = true := by decide +kernel

private theorem c143 : preflight b143 = true := by decide +kernel

private theorem pass143 : (preflight b143 || bucketOK (scores b143)) = true := by simp only [c143, Bool.true_or]

def b144 : Bucket := ([17, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 2, 1, 1], [8, 6]])

private theorem hs144 : b144.2.all (fun w => decide (augmented w = b144.1)) = true := by decide +kernel

private theorem c144 : preflight b144 = true := by decide +kernel

private theorem pass144 : (preflight b144 || bucketOK (scores b144)) = true := by simp only [c144, Bool.true_or]

def b145 : Bucket := ([17, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 2, 2, 1, 1, 1, 1], [9, 5]])

private theorem hs145 : b145.2.all (fun w => decide (augmented w = b145.1)) = true := by decide +kernel

private theorem c145 : preflight b145 = true := by decide +kernel

private theorem pass145 : (preflight b145 || bucketOK (scores b145)) = true := by simp only [c145, Bool.true_or]

def b146 : Bucket := ([17, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 3, 1, 1, 1, 1], [6, 2, 2, 1]])

private theorem hs146 : b146.2.all (fun w => decide (augmented w = b146.1)) = true := by decide +kernel

private theorem c146 : preflight b146 = true := by decide +kernel

private theorem pass146 : (preflight b146 || bucketOK (scores b146)) = true := by simp only [c146, Bool.true_or]

def b147 : Bucket := ([17, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 1, 1, 1, 1], [6, 2, 2]])

private theorem hs147 : b147.2.all (fun w => decide (augmented w = b147.1)) = true := by decide +kernel

private theorem c147 : preflight b147 = true := by decide +kernel

private theorem pass147 : (preflight b147 || bucketOK (scores b147)) = true := by simp only [c147, Bool.true_or]

def b148 : Bucket := ([17, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 2, 2], [4, 4, 2]])

private theorem hs148 : b148.2.all (fun w => decide (augmented w = b148.1)) = true := by decide +kernel

private theorem c148 : preflight b148 = true := by decide +kernel

private theorem pass148 : (preflight b148 || bucketOK (scores b148)) = true := by simp only [c148, Bool.true_or]

def b149 : Bucket := ([18, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 1, 1, 1], [7, 4, 2]])

private theorem hs149 : b149.2.all (fun w => decide (augmented w = b149.1)) = true := by decide +kernel

private theorem c149 : preflight b149 = true := by decide +kernel

private theorem pass149 : (preflight b149 || bucketOK (scores b149)) = true := by simp only [c149, Bool.true_or]

def b150 : Bucket := ([18, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1, 1, 1, 1, 1], [9, 3, 1]])

private theorem hs150 : b150.2.all (fun w => decide (augmented w = b150.1)) = true := by decide +kernel

private theorem c150 : preflight b150 = true := by decide +kernel

private theorem pass150 : (preflight b150 || bucketOK (scores b150)) = true := by simp only [c150, Bool.true_or]

def b151 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[6, 1, 1, 1, 1, 1, 1, 1, 1], [9, 1, 1, 1, 1, 1]])

private theorem hs151 : b151.2.all (fun w => decide (augmented w = b151.1)) = true := by decide +kernel

private theorem c151 : preflight b151 = true := by decide +kernel

private theorem pass151 : (preflight b151 || bucketOK (scores b151)) = true := by simp only [c151, Bool.true_or]

def b152 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 1, 1, 1, 1], [8, 4, 2]])

private theorem hs152 : b152.2.all (fun w => decide (augmented w = b152.1)) = true := by decide +kernel

private theorem c152 : preflight b152 = true := by decide +kernel

private theorem pass152 : (preflight b152 || bucketOK (scores b152)) = true := by simp only [c152, Bool.true_or]

def b153 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 3, 2, 2, 2], [5, 5, 2, 1]])

private theorem hs153 : b153.2.all (fun w => decide (augmented w = b153.1)) = true := by decide +kernel

private theorem c153 : preflight b153 = true := by decide +kernel

private theorem pass153 : (preflight b153 || bucketOK (scores b153)) = true := by simp only [c153, Bool.true_or]

def b154 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1, 1, 1, 1], [9, 3]])

private theorem hs154 : b154.2.all (fun w => decide (augmented w = b154.1)) = true := by decide +kernel

private theorem c154 : preflight b154 = true := by decide +kernel

private theorem pass154 : (preflight b154 || bucketOK (scores b154)) = true := by simp only [c154, Bool.true_or]

def b155 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 1, 1, 1], [6, 3, 3]])

private theorem hs155 : b155.2.all (fun w => decide (augmented w = b155.1)) = true := by decide +kernel

private theorem c155 : preflight b155 = true := by decide +kernel

private theorem pass155 : (preflight b155 || bucketOK (scores b155)) = true := by simp only [c155, Bool.true_or]

def b156 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 2], [5, 5, 2]])

private theorem hs156 : b156.2.all (fun w => decide (augmented w = b156.1)) = true := by decide +kernel

private theorem c156 : preflight b156 = true := by decide +kernel

private theorem pass156 : (preflight b156 || bucketOK (scores b156)) = true := by simp only [c156, Bool.true_or]

def b157 : Bucket := ([19, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1, 1], [9, 1]])

private theorem hs157 : b157.2.all (fun w => decide (augmented w = b157.1)) = true := by decide +kernel

private theorem c157 : preflight b157 = true := by decide +kernel

private theorem pass157 : (preflight b157 || bucketOK (scores b157)) = true := by simp only [c157, Bool.true_or]

def b158 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 2, 1, 1, 1], [7, 4, 1, 1, 1]])

private theorem hs158 : b158.2.all (fun w => decide (augmented w = b158.1)) = true := by decide +kernel

private theorem c158 : preflight b158 = true := by decide +kernel

private theorem pass158 : (preflight b158 || bucketOK (scores b158)) = true := by simp only [c158, Bool.true_or]

def b159 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [10, 3]])

private theorem hs159 : b159.2.all (fun w => decide (augmented w = b159.1)) = true := by decide +kernel

private theorem c159 : preflight b159 = true := by decide +kernel

private theorem pass159 : (preflight b159 || bucketOK (scores b159)) = true := by simp only [c159, Bool.true_or]

def b160 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 1, 1, 1, 1], [7, 3, 3]])

private theorem hs160 : b160.2.all (fun w => decide (augmented w = b160.1)) = true := by decide +kernel

private theorem c160 : preflight b160 = true := by decide +kernel

private theorem pass160 : (preflight b160 || bucketOK (scores b160)) = true := by simp only [c160, Bool.true_or]

def b161 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 2, 2], [5, 5, 3]])

private theorem hs161 : b161.2.all (fun w => decide (augmented w = b161.1)) = true := by decide +kernel

private theorem c161 : preflight b161 = true := by decide +kernel

private theorem pass161 : (preflight b161 || bucketOK (scores b161)) = true := by simp only [c161, Bool.true_or]

def b162 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4], [[4, 3, 2, 1, 1], [5, 3, 2, 1]])

private theorem hs162 : b162.2.all (fun w => decide (augmented w = b162.1)) = true := by decide +kernel

private theorem c162 : preflight b162 = true := by decide +kernel

private theorem pass162 : (preflight b162 || bucketOK (scores b162)) = true := by simp only [c162, Bool.true_or]

def b163 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2], [5, 5, 1]])

private theorem hs163 : b163.2.all (fun w => decide (augmented w = b163.1)) = true := by decide +kernel

private theorem c163 : preflight b163 = true := by decide +kernel

private theorem pass163 : (preflight b163 || bucketOK (scores b163)) = true := by simp only [c163, Bool.true_or]

def b164 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 3, 1, 1, 1], [5, 2, 2, 1]])

private theorem hs164 : b164.2.all (fun w => decide (augmented w = b164.1)) = true := by decide +kernel

private theorem c164 : preflight b164 = true := by decide +kernel

private theorem pass164 : (preflight b164 || bucketOK (scores b164)) = true := by simp only [c164, Bool.true_or]

def b165 : Bucket := ([20, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [[3, 2, 2, 1], [4, 3, 1]])

private theorem hs165 : b165.2.all (fun w => decide (augmented w = b165.1)) = true := by decide +kernel

private theorem c165 : preflight b165 = true := by decide +kernel

private theorem pass165 : (preflight b165 || bucketOK (scores b165)) = true := by simp only [c165, Bool.true_or]

def b166 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [11, 3]])

private theorem hs166 : b166.2.all (fun w => decide (augmented w = b166.1)) = true := by decide +kernel

private theorem c166 : preflight b166 = true := by decide +kernel

private theorem pass166 : (preflight b166 || bucketOK (scores b166)) = true := by simp only [c166, Bool.true_or]

def b167 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 1, 1, 1, 1, 1], [8, 3, 3]])

private theorem hs167 : b167.2.all (fun w => decide (augmented w = b167.1)) = true := by decide +kernel

private theorem c167 : preflight b167 = true := by decide +kernel

private theorem pass167 : (preflight b167 || bucketOK (scores b167)) = true := by simp only [c167, Bool.true_or]

def b168 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 2, 1, 1], [7, 5, 2]])

private theorem hs168 : b168.2.all (fun w => decide (augmented w = b168.1)) = true := by decide +kernel

private theorem c168 : preflight b168 = true := by decide +kernel

private theorem pass168 : (preflight b168 || bucketOK (scores b168)) = true := by simp only [c168, Bool.true_or]

def b169 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 1, 1, 1]])

private theorem hs169 : b169.2.all (fun w => decide (augmented w = b169.1)) = true := by decide +kernel

private theorem c169 : preflight b169 = true := by decide +kernel

private theorem pass169 : (preflight b169 || bucketOK (scores b169)) = true := by simp only [c169, Bool.true_or]

def b170 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2]])

private theorem hs170 : b170.2.all (fun w => decide (augmented w = b170.1)) = true := by decide +kernel

private theorem c170 : preflight b170 = true := by decide +kernel

private theorem pass170 : (preflight b170 || bucketOK (scores b170)) = true := by simp only [c170, Bool.true_or]

def b171 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 3, 2, 1, 1, 1], [6, 3, 2, 1]])

private theorem hs171 : b171.2.all (fun w => decide (augmented w = b171.1)) = true := by decide +kernel

private theorem c171 : preflight b171 = true := by decide +kernel

private theorem pass171 : (preflight b171 || bucketOK (scores b171)) = true := by simp only [c171, Bool.true_or]

def b172 : Bucket := ([21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1], [5, 1, 1, 1]])

private theorem hs172 : b172.2.all (fun w => decide (augmented w = b172.1)) = true := by decide +kernel

private theorem c172 : preflight b172 = true := by decide +kernel

private theorem pass172 : (preflight b172 || bucketOK (scores b172)) = true := by simp only [c172, Bool.true_or]

def b173 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 2, 1]])

private theorem hs173 : b173.2.all (fun w => decide (augmented w = b173.1)) = true := by decide +kernel

private theorem c173 : preflight b173 = true := by decide +kernel

private theorem pass173 : (preflight b173 || bucketOK (scores b173)) = true := by simp only [c173, Bool.true_or]

def b174 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 2]])

private theorem hs174 : b174.2.all (fun w => decide (augmented w = b174.1)) = true := by decide +kernel

private theorem c174 : preflight b174 = true := by decide +kernel

private theorem pass174 : (preflight b174 || bucketOK (scores b174)) = true := by simp only [c174, Bool.true_or]

def b175 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 1, 1, 1, 1, 1], [7, 2, 1, 1, 1, 1]])

private theorem hs175 : b175.2.all (fun w => decide (augmented w = b175.1)) = true := by decide +kernel

private theorem c175 : preflight b175 = true := by decide +kernel

private theorem pass175 : (preflight b175 || bucketOK (scores b175)) = true := by simp only [c175, Bool.true_or]

def b176 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 1, 1, 1, 1], [7, 3, 1, 1, 1]])

private theorem hs176 : b176.2.all (fun w => decide (augmented w = b176.1)) = true := by decide +kernel

private theorem c176 : preflight b176 = true := by decide +kernel

private theorem pass176 : (preflight b176 || bucketOK (scores b176)) = true := by simp only [c176, Bool.true_or]

def b177 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [[4, 3, 2, 2, 1, 1], [6, 4, 2, 1]])

private theorem hs177 : b177.2.all (fun w => decide (augmented w = b177.1)) = true := by decide +kernel

private theorem c177 : preflight b177 = true := by decide +kernel

private theorem pass177 : (preflight b177 || bucketOK (scores b177)) = true := by simp only [c177, Bool.true_or]

def b178 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1, 1, 1], [6, 3, 1, 1]])

private theorem hs178 : b178.2.all (fun w => decide (augmented w = b178.1)) = true := by decide +kernel

private theorem c178 : preflight b178 = true := by decide +kernel

private theorem pass178 : (preflight b178 || bucketOK (scores b178)) = true := by simp only [c178, Bool.true_or]

def b179 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1, 1], [6, 2, 1, 1]])

private theorem hs179 : b179.2.all (fun w => decide (augmented w = b179.1)) = true := by decide +kernel

private theorem c179 : preflight b179 = true := by decide +kernel

private theorem pass179 : (preflight b179 || bucketOK (scores b179)) = true := by simp only [c179, Bool.true_or]

def b180 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 1, 1], [5, 3, 2]])

private theorem hs180 : b180.2.all (fun w => decide (augmented w = b180.1)) = true := by decide +kernel

private theorem c180 : preflight b180 = true := by decide +kernel

private theorem pass180 : (preflight b180 || bucketOK (scores b180)) = true := by simp only [c180, Bool.true_or]

def b181 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1, 1], [7, 2, 1]])

private theorem hs181 : b181.2.all (fun w => decide (augmented w = b181.1)) = true := by decide +kernel

private theorem c181 : preflight b181 = true := by decide +kernel

private theorem pass181 : (preflight b181 || bucketOK (scores b181)) = true := by simp only [c181, Bool.true_or]

def b182 : Bucket := ([22, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1], [7, 1, 1]])

private theorem hs182 : b182.2.all (fun w => decide (augmented w = b182.1)) = true := by decide +kernel

private theorem c182 : preflight b182 = true := by decide +kernel

private theorem pass182 : (preflight b182 || bucketOK (scores b182)) = true := by simp only [c182, Bool.true_or]

def b183 : Bucket := ([23, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [[5, 4, 2, 1, 1, 1], [6, 3, 2, 2, 1]])

private theorem hs183 : b183.2.all (fun w => decide (augmented w = b183.1)) = true := by decide +kernel

private theorem c183 : preflight b183 = true := by decide +kernel

private theorem pass183 : (preflight b183 || bucketOK (scores b183)) = true := by simp only [c183, Bool.true_or]

def b184 : Bucket := ([23, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 1, 1, 1, 1, 1, 1], [8, 2, 1, 1, 1, 1]])

private theorem hs184 : b184.2.all (fun w => decide (augmented w = b184.1)) = true := by decide +kernel

private theorem c184 : preflight b184 = true := by decide +kernel

private theorem pass184 : (preflight b184 || bucketOK (scores b184)) = true := by simp only [c184, Bool.true_or]

def b185 : Bucket := ([23, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [[4, 4, 2, 2, 1, 1], [6, 4, 2, 2]])

private theorem hs185 : b185.2.all (fun w => decide (augmented w = b185.1)) = true := by decide +kernel

private theorem c185 : preflight b185 = true := by decide +kernel

private theorem pass185 : (preflight b185 || bucketOK (scores b185)) = true := by simp only [c185, Bool.true_or]

def b186 : Bucket := ([23, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 1]])

private theorem hs186 : b186.2.all (fun w => decide (augmented w = b186.1)) = true := by decide +kernel

private theorem c186 : preflight b186 = true := by decide +kernel

private theorem pass186 : (preflight b186 || bucketOK (scores b186)) = true := by simp only [c186, Bool.true_or]

def b187 : Bucket := ([23, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [[3, 3, 3, 1], [4, 3, 3]])

private theorem hs187 : b187.2.all (fun w => decide (augmented w = b187.1)) = true := by decide +kernel

private theorem c187 : preflight b187 = true := by decide +kernel

private theorem pass187 : (preflight b187 || bucketOK (scores b187)) = true := by simp only [c187, Bool.true_or]

def b188 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 2, 1, 1, 1], [7, 4, 3]])

private theorem hs188 : b188.2.all (fun w => decide (augmented w = b188.1)) = true := by decide +kernel

private theorem c188 : preflight b188 = true := by decide +kernel

private theorem pass188 : (preflight b188 || bucketOK (scores b188)) = true := by simp only [c188, Bool.true_or]

def b189 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 4, 1, 1, 1, 1], [6, 2, 2, 2, 1]])

private theorem hs189 : b189.2.all (fun w => decide (augmented w = b189.1)) = true := by decide +kernel

private theorem c189 : preflight b189 = true := by decide +kernel

private theorem pass189 : (preflight b189 || bucketOK (scores b189)) = true := by simp only [c189, Bool.true_or]

def b190 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 2, 1, 1], [6, 4, 1, 1, 1]])

private theorem hs190 : b190.2.all (fun w => decide (augmented w = b190.1)) = true := by decide +kernel

private theorem c190 : preflight b190 = true := by decide +kernel

private theorem pass190 : (preflight b190 || bucketOK (scores b190)) = true := by simp only [c190, Bool.true_or]

def b191 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 3, 3, 2, 1], [5, 4, 3, 1]])

private theorem hs191 : b191.2.all (fun w => decide (augmented w = b191.1)) = true := by decide +kernel

private theorem c191 : preflight b191 = true := by decide +kernel

private theorem pass191 : (preflight b191 || bucketOK (scores b191)) = true := by simp only [c191, Bool.true_or]

def b192 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 1, 1, 1, 1], [6, 2, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (augmented w = b192.1)) = true := by decide +kernel

private theorem c192 : preflight b192 = true := by decide +kernel

private theorem pass192 : (preflight b192 || bucketOK (scores b192)) = true := by simp only [c192, Bool.true_or]

def b193 : Bucket := ([24, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 1, 1], [3, 3, 2, 2, 1], [5, 4, 2], [6, 4, 1]])

private theorem hs193 : b193.2.all (fun w => decide (augmented w = b193.1)) = true := by decide +kernel

private theorem c193 : bucketOK (scores b193) = true := by decide +kernel

private theorem pass193 : (preflight b193 || bucketOK (scores b193)) = true := by simp only [c193, Bool.or_true]

def b194 : Bucket := ([25, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 4, 2, 1, 1, 1, 1], [7, 3, 2, 2]])

private theorem hs194 : b194.2.all (fun w => decide (augmented w = b194.1)) = true := by decide +kernel

private theorem c194 : preflight b194 = true := by decide +kernel

private theorem pass194 : (preflight b194 || bucketOK (scores b194)) = true := by simp only [c194, Bool.true_or]

def b195 : Bucket := ([25, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[6, 1, 1, 1, 1, 1, 1, 1], [8, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (augmented w = b195.1)) = true := by decide +kernel

private theorem c195 : preflight b195 = true := by decide +kernel

private theorem pass195 : (preflight b195 || bucketOK (scores b195)) = true := by simp only [c195, Bool.true_or]

def b196 : Bucket := ([25, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 4, 1, 1, 1, 1], [6, 2, 2, 2]])

private theorem hs196 : b196.2.all (fun w => decide (augmented w = b196.1)) = true := by decide +kernel

private theorem c196 : preflight b196 = true := by decide +kernel

private theorem pass196 : (preflight b196 || bucketOK (scores b196)) = true := by simp only [c196, Bool.true_or]

def b197 : Bucket := ([25, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1, 1, 1, 1], [8, 3, 1]])

private theorem hs197 : b197.2.all (fun w => decide (augmented w = b197.1)) = true := by decide +kernel

private theorem c197 : preflight b197 = true := by decide +kernel

private theorem pass197 : (preflight b197 || bucketOK (scores b197)) = true := by simp only [c197, Bool.true_or]

def b198 : Bucket := ([25, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1, 1], [8, 1, 1]])

private theorem hs198 : b198.2.all (fun w => decide (augmented w = b198.1)) = true := by decide +kernel

private theorem c198 : preflight b198 = true := by decide +kernel

private theorem pass198 : (preflight b198 || bucketOK (scores b198)) = true := by simp only [c198, Bool.true_or]

def b199 : Bucket := ([26, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 4, 1, 1, 1, 1, 1], [7, 2, 2, 2, 1]])

private theorem hs199 : b199.2.all (fun w => decide (augmented w = b199.1)) = true := by decide +kernel

private theorem c199 : preflight b199 = true := by decide +kernel

private theorem pass199 : (preflight b199 || bucketOK (scores b199)) = true := by simp only [c199, Bool.true_or]

def b200 : Bucket := ([26, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 1, 1, 1, 1, 1, 1, 1], [9, 2, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (augmented w = b200.1)) = true := by decide +kernel

private theorem c200 : preflight b200 = true := by decide +kernel

private theorem pass200 : (preflight b200 || bucketOK (scores b200)) = true := by simp only [c200, Bool.true_or]

def b201 : Bucket := ([26, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 4, 1, 1, 1, 1, 1], [7, 2, 2, 2]])

private theorem hs201 : b201.2.all (fun w => decide (augmented w = b201.1)) = true := by decide +kernel

private theorem c201 : preflight b201 = true := by decide +kernel

private theorem pass201 : (preflight b201 || bucketOK (scores b201)) = true := by simp only [c201, Bool.true_or]

def b202 : Bucket := ([27, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [13, 1]])

private theorem hs202 : b202.2.all (fun w => decide (augmented w = b202.1)) = true := by decide +kernel

private theorem c202 : preflight b202 = true := by decide +kernel

private theorem pass202 : (preflight b202 || bucketOK (scores b202)) = true := by simp only [c202, Bool.true_or]

def b203 : Bucket := ([27, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [[4, 3, 2, 2, 2, 1], [6, 5, 2, 1]])

private theorem hs203 : b203.2.all (fun w => decide (augmented w = b203.1)) = true := by decide +kernel

private theorem c203 : preflight b203 = true := by decide +kernel

private theorem pass203 : (preflight b203 || bucketOK (scores b203)) = true := by simp only [c203, Bool.true_or]

def b204 : Bucket := ([27, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 3, 3, 2, 2], [5, 5, 3, 1]])

private theorem hs204 : b204.2.all (fun w => decide (augmented w = b204.1)) = true := by decide +kernel

private theorem c204 : preflight b204 = true := by decide +kernel

private theorem pass204 : (preflight b204 || bucketOK (scores b204)) = true := by simp only [c204, Bool.true_or]

def b205 : Bucket := ([27, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 4, 3, 3], [4, 4, 4, 2]])

private theorem hs205 : b205.2.all (fun w => decide (augmented w = b205.1)) = true := by decide +kernel

private theorem c205 : preflight b205 = true := by decide +kernel

private theorem pass205 : (preflight b205 || bucketOK (scores b205)) = true := by simp only [c205, Bool.true_or]

def b206 : Bucket := ([27, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1, 1], [5, 3, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (augmented w = b206.1)) = true := by decide +kernel

private theorem c206 : preflight b206 = true := by decide +kernel

private theorem pass206 : (preflight b206 || bucketOK (scores b206)) = true := by simp only [c206, Bool.true_or]

def b207 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 3, 1, 1, 1, 1, 1, 1, 1], [9, 2, 2, 1]])

private theorem hs207 : b207.2.all (fun w => decide (augmented w = b207.1)) = true := by decide +kernel

private theorem c207 : preflight b207 = true := by decide +kernel

private theorem pass207 : (preflight b207 || bucketOK (scores b207)) = true := by simp only [c207, Bool.true_or]

def b208 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 2, 2, 1], [6, 5, 3]])

private theorem hs208 : b208.2.all (fun w => decide (augmented w = b208.1)) = true := by decide +kernel

private theorem c208 : preflight b208 = true := by decide +kernel

private theorem pass208 : (preflight b208 || bucketOK (scores b208)) = true := by simp only [c208, Bool.true_or]

def b209 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 3, 3, 3, 1], [5, 4, 4, 1]])

private theorem hs209 : b209.2.all (fun w => decide (augmented w = b209.1)) = true := by decide +kernel

private theorem c209 : preflight b209 = true := by decide +kernel

private theorem pass209 : (preflight b209 || bucketOK (scores b209)) = true := by simp only [c209, Bool.true_or]

def b210 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 2, 1], [6, 5, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (augmented w = b210.1)) = true := by decide +kernel

private theorem c210 : preflight b210 = true := by decide +kernel

private theorem pass210 : (preflight b210 || bucketOK (scores b210)) = true := by simp only [c210, Bool.true_or]

def b211 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 1, 1, 1, 1], [8, 4, 1]])

private theorem hs211 : b211.2.all (fun w => decide (augmented w = b211.1)) = true := by decide +kernel

private theorem c211 : preflight b211 = true := by decide +kernel

private theorem pass211 : (preflight b211 || bucketOK (scores b211)) = true := by simp only [c211, Bool.true_or]

def b212 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 1, 1, 1, 1, 1, 1, 1], [9, 2, 2]])

private theorem hs212 : b212.2.all (fun w => decide (augmented w = b212.1)) = true := by decide +kernel

private theorem c212 : preflight b212 = true := by decide +kernel

private theorem pass212 : (preflight b212 || bucketOK (scores b212)) = true := by simp only [c212, Bool.true_or]

def b213 : Bucket := ([28, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2, 1], [6, 5, 1]])

private theorem hs213 : b213.2.all (fun w => decide (augmented w = b213.1)) = true := by decide +kernel

private theorem c213 : preflight b213 = true := by decide +kernel

private theorem pass213 : (preflight b213 || bucketOK (scores b213)) = true := by simp only [c213, Bool.true_or]

def b214 : Bucket := ([29, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2, 2]])

private theorem hs214 : b214.2.all (fun w => decide (augmented w = b214.1)) = true := by decide +kernel

private theorem c214 : preflight b214 = true := by decide +kernel

private theorem pass214 : (preflight b214 || bucketOK (scores b214)) = true := by simp only [c214, Bool.true_or]

def b215 : Bucket := ([29, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 3, 1, 1, 1, 1], [6, 2, 2, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (augmented w = b215.1)) = true := by decide +kernel

private theorem c215 : preflight b215 = true := by decide +kernel

private theorem pass215 : (preflight b215 || bucketOK (scores b215)) = true := by simp only [c215, Bool.true_or]

def b216 : Bucket := ([29, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1, 1], [7, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (augmented w = b216.1)) = true := by decide +kernel

private theorem c216 : preflight b216 = true := by decide +kernel

private theorem pass216 : (preflight b216 || bucketOK (scores b216)) = true := by simp only [c216, Bool.true_or]

def b217 : Bucket := ([30, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 1, 1, 1], [6, 3, 2]])

private theorem hs217 : b217.2.all (fun w => decide (augmented w = b217.1)) = true := by decide +kernel

private theorem c217 : preflight b217 = true := by decide +kernel

private theorem pass217 : (preflight b217 || bucketOK (scores b217)) = true := by simp only [c217, Bool.true_or]

def b218 : Bucket := ([31, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (augmented w = b218.1)) = true := by decide +kernel

private theorem c218 : preflight b218 = true := by decide +kernel

private theorem pass218 : (preflight b218 || bucketOK (scores b218)) = true := by simp only [c218, Bool.true_or]

def b219 : Bucket := ([31, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [[4, 3, 3, 2], [4, 4, 3, 1]])

private theorem hs219 : b219.2.all (fun w => decide (augmented w = b219.1)) = true := by decide +kernel

private theorem c219 : preflight b219 = true := by decide +kernel

private theorem pass219 : (preflight b219 || bucketOK (scores b219)) = true := by simp only [c219, Bool.true_or]

def b220 : Bucket := ([31, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1, 1], [6, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (augmented w = b220.1)) = true := by decide +kernel

private theorem c220 : preflight b220 = true := by decide +kernel

private theorem pass220 : (preflight b220 || bucketOK (scores b220)) = true := by simp only [c220, Bool.true_or]

def b221 : Bucket := ([32, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 1, 1, 1, 1, 1, 1], [8, 2, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (augmented w = b221.1)) = true := by decide +kernel

private theorem c221 : preflight b221 = true := by decide +kernel

private theorem pass221 : (preflight b221 || bucketOK (scores b221)) = true := by simp only [c221, Bool.true_or]

def b222 : Bucket := ([32, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 2, 2], [5, 5, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (augmented w = b222.1)) = true := by decide +kernel

private theorem c222 : preflight b222 = true := by decide +kernel

private theorem pass222 : (preflight b222 || bucketOK (scores b222)) = true := by simp only [c222, Bool.true_or]

def b223 : Bucket := ([33, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4], [[4, 4, 4, 1, 1], [5, 3, 3, 3]])

private theorem hs223 : b223.2.all (fun w => decide (augmented w = b223.1)) = true := by decide +kernel

private theorem c223 : preflight b223 = true := by decide +kernel

private theorem pass223 : (preflight b223 || bucketOK (scores b223)) = true := by simp only [c223, Bool.true_or]

def b224 : Bucket := ([33, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1, 1, 1, 1], [8, 2, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (augmented w = b224.1)) = true := by decide +kernel

private theorem c224 : preflight b224 = true := by decide +kernel

private theorem pass224 : (preflight b224 || bucketOK (scores b224)) = true := by simp only [c224, Bool.true_or]

def b225 : Bucket := ([33, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4], [[4, 3, 3, 1, 1], [5, 3, 3, 1]])

private theorem hs225 : b225.2.all (fun w => decide (augmented w = b225.1)) = true := by decide +kernel

private theorem c225 : preflight b225 = true := by decide +kernel

private theorem pass225 : (preflight b225 || bucketOK (scores b225)) = true := by simp only [c225, Bool.true_or]

def b226 : Bucket := ([33, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 2], [5, 5, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (augmented w = b226.1)) = true := by decide +kernel

private theorem c226 : preflight b226 = true := by decide +kernel

private theorem pass226 : (preflight b226 || bucketOK (scores b226)) = true := by simp only [c226, Bool.true_or]

def b227 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 2, 2, 1, 1, 1], [8, 5, 1]])

private theorem hs227 : b227.2.all (fun w => decide (augmented w = b227.1)) = true := by decide +kernel

private theorem c227 : preflight b227 = true := by decide +kernel

private theorem pass227 : (preflight b227 || bucketOK (scores b227)) = true := by simp only [c227, Bool.true_or]

def b228 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (augmented w = b228.1)) = true := by decide +kernel

private theorem c228 : preflight b228 = true := by decide +kernel

private theorem pass228 : (preflight b228 || bucketOK (scores b228)) = true := by simp only [c228, Bool.true_or]

def b229 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 3, 1], [5, 4, 4]])

private theorem hs229 : b229.2.all (fun w => decide (augmented w = b229.1)) = true := by decide +kernel

private theorem c229 : preflight b229 = true := by decide +kernel

private theorem pass229 : (preflight b229 || bucketOK (scores b229)) = true := by simp only [c229, Bool.true_or]

def b230 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 1, 1, 1, 1, 1], [7, 2, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (augmented w = b230.1)) = true := by decide +kernel

private theorem c230 : preflight b230 = true := by decide +kernel

private theorem pass230 : (preflight b230 || bucketOK (scores b230)) = true := by simp only [c230, Bool.true_or]

def b231 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 1, 1], [6, 4, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (augmented w = b231.1)) = true := by decide +kernel

private theorem c231 : preflight b231 = true := by decide +kernel

private theorem pass231 : (preflight b231 || bucketOK (scores b231)) = true := by simp only [c231, Bool.true_or]

def b232 : Bucket := ([34, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [[3, 3, 1, 1, 1, 1, 1], [7, 2, 2]])

private theorem hs232 : b232.2.all (fun w => decide (augmented w = b232.1)) = true := by decide +kernel

private theorem c232 : preflight b232 = true := by decide +kernel

private theorem pass232 : (preflight b232 || bucketOK (scores b232)) = true := by simp only [c232, Bool.true_or]

def b233 : Bucket := ([35, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 1, 1, 1], [6, 3, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (augmented w = b233.1)) = true := by decide +kernel

private theorem c233 : preflight b233 = true := by decide +kernel

private theorem pass233 : (preflight b233 || bucketOK (scores b233)) = true := by simp only [c233, Bool.true_or]

def b234 : Bucket := ([36, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1, 1, 1], [7, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (augmented w = b234.1)) = true := by decide +kernel

private theorem c234 : preflight b234 = true := by decide +kernel

private theorem pass234 : (preflight b234 || bucketOK (scores b234)) = true := by simp only [c234, Bool.true_or]

def b235 : Bucket := ([37, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [[5, 3, 2, 1, 1, 1, 1], [7, 3, 2, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (augmented w = b235.1)) = true := by decide +kernel

private theorem c235 : preflight b235 = true := by decide +kernel

private theorem pass235 : (preflight b235 || bucketOK (scores b235)) = true := by simp only [c235, Bool.true_or]

def b236 : Bucket := ([37, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1, 1, 1, 1], [9, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (augmented w = b236.1)) = true := by decide +kernel

private theorem c236 : preflight b236 = true := by decide +kernel

private theorem pass236 : (preflight b236 || bucketOK (scores b236)) = true := by simp only [c236, Bool.true_or]

def b237 : Bucket := ([40, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 2, 2, 1], [6, 5, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (augmented w = b237.1)) = true := by decide +kernel

private theorem c237 : preflight b237 = true := by decide +kernel

private theorem pass237 : (preflight b237 || bucketOK (scores b237)) = true := by simp only [c237, Bool.true_or]

def b238 : Bucket := ([40, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2, 1]])

private theorem hs238 : b238.2.all (fun w => decide (augmented w = b238.1)) = true := by decide +kernel

private theorem c238 : preflight b238 = true := by decide +kernel

private theorem pass238 : (preflight b238 || bucketOK (scores b238)) = true := by simp only [c238, Bool.true_or]

def b239 : Bucket := ([41, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [[5, 3, 2, 1, 1, 1], [6, 3, 2, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (augmented w = b239.1)) = true := by decide +kernel

private theorem c239 : preflight b239 = true := by decide +kernel

private theorem pass239 : (preflight b239 || bucketOK (scores b239)) = true := by simp only [c239, Bool.true_or]

def b240 : Bucket := ([41, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1, 1, 1, 1], [8, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (augmented w = b240.1)) = true := by decide +kernel

private theorem c240 : preflight b240 = true := by decide +kernel

private theorem pass240 : (preflight b240 || bucketOK (scores b240)) = true := by simp only [c240, Bool.true_or]

def b241 : Bucket := ([43, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[6, 1, 1, 1, 1, 1, 1], [7, 1, 1, 1, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (augmented w = b241.1)) = true := by decide +kernel

private theorem c241 : preflight b241 = true := by decide +kernel

private theorem pass241 : (preflight b241 || bucketOK (scores b241)) = true := by simp only [c241, Bool.true_or]

def b242 : Bucket := ([44, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1, 1, 1, 1, 1], [9, 2, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (augmented w = b242.1)) = true := by decide +kernel

private theorem c242 : preflight b242 = true := by decide +kernel

private theorem pass242 : (preflight b242 || bucketOK (scores b242)) = true := by simp only [c242, Bool.true_or]

def b243 : Bucket := ([45, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (augmented w = b243.1)) = true := by decide +kernel

private theorem c243 : preflight b243 = true := by decide +kernel

private theorem pass243 : (preflight b243 || bucketOK (scores b243)) = true := by simp only [c243, Bool.true_or]

def b244 : Bucket := ([45, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4], [[4, 4, 3, 1, 1, 1], [6, 3, 3, 2]])

private theorem hs244 : b244.2.all (fun w => decide (augmented w = b244.1)) = true := by decide +kernel

private theorem c244 : preflight b244 = true := by decide +kernel

private theorem pass244 : (preflight b244 || bucketOK (scores b244)) = true := by simp only [c244, Bool.true_or]

def b245 : Bucket := ([46, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [[5, 3, 3, 1, 1, 1], [6, 3, 3, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (augmented w = b245.1)) = true := by decide +kernel

private theorem c245 : preflight b245 = true := by decide +kernel

private theorem pass245 : (preflight b245 || bucketOK (scores b245)) = true := by simp only [c245, Bool.true_or]

def b246 : Bucket := ([46, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[5, 1, 1, 1, 1, 1, 1, 1, 1], [9, 1, 1, 1, 1]])

private theorem hs246 : b246.2.all (fun w => decide (augmented w = b246.1)) = true := by decide +kernel

private theorem c246 : preflight b246 = true := by decide +kernel

private theorem pass246 : (preflight b246 || bucketOK (scores b246)) = true := by simp only [c246, Bool.true_or]

def b247 : Bucket := ([46, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 3, 2, 1, 1], [6, 4, 3]])

private theorem hs247 : b247.2.all (fun w => decide (augmented w = b247.1)) = true := by decide +kernel

private theorem c247 : preflight b247 = true := by decide +kernel

private theorem pass247 : (preflight b247 || bucketOK (scores b247)) = true := by simp only [c247, Bool.true_or]

def b248 : Bucket := ([46, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 3, 1, 1, 1, 1, 1], [7, 2, 2, 1]])

private theorem hs248 : b248.2.all (fun w => decide (augmented w = b248.1)) = true := by decide +kernel

private theorem c248 : preflight b248 = true := by decide +kernel

private theorem pass248 : (preflight b248 || bucketOK (scores b248)) = true := by simp only [c248, Bool.true_or]

def b249 : Bucket := ([47, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 2, 2, 1], [6, 5, 2]])

private theorem hs249 : b249.2.all (fun w => decide (augmented w = b249.1)) = true := by decide +kernel

private theorem c249 : preflight b249 = true := by decide +kernel

private theorem pass249 : (preflight b249 || bucketOK (scores b249)) = true := by simp only [c249, Bool.true_or]

def b250 : Bucket := ([48, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 3, 1, 1, 1, 1, 1], [7, 2, 2, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (augmented w = b250.1)) = true := by decide +kernel

private theorem c250 : preflight b250 = true := by decide +kernel

private theorem pass250 : (preflight b250 || bucketOK (scores b250)) = true := by simp only [c250, Bool.true_or]

def b251 : Bucket := ([49, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 2, 1, 1, 1, 1], [7, 3, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (augmented w = b251.1)) = true := by decide +kernel

private theorem c251 : preflight b251 = true := by decide +kernel

private theorem pass251 : (preflight b251 || bucketOK (scores b251)) = true := by simp only [c251, Bool.true_or]

def b252 : Bucket := ([51, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 1, 1, 1, 1, 1, 1], [9, 3, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (augmented w = b252.1)) = true := by decide +kernel

private theorem c252 : preflight b252 = true := by decide +kernel

private theorem pass252 : (preflight b252 || bucketOK (scores b252)) = true := by simp only [c252, Bool.true_or]

def b253 : Bucket := ([51, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 3, 2, 1, 1, 1, 1, 1, 1], [9, 3, 2]])

private theorem hs253 : b253.2.all (fun w => decide (augmented w = b253.1)) = true := by decide +kernel

private theorem c253 : preflight b253 = true := by decide +kernel

private theorem pass253 : (preflight b253 || bucketOK (scores b253)) = true := by simp only [c253, Bool.true_or]

def b254 : Bucket := ([51, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 2, 2, 1, 1, 1], [7, 4, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (augmented w = b254.1)) = true := by decide +kernel

private theorem c254 : preflight b254 = true := by decide +kernel

private theorem pass254 : (preflight b254 || bucketOK (scores b254)) = true := by simp only [c254, Bool.true_or]

def b255 : Bucket := ([53, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 3, 1, 1, 1, 1, 1, 1], [8, 2, 2, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (augmented w = b255.1)) = true := by decide +kernel

private theorem c255 : preflight b255 = true := by decide +kernel

private theorem pass255 : (preflight b255 || bucketOK (scores b255)) = true := by simp only [c255, Bool.true_or]

def b256 : Bucket := ([53, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [[5, 3, 2, 2, 2], [5, 5, 2, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (augmented w = b256.1)) = true := by decide +kernel

private theorem c256 : preflight b256 = true := by decide +kernel

private theorem pass256 : (preflight b256 || bucketOK (scores b256)) = true := by simp only [c256, Bool.true_or]

def b257 : Bucket := ([54, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[5, 2, 2, 1, 1, 1, 1, 1], [8, 3, 1, 1, 1]])

private theorem hs257 : b257.2.all (fun w => decide (augmented w = b257.1)) = true := by decide +kernel

private theorem c257 : preflight b257 = true := by decide +kernel

private theorem pass257 : (preflight b257 || bucketOK (scores b257)) = true := by simp only [c257, Bool.true_or]

def b258 : Bucket := ([56, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [10, 3, 1]])

private theorem hs258 : b258.2.all (fun w => decide (augmented w = b258.1)) = true := by decide +kernel

private theorem c258 : preflight b258 = true := by decide +kernel

private theorem pass258 : (preflight b258 || bucketOK (scores b258)) = true := by simp only [c258, Bool.true_or]

def b259 : Bucket := ([57, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[7, 1, 1, 1, 1, 1, 1, 1], [8, 1, 1, 1, 1, 1, 1]])

private theorem hs259 : b259.2.all (fun w => decide (augmented w = b259.1)) = true := by decide +kernel

private theorem c259 : preflight b259 = true := by decide +kernel

private theorem pass259 : (preflight b259 || bucketOK (scores b259)) = true := by simp only [c259, Bool.true_or]

def b260 : Bucket := ([57, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[6, 2, 2, 1, 1, 1], [6, 3, 1, 1, 1, 1]])

private theorem hs260 : b260.2.all (fun w => decide (augmented w = b260.1)) = true := by decide +kernel

private theorem c260 : preflight b260 = true := by decide +kernel

private theorem pass260 : (preflight b260 || bucketOK (scores b260)) = true := by simp only [c260, Bool.true_or]

def b261 : Bucket := ([58, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [[4, 2, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2, 1, 1]])

private theorem hs261 : b261.2.all (fun w => decide (augmented w = b261.1)) = true := by decide +kernel

private theorem c261 : preflight b261 = true := by decide +kernel

private theorem pass261 : (preflight b261 || bucketOK (scores b261)) = true := by simp only [c261, Bool.true_or]

def b262 : Bucket := ([63, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [[5, 3, 2, 2, 1, 1], [6, 4, 2, 1, 1]])

private theorem hs262 : b262.2.all (fun w => decide (augmented w = b262.1)) = true := by decide +kernel

private theorem c262 : preflight b262 = true := by decide +kernel

private theorem pass262 : (preflight b262 || bucketOK (scores b262)) = true := by simp only [c262, Bool.true_or]

def b263 : Bucket := ([70, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [[4, 3, 3, 1, 1, 1, 1], [7, 3, 3, 1]])

private theorem hs263 : b263.2.all (fun w => decide (augmented w = b263.1)) = true := by decide +kernel

private theorem c263 : preflight b263 = true := by decide +kernel

private theorem pass263 : (preflight b263 || bucketOK (scores b263)) = true := by simp only [c263, Bool.true_or]

def b264 : Bucket := ([70, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [[5, 3, 2, 2, 1], [5, 4, 2, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (augmented w = b264.1)) = true := by decide +kernel

private theorem c264 : preflight b264 = true := by decide +kernel

private theorem pass264 : (preflight b264 || bucketOK (scores b264)) = true := by simp only [c264, Bool.true_or]

def table : List Bucket := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139, b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159, b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179, b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255, b256, b257, b258, b259, b260, b261, b262, b263, b264]

theorem cover : insSort (↑(table.flatMap Prod.snd) : Multiset (List ℕ)) = insSort (↑(boundedRows 14 14) : Multiset (List ℕ)) := by decide +kernel

theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

theorem ok : table.all (fun g => preflight g || bucketOK (scores g)) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, pass0, pass1, pass2, pass3, pass4, pass5, pass6, pass7, pass8, pass9, pass10, pass11, pass12, pass13, pass14, pass15, pass16, pass17, pass18, pass19, pass20, pass21, pass22, pass23, pass24, pass25, pass26, pass27, pass28, pass29, pass30, pass31, pass32, pass33, pass34, pass35, pass36, pass37, pass38, pass39, pass40, pass41, pass42, pass43, pass44, pass45, pass46, pass47, pass48, pass49, pass50, pass51, pass52, pass53, pass54, pass55, pass56, pass57, pass58, pass59, pass60, pass61, pass62, pass63, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127, pass128, pass129, pass130, pass131, pass132, pass133, pass134, pass135, pass136, pass137, pass138, pass139, pass140, pass141, pass142, pass143, pass144, pass145, pass146, pass147, pass148, pass149, pass150, pass151, pass152, pass153, pass154, pass155, pass156, pass157, pass158, pass159, pass160, pass161, pass162, pass163, pass164, pass165, pass166, pass167, pass168, pass169, pass170, pass171, pass172, pass173, pass174, pass175, pass176, pass177, pass178, pass179, pass180, pass181, pass182, pass183, pass184, pass185, pass186, pass187, pass188, pass189, pass190, pass191, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264]

theorem histograms : table.all (fun g => g.2.all (fun w => decide (augmented w = g.1))) = true := by

  simp only [table, List.all_cons, List.all_nil, Bool.true_and, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35, hs36, hs37, hs38, hs39, hs40, hs41, hs42, hs43, hs44, hs45, hs46, hs47, hs48, hs49, hs50, hs51, hs52, hs53, hs54, hs55, hs56, hs57, hs58, hs59, hs60, hs61, hs62, hs63, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127, hs128, hs129, hs130, hs131, hs132, hs133, hs134, hs135, hs136, hs137, hs138, hs139, hs140, hs141, hs142, hs143, hs144, hs145, hs146, hs147, hs148, hs149, hs150, hs151, hs152, hs153, hs154, hs155, hs156, hs157, hs158, hs159, hs160, hs161, hs162, hs163, hs164, hs165, hs166, hs167, hs168, hs169, hs170, hs171, hs172, hs173, hs174, hs175, hs176, hs177, hs178, hs179, hs180, hs181, hs182, hs183, hs184, hs185, hs186, hs187, hs188, hs189, hs190, hs191, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264]

theorem no_collision {D E : YoungDiagram} (hd : D.card ≤ 14) (he : E.card ≤ 14)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  bucket_by_key 14 table augmented augmented_inv (covers_from_rows cover) (keys_sorted sorted)
    (augmented_data histograms) (all_buckets ok) hd he hb

end AllDiagrams.Augmented14

#print axioms AllDiagrams.Augmented14.no_collision
