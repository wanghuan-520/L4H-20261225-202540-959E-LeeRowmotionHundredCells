import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2944 : Bucket := ([2668, 344, 1168], [[10, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2944 : b2944.2.all (fun w => decide (numericShortKey w = b2944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2944 : (mixedCheck b2944 || distinguishes numericPairs b2944) = true := by
  rw [show mixedCheck b2944 = true from (numericMixedCheck_eq b2944).symm.trans (by decide +kernel : numericMixedCheck b2944 = true), Bool.true_or]

private theorem pass2944 : (mixedCheck b2944 || distinguishes numericPairs b2944 || distinguishes (singletonReturnSignature [10,15]) b2944) = true := by
  rw [baseline2944, Bool.true_or]

def b2945 : Bucket := ([2669, 334, 1056], [[8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2945 : b2945.2.all (fun w => decide (numericShortKey w = b2945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2945 : (mixedCheck b2945 || distinguishes numericPairs b2945) = true := by
  rw [show mixedCheck b2945 = true from (numericMixedCheck_eq b2945).symm.trans (by decide +kernel : numericMixedCheck b2945 = true), Bool.true_or]

private theorem pass2945 : (mixedCheck b2945 || distinguishes numericPairs b2945 || distinguishes (singletonReturnSignature [10,15]) b2945) = true := by
  rw [baseline2945, Bool.true_or]

def b2946 : Bucket := ([2670, 291, 857], [[7, 7, 5, 5, 5, 4, 1, 1]])

private theorem hs2946 : b2946.2.all (fun w => decide (numericShortKey w = b2946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2946 : (mixedCheck b2946 || distinguishes numericPairs b2946) = true := by
  rw [show mixedCheck b2946 = true from (numericMixedCheck_eq b2946).symm.trans (by decide +kernel : numericMixedCheck b2946 = true), Bool.true_or]

private theorem pass2946 : (mixedCheck b2946 || distinguishes numericPairs b2946 || distinguishes (singletonReturnSignature [10,15]) b2946) = true := by
  rw [baseline2946, Bool.true_or]

def b2947 : Bucket := ([2670, 314, 952], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2947 : b2947.2.all (fun w => decide (numericShortKey w = b2947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2947 : (mixedCheck b2947 || distinguishes numericPairs b2947) = true := by
  rw [show mixedCheck b2947 = true from (numericMixedCheck_eq b2947).symm.trans (by decide +kernel : numericMixedCheck b2947 = true), Bool.true_or]

private theorem pass2947 : (mixedCheck b2947 || distinguishes numericPairs b2947 || distinguishes (singletonReturnSignature [10,15]) b2947) = true := by
  rw [baseline2947, Bool.true_or]

def b2948 : Bucket := ([2670, 315, 944], [[8, 8, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs2948 : b2948.2.all (fun w => decide (numericShortKey w = b2948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2948 : (mixedCheck b2948 || distinguishes numericPairs b2948) = true := by
  rw [show mixedCheck b2948 = true from (numericMixedCheck_eq b2948).symm.trans (by decide +kernel : numericMixedCheck b2948 = true), Bool.true_or]

private theorem pass2948 : (mixedCheck b2948 || distinguishes numericPairs b2948 || distinguishes (singletonReturnSignature [10,15]) b2948) = true := by
  rw [baseline2948, Bool.true_or]

def b2949 : Bucket := ([2670, 345, 1134], [[11, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1], [11, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2949 : b2949.2.all (fun w => decide (numericShortKey w = b2949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2949 : (mixedCheck b2949 || distinguishes numericPairs b2949) = true := by
  rw [show mixedCheck b2949 = true from (numericMixedCheck_eq b2949).symm.trans (by decide +kernel : numericMixedCheck b2949 = true), Bool.true_or]

private theorem pass2949 : (mixedCheck b2949 || distinguishes numericPairs b2949 || distinguishes (singletonReturnSignature [10,15]) b2949) = true := by
  rw [baseline2949, Bool.true_or]

def b2950 : Bucket := ([2671, 318, 989], [[5, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2950 : b2950.2.all (fun w => decide (numericShortKey w = b2950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2950 : (mixedCheck b2950 || distinguishes numericPairs b2950) = true := by
  rw [show mixedCheck b2950 = true from (numericMixedCheck_eq b2950).symm.trans (by decide +kernel : numericMixedCheck b2950 = true), Bool.true_or]

private theorem pass2950 : (mixedCheck b2950 || distinguishes numericPairs b2950 || distinguishes (singletonReturnSignature [10,15]) b2950) = true := by
  rw [baseline2950, Bool.true_or]

def b2951 : Bucket := ([2671, 344, 1157], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2951 : b2951.2.all (fun w => decide (numericShortKey w = b2951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2951 : (mixedCheck b2951 || distinguishes numericPairs b2951) = true := by
  rw [show mixedCheck b2951 = true from (numericMixedCheck_eq b2951).symm.trans (by decide +kernel : numericMixedCheck b2951 = true), Bool.true_or]

private theorem pass2951 : (mixedCheck b2951 || distinguishes numericPairs b2951 || distinguishes (singletonReturnSignature [10,15]) b2951) = true := by
  rw [baseline2951, Bool.true_or]

def b2952 : Bucket := ([2671, 350, 1151], [[10, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2952 : b2952.2.all (fun w => decide (numericShortKey w = b2952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2952 : (mixedCheck b2952 || distinguishes numericPairs b2952) = true := by
  rw [show mixedCheck b2952 = true from (numericMixedCheck_eq b2952).symm.trans (by decide +kernel : numericMixedCheck b2952 = true), Bool.true_or]

private theorem pass2952 : (mixedCheck b2952 || distinguishes numericPairs b2952 || distinguishes (singletonReturnSignature [10,15]) b2952) = true := by
  rw [baseline2952, Bool.true_or]

def b2953 : Bucket := ([2672, 296, 876], [[6, 6, 6, 5, 4, 4, 2, 1, 1]])

private theorem hs2953 : b2953.2.all (fun w => decide (numericShortKey w = b2953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2953 : (mixedCheck b2953 || distinguishes numericPairs b2953) = true := by
  rw [show mixedCheck b2953 = true from (numericMixedCheck_eq b2953).symm.trans (by decide +kernel : numericMixedCheck b2953 = true), Bool.true_or]

private theorem pass2953 : (mixedCheck b2953 || distinguishes numericPairs b2953 || distinguishes (singletonReturnSignature [10,15]) b2953) = true := by
  rw [baseline2953, Bool.true_or]

def b2954 : Bucket := ([2673, 324, 983], [[8, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2954 : b2954.2.all (fun w => decide (numericShortKey w = b2954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2954 : (mixedCheck b2954 || distinguishes numericPairs b2954) = true := by
  rw [show mixedCheck b2954 = true from (numericMixedCheck_eq b2954).symm.trans (by decide +kernel : numericMixedCheck b2954 = true), Bool.true_or]

private theorem pass2954 : (mixedCheck b2954 || distinguishes numericPairs b2954 || distinguishes (singletonReturnSignature [10,15]) b2954) = true := by
  rw [baseline2954, Bool.true_or]

def b2955 : Bucket := ([2674, 310, 964], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2955 : b2955.2.all (fun w => decide (numericShortKey w = b2955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2955 : (mixedCheck b2955 || distinguishes numericPairs b2955) = true := by
  rw [show mixedCheck b2955 = true from (numericMixedCheck_eq b2955).symm.trans (by decide +kernel : numericMixedCheck b2955 = true), Bool.true_or]

private theorem pass2955 : (mixedCheck b2955 || distinguishes numericPairs b2955 || distinguishes (singletonReturnSignature [10,15]) b2955) = true := by
  rw [baseline2955, Bool.true_or]

def b2956 : Bucket := ([2674, 311, 922], [[6, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2956 : b2956.2.all (fun w => decide (numericShortKey w = b2956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2956 : (mixedCheck b2956 || distinguishes numericPairs b2956) = true := by
  rw [show mixedCheck b2956 = true from (numericMixedCheck_eq b2956).symm.trans (by decide +kernel : numericMixedCheck b2956 = true), Bool.true_or]

private theorem pass2956 : (mixedCheck b2956 || distinguishes numericPairs b2956 || distinguishes (singletonReturnSignature [10,15]) b2956) = true := by
  rw [baseline2956, Bool.true_or]

def b2957 : Bucket := ([2674, 323, 1005], [[8, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2957 : b2957.2.all (fun w => decide (numericShortKey w = b2957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2957 : (mixedCheck b2957 || distinguishes numericPairs b2957) = true := by
  rw [show mixedCheck b2957 = true from (numericMixedCheck_eq b2957).symm.trans (by decide +kernel : numericMixedCheck b2957 = true), Bool.true_or]

private theorem pass2957 : (mixedCheck b2957 || distinguishes numericPairs b2957 || distinguishes (singletonReturnSignature [10,15]) b2957) = true := by
  rw [baseline2957, Bool.true_or]

def b2958 : Bucket := ([2675, 342, 1071], [[10, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2958 : b2958.2.all (fun w => decide (numericShortKey w = b2958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2958 : (mixedCheck b2958 || distinguishes numericPairs b2958) = true := by
  rw [show mixedCheck b2958 = true from (numericMixedCheck_eq b2958).symm.trans (by decide +kernel : numericMixedCheck b2958 = true), Bool.true_or]

private theorem pass2958 : (mixedCheck b2958 || distinguishes numericPairs b2958 || distinguishes (singletonReturnSignature [10,15]) b2958) = true := by
  rw [baseline2958, Bool.true_or]

def b2959 : Bucket := ([2676, 312, 964], [[5, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2959 : b2959.2.all (fun w => decide (numericShortKey w = b2959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2959 : (mixedCheck b2959 || distinguishes numericPairs b2959) = true := by
  rw [show mixedCheck b2959 = true from (numericMixedCheck_eq b2959).symm.trans (by decide +kernel : numericMixedCheck b2959 = true), Bool.true_or]

private theorem pass2959 : (mixedCheck b2959 || distinguishes numericPairs b2959 || distinguishes (singletonReturnSignature [10,15]) b2959) = true := by
  rw [baseline2959, Bool.true_or]

def b2960 : Bucket := ([2676, 325, 1025], [[6, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2960 : b2960.2.all (fun w => decide (numericShortKey w = b2960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2960 : (mixedCheck b2960 || distinguishes numericPairs b2960) = true := by
  rw [show mixedCheck b2960 = true from (numericMixedCheck_eq b2960).symm.trans (by decide +kernel : numericMixedCheck b2960 = true), Bool.true_or]

private theorem pass2960 : (mixedCheck b2960 || distinguishes numericPairs b2960 || distinguishes (singletonReturnSignature [10,15]) b2960) = true := by
  rw [baseline2960, Bool.true_or]

def b2961 : Bucket := ([2677, 321, 995], [[6, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2961 : b2961.2.all (fun w => decide (numericShortKey w = b2961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2961 : (mixedCheck b2961 || distinguishes numericPairs b2961) = true := by
  rw [show mixedCheck b2961 = true from (numericMixedCheck_eq b2961).symm.trans (by decide +kernel : numericMixedCheck b2961 = true), Bool.true_or]

private theorem pass2961 : (mixedCheck b2961 || distinguishes numericPairs b2961 || distinguishes (singletonReturnSignature [10,15]) b2961) = true := by
  rw [baseline2961, Bool.true_or]

def b2962 : Bucket := ([2677, 346, 1155], [[9, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2962 : b2962.2.all (fun w => decide (numericShortKey w = b2962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2962 : (mixedCheck b2962 || distinguishes numericPairs b2962) = true := by
  rw [show mixedCheck b2962 = true from (numericMixedCheck_eq b2962).symm.trans (by decide +kernel : numericMixedCheck b2962 = true), Bool.true_or]

private theorem pass2962 : (mixedCheck b2962 || distinguishes numericPairs b2962 || distinguishes (singletonReturnSignature [10,15]) b2962) = true := by
  rw [baseline2962, Bool.true_or]

def b2963 : Bucket := ([2677, 350, 1157], [[12, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2963 : b2963.2.all (fun w => decide (numericShortKey w = b2963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2963 : (mixedCheck b2963 || distinguishes numericPairs b2963) = true := by
  rw [show mixedCheck b2963 = true from (numericMixedCheck_eq b2963).symm.trans (by decide +kernel : numericMixedCheck b2963 = true), Bool.true_or]

private theorem pass2963 : (mixedCheck b2963 || distinguishes numericPairs b2963 || distinguishes (singletonReturnSignature [10,15]) b2963) = true := by
  rw [baseline2963, Bool.true_or]

def b2964 : Bucket := ([2678, 297, 909], [[7, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2964 : b2964.2.all (fun w => decide (numericShortKey w = b2964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2964 : (mixedCheck b2964 || distinguishes numericPairs b2964) = true := by
  rw [show mixedCheck b2964 = true from (numericMixedCheck_eq b2964).symm.trans (by decide +kernel : numericMixedCheck b2964 = true), Bool.true_or]

private theorem pass2964 : (mixedCheck b2964 || distinguishes numericPairs b2964 || distinguishes (singletonReturnSignature [10,15]) b2964) = true := by
  rw [baseline2964, Bool.true_or]

def b2965 : Bucket := ([2679, 324, 1021], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2965 : b2965.2.all (fun w => decide (numericShortKey w = b2965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2965 : (mixedCheck b2965 || distinguishes numericPairs b2965) = true := by
  rw [show mixedCheck b2965 = true from (numericMixedCheck_eq b2965).symm.trans (by decide +kernel : numericMixedCheck b2965 = true), Bool.true_or]

private theorem pass2965 : (mixedCheck b2965 || distinguishes numericPairs b2965 || distinguishes (singletonReturnSignature [10,15]) b2965) = true := by
  rw [baseline2965, Bool.true_or]

def b2966 : Bucket := ([2680, 306, 948], [[7, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2966 : b2966.2.all (fun w => decide (numericShortKey w = b2966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2966 : (mixedCheck b2966 || distinguishes numericPairs b2966) = true := by
  rw [show mixedCheck b2966 = true from (numericMixedCheck_eq b2966).symm.trans (by decide +kernel : numericMixedCheck b2966 = true), Bool.true_or]

private theorem pass2966 : (mixedCheck b2966 || distinguishes numericPairs b2966 || distinguishes (singletonReturnSignature [10,15]) b2966) = true := by
  rw [baseline2966, Bool.true_or]

def b2967 : Bucket := ([2680, 318, 994], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2967 : b2967.2.all (fun w => decide (numericShortKey w = b2967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2967 : (mixedCheck b2967 || distinguishes numericPairs b2967) = true := by
  rw [show mixedCheck b2967 = true from (numericMixedCheck_eq b2967).symm.trans (by decide +kernel : numericMixedCheck b2967 = true), Bool.true_or]

private theorem pass2967 : (mixedCheck b2967 || distinguishes numericPairs b2967 || distinguishes (singletonReturnSignature [10,15]) b2967) = true := by
  rw [baseline2967, Bool.true_or]

def b2968 : Bucket := ([2681, 304, 890], [[6, 5, 5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs2968 : b2968.2.all (fun w => decide (numericShortKey w = b2968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2968 : (mixedCheck b2968 || distinguishes numericPairs b2968) = true := by
  rw [show mixedCheck b2968 = true from (numericMixedCheck_eq b2968).symm.trans (by decide +kernel : numericMixedCheck b2968 = true), Bool.true_or]

private theorem pass2968 : (mixedCheck b2968 || distinguishes numericPairs b2968 || distinguishes (singletonReturnSignature [10,15]) b2968) = true := by
  rw [baseline2968, Bool.true_or]

def b2969 : Bucket := ([2681, 330, 1049], [[6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2969 : b2969.2.all (fun w => decide (numericShortKey w = b2969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2969 : (mixedCheck b2969 || distinguishes numericPairs b2969) = true := by
  rw [show mixedCheck b2969 = true from (numericMixedCheck_eq b2969).symm.trans (by decide +kernel : numericMixedCheck b2969 = true), Bool.true_or]

private theorem pass2969 : (mixedCheck b2969 || distinguishes numericPairs b2969 || distinguishes (singletonReturnSignature [10,15]) b2969) = true := by
  rw [baseline2969, Bool.true_or]

def b2970 : Bucket := ([2681, 345, 1093], [[10, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2970 : b2970.2.all (fun w => decide (numericShortKey w = b2970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2970 : (mixedCheck b2970 || distinguishes numericPairs b2970) = true := by
  rw [show mixedCheck b2970 = true from (numericMixedCheck_eq b2970).symm.trans (by decide +kernel : numericMixedCheck b2970 = true), Bool.true_or]

private theorem pass2970 : (mixedCheck b2970 || distinguishes numericPairs b2970 || distinguishes (singletonReturnSignature [10,15]) b2970) = true := by
  rw [baseline2970, Bool.true_or]

def b2971 : Bucket := ([2681, 346, 1165], [[10, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2971 : b2971.2.all (fun w => decide (numericShortKey w = b2971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2971 : (mixedCheck b2971 || distinguishes numericPairs b2971) = true := by
  rw [show mixedCheck b2971 = true from (numericMixedCheck_eq b2971).symm.trans (by decide +kernel : numericMixedCheck b2971 = true), Bool.true_or]

private theorem pass2971 : (mixedCheck b2971 || distinguishes numericPairs b2971 || distinguishes (singletonReturnSignature [10,15]) b2971) = true := by
  rw [baseline2971, Bool.true_or]

def b2972 : Bucket := ([2682, 297, 867], [[7, 7, 7, 4, 4, 4, 1, 1]])

private theorem hs2972 : b2972.2.all (fun w => decide (numericShortKey w = b2972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2972 : (mixedCheck b2972 || distinguishes numericPairs b2972) = true := by
  rw [show mixedCheck b2972 = true from (numericMixedCheck_eq b2972).symm.trans (by decide +kernel : numericMixedCheck b2972 = true), Bool.true_or]

private theorem pass2972 : (mixedCheck b2972 || distinguishes numericPairs b2972 || distinguishes (singletonReturnSignature [10,15]) b2972) = true := by
  rw [baseline2972, Bool.true_or]

def b2973 : Bucket := ([2684, 314, 966], [[5, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2973 : b2973.2.all (fun w => decide (numericShortKey w = b2973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2973 : (mixedCheck b2973 || distinguishes numericPairs b2973) = true := by
  rw [show mixedCheck b2973 = true from (numericMixedCheck_eq b2973).symm.trans (by decide +kernel : numericMixedCheck b2973 = true), Bool.true_or]

private theorem pass2973 : (mixedCheck b2973 || distinguishes numericPairs b2973 || distinguishes (singletonReturnSignature [10,15]) b2973) = true := by
  rw [baseline2973, Bool.true_or]

def b2974 : Bucket := ([2684, 331, 1015], [[6, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2974 : b2974.2.all (fun w => decide (numericShortKey w = b2974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2974 : (mixedCheck b2974 || distinguishes numericPairs b2974) = true := by
  rw [show mixedCheck b2974 = true from (numericMixedCheck_eq b2974).symm.trans (by decide +kernel : numericMixedCheck b2974 = true), Bool.true_or]

private theorem pass2974 : (mixedCheck b2974 || distinguishes numericPairs b2974 || distinguishes (singletonReturnSignature [10,15]) b2974) = true := by
  rw [baseline2974, Bool.true_or]

def b2975 : Bucket := ([2685, 320, 990], [[5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2975 : b2975.2.all (fun w => decide (numericShortKey w = b2975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2975 : (mixedCheck b2975 || distinguishes numericPairs b2975) = true := by
  rw [show mixedCheck b2975 = true from (numericMixedCheck_eq b2975).symm.trans (by decide +kernel : numericMixedCheck b2975 = true), Bool.true_or]

private theorem pass2975 : (mixedCheck b2975 || distinguishes numericPairs b2975 || distinguishes (singletonReturnSignature [10,15]) b2975) = true := by
  rw [baseline2975, Bool.true_or]

def b2976 : Bucket := ([2686, 316, 983], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2976 : b2976.2.all (fun w => decide (numericShortKey w = b2976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2976 : (mixedCheck b2976 || distinguishes numericPairs b2976) = true := by
  rw [show mixedCheck b2976 = true from (numericMixedCheck_eq b2976).symm.trans (by decide +kernel : numericMixedCheck b2976 = true), Bool.true_or]

private theorem pass2976 : (mixedCheck b2976 || distinguishes numericPairs b2976 || distinguishes (singletonReturnSignature [10,15]) b2976) = true := by
  rw [baseline2976, Bool.true_or]

def b2977 : Bucket := ([2688, 304, 923], [[6, 4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2977 : b2977.2.all (fun w => decide (numericShortKey w = b2977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2977 : (mixedCheck b2977 || distinguishes numericPairs b2977) = true := by
  rw [show mixedCheck b2977 = true from (numericMixedCheck_eq b2977).symm.trans (by decide +kernel : numericMixedCheck b2977 = true), Bool.true_or]

private theorem pass2977 : (mixedCheck b2977 || distinguishes numericPairs b2977 || distinguishes (singletonReturnSignature [10,15]) b2977) = true := by
  rw [baseline2977, Bool.true_or]

def b2978 : Bucket := ([2688, 309, 943], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs2978 : b2978.2.all (fun w => decide (numericShortKey w = b2978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2978 : (mixedCheck b2978 || distinguishes numericPairs b2978) = true := by
  rw [show mixedCheck b2978 = true from (numericMixedCheck_eq b2978).symm.trans (by decide +kernel : numericMixedCheck b2978 = true), Bool.true_or]

private theorem pass2978 : (mixedCheck b2978 || distinguishes numericPairs b2978 || distinguishes (singletonReturnSignature [10,15]) b2978) = true := by
  rw [baseline2978, Bool.true_or]

def b2979 : Bucket := ([2688, 316, 956], [[6, 6, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2979 : b2979.2.all (fun w => decide (numericShortKey w = b2979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2979 : (mixedCheck b2979 || distinguishes numericPairs b2979) = true := by
  rw [show mixedCheck b2979 = true from (numericMixedCheck_eq b2979).symm.trans (by decide +kernel : numericMixedCheck b2979 = true), Bool.true_or]

private theorem pass2979 : (mixedCheck b2979 || distinguishes numericPairs b2979 || distinguishes (singletonReturnSignature [10,15]) b2979) = true := by
  rw [baseline2979, Bool.true_or]

def b2980 : Bucket := ([2690, 324, 1045], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2980 : b2980.2.all (fun w => decide (numericShortKey w = b2980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2980 : (mixedCheck b2980 || distinguishes numericPairs b2980) = true := by
  rw [show mixedCheck b2980 = true from (numericMixedCheck_eq b2980).symm.trans (by decide +kernel : numericMixedCheck b2980 = true), Bool.true_or]

private theorem pass2980 : (mixedCheck b2980 || distinguishes numericPairs b2980 || distinguishes (singletonReturnSignature [10,15]) b2980) = true := by
  rw [baseline2980, Bool.true_or]

def b2981 : Bucket := ([2690, 350, 1188], [[12, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2981 : b2981.2.all (fun w => decide (numericShortKey w = b2981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2981 : (mixedCheck b2981 || distinguishes numericPairs b2981) = true := by
  rw [show mixedCheck b2981 = true from (numericMixedCheck_eq b2981).symm.trans (by decide +kernel : numericMixedCheck b2981 = true), Bool.true_or]

private theorem pass2981 : (mixedCheck b2981 || distinguishes numericPairs b2981 || distinguishes (singletonReturnSignature [10,15]) b2981) = true := by
  rw [baseline2981, Bool.true_or]

def b2982 : Bucket := ([2693, 319, 989], [[6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2982 : b2982.2.all (fun w => decide (numericShortKey w = b2982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2982 : (mixedCheck b2982 || distinguishes numericPairs b2982) = true := by
  rw [show mixedCheck b2982 = true from (numericMixedCheck_eq b2982).symm.trans (by decide +kernel : numericMixedCheck b2982 = true), Bool.true_or]

private theorem pass2982 : (mixedCheck b2982 || distinguishes numericPairs b2982 || distinguishes (singletonReturnSignature [10,15]) b2982) = true := by
  rw [baseline2982, Bool.true_or]

def b2983 : Bucket := ([2693, 336, 1072], [[8, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2983 : b2983.2.all (fun w => decide (numericShortKey w = b2983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2983 : (mixedCheck b2983 || distinguishes numericPairs b2983) = true := by
  rw [show mixedCheck b2983 = true from (numericMixedCheck_eq b2983).symm.trans (by decide +kernel : numericMixedCheck b2983 = true), Bool.true_or]

private theorem pass2983 : (mixedCheck b2983 || distinguishes numericPairs b2983 || distinguishes (singletonReturnSignature [10,15]) b2983) = true := by
  rw [baseline2983, Bool.true_or]

def b2984 : Bucket := ([2694, 299, 917], [[7, 5, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2984 : b2984.2.all (fun w => decide (numericShortKey w = b2984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2984 : (mixedCheck b2984 || distinguishes numericPairs b2984) = true := by
  rw [show mixedCheck b2984 = true from (numericMixedCheck_eq b2984).symm.trans (by decide +kernel : numericMixedCheck b2984 = true), Bool.true_or]

private theorem pass2984 : (mixedCheck b2984 || distinguishes numericPairs b2984 || distinguishes (singletonReturnSignature [10,15]) b2984) = true := by
  rw [baseline2984, Bool.true_or]

def b2985 : Bucket := ([2694, 315, 967], [[5, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2985 : b2985.2.all (fun w => decide (numericShortKey w = b2985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2985 : (mixedCheck b2985 || distinguishes numericPairs b2985) = true := by
  rw [show mixedCheck b2985 = true from (numericMixedCheck_eq b2985).symm.trans (by decide +kernel : numericMixedCheck b2985 = true), Bool.true_or]

private theorem pass2985 : (mixedCheck b2985 || distinguishes numericPairs b2985 || distinguishes (singletonReturnSignature [10,15]) b2985) = true := by
  rw [baseline2985, Bool.true_or]

def b2986 : Bucket := ([2695, 345, 1087], [[9, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2986 : b2986.2.all (fun w => decide (numericShortKey w = b2986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2986 : (mixedCheck b2986 || distinguishes numericPairs b2986) = true := by
  rw [show mixedCheck b2986 = true from (numericMixedCheck_eq b2986).symm.trans (by decide +kernel : numericMixedCheck b2986 = true), Bool.true_or]

private theorem pass2986 : (mixedCheck b2986 || distinguishes numericPairs b2986 || distinguishes (singletonReturnSignature [10,15]) b2986) = true := by
  rw [baseline2986, Bool.true_or]

def b2987 : Bucket := ([2696, 350, 1160], [[10, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2987 : b2987.2.all (fun w => decide (numericShortKey w = b2987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2987 : (mixedCheck b2987 || distinguishes numericPairs b2987) = true := by
  rw [show mixedCheck b2987 = true from (numericMixedCheck_eq b2987).symm.trans (by decide +kernel : numericMixedCheck b2987 = true), Bool.true_or]

private theorem pass2987 : (mixedCheck b2987 || distinguishes numericPairs b2987 || distinguishes (singletonReturnSignature [10,15]) b2987) = true := by
  rw [baseline2987, Bool.true_or]

def b2988 : Bucket := ([2696, 356, 1182], [[13, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2988 : b2988.2.all (fun w => decide (numericShortKey w = b2988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2988 : (mixedCheck b2988 || distinguishes numericPairs b2988) = true := by
  rw [show mixedCheck b2988 = true from (numericMixedCheck_eq b2988).symm.trans (by decide +kernel : numericMixedCheck b2988 = true), Bool.true_or]

private theorem pass2988 : (mixedCheck b2988 || distinguishes numericPairs b2988 || distinguishes (singletonReturnSignature [10,15]) b2988) = true := by
  rw [baseline2988, Bool.true_or]

def b2989 : Bucket := ([2697, 319, 983], [[6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2989 : b2989.2.all (fun w => decide (numericShortKey w = b2989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2989 : (mixedCheck b2989 || distinguishes numericPairs b2989) = true := by
  rw [show mixedCheck b2989 = true from (numericMixedCheck_eq b2989).symm.trans (by decide +kernel : numericMixedCheck b2989 = true), Bool.true_or]

private theorem pass2989 : (mixedCheck b2989 || distinguishes numericPairs b2989 || distinguishes (singletonReturnSignature [10,15]) b2989) = true := by
  rw [baseline2989, Bool.true_or]

def b2990 : Bucket := ([2698, 349, 1102], [[12, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2990 : b2990.2.all (fun w => decide (numericShortKey w = b2990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2990 : (mixedCheck b2990 || distinguishes numericPairs b2990) = true := by
  rw [show mixedCheck b2990 = true from (numericMixedCheck_eq b2990).symm.trans (by decide +kernel : numericMixedCheck b2990 = true), Bool.true_or]

private theorem pass2990 : (mixedCheck b2990 || distinguishes numericPairs b2990 || distinguishes (singletonReturnSignature [10,15]) b2990) = true := by
  rw [baseline2990, Bool.true_or]

def b2991 : Bucket := ([2700, 292, 862], [[7, 5, 4, 4, 3, 3, 3, 3, 3]])

private theorem hs2991 : b2991.2.all (fun w => decide (numericShortKey w = b2991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2991 : (mixedCheck b2991 || distinguishes numericPairs b2991) = true := by
  rw [show mixedCheck b2991 = true from (numericMixedCheck_eq b2991).symm.trans (by decide +kernel : numericMixedCheck b2991 = true), Bool.true_or]

private theorem pass2991 : (mixedCheck b2991 || distinguishes numericPairs b2991 || distinguishes (singletonReturnSignature [10,15]) b2991) = true := by
  rw [baseline2991, Bool.true_or]

def b2992 : Bucket := ([2700, 308, 962], [[8, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2992 : b2992.2.all (fun w => decide (numericShortKey w = b2992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2992 : (mixedCheck b2992 || distinguishes numericPairs b2992) = true := by
  rw [show mixedCheck b2992 = true from (numericMixedCheck_eq b2992).symm.trans (by decide +kernel : numericMixedCheck b2992 = true), Bool.true_or]

private theorem pass2992 : (mixedCheck b2992 || distinguishes numericPairs b2992 || distinguishes (singletonReturnSignature [10,15]) b2992) = true := by
  rw [baseline2992, Bool.true_or]

def b2993 : Bucket := ([2700, 314, 969], [[5, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2993 : b2993.2.all (fun w => decide (numericShortKey w = b2993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2993 : (mixedCheck b2993 || distinguishes numericPairs b2993) = true := by
  rw [show mixedCheck b2993 = true from (numericMixedCheck_eq b2993).symm.trans (by decide +kernel : numericMixedCheck b2993 = true), Bool.true_or]

private theorem pass2993 : (mixedCheck b2993 || distinguishes numericPairs b2993 || distinguishes (singletonReturnSignature [10,15]) b2993) = true := by
  rw [baseline2993, Bool.true_or]

def b2994 : Bucket := ([2703, 312, 971], [[6, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2994 : b2994.2.all (fun w => decide (numericShortKey w = b2994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2994 : (mixedCheck b2994 || distinguishes numericPairs b2994) = true := by
  rw [show mixedCheck b2994 = true from (numericMixedCheck_eq b2994).symm.trans (by decide +kernel : numericMixedCheck b2994 = true), Bool.true_or]

private theorem pass2994 : (mixedCheck b2994 || distinguishes numericPairs b2994 || distinguishes (singletonReturnSignature [10,15]) b2994) = true := by
  rw [baseline2994, Bool.true_or]

def b2995 : Bucket := ([2705, 311, 954], [[5, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2995 : b2995.2.all (fun w => decide (numericShortKey w = b2995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2995 : (mixedCheck b2995 || distinguishes numericPairs b2995) = true := by
  rw [show mixedCheck b2995 = true from (numericMixedCheck_eq b2995).symm.trans (by decide +kernel : numericMixedCheck b2995 = true), Bool.true_or]

private theorem pass2995 : (mixedCheck b2995 || distinguishes numericPairs b2995 || distinguishes (singletonReturnSignature [10,15]) b2995) = true := by
  rw [baseline2995, Bool.true_or]

def b2996 : Bucket := ([2705, 313, 956], [[8, 7, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs2996 : b2996.2.all (fun w => decide (numericShortKey w = b2996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2996 : (mixedCheck b2996 || distinguishes numericPairs b2996) = true := by
  rw [show mixedCheck b2996 = true from (numericMixedCheck_eq b2996).symm.trans (by decide +kernel : numericMixedCheck b2996 = true), Bool.true_or]

private theorem pass2996 : (mixedCheck b2996 || distinguishes numericPairs b2996 || distinguishes (singletonReturnSignature [10,15]) b2996) = true := by
  rw [baseline2996, Bool.true_or]

def b2997 : Bucket := ([2705, 315, 975], [[5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2997 : b2997.2.all (fun w => decide (numericShortKey w = b2997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2997 : (mixedCheck b2997 || distinguishes numericPairs b2997) = true := by
  rw [show mixedCheck b2997 = true from (numericMixedCheck_eq b2997).symm.trans (by decide +kernel : numericMixedCheck b2997 = true), Bool.true_or]

private theorem pass2997 : (mixedCheck b2997 || distinguishes numericPairs b2997 || distinguishes (singletonReturnSignature [10,15]) b2997) = true := by
  rw [baseline2997, Bool.true_or]

def b2998 : Bucket := ([2706, 295, 878], [[6, 5, 5, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs2998 : b2998.2.all (fun w => decide (numericShortKey w = b2998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2998 : (mixedCheck b2998 || distinguishes numericPairs b2998) = true := by
  rw [show mixedCheck b2998 = true from (numericMixedCheck_eq b2998).symm.trans (by decide +kernel : numericMixedCheck b2998 = true), Bool.true_or]

private theorem pass2998 : (mixedCheck b2998 || distinguishes numericPairs b2998 || distinguishes (singletonReturnSignature [10,15]) b2998) = true := by
  rw [baseline2998, Bool.true_or]

def b2999 : Bucket := ([2706, 322, 996], [[5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2999 : b2999.2.all (fun w => decide (numericShortKey w = b2999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2999 : (mixedCheck b2999 || distinguishes numericPairs b2999) = true := by
  rw [show mixedCheck b2999 = true from (numericMixedCheck_eq b2999).symm.trans (by decide +kernel : numericMixedCheck b2999 = true), Bool.true_or]

private theorem pass2999 : (mixedCheck b2999 || distinguishes numericPairs b2999 || distinguishes (singletonReturnSignature [10,15]) b2999) = true := by
  rw [baseline2999, Bool.true_or]

def b3000 : Bucket := ([2707, 326, 973], [[6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3000 : b3000.2.all (fun w => decide (numericShortKey w = b3000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3000 : (mixedCheck b3000 || distinguishes numericPairs b3000) = true := by
  rw [show mixedCheck b3000 = true from (numericMixedCheck_eq b3000).symm.trans (by decide +kernel : numericMixedCheck b3000 = true), Bool.true_or]

private theorem pass3000 : (mixedCheck b3000 || distinguishes numericPairs b3000 || distinguishes (singletonReturnSignature [10,15]) b3000) = true := by
  rw [baseline3000, Bool.true_or]

def b3001 : Bucket := ([2708, 323, 1003], [[5, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3001 : b3001.2.all (fun w => decide (numericShortKey w = b3001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3001 : (mixedCheck b3001 || distinguishes numericPairs b3001) = true := by
  rw [show mixedCheck b3001 = true from (numericMixedCheck_eq b3001).symm.trans (by decide +kernel : numericMixedCheck b3001 = true), Bool.true_or]

private theorem pass3001 : (mixedCheck b3001 || distinguishes numericPairs b3001 || distinguishes (singletonReturnSignature [10,15]) b3001) = true := by
  rw [baseline3001, Bool.true_or]

def b3002 : Bucket := ([2708, 325, 997], [[7, 7, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3002 : b3002.2.all (fun w => decide (numericShortKey w = b3002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3002 : (mixedCheck b3002 || distinguishes numericPairs b3002) = true := by
  rw [show mixedCheck b3002 = true from (numericMixedCheck_eq b3002).symm.trans (by decide +kernel : numericMixedCheck b3002 = true), Bool.true_or]

private theorem pass3002 : (mixedCheck b3002 || distinguishes numericPairs b3002 || distinguishes (singletonReturnSignature [10,15]) b3002) = true := by
  rw [baseline3002, Bool.true_or]

def b3003 : Bucket := ([2708, 326, 1022], [[7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3003 : b3003.2.all (fun w => decide (numericShortKey w = b3003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3003 : (mixedCheck b3003 || distinguishes numericPairs b3003) = true := by
  rw [show mixedCheck b3003 = true from (numericMixedCheck_eq b3003).symm.trans (by decide +kernel : numericMixedCheck b3003 = true), Bool.true_or]

private theorem pass3003 : (mixedCheck b3003 || distinguishes numericPairs b3003 || distinguishes (singletonReturnSignature [10,15]) b3003) = true := by
  rw [baseline3003, Bool.true_or]

def b3004 : Bucket := ([2709, 313, 975], [[6, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3004 : b3004.2.all (fun w => decide (numericShortKey w = b3004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3004 : (mixedCheck b3004 || distinguishes numericPairs b3004) = true := by
  rw [show mixedCheck b3004 = true from (numericMixedCheck_eq b3004).symm.trans (by decide +kernel : numericMixedCheck b3004 = true), Bool.true_or]

private theorem pass3004 : (mixedCheck b3004 || distinguishes numericPairs b3004 || distinguishes (singletonReturnSignature [10,15]) b3004) = true := by
  rw [baseline3004, Bool.true_or]

def b3005 : Bucket := ([2709, 329, 1050], [[6, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3005 : b3005.2.all (fun w => decide (numericShortKey w = b3005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3005 : (mixedCheck b3005 || distinguishes numericPairs b3005) = true := by
  rw [show mixedCheck b3005 = true from (numericMixedCheck_eq b3005).symm.trans (by decide +kernel : numericMixedCheck b3005 = true), Bool.true_or]

private theorem pass3005 : (mixedCheck b3005 || distinguishes numericPairs b3005 || distinguishes (singletonReturnSignature [10,15]) b3005) = true := by
  rw [baseline3005, Bool.true_or]

def b3006 : Bucket := ([2709, 331, 1035], [[9, 9, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3006 : b3006.2.all (fun w => decide (numericShortKey w = b3006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3006 : (mixedCheck b3006 || distinguishes numericPairs b3006) = true := by
  rw [show mixedCheck b3006 = true from (numericMixedCheck_eq b3006).symm.trans (by decide +kernel : numericMixedCheck b3006 = true), Bool.true_or]

private theorem pass3006 : (mixedCheck b3006 || distinguishes numericPairs b3006 || distinguishes (singletonReturnSignature [10,15]) b3006) = true := by
  rw [baseline3006, Bool.true_or]

def b3007 : Bucket := ([2709, 348, 1189], [[11, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3007 : b3007.2.all (fun w => decide (numericShortKey w = b3007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3007 : (mixedCheck b3007 || distinguishes numericPairs b3007) = true := by
  rw [show mixedCheck b3007 = true from (numericMixedCheck_eq b3007).symm.trans (by decide +kernel : numericMixedCheck b3007 = true), Bool.true_or]

private theorem pass3007 : (mixedCheck b3007 || distinguishes numericPairs b3007 || distinguishes (singletonReturnSignature [10,15]) b3007) = true := by
  rw [baseline3007, Bool.true_or]

def b3008 : Bucket := ([2711, 320, 999], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3008 : b3008.2.all (fun w => decide (numericShortKey w = b3008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3008 : (mixedCheck b3008 || distinguishes numericPairs b3008) = true := by
  rw [show mixedCheck b3008 = true from (numericMixedCheck_eq b3008).symm.trans (by decide +kernel : numericMixedCheck b3008 = true), Bool.true_or]

private theorem pass3008 : (mixedCheck b3008 || distinguishes numericPairs b3008 || distinguishes (singletonReturnSignature [10,15]) b3008) = true := by
  rw [baseline3008, Bool.true_or]

def b3009 : Bucket := ([2712, 327, 1057], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3009 : b3009.2.all (fun w => decide (numericShortKey w = b3009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3009 : (mixedCheck b3009 || distinguishes numericPairs b3009) = true := by
  rw [show mixedCheck b3009 = true from (numericMixedCheck_eq b3009).symm.trans (by decide +kernel : numericMixedCheck b3009 = true), Bool.true_or]

private theorem pass3009 : (mixedCheck b3009 || distinguishes numericPairs b3009 || distinguishes (singletonReturnSignature [10,15]) b3009) = true := by
  rw [baseline3009, Bool.true_or]

def b3010 : Bucket := ([2713, 313, 971], [[7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3010 : b3010.2.all (fun w => decide (numericShortKey w = b3010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3010 : (mixedCheck b3010 || distinguishes numericPairs b3010) = true := by
  rw [show mixedCheck b3010 = true from (numericMixedCheck_eq b3010).symm.trans (by decide +kernel : numericMixedCheck b3010 = true), Bool.true_or]

private theorem pass3010 : (mixedCheck b3010 || distinguishes numericPairs b3010 || distinguishes (singletonReturnSignature [10,15]) b3010) = true := by
  rw [baseline3010, Bool.true_or]

def b3011 : Bucket := ([2714, 308, 960], [[7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3011 : b3011.2.all (fun w => decide (numericShortKey w = b3011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3011 : (mixedCheck b3011 || distinguishes numericPairs b3011) = true := by
  rw [show mixedCheck b3011 = true from (numericMixedCheck_eq b3011).symm.trans (by decide +kernel : numericMixedCheck b3011 = true), Bool.true_or]

private theorem pass3011 : (mixedCheck b3011 || distinguishes numericPairs b3011 || distinguishes (singletonReturnSignature [10,15]) b3011) = true := by
  rw [baseline3011, Bool.true_or]

def b3012 : Bucket := ([2714, 344, 1090], [[9, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3012 : b3012.2.all (fun w => decide (numericShortKey w = b3012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3012 : (mixedCheck b3012 || distinguishes numericPairs b3012) = true := by
  rw [show mixedCheck b3012 = true from (numericMixedCheck_eq b3012).symm.trans (by decide +kernel : numericMixedCheck b3012 = true), Bool.true_or]

private theorem pass3012 : (mixedCheck b3012 || distinguishes numericPairs b3012 || distinguishes (singletonReturnSignature [10,15]) b3012) = true := by
  rw [baseline3012, Bool.true_or]

def b3013 : Bucket := ([2715, 296, 879], [[6, 5, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs3013 : b3013.2.all (fun w => decide (numericShortKey w = b3013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3013 : (mixedCheck b3013 || distinguishes numericPairs b3013) = true := by
  rw [show mixedCheck b3013 = true from (numericMixedCheck_eq b3013).symm.trans (by decide +kernel : numericMixedCheck b3013 = true), Bool.true_or]

private theorem pass3013 : (mixedCheck b3013 || distinguishes numericPairs b3013 || distinguishes (singletonReturnSignature [10,15]) b3013) = true := by
  rw [baseline3013, Bool.true_or]

def b3014 : Bucket := ([2715, 305, 905], [[6, 6, 6, 4, 3, 3, 3, 2, 2]])

private theorem hs3014 : b3014.2.all (fun w => decide (numericShortKey w = b3014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3014 : (mixedCheck b3014 || distinguishes numericPairs b3014) = true := by
  rw [show mixedCheck b3014 = true from (numericMixedCheck_eq b3014).symm.trans (by decide +kernel : numericMixedCheck b3014 = true), Bool.true_or]

private theorem pass3014 : (mixedCheck b3014 || distinguishes numericPairs b3014 || distinguishes (singletonReturnSignature [10,15]) b3014) = true := by
  rw [baseline3014, Bool.true_or]

def b3015 : Bucket := ([2716, 296, 873], [[7, 6, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs3015 : b3015.2.all (fun w => decide (numericShortKey w = b3015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3015 : (mixedCheck b3015 || distinguishes numericPairs b3015) = true := by
  rw [show mixedCheck b3015 = true from (numericMixedCheck_eq b3015).symm.trans (by decide +kernel : numericMixedCheck b3015 = true), Bool.true_or]

private theorem pass3015 : (mixedCheck b3015 || distinguishes numericPairs b3015 || distinguishes (singletonReturnSignature [10,15]) b3015) = true := by
  rw [baseline3015, Bool.true_or]

def b3016 : Bucket := ([2716, 356, 1190], [[13, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3016 : b3016.2.all (fun w => decide (numericShortKey w = b3016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3016 : (mixedCheck b3016 || distinguishes numericPairs b3016) = true := by
  rw [show mixedCheck b3016 = true from (numericMixedCheck_eq b3016).symm.trans (by decide +kernel : numericMixedCheck b3016 = true), Bool.true_or]

private theorem pass3016 : (mixedCheck b3016 || distinguishes numericPairs b3016 || distinguishes (singletonReturnSignature [10,15]) b3016) = true := by
  rw [baseline3016, Bool.true_or]

def b3017 : Bucket := ([2717, 309, 948], [[6, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs3017 : b3017.2.all (fun w => decide (numericShortKey w = b3017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3017 : (mixedCheck b3017 || distinguishes numericPairs b3017) = true := by
  rw [show mixedCheck b3017 = true from (numericMixedCheck_eq b3017).symm.trans (by decide +kernel : numericMixedCheck b3017 = true), Bool.true_or]

private theorem pass3017 : (mixedCheck b3017 || distinguishes numericPairs b3017 || distinguishes (singletonReturnSignature [10,15]) b3017) = true := by
  rw [baseline3017, Bool.true_or]

def b3018 : Bucket := ([2717, 313, 973], [[5, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3018 : b3018.2.all (fun w => decide (numericShortKey w = b3018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3018 : (mixedCheck b3018 || distinguishes numericPairs b3018) = true := by
  rw [show mixedCheck b3018 = true from (numericMixedCheck_eq b3018).symm.trans (by decide +kernel : numericMixedCheck b3018 = true), Bool.true_or]

private theorem pass3018 : (mixedCheck b3018 || distinguishes numericPairs b3018 || distinguishes (singletonReturnSignature [10,15]) b3018) = true := by
  rw [baseline3018, Bool.true_or]

def b3019 : Bucket := ([2718, 299, 889], [[6, 6, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs3019 : b3019.2.all (fun w => decide (numericShortKey w = b3019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3019 : (mixedCheck b3019 || distinguishes numericPairs b3019) = true := by
  rw [show mixedCheck b3019 = true from (numericMixedCheck_eq b3019).symm.trans (by decide +kernel : numericMixedCheck b3019 = true), Bool.true_or]

private theorem pass3019 : (mixedCheck b3019 || distinguishes numericPairs b3019 || distinguishes (singletonReturnSignature [10,15]) b3019) = true := by
  rw [baseline3019, Bool.true_or]

def b3020 : Bucket := ([2718, 313, 980], [[6, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs3020 : b3020.2.all (fun w => decide (numericShortKey w = b3020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3020 : (mixedCheck b3020 || distinguishes numericPairs b3020) = true := by
  rw [show mixedCheck b3020 = true from (numericMixedCheck_eq b3020).symm.trans (by decide +kernel : numericMixedCheck b3020 = true), Bool.true_or]

private theorem pass3020 : (mixedCheck b3020 || distinguishes numericPairs b3020 || distinguishes (singletonReturnSignature [10,15]) b3020) = true := by
  rw [baseline3020, Bool.true_or]

def b3021 : Bucket := ([2719, 306, 909], [[6, 6, 6, 5, 3, 3, 2, 2, 2]])

private theorem hs3021 : b3021.2.all (fun w => decide (numericShortKey w = b3021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3021 : (mixedCheck b3021 || distinguishes numericPairs b3021) = true := by
  rw [show mixedCheck b3021 = true from (numericMixedCheck_eq b3021).symm.trans (by decide +kernel : numericMixedCheck b3021 = true), Bool.true_or]

private theorem pass3021 : (mixedCheck b3021 || distinguishes numericPairs b3021 || distinguishes (singletonReturnSignature [10,15]) b3021) = true := by
  rw [baseline3021, Bool.true_or]

def b3022 : Bucket := ([2719, 330, 988], [[9, 9, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3022 : b3022.2.all (fun w => decide (numericShortKey w = b3022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3022 : (mixedCheck b3022 || distinguishes numericPairs b3022) = true := by
  rw [show mixedCheck b3022 = true from (numericMixedCheck_eq b3022).symm.trans (by decide +kernel : numericMixedCheck b3022 = true), Bool.true_or]

private theorem pass3022 : (mixedCheck b3022 || distinguishes numericPairs b3022 || distinguishes (singletonReturnSignature [10,15]) b3022) = true := by
  rw [baseline3022, Bool.true_or]

def b3023 : Bucket := ([2719, 337, 1033], [[8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3023 : b3023.2.all (fun w => decide (numericShortKey w = b3023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3023 : (mixedCheck b3023 || distinguishes numericPairs b3023) = true := by
  rw [show mixedCheck b3023 = true from (numericMixedCheck_eq b3023).symm.trans (by decide +kernel : numericMixedCheck b3023 = true), Bool.true_or]

private theorem pass3023 : (mixedCheck b3023 || distinguishes numericPairs b3023 || distinguishes (singletonReturnSignature [10,15]) b3023) = true := by
  rw [baseline3023, Bool.true_or]

def b3024 : Bucket := ([2720, 329, 1023], [[7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3024 : b3024.2.all (fun w => decide (numericShortKey w = b3024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3024 : (mixedCheck b3024 || distinguishes numericPairs b3024) = true := by
  rw [show mixedCheck b3024 = true from (numericMixedCheck_eq b3024).symm.trans (by decide +kernel : numericMixedCheck b3024 = true), Bool.true_or]

private theorem pass3024 : (mixedCheck b3024 || distinguishes numericPairs b3024 || distinguishes (singletonReturnSignature [10,15]) b3024) = true := by
  rw [baseline3024, Bool.true_or]

def b3025 : Bucket := ([2720, 339, 1063], [[8, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3025 : b3025.2.all (fun w => decide (numericShortKey w = b3025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3025 : (mixedCheck b3025 || distinguishes numericPairs b3025) = true := by
  rw [show mixedCheck b3025 = true from (numericMixedCheck_eq b3025).symm.trans (by decide +kernel : numericMixedCheck b3025 = true), Bool.true_or]

private theorem pass3025 : (mixedCheck b3025 || distinguishes numericPairs b3025 || distinguishes (singletonReturnSignature [10,15]) b3025) = true := by
  rw [baseline3025, Bool.true_or]

def b3026 : Bucket := ([2721, 313, 979], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3026 : b3026.2.all (fun w => decide (numericShortKey w = b3026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3026 : (mixedCheck b3026 || distinguishes numericPairs b3026) = true := by
  rw [show mixedCheck b3026 = true from (numericMixedCheck_eq b3026).symm.trans (by decide +kernel : numericMixedCheck b3026 = true), Bool.true_or]

private theorem pass3026 : (mixedCheck b3026 || distinguishes numericPairs b3026 || distinguishes (singletonReturnSignature [10,15]) b3026) = true := by
  rw [baseline3026, Bool.true_or]

def b3027 : Bucket := ([2721, 326, 1025], [[8, 7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3027 : b3027.2.all (fun w => decide (numericShortKey w = b3027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3027 : (mixedCheck b3027 || distinguishes numericPairs b3027) = true := by
  rw [show mixedCheck b3027 = true from (numericMixedCheck_eq b3027).symm.trans (by decide +kernel : numericMixedCheck b3027 = true), Bool.true_or]

private theorem pass3027 : (mixedCheck b3027 || distinguishes numericPairs b3027 || distinguishes (singletonReturnSignature [10,15]) b3027) = true := by
  rw [baseline3027, Bool.true_or]

def b3028 : Bucket := ([2722, 322, 1036], [[8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3028 : b3028.2.all (fun w => decide (numericShortKey w = b3028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3028 : (mixedCheck b3028 || distinguishes numericPairs b3028) = true := by
  rw [show mixedCheck b3028 = true from (numericMixedCheck_eq b3028).symm.trans (by decide +kernel : numericMixedCheck b3028 = true), Bool.true_or]

private theorem pass3028 : (mixedCheck b3028 || distinguishes numericPairs b3028 || distinguishes (singletonReturnSignature [10,15]) b3028) = true := by
  rw [baseline3028, Bool.true_or]

def b3029 : Bucket := ([2723, 322, 986], [[6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3029 : b3029.2.all (fun w => decide (numericShortKey w = b3029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3029 : (mixedCheck b3029 || distinguishes numericPairs b3029) = true := by
  rw [show mixedCheck b3029 = true from (numericMixedCheck_eq b3029).symm.trans (by decide +kernel : numericMixedCheck b3029 = true), Bool.true_or]

private theorem pass3029 : (mixedCheck b3029 || distinguishes numericPairs b3029 || distinguishes (singletonReturnSignature [10,15]) b3029) = true := by
  rw [baseline3029, Bool.true_or]

def b3030 : Bucket := ([2724, 333, 1025], [[7, 7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3030 : b3030.2.all (fun w => decide (numericShortKey w = b3030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3030 : (mixedCheck b3030 || distinguishes numericPairs b3030) = true := by
  rw [show mixedCheck b3030 = true from (numericMixedCheck_eq b3030).symm.trans (by decide +kernel : numericMixedCheck b3030 = true), Bool.true_or]

private theorem pass3030 : (mixedCheck b3030 || distinguishes numericPairs b3030 || distinguishes (singletonReturnSignature [10,15]) b3030) = true := by
  rw [baseline3030, Bool.true_or]

def b3031 : Bucket := ([2725, 324, 1012], [[6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3031 : b3031.2.all (fun w => decide (numericShortKey w = b3031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3031 : (mixedCheck b3031 || distinguishes numericPairs b3031) = true := by
  rw [show mixedCheck b3031 = true from (numericMixedCheck_eq b3031).symm.trans (by decide +kernel : numericMixedCheck b3031 = true), Bool.true_or]

private theorem pass3031 : (mixedCheck b3031 || distinguishes numericPairs b3031 || distinguishes (singletonReturnSignature [10,15]) b3031) = true := by
  rw [baseline3031, Bool.true_or]

def b3032 : Bucket := ([2725, 326, 1012], [[7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3032 : b3032.2.all (fun w => decide (numericShortKey w = b3032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3032 : (mixedCheck b3032 || distinguishes numericPairs b3032) = true := by
  rw [show mixedCheck b3032 = true from (numericMixedCheck_eq b3032).symm.trans (by decide +kernel : numericMixedCheck b3032 = true), Bool.true_or]

private theorem pass3032 : (mixedCheck b3032 || distinguishes numericPairs b3032 || distinguishes (singletonReturnSignature [10,15]) b3032) = true := by
  rw [baseline3032, Bool.true_or]

def b3033 : Bucket := ([2725, 334, 1050], [[8, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3033 : b3033.2.all (fun w => decide (numericShortKey w = b3033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3033 : (mixedCheck b3033 || distinguishes numericPairs b3033) = true := by
  rw [show mixedCheck b3033 = true from (numericMixedCheck_eq b3033).symm.trans (by decide +kernel : numericMixedCheck b3033 = true), Bool.true_or]

private theorem pass3033 : (mixedCheck b3033 || distinguishes numericPairs b3033 || distinguishes (singletonReturnSignature [10,15]) b3033) = true := by
  rw [baseline3033, Bool.true_or]

def b3034 : Bucket := ([2725, 337, 1045], [[8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3034 : b3034.2.all (fun w => decide (numericShortKey w = b3034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3034 : (mixedCheck b3034 || distinguishes numericPairs b3034) = true := by
  rw [show mixedCheck b3034 = true from (numericMixedCheck_eq b3034).symm.trans (by decide +kernel : numericMixedCheck b3034 = true), Bool.true_or]

private theorem pass3034 : (mixedCheck b3034 || distinguishes numericPairs b3034 || distinguishes (singletonReturnSignature [10,15]) b3034) = true := by
  rw [baseline3034, Bool.true_or]

def b3035 : Bucket := ([2725, 342, 1084], [[8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3035 : b3035.2.all (fun w => decide (numericShortKey w = b3035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3035 : (mixedCheck b3035 || distinguishes numericPairs b3035) = true := by
  rw [show mixedCheck b3035 = true from (numericMixedCheck_eq b3035).symm.trans (by decide +kernel : numericMixedCheck b3035 = true), Bool.true_or]

private theorem pass3035 : (mixedCheck b3035 || distinguishes numericPairs b3035 || distinguishes (singletonReturnSignature [10,15]) b3035) = true := by
  rw [baseline3035, Bool.true_or]

def b3036 : Bucket := ([2725, 342, 1093], [[9, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3036 : b3036.2.all (fun w => decide (numericShortKey w = b3036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3036 : (mixedCheck b3036 || distinguishes numericPairs b3036) = true := by
  rw [show mixedCheck b3036 = true from (numericMixedCheck_eq b3036).symm.trans (by decide +kernel : numericMixedCheck b3036 = true), Bool.true_or]

private theorem pass3036 : (mixedCheck b3036 || distinguishes numericPairs b3036 || distinguishes (singletonReturnSignature [10,15]) b3036) = true := by
  rw [baseline3036, Bool.true_or]

def b3037 : Bucket := ([2726, 324, 1018], [[7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3037 : b3037.2.all (fun w => decide (numericShortKey w = b3037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3037 : (mixedCheck b3037 || distinguishes numericPairs b3037) = true := by
  rw [show mixedCheck b3037 = true from (numericMixedCheck_eq b3037).symm.trans (by decide +kernel : numericMixedCheck b3037 = true), Bool.true_or]

private theorem pass3037 : (mixedCheck b3037 || distinguishes numericPairs b3037 || distinguishes (singletonReturnSignature [10,15]) b3037) = true := by
  rw [baseline3037, Bool.true_or]

def b3038 : Bucket := ([2727, 294, 869], [[7, 7, 7, 5, 5, 2, 1, 1]])

private theorem hs3038 : b3038.2.all (fun w => decide (numericShortKey w = b3038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3038 : (mixedCheck b3038 || distinguishes numericPairs b3038) = true := by
  rw [show mixedCheck b3038 = true from (numericMixedCheck_eq b3038).symm.trans (by decide +kernel : numericMixedCheck b3038 = true), Bool.true_or]

private theorem pass3038 : (mixedCheck b3038 || distinguishes numericPairs b3038 || distinguishes (singletonReturnSignature [10,15]) b3038) = true := by
  rw [baseline3038, Bool.true_or]

def b3039 : Bucket := ([2727, 351, 1185], [[11, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3039 : b3039.2.all (fun w => decide (numericShortKey w = b3039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3039 : (mixedCheck b3039 || distinguishes numericPairs b3039) = true := by
  rw [show mixedCheck b3039 = true from (numericMixedCheck_eq b3039).symm.trans (by decide +kernel : numericMixedCheck b3039 = true), Bool.true_or]

private theorem pass3039 : (mixedCheck b3039 || distinguishes numericPairs b3039 || distinguishes (singletonReturnSignature [10,15]) b3039) = true := by
  rw [baseline3039, Bool.true_or]

def b3040 : Bucket := ([2727, 357, 1194], [[14, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3040 : b3040.2.all (fun w => decide (numericShortKey w = b3040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3040 : (mixedCheck b3040 || distinguishes numericPairs b3040) = true := by
  rw [show mixedCheck b3040 = true from (numericMixedCheck_eq b3040).symm.trans (by decide +kernel : numericMixedCheck b3040 = true), Bool.true_or]

private theorem pass3040 : (mixedCheck b3040 || distinguishes numericPairs b3040 || distinguishes (singletonReturnSignature [10,15]) b3040) = true := by
  rw [baseline3040, Bool.true_or]

def b3041 : Bucket := ([2729, 302, 928], [[8, 5, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs3041 : b3041.2.all (fun w => decide (numericShortKey w = b3041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3041 : (mixedCheck b3041 || distinguishes numericPairs b3041) = true := by
  rw [show mixedCheck b3041 = true from (numericMixedCheck_eq b3041).symm.trans (by decide +kernel : numericMixedCheck b3041 = true), Bool.true_or]

private theorem pass3041 : (mixedCheck b3041 || distinguishes numericPairs b3041 || distinguishes (singletonReturnSignature [10,15]) b3041) = true := by
  rw [baseline3041, Bool.true_or]

def b3042 : Bucket := ([2730, 291, 862], [[7, 7, 6, 6, 5, 2, 1, 1]])

private theorem hs3042 : b3042.2.all (fun w => decide (numericShortKey w = b3042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3042 : (mixedCheck b3042 || distinguishes numericPairs b3042) = true := by
  rw [show mixedCheck b3042 = true from (numericMixedCheck_eq b3042).symm.trans (by decide +kernel : numericMixedCheck b3042 = true), Bool.true_or]

private theorem pass3042 : (mixedCheck b3042 || distinguishes numericPairs b3042 || distinguishes (singletonReturnSignature [10,15]) b3042) = true := by
  rw [baseline3042, Bool.true_or]

def b3043 : Bucket := ([2730, 297, 879], [[7, 7, 7, 6, 3, 3, 1, 1]])

private theorem hs3043 : b3043.2.all (fun w => decide (numericShortKey w = b3043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3043 : (mixedCheck b3043 || distinguishes numericPairs b3043) = true := by
  rw [show mixedCheck b3043 = true from (numericMixedCheck_eq b3043).symm.trans (by decide +kernel : numericMixedCheck b3043 = true), Bool.true_or]

private theorem pass3043 : (mixedCheck b3043 || distinguishes numericPairs b3043 || distinguishes (singletonReturnSignature [10,15]) b3043) = true := by
  rw [baseline3043, Bool.true_or]

def b3044 : Bucket := ([2730, 300, 894], [[6, 6, 5, 4, 4, 4, 2, 2, 2], [6, 6, 6, 4, 4, 4, 2, 2, 1]])

private theorem hs3044 : b3044.2.all (fun w => decide (numericShortKey w = b3044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3044 : (mixedCheck b3044 || distinguishes numericPairs b3044) = true := by
  have hleft := numericPairs_eq_prefix [6, 6, 5, 4, 4, 4, 2, 2, 2] 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [6, 6, 6, 4, 4, 4, 2, 2, 1] 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [6, 6, 5, 4, 4, 4, 2, 2, 2] ≠ numericPairs [6, 6, 6, 4, 4, 4, 2, 2, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b3044 = true :=
    distinguishes_of_doubleton (a := [6, 6, 5, 4, 4, 4, 2, 2, 2]) (b := [6, 6, 6, 4, 4, 4, 2, 2, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass3044 : (mixedCheck b3044 || distinguishes numericPairs b3044 || distinguishes (singletonReturnSignature [10,15]) b3044) = true := by
  rw [baseline3044, Bool.true_or]

def b3045 : Bucket := ([2730, 313, 986], [[9, 4, 4, 4, 4, 4, 2, 2, 2], [9, 9, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs3045 : b3045.2.all (fun w => decide (numericShortKey w = b3045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3045 : (mixedCheck b3045 || distinguishes numericPairs b3045) = true := by
  rw [show mixedCheck b3045 = true from (numericMixedCheck_eq b3045).symm.trans (by decide +kernel : numericMixedCheck b3045 = true), Bool.true_or]

private theorem pass3045 : (mixedCheck b3045 || distinguishes numericPairs b3045 || distinguishes (singletonReturnSignature [10,15]) b3045) = true := by
  rw [baseline3045, Bool.true_or]

def b3046 : Bucket := ([2730, 315, 956], [[6, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3046 : b3046.2.all (fun w => decide (numericShortKey w = b3046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3046 : (mixedCheck b3046 || distinguishes numericPairs b3046) = true := by
  rw [show mixedCheck b3046 = true from (numericMixedCheck_eq b3046).symm.trans (by decide +kernel : numericMixedCheck b3046 = true), Bool.true_or]

private theorem pass3046 : (mixedCheck b3046 || distinguishes numericPairs b3046 || distinguishes (singletonReturnSignature [10,15]) b3046) = true := by
  rw [baseline3046, Bool.true_or]

def b3047 : Bucket := ([2731, 355, 1185], [[12, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3047 : b3047.2.all (fun w => decide (numericShortKey w = b3047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3047 : (mixedCheck b3047 || distinguishes numericPairs b3047) = true := by
  rw [show mixedCheck b3047 = true from (numericMixedCheck_eq b3047).symm.trans (by decide +kernel : numericMixedCheck b3047 = true), Bool.true_or]

private theorem pass3047 : (mixedCheck b3047 || distinguishes numericPairs b3047 || distinguishes (singletonReturnSignature [10,15]) b3047) = true := by
  rw [baseline3047, Bool.true_or]

def b3048 : Bucket := ([2732, 334, 1066], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3048 : b3048.2.all (fun w => decide (numericShortKey w = b3048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3048 : (mixedCheck b3048 || distinguishes numericPairs b3048) = true := by
  rw [show mixedCheck b3048 = true from (numericMixedCheck_eq b3048).symm.trans (by decide +kernel : numericMixedCheck b3048 = true), Bool.true_or]

private theorem pass3048 : (mixedCheck b3048 || distinguishes numericPairs b3048 || distinguishes (singletonReturnSignature [10,15]) b3048) = true := by
  rw [baseline3048, Bool.true_or]

def b3049 : Bucket := ([2732, 342, 1087], [[10, 10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3049 : b3049.2.all (fun w => decide (numericShortKey w = b3049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3049 : (mixedCheck b3049 || distinguishes numericPairs b3049) = true := by
  rw [show mixedCheck b3049 = true from (numericMixedCheck_eq b3049).symm.trans (by decide +kernel : numericMixedCheck b3049 = true), Bool.true_or]

private theorem pass3049 : (mixedCheck b3049 || distinguishes numericPairs b3049 || distinguishes (singletonReturnSignature [10,15]) b3049) = true := by
  rw [baseline3049, Bool.true_or]

def b3050 : Bucket := ([2733, 323, 975], [[6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3050 : b3050.2.all (fun w => decide (numericShortKey w = b3050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3050 : (mixedCheck b3050 || distinguishes numericPairs b3050) = true := by
  rw [show mixedCheck b3050 = true from (numericMixedCheck_eq b3050).symm.trans (by decide +kernel : numericMixedCheck b3050 = true), Bool.true_or]

private theorem pass3050 : (mixedCheck b3050 || distinguishes numericPairs b3050 || distinguishes (singletonReturnSignature [10,15]) b3050) = true := by
  rw [baseline3050, Bool.true_or]

def b3051 : Bucket := ([2734, 333, 1040], [[8, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3051 : b3051.2.all (fun w => decide (numericShortKey w = b3051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3051 : (mixedCheck b3051 || distinguishes numericPairs b3051) = true := by
  rw [show mixedCheck b3051 = true from (numericMixedCheck_eq b3051).symm.trans (by decide +kernel : numericMixedCheck b3051 = true), Bool.true_or]

private theorem pass3051 : (mixedCheck b3051 || distinguishes numericPairs b3051 || distinguishes (singletonReturnSignature [10,15]) b3051) = true := by
  rw [baseline3051, Bool.true_or]

def b3052 : Bucket := ([2735, 320, 998], [[5, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3052 : b3052.2.all (fun w => decide (numericShortKey w = b3052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3052 : (mixedCheck b3052 || distinguishes numericPairs b3052) = true := by
  rw [show mixedCheck b3052 = true from (numericMixedCheck_eq b3052).symm.trans (by decide +kernel : numericMixedCheck b3052 = true), Bool.true_or]

private theorem pass3052 : (mixedCheck b3052 || distinguishes numericPairs b3052 || distinguishes (singletonReturnSignature [10,15]) b3052) = true := by
  rw [baseline3052, Bool.true_or]

def b3053 : Bucket := ([2736, 312, 936], [[6, 6, 6, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs3053 : b3053.2.all (fun w => decide (numericShortKey w = b3053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3053 : (mixedCheck b3053 || distinguishes numericPairs b3053) = true := by
  rw [show mixedCheck b3053 = true from (numericMixedCheck_eq b3053).symm.trans (by decide +kernel : numericMixedCheck b3053 = true), Bool.true_or]

private theorem pass3053 : (mixedCheck b3053 || distinguishes numericPairs b3053 || distinguishes (singletonReturnSignature [10,15]) b3053) = true := by
  rw [baseline3053, Bool.true_or]

def b3054 : Bucket := ([2737, 318, 979], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3054 : b3054.2.all (fun w => decide (numericShortKey w = b3054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3054 : (mixedCheck b3054 || distinguishes numericPairs b3054) = true := by
  rw [show mixedCheck b3054 = true from (numericMixedCheck_eq b3054).symm.trans (by decide +kernel : numericMixedCheck b3054 = true), Bool.true_or]

private theorem pass3054 : (mixedCheck b3054 || distinguishes numericPairs b3054 || distinguishes (singletonReturnSignature [10,15]) b3054) = true := by
  rw [baseline3054, Bool.true_or]

def b3055 : Bucket := ([2738, 310, 958], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3055 : b3055.2.all (fun w => decide (numericShortKey w = b3055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3055 : (mixedCheck b3055 || distinguishes numericPairs b3055) = true := by
  rw [show mixedCheck b3055 = true from (numericMixedCheck_eq b3055).symm.trans (by decide +kernel : numericMixedCheck b3055 = true), Bool.true_or]

private theorem pass3055 : (mixedCheck b3055 || distinguishes numericPairs b3055 || distinguishes (singletonReturnSignature [10,15]) b3055) = true := by
  rw [baseline3055, Bool.true_or]

def b3056 : Bucket := ([2739, 303, 903], [[6, 6, 5, 5, 3, 3, 3, 2, 2]])

private theorem hs3056 : b3056.2.all (fun w => decide (numericShortKey w = b3056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3056 : (mixedCheck b3056 || distinguishes numericPairs b3056) = true := by
  rw [show mixedCheck b3056 = true from (numericMixedCheck_eq b3056).symm.trans (by decide +kernel : numericMixedCheck b3056 = true), Bool.true_or]

private theorem pass3056 : (mixedCheck b3056 || distinguishes numericPairs b3056 || distinguishes (singletonReturnSignature [10,15]) b3056) = true := by
  rw [baseline3056, Bool.true_or]

def b3057 : Bucket := ([2739, 348, 1179], [[11, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3057 : b3057.2.all (fun w => decide (numericShortKey w = b3057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3057 : (mixedCheck b3057 || distinguishes numericPairs b3057) = true := by
  rw [show mixedCheck b3057 = true from (numericMixedCheck_eq b3057).symm.trans (by decide +kernel : numericMixedCheck b3057 = true), Bool.true_or]

private theorem pass3057 : (mixedCheck b3057 || distinguishes numericPairs b3057 || distinguishes (singletonReturnSignature [10,15]) b3057) = true := by
  rw [baseline3057, Bool.true_or]

def b3058 : Bucket := ([2741, 350, 1179], [[12, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3058 : b3058.2.all (fun w => decide (numericShortKey w = b3058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3058 : (mixedCheck b3058 || distinguishes numericPairs b3058) = true := by
  rw [show mixedCheck b3058 = true from (numericMixedCheck_eq b3058).symm.trans (by decide +kernel : numericMixedCheck b3058 = true), Bool.true_or]

private theorem pass3058 : (mixedCheck b3058 || distinguishes numericPairs b3058 || distinguishes (singletonReturnSignature [10,15]) b3058) = true := by
  rw [baseline3058, Bool.true_or]

def b3059 : Bucket := ([2742, 311, 960], [[5, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3059 : b3059.2.all (fun w => decide (numericShortKey w = b3059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3059 : (mixedCheck b3059 || distinguishes numericPairs b3059) = true := by
  rw [show mixedCheck b3059 = true from (numericMixedCheck_eq b3059).symm.trans (by decide +kernel : numericMixedCheck b3059 = true), Bool.true_or]

private theorem pass3059 : (mixedCheck b3059 || distinguishes numericPairs b3059 || distinguishes (singletonReturnSignature [10,15]) b3059) = true := by
  rw [baseline3059, Bool.true_or]

def b3060 : Bucket := ([2742, 345, 1070], [[10, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3060 : b3060.2.all (fun w => decide (numericShortKey w = b3060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3060 : (mixedCheck b3060 || distinguishes numericPairs b3060) = true := by
  rw [show mixedCheck b3060 = true from (numericMixedCheck_eq b3060).symm.trans (by decide +kernel : numericMixedCheck b3060 = true), Bool.true_or]

private theorem pass3060 : (mixedCheck b3060 || distinguishes numericPairs b3060 || distinguishes (singletonReturnSignature [10,15]) b3060) = true := by
  rw [baseline3060, Bool.true_or]

def b3061 : Bucket := ([2743, 349, 1117], [[12, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3061 : b3061.2.all (fun w => decide (numericShortKey w = b3061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3061 : (mixedCheck b3061 || distinguishes numericPairs b3061) = true := by
  rw [show mixedCheck b3061 = true from (numericMixedCheck_eq b3061).symm.trans (by decide +kernel : numericMixedCheck b3061 = true), Bool.true_or]

private theorem pass3061 : (mixedCheck b3061 || distinguishes numericPairs b3061 || distinguishes (singletonReturnSignature [10,15]) b3061) = true := by
  rw [baseline3061, Bool.true_or]

def b3062 : Bucket := ([2744, 309, 949], [[6, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3062 : b3062.2.all (fun w => decide (numericShortKey w = b3062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3062 : (mixedCheck b3062 || distinguishes numericPairs b3062) = true := by
  rw [show mixedCheck b3062 = true from (numericMixedCheck_eq b3062).symm.trans (by decide +kernel : numericMixedCheck b3062 = true), Bool.true_or]

private theorem pass3062 : (mixedCheck b3062 || distinguishes numericPairs b3062 || distinguishes (singletonReturnSignature [10,15]) b3062) = true := by
  rw [baseline3062, Bool.true_or]

def b3063 : Bucket := ([2744, 350, 1168], [[11, 9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3063 : b3063.2.all (fun w => decide (numericShortKey w = b3063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3063 : (mixedCheck b3063 || distinguishes numericPairs b3063) = true := by
  rw [show mixedCheck b3063 = true from (numericMixedCheck_eq b3063).symm.trans (by decide +kernel : numericMixedCheck b3063 = true), Bool.true_or]

private theorem pass3063 : (mixedCheck b3063 || distinguishes numericPairs b3063 || distinguishes (singletonReturnSignature [10,15]) b3063) = true := by
  rw [baseline3063, Bool.true_or]

def b3064 : Bucket := ([2745, 310, 962], [[6, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3064 : b3064.2.all (fun w => decide (numericShortKey w = b3064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3064 : (mixedCheck b3064 || distinguishes numericPairs b3064) = true := by
  rw [show mixedCheck b3064 = true from (numericMixedCheck_eq b3064).symm.trans (by decide +kernel : numericMixedCheck b3064 = true), Bool.true_or]

private theorem pass3064 : (mixedCheck b3064 || distinguishes numericPairs b3064 || distinguishes (singletonReturnSignature [10,15]) b3064) = true := by
  rw [baseline3064, Bool.true_or]

def b3065 : Bucket := ([2745, 312, 981], [[9, 4, 4, 4, 3, 3, 3, 3, 2], [9, 9, 8, 4, 1, 1, 1, 1, 1]])

private theorem hs3065 : b3065.2.all (fun w => decide (numericShortKey w = b3065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3065 : (mixedCheck b3065 || distinguishes numericPairs b3065) = true := by
  rw [show mixedCheck b3065 = true from (numericMixedCheck_eq b3065).symm.trans (by decide +kernel : numericMixedCheck b3065 = true), Bool.true_or]

private theorem pass3065 : (mixedCheck b3065 || distinguishes numericPairs b3065 || distinguishes (singletonReturnSignature [10,15]) b3065) = true := by
  rw [baseline3065, Bool.true_or]

def b3066 : Bucket := ([2745, 322, 1006], [[6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3066 : b3066.2.all (fun w => decide (numericShortKey w = b3066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3066 : (mixedCheck b3066 || distinguishes numericPairs b3066) = true := by
  rw [show mixedCheck b3066 = true from (numericMixedCheck_eq b3066).symm.trans (by decide +kernel : numericMixedCheck b3066 = true), Bool.true_or]

private theorem pass3066 : (mixedCheck b3066 || distinguishes numericPairs b3066 || distinguishes (singletonReturnSignature [10,15]) b3066) = true := by
  rw [baseline3066, Bool.true_or]

def b3067 : Bucket := ([2745, 340, 1078], [[9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3067 : b3067.2.all (fun w => decide (numericShortKey w = b3067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3067 : (mixedCheck b3067 || distinguishes numericPairs b3067) = true := by
  rw [show mixedCheck b3067 = true from (numericMixedCheck_eq b3067).symm.trans (by decide +kernel : numericMixedCheck b3067 = true), Bool.true_or]

private theorem pass3067 : (mixedCheck b3067 || distinguishes numericPairs b3067 || distinguishes (singletonReturnSignature [10,15]) b3067) = true := by
  rw [baseline3067, Bool.true_or]

def b3068 : Bucket := ([2745, 342, 1066], [[8, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3068 : b3068.2.all (fun w => decide (numericShortKey w = b3068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3068 : (mixedCheck b3068 || distinguishes numericPairs b3068) = true := by
  rw [show mixedCheck b3068 = true from (numericMixedCheck_eq b3068).symm.trans (by decide +kernel : numericMixedCheck b3068 = true), Bool.true_or]

private theorem pass3068 : (mixedCheck b3068 || distinguishes numericPairs b3068 || distinguishes (singletonReturnSignature [10,15]) b3068) = true := by
  rw [baseline3068, Bool.true_or]

def b3069 : Bucket := ([2745, 354, 1185], [[12, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3069 : b3069.2.all (fun w => decide (numericShortKey w = b3069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3069 : (mixedCheck b3069 || distinguishes numericPairs b3069) = true := by
  rw [show mixedCheck b3069 = true from (numericMixedCheck_eq b3069).symm.trans (by decide +kernel : numericMixedCheck b3069 = true), Bool.true_or]

private theorem pass3069 : (mixedCheck b3069 || distinguishes numericPairs b3069 || distinguishes (singletonReturnSignature [10,15]) b3069) = true := by
  rw [baseline3069, Bool.true_or]

def b3070 : Bucket := ([2747, 307, 957], [[8, 4, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs3070 : b3070.2.all (fun w => decide (numericShortKey w = b3070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3070 : (mixedCheck b3070 || distinguishes numericPairs b3070) = true := by
  rw [show mixedCheck b3070 = true from (numericMixedCheck_eq b3070).symm.trans (by decide +kernel : numericMixedCheck b3070 = true), Bool.true_or]

private theorem pass3070 : (mixedCheck b3070 || distinguishes numericPairs b3070 || distinguishes (singletonReturnSignature [10,15]) b3070) = true := by
  rw [baseline3070, Bool.true_or]

def b3071 : Bucket := ([2747, 308, 946], [[7, 7, 7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs3071 : b3071.2.all (fun w => decide (numericShortKey w = b3071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3071 : (mixedCheck b3071 || distinguishes numericPairs b3071) = true := by
  rw [show mixedCheck b3071 = true from (numericMixedCheck_eq b3071).symm.trans (by decide +kernel : numericMixedCheck b3071 = true), Bool.true_or]

private theorem pass3071 : (mixedCheck b3071 || distinguishes numericPairs b3071 || distinguishes (singletonReturnSignature [10,15]) b3071) = true := by
  rw [baseline3071, Bool.true_or]

def chunk23 : List Bucket := [b2944, b2945, b2946, b2947, b2948, b2949, b2950, b2951, b2952, b2953, b2954, b2955, b2956, b2957, b2958, b2959, b2960, b2961, b2962, b2963, b2964, b2965, b2966, b2967, b2968, b2969, b2970, b2971, b2972, b2973, b2974, b2975, b2976, b2977, b2978, b2979, b2980, b2981, b2982, b2983, b2984, b2985, b2986, b2987, b2988, b2989, b2990, b2991, b2992, b2993, b2994, b2995, b2996, b2997, b2998, b2999, b3000, b3001, b3002, b3003, b3004, b3005, b3006, b3007, b3008, b3009, b3010, b3011, b3012, b3013, b3014, b3015, b3016, b3017, b3018, b3019, b3020, b3021, b3022, b3023, b3024, b3025, b3026, b3027, b3028, b3029, b3030, b3031, b3032, b3033, b3034, b3035, b3036, b3037, b3038, b3039, b3040, b3041, b3042, b3043, b3044, b3045, b3046, b3047, b3048, b3049, b3050, b3051, b3052, b3053, b3054, b3055, b3056, b3057, b3058, b3059, b3060, b3061, b3062, b3063, b3064, b3065, b3066, b3067, b3068, b3069, b3070, b3071]

theorem chunk23_checks : chunk23.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, pass2944, pass2945, pass2946, pass2947, pass2948, pass2949, pass2950, pass2951, pass2952, pass2953, pass2954, pass2955, pass2956, pass2957, pass2958, pass2959, pass2960, pass2961, pass2962, pass2963, pass2964, pass2965, pass2966, pass2967, pass2968, pass2969, pass2970, pass2971, pass2972, pass2973, pass2974, pass2975, pass2976, pass2977, pass2978, pass2979, pass2980, pass2981, pass2982, pass2983, pass2984, pass2985, pass2986, pass2987, pass2988, pass2989, pass2990, pass2991, pass2992, pass2993, pass2994, pass2995, pass2996, pass2997, pass2998, pass2999, pass3000, pass3001, pass3002, pass3003, pass3004, pass3005, pass3006, pass3007, pass3008, pass3009, pass3010, pass3011, pass3012, pass3013, pass3014, pass3015, pass3016, pass3017, pass3018, pass3019, pass3020, pass3021, pass3022, pass3023, pass3024, pass3025, pass3026, pass3027, pass3028, pass3029, pass3030, pass3031, pass3032, pass3033, pass3034, pass3035, pass3036, pass3037, pass3038, pass3039, pass3040, pass3041, pass3042, pass3043, pass3044, pass3045, pass3046, pass3047, pass3048, pass3049, pass3050, pass3051, pass3052, pass3053, pass3054, pass3055, pass3056, pass3057, pass3058, pass3059, pass3060, pass3061, pass3062, pass3063, pass3064, pass3065, pass3066, pass3067, pass3068, pass3069, pass3070, pass3071]

theorem chunk23_keys : chunk23.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk23, List.all_cons, List.all_nil, Bool.true_and, hs2944, hs2945, hs2946, hs2947, hs2948, hs2949, hs2950, hs2951, hs2952, hs2953, hs2954, hs2955, hs2956, hs2957, hs2958, hs2959, hs2960, hs2961, hs2962, hs2963, hs2964, hs2965, hs2966, hs2967, hs2968, hs2969, hs2970, hs2971, hs2972, hs2973, hs2974, hs2975, hs2976, hs2977, hs2978, hs2979, hs2980, hs2981, hs2982, hs2983, hs2984, hs2985, hs2986, hs2987, hs2988, hs2989, hs2990, hs2991, hs2992, hs2993, hs2994, hs2995, hs2996, hs2997, hs2998, hs2999, hs3000, hs3001, hs3002, hs3003, hs3004, hs3005, hs3006, hs3007, hs3008, hs3009, hs3010, hs3011, hs3012, hs3013, hs3014, hs3015, hs3016, hs3017, hs3018, hs3019, hs3020, hs3021, hs3022, hs3023, hs3024, hs3025, hs3026, hs3027, hs3028, hs3029, hs3030, hs3031, hs3032, hs3033, hs3034, hs3035, hs3036, hs3037, hs3038, hs3039, hs3040, hs3041, hs3042, hs3043, hs3044, hs3045, hs3046, hs3047, hs3048, hs3049, hs3050, hs3051, hs3052, hs3053, hs3054, hs3055, hs3056, hs3057, hs3058, hs3059, hs3060, hs3061, hs3062, hs3063, hs3064, hs3065, hs3066, hs3067, hs3068, hs3069, hs3070, hs3071]

end AllDiagrams.NumericCompact35
