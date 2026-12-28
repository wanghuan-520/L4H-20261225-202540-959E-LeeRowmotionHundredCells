import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7936 : Bucket := ([5265, 383, 1525], [[11, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7936 : b7936.2.all (fun w => decide (numericShortKey w = b7936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7936 : (mixedCheck b7936 || distinguishes numericPairs b7936) = true := by
  rw [show mixedCheck b7936 = true from (numericMixedCheck_eq b7936).symm.trans (by decide +kernel : numericMixedCheck b7936 = true), Bool.true_or]

def b7937 : Bucket := ([5266, 378, 1486], [[10, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7937 : b7937.2.all (fun w => decide (numericShortKey w = b7937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7937 : (mixedCheck b7937 || distinguishes numericPairs b7937) = true := by
  rw [show mixedCheck b7937 = true from (numericMixedCheck_eq b7937).symm.trans (by decide +kernel : numericMixedCheck b7937 = true), Bool.true_or]

def b7938 : Bucket := ([5267, 349, 1276], [[8, 8, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs7938 : b7938.2.all (fun w => decide (numericShortKey w = b7938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7938 : (mixedCheck b7938 || distinguishes numericPairs b7938) = true := by
  rw [show mixedCheck b7938 = true from (numericMixedCheck_eq b7938).symm.trans (by decide +kernel : numericMixedCheck b7938 = true), Bool.true_or]

def b7939 : Bucket := ([5267, 361, 1355], [[9, 6, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs7939 : b7939.2.all (fun w => decide (numericShortKey w = b7939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7939 : (mixedCheck b7939 || distinguishes numericPairs b7939) = true := by
  rw [show mixedCheck b7939 = true from (numericMixedCheck_eq b7939).symm.trans (by decide +kernel : numericMixedCheck b7939 = true), Bool.true_or]

def b7940 : Bucket := ([5268, 371, 1445], [[10, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7940 : b7940.2.all (fun w => decide (numericShortKey w = b7940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7940 : (mixedCheck b7940 || distinguishes numericPairs b7940) = true := by
  rw [show mixedCheck b7940 = true from (numericMixedCheck_eq b7940).symm.trans (by decide +kernel : numericMixedCheck b7940 = true), Bool.true_or]

def b7941 : Bucket := ([5268, 375, 1464], [[11, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7941 : b7941.2.all (fun w => decide (numericShortKey w = b7941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7941 : (mixedCheck b7941 || distinguishes numericPairs b7941) = true := by
  rw [show mixedCheck b7941 = true from (numericMixedCheck_eq b7941).symm.trans (by decide +kernel : numericMixedCheck b7941 = true), Bool.true_or]

def b7942 : Bucket := ([5269, 367, 1392], [[8, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7942 : b7942.2.all (fun w => decide (numericShortKey w = b7942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7942 : (mixedCheck b7942 || distinguishes numericPairs b7942) = true := by
  rw [show mixedCheck b7942 = true from (numericMixedCheck_eq b7942).symm.trans (by decide +kernel : numericMixedCheck b7942 = true), Bool.true_or]

def b7943 : Bucket := ([5269, 371, 1413], [[8, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7943 : b7943.2.all (fun w => decide (numericShortKey w = b7943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7943 : (mixedCheck b7943 || distinguishes numericPairs b7943) = true := by
  rw [show mixedCheck b7943 = true from (numericMixedCheck_eq b7943).symm.trans (by decide +kernel : numericMixedCheck b7943 = true), Bool.true_or]

def b7944 : Bucket := ([5271, 355, 1319], [[9, 7, 6, 5, 2, 2, 2, 2, 1], [9, 8, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs7944 : b7944.2.all (fun w => decide (numericShortKey w = b7944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7944 : (mixedCheck b7944 || distinguishes numericPairs b7944) = true := by
  rw [show mixedCheck b7944 = true from (numericMixedCheck_eq b7944).symm.trans (by decide +kernel : numericMixedCheck b7944 = true), Bool.true_or]

def b7945 : Bucket := ([5271, 380, 1490], [[10, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7945 : b7945.2.all (fun w => decide (numericShortKey w = b7945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7945 : (mixedCheck b7945 || distinguishes numericPairs b7945) = true := by
  rw [show mixedCheck b7945 = true from (numericMixedCheck_eq b7945).symm.trans (by decide +kernel : numericMixedCheck b7945 = true), Bool.true_or]

def b7946 : Bucket := ([5273, 367, 1408], [[9, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7946 : b7946.2.all (fun w => decide (numericShortKey w = b7946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7946 : (mixedCheck b7946 || distinguishes numericPairs b7946) = true := by
  rw [show mixedCheck b7946 = true from (numericMixedCheck_eq b7946).symm.trans (by decide +kernel : numericMixedCheck b7946 = true), Bool.true_or]

def b7947 : Bucket := ([5274, 354, 1327], [[8, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7947 : b7947.2.all (fun w => decide (numericShortKey w = b7947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7947 : (mixedCheck b7947 || distinguishes numericPairs b7947) = true := by
  rw [show mixedCheck b7947 = true from (numericMixedCheck_eq b7947).symm.trans (by decide +kernel : numericMixedCheck b7947 = true), Bool.true_or]

def b7948 : Bucket := ([5275, 384, 1528], [[12, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7948 : b7948.2.all (fun w => decide (numericShortKey w = b7948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7948 : (mixedCheck b7948 || distinguishes numericPairs b7948) = true := by
  rw [show mixedCheck b7948 = true from (numericMixedCheck_eq b7948).symm.trans (by decide +kernel : numericMixedCheck b7948 = true), Bool.true_or]

def b7949 : Bucket := ([5276, 359, 1355], [[9, 6, 6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs7949 : b7949.2.all (fun w => decide (numericShortKey w = b7949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7949 : (mixedCheck b7949 || distinguishes numericPairs b7949) = true := by
  rw [show mixedCheck b7949 = true from (numericMixedCheck_eq b7949).symm.trans (by decide +kernel : numericMixedCheck b7949 = true), Bool.true_or]

def b7950 : Bucket := ([5277, 363, 1363], [[8, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7950 : b7950.2.all (fun w => decide (numericShortKey w = b7950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7950 : (mixedCheck b7950 || distinguishes numericPairs b7950) = true := by
  rw [show mixedCheck b7950 = true from (numericMixedCheck_eq b7950).symm.trans (by decide +kernel : numericMixedCheck b7950 = true), Bool.true_or]

def b7951 : Bucket := ([5277, 371, 1412], [[8, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7951 : b7951.2.all (fun w => decide (numericShortKey w = b7951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7951 : (mixedCheck b7951 || distinguishes numericPairs b7951) = true := by
  rw [show mixedCheck b7951 = true from (numericMixedCheck_eq b7951).symm.trans (by decide +kernel : numericMixedCheck b7951 = true), Bool.true_or]

def b7952 : Bucket := ([5277, 377, 1449], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7952 : b7952.2.all (fun w => decide (numericShortKey w = b7952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7952 : (mixedCheck b7952 || distinguishes numericPairs b7952) = true := by
  rw [show mixedCheck b7952 = true from (numericMixedCheck_eq b7952).symm.trans (by decide +kernel : numericMixedCheck b7952 = true), Bool.true_or]

def b7953 : Bucket := ([5279, 353, 1290], [[8, 8, 6, 4, 3, 2, 2, 2, 1]])

private theorem hs7953 : b7953.2.all (fun w => decide (numericShortKey w = b7953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7953 : (mixedCheck b7953 || distinguishes numericPairs b7953) = true := by
  rw [show mixedCheck b7953 = true from (numericMixedCheck_eq b7953).symm.trans (by decide +kernel : numericMixedCheck b7953 = true), Bool.true_or]

def b7954 : Bucket := ([5279, 365, 1370], [[9, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7954 : b7954.2.all (fun w => decide (numericShortKey w = b7954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7954 : (mixedCheck b7954 || distinguishes numericPairs b7954) = true := by
  rw [show mixedCheck b7954 = true from (numericMixedCheck_eq b7954).symm.trans (by decide +kernel : numericMixedCheck b7954 = true), Bool.true_or]

def b7955 : Bucket := ([5280, 357, 1328], [[9, 7, 4, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 2, 2, 2, 1, 1]])

private theorem hs7955 : b7955.2.all (fun w => decide (numericShortKey w = b7955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7955 : (mixedCheck b7955 || distinguishes numericPairs b7955) = true := by
  rw [show mixedCheck b7955 = true from (numericMixedCheck_eq b7955).symm.trans (by decide +kernel : numericMixedCheck b7955 = true), Bool.true_or]

def b7956 : Bucket := ([5280, 363, 1384], [[8, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7956 : b7956.2.all (fun w => decide (numericShortKey w = b7956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7956 : (mixedCheck b7956 || distinguishes numericPairs b7956) = true := by
  rw [show mixedCheck b7956 = true from (numericMixedCheck_eq b7956).symm.trans (by decide +kernel : numericMixedCheck b7956 = true), Bool.true_or]

def b7957 : Bucket := ([5282, 353, 1291], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs7957 : b7957.2.all (fun w => decide (numericShortKey w = b7957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7957 : (mixedCheck b7957 || distinguishes numericPairs b7957) = true := by
  rw [show mixedCheck b7957 = true from (numericMixedCheck_eq b7957).symm.trans (by decide +kernel : numericMixedCheck b7957 = true), Bool.true_or]

def b7958 : Bucket := ([5282, 374, 1430], [[8, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7958 : b7958.2.all (fun w => decide (numericShortKey w = b7958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7958 : (mixedCheck b7958 || distinguishes numericPairs b7958) = true := by
  rw [show mixedCheck b7958 = true from (numericMixedCheck_eq b7958).symm.trans (by decide +kernel : numericMixedCheck b7958 = true), Bool.true_or]

def b7959 : Bucket := ([5283, 383, 1514], [[11, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7959 : b7959.2.all (fun w => decide (numericShortKey w = b7959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7959 : (mixedCheck b7959 || distinguishes numericPairs b7959) = true := by
  rw [show mixedCheck b7959 = true from (numericMixedCheck_eq b7959).symm.trans (by decide +kernel : numericMixedCheck b7959 = true), Bool.true_or]

def b7960 : Bucket := ([5284, 353, 1309], [[8, 8, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs7960 : b7960.2.all (fun w => decide (numericShortKey w = b7960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7960 : (mixedCheck b7960 || distinguishes numericPairs b7960) = true := by
  rw [show mixedCheck b7960 = true from (numericMixedCheck_eq b7960).symm.trans (by decide +kernel : numericMixedCheck b7960 = true), Bool.true_or]

def b7961 : Bucket := ([5284, 360, 1376], [[9, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs7961 : b7961.2.all (fun w => decide (numericShortKey w = b7961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7961 : (mixedCheck b7961 || distinguishes numericPairs b7961) = true := by
  rw [show mixedCheck b7961 = true from (numericMixedCheck_eq b7961).symm.trans (by decide +kernel : numericMixedCheck b7961 = true), Bool.true_or]

def b7962 : Bucket := ([5285, 351, 1279], [[8, 7, 5, 4, 3, 3, 2, 2, 2]])

private theorem hs7962 : b7962.2.all (fun w => decide (numericShortKey w = b7962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7962 : (mixedCheck b7962 || distinguishes numericPairs b7962) = true := by
  rw [show mixedCheck b7962 = true from (numericMixedCheck_eq b7962).symm.trans (by decide +kernel : numericMixedCheck b7962 = true), Bool.true_or]

def b7963 : Bucket := ([5285, 368, 1425], [[9, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7963 : b7963.2.all (fun w => decide (numericShortKey w = b7963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7963 : (mixedCheck b7963 || distinguishes numericPairs b7963) = true := by
  rw [show mixedCheck b7963 = true from (numericMixedCheck_eq b7963).symm.trans (by decide +kernel : numericMixedCheck b7963 = true), Bool.true_or]

def b7964 : Bucket := ([5287, 384, 1510], [[11, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7964 : b7964.2.all (fun w => decide (numericShortKey w = b7964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7964 : (mixedCheck b7964 || distinguishes numericPairs b7964) = true := by
  rw [show mixedCheck b7964 = true from (numericMixedCheck_eq b7964).symm.trans (by decide +kernel : numericMixedCheck b7964 = true), Bool.true_or]

def b7965 : Bucket := ([5289, 354, 1324], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs7965 : b7965.2.all (fun w => decide (numericShortKey w = b7965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7965 : (mixedCheck b7965 || distinguishes numericPairs b7965) = true := by
  rw [show mixedCheck b7965 = true from (numericMixedCheck_eq b7965).symm.trans (by decide +kernel : numericMixedCheck b7965 = true), Bool.true_or]

def b7966 : Bucket := ([5289, 374, 1469], [[10, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7966 : b7966.2.all (fun w => decide (numericShortKey w = b7966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7966 : (mixedCheck b7966 || distinguishes numericPairs b7966) = true := by
  rw [show mixedCheck b7966 = true from (numericMixedCheck_eq b7966).symm.trans (by decide +kernel : numericMixedCheck b7966 = true), Bool.true_or]

def b7967 : Bucket := ([5290, 349, 1274], [[8, 7, 6, 4, 4, 2, 2, 2, 1]])

private theorem hs7967 : b7967.2.all (fun w => decide (numericShortKey w = b7967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7967 : (mixedCheck b7967 || distinguishes numericPairs b7967) = true := by
  rw [show mixedCheck b7967 = true from (numericMixedCheck_eq b7967).symm.trans (by decide +kernel : numericMixedCheck b7967 = true), Bool.true_or]

def b7968 : Bucket := ([5293, 378, 1495], [[11, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7968 : b7968.2.all (fun w => decide (numericShortKey w = b7968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7968 : (mixedCheck b7968 || distinguishes numericPairs b7968) = true := by
  rw [show mixedCheck b7968 = true from (numericMixedCheck_eq b7968).symm.trans (by decide +kernel : numericMixedCheck b7968 = true), Bool.true_or]

def b7969 : Bucket := ([5293, 379, 1507], [[11, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7969 : b7969.2.all (fun w => decide (numericShortKey w = b7969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7969 : (mixedCheck b7969 || distinguishes numericPairs b7969) = true := by
  rw [show mixedCheck b7969 = true from (numericMixedCheck_eq b7969).symm.trans (by decide +kernel : numericMixedCheck b7969 = true), Bool.true_or]

def b7970 : Bucket := ([5294, 354, 1307], [[9, 6, 5, 5, 3, 2, 2, 2, 2], [9, 9, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs7970 : b7970.2.all (fun w => decide (numericShortKey w = b7970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7970 : (mixedCheck b7970 || distinguishes numericPairs b7970) = true := by
  rw [show mixedCheck b7970 = true from (numericMixedCheck_eq b7970).symm.trans (by decide +kernel : numericMixedCheck b7970 = true), Bool.true_or]

def b7971 : Bucket := ([5295, 362, 1381], [[8, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7971 : b7971.2.all (fun w => decide (numericShortKey w = b7971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7971 : (mixedCheck b7971 || distinguishes numericPairs b7971) = true := by
  rw [show mixedCheck b7971 = true from (numericMixedCheck_eq b7971).symm.trans (by decide +kernel : numericMixedCheck b7971 = true), Bool.true_or]

def b7972 : Bucket := ([5296, 356, 1333], [[9, 6, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs7972 : b7972.2.all (fun w => decide (numericShortKey w = b7972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7972 : (mixedCheck b7972 || distinguishes numericPairs b7972) = true := by
  rw [show mixedCheck b7972 = true from (numericMixedCheck_eq b7972).symm.trans (by decide +kernel : numericMixedCheck b7972 = true), Bool.true_or]

def b7973 : Bucket := ([5297, 377, 1491], [[11, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7973 : b7973.2.all (fun w => decide (numericShortKey w = b7973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7973 : (mixedCheck b7973 || distinguishes numericPairs b7973) = true := by
  rw [show mixedCheck b7973 = true from (numericMixedCheck_eq b7973).symm.trans (by decide +kernel : numericMixedCheck b7973 = true), Bool.true_or]

def b7974 : Bucket := ([5298, 370, 1437], [[10, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7974 : b7974.2.all (fun w => decide (numericShortKey w = b7974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7974 : (mixedCheck b7974 || distinguishes numericPairs b7974) = true := by
  rw [show mixedCheck b7974 = true from (numericMixedCheck_eq b7974).symm.trans (by decide +kernel : numericMixedCheck b7974 = true), Bool.true_or]

def b7975 : Bucket := ([5299, 350, 1286], [[7, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7975 : b7975.2.all (fun w => decide (numericShortKey w = b7975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7975 : (mixedCheck b7975 || distinguishes numericPairs b7975) = true := by
  rw [show mixedCheck b7975 = true from (numericMixedCheck_eq b7975).symm.trans (by decide +kernel : numericMixedCheck b7975 = true), Bool.true_or]

def b7976 : Bucket := ([5300, 354, 1312], [[8, 7, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs7976 : b7976.2.all (fun w => decide (numericShortKey w = b7976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7976 : (mixedCheck b7976 || distinguishes numericPairs b7976) = true := by
  rw [show mixedCheck b7976 = true from (numericMixedCheck_eq b7976).symm.trans (by decide +kernel : numericMixedCheck b7976 = true), Bool.true_or]

def b7977 : Bucket := ([5300, 360, 1357], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7977 : b7977.2.all (fun w => decide (numericShortKey w = b7977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7977 : (mixedCheck b7977 || distinguishes numericPairs b7977) = true := by
  rw [show mixedCheck b7977 = true from (numericMixedCheck_eq b7977).symm.trans (by decide +kernel : numericMixedCheck b7977 = true), Bool.true_or]

def b7978 : Bucket := ([5303, 378, 1486], [[10, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7978 : b7978.2.all (fun w => decide (numericShortKey w = b7978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7978 : (mixedCheck b7978 || distinguishes numericPairs b7978) = true := by
  rw [show mixedCheck b7978 = true from (numericMixedCheck_eq b7978).symm.trans (by decide +kernel : numericMixedCheck b7978 = true), Bool.true_or]

def b7979 : Bucket := ([5304, 384, 1537], [[11, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7979 : b7979.2.all (fun w => decide (numericShortKey w = b7979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7979 : (mixedCheck b7979 || distinguishes numericPairs b7979) = true := by
  rw [show mixedCheck b7979 = true from (numericMixedCheck_eq b7979).symm.trans (by decide +kernel : numericMixedCheck b7979 = true), Bool.true_or]

def b7980 : Bucket := ([5305, 359, 1337], [[8, 8, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs7980 : b7980.2.all (fun w => decide (numericShortKey w = b7980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7980 : (mixedCheck b7980 || distinguishes numericPairs b7980) = true := by
  rw [show mixedCheck b7980 = true from (numericMixedCheck_eq b7980).symm.trans (by decide +kernel : numericMixedCheck b7980 = true), Bool.true_or]

def b7981 : Bucket := ([5305, 374, 1476], [[10, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7981 : b7981.2.all (fun w => decide (numericShortKey w = b7981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7981 : (mixedCheck b7981 || distinguishes numericPairs b7981) = true := by
  rw [show mixedCheck b7981 = true from (numericMixedCheck_eq b7981).symm.trans (by decide +kernel : numericMixedCheck b7981 = true), Bool.true_or]

def b7982 : Bucket := ([5306, 351, 1302], [[8, 7, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs7982 : b7982.2.all (fun w => decide (numericShortKey w = b7982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7982 : (mixedCheck b7982 || distinguishes numericPairs b7982) = true := by
  rw [show mixedCheck b7982 = true from (numericMixedCheck_eq b7982).symm.trans (by decide +kernel : numericMixedCheck b7982 = true), Bool.true_or]

def b7983 : Bucket := ([5306, 361, 1374], [[9, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7983 : b7983.2.all (fun w => decide (numericShortKey w = b7983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7983 : (mixedCheck b7983 || distinguishes numericPairs b7983) = true := by
  rw [show mixedCheck b7983 = true from (numericMixedCheck_eq b7983).symm.trans (by decide +kernel : numericMixedCheck b7983 = true), Bool.true_or]

def b7984 : Bucket := ([5306, 372, 1418], [[9, 9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7984 : b7984.2.all (fun w => decide (numericShortKey w = b7984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7984 : (mixedCheck b7984 || distinguishes numericPairs b7984) = true := by
  rw [show mixedCheck b7984 = true from (numericMixedCheck_eq b7984).symm.trans (by decide +kernel : numericMixedCheck b7984 = true), Bool.true_or]

def b7985 : Bucket := ([5307, 365, 1382], [[7, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7985 : b7985.2.all (fun w => decide (numericShortKey w = b7985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7985 : (mixedCheck b7985 || distinguishes numericPairs b7985) = true := by
  rw [show mixedCheck b7985 = true from (numericMixedCheck_eq b7985).symm.trans (by decide +kernel : numericMixedCheck b7985 = true), Bool.true_or]

def b7986 : Bucket := ([5307, 365, 1397], [[10, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7986 : b7986.2.all (fun w => decide (numericShortKey w = b7986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7986 : (mixedCheck b7986 || distinguishes numericPairs b7986) = true := by
  rw [show mixedCheck b7986 = true from (numericMixedCheck_eq b7986).symm.trans (by decide +kernel : numericMixedCheck b7986 = true), Bool.true_or]

def b7987 : Bucket := ([5307, 387, 1548], [[12, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7987 : b7987.2.all (fun w => decide (numericShortKey w = b7987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7987 : (mixedCheck b7987 || distinguishes numericPairs b7987) = true := by
  rw [show mixedCheck b7987 = true from (numericMixedCheck_eq b7987).symm.trans (by decide +kernel : numericMixedCheck b7987 = true), Bool.true_or]

def b7988 : Bucket := ([5309, 363, 1384], [[8, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7988 : b7988.2.all (fun w => decide (numericShortKey w = b7988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7988 : (mixedCheck b7988 || distinguishes numericPairs b7988) = true := by
  rw [show mixedCheck b7988 = true from (numericMixedCheck_eq b7988).symm.trans (by decide +kernel : numericMixedCheck b7988 = true), Bool.true_or]

def b7989 : Bucket := ([5310, 352, 1294], [[7, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7989 : b7989.2.all (fun w => decide (numericShortKey w = b7989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7989 : (mixedCheck b7989 || distinguishes numericPairs b7989) = true := by
  rw [show mixedCheck b7989 = true from (numericMixedCheck_eq b7989).symm.trans (by decide +kernel : numericMixedCheck b7989 = true), Bool.true_or]

def b7990 : Bucket := ([5310, 370, 1440], [[9, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7990 : b7990.2.all (fun w => decide (numericShortKey w = b7990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7990 : (mixedCheck b7990 || distinguishes numericPairs b7990) = true := by
  rw [show mixedCheck b7990 = true from (numericMixedCheck_eq b7990).symm.trans (by decide +kernel : numericMixedCheck b7990 = true), Bool.true_or]

def b7991 : Bucket := ([5310, 370, 1441], [[9, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7991 : b7991.2.all (fun w => decide (numericShortKey w = b7991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7991 : (mixedCheck b7991 || distinguishes numericPairs b7991) = true := by
  rw [show mixedCheck b7991 = true from (numericMixedCheck_eq b7991).symm.trans (by decide +kernel : numericMixedCheck b7991 = true), Bool.true_or]

def b7992 : Bucket := ([5310, 374, 1457], [[11, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7992 : b7992.2.all (fun w => decide (numericShortKey w = b7992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7992 : (mixedCheck b7992 || distinguishes numericPairs b7992) = true := by
  rw [show mixedCheck b7992 = true from (numericMixedCheck_eq b7992).symm.trans (by decide +kernel : numericMixedCheck b7992 = true), Bool.true_or]

def b7993 : Bucket := ([5311, 371, 1445], [[10, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7993 : b7993.2.all (fun w => decide (numericShortKey w = b7993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7993 : (mixedCheck b7993 || distinguishes numericPairs b7993) = true := by
  rw [show mixedCheck b7993 = true from (numericMixedCheck_eq b7993).symm.trans (by decide +kernel : numericMixedCheck b7993 = true), Bool.true_or]

def b7994 : Bucket := ([5313, 353, 1310], [[8, 7, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs7994 : b7994.2.all (fun w => decide (numericShortKey w = b7994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7994 : (mixedCheck b7994 || distinguishes numericPairs b7994) = true := by
  rw [show mixedCheck b7994 = true from (numericMixedCheck_eq b7994).symm.trans (by decide +kernel : numericMixedCheck b7994 = true), Bool.true_or]

def b7995 : Bucket := ([5314, 366, 1387], [[9, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7995 : b7995.2.all (fun w => decide (numericShortKey w = b7995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7995 : (mixedCheck b7995 || distinguishes numericPairs b7995) = true := by
  rw [show mixedCheck b7995 = true from (numericMixedCheck_eq b7995).symm.trans (by decide +kernel : numericMixedCheck b7995 = true), Bool.true_or]

def b7996 : Bucket := ([5315, 365, 1366], [[9, 9, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs7996 : b7996.2.all (fun w => decide (numericShortKey w = b7996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7996 : (mixedCheck b7996 || distinguishes numericPairs b7996) = true := by
  rw [show mixedCheck b7996 = true from (numericMixedCheck_eq b7996).symm.trans (by decide +kernel : numericMixedCheck b7996 = true), Bool.true_or]

def b7997 : Bucket := ([5315, 385, 1537], [[11, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7997 : b7997.2.all (fun w => decide (numericShortKey w = b7997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7997 : (mixedCheck b7997 || distinguishes numericPairs b7997) = true := by
  rw [show mixedCheck b7997 = true from (numericMixedCheck_eq b7997).symm.trans (by decide +kernel : numericMixedCheck b7997 = true), Bool.true_or]

def b7998 : Bucket := ([5316, 348, 1283], [[8, 6, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs7998 : b7998.2.all (fun w => decide (numericShortKey w = b7998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7998 : (mixedCheck b7998 || distinguishes numericPairs b7998) = true := by
  rw [show mixedCheck b7998 = true from (numericMixedCheck_eq b7998).symm.trans (by decide +kernel : numericMixedCheck b7998 = true), Bool.true_or]

def b7999 : Bucket := ([5318, 380, 1503], [[10, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7999 : b7999.2.all (fun w => decide (numericShortKey w = b7999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7999 : (mixedCheck b7999 || distinguishes numericPairs b7999) = true := by
  rw [show mixedCheck b7999 = true from (numericMixedCheck_eq b7999).symm.trans (by decide +kernel : numericMixedCheck b7999 = true), Bool.true_or]

def b8000 : Bucket := ([5320, 368, 1400], [[8, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8000 : b8000.2.all (fun w => decide (numericShortKey w = b8000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8000 : (mixedCheck b8000 || distinguishes numericPairs b8000) = true := by
  rw [show mixedCheck b8000 = true from (numericMixedCheck_eq b8000).symm.trans (by decide +kernel : numericMixedCheck b8000 = true), Bool.true_or]

def b8001 : Bucket := ([5320, 371, 1444], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8001 : b8001.2.all (fun w => decide (numericShortKey w = b8001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8001 : (mixedCheck b8001 || distinguishes numericPairs b8001) = true := by
  rw [show mixedCheck b8001 = true from (numericMixedCheck_eq b8001).symm.trans (by decide +kernel : numericMixedCheck b8001 = true), Bool.true_or]

def b8002 : Bucket := ([5320, 375, 1471], [[11, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8002 : b8002.2.all (fun w => decide (numericShortKey w = b8002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8002 : (mixedCheck b8002 || distinguishes numericPairs b8002) = true := by
  rw [show mixedCheck b8002 = true from (numericMixedCheck_eq b8002).symm.trans (by decide +kernel : numericMixedCheck b8002 = true), Bool.true_or]

def b8003 : Bucket := ([5320, 378, 1492], [[10, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8003 : b8003.2.all (fun w => decide (numericShortKey w = b8003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8003 : (mixedCheck b8003 || distinguishes numericPairs b8003) = true := by
  rw [show mixedCheck b8003 = true from (numericMixedCheck_eq b8003).symm.trans (by decide +kernel : numericMixedCheck b8003 = true), Bool.true_or]

def b8004 : Bucket := ([5321, 359, 1343], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs8004 : b8004.2.all (fun w => decide (numericShortKey w = b8004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8004 : (mixedCheck b8004 || distinguishes numericPairs b8004) = true := by
  rw [show mixedCheck b8004 = true from (numericMixedCheck_eq b8004).symm.trans (by decide +kernel : numericMixedCheck b8004 = true), Bool.true_or]

def b8005 : Bucket := ([5321, 372, 1418], [[8, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8005 : b8005.2.all (fun w => decide (numericShortKey w = b8005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8005 : (mixedCheck b8005 || distinguishes numericPairs b8005) = true := by
  rw [show mixedCheck b8005 = true from (numericMixedCheck_eq b8005).symm.trans (by decide +kernel : numericMixedCheck b8005 = true), Bool.true_or]

def b8006 : Bucket := ([5322, 358, 1344], [[8, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8006 : b8006.2.all (fun w => decide (numericShortKey w = b8006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8006 : (mixedCheck b8006 || distinguishes numericPairs b8006) = true := by
  rw [show mixedCheck b8006 = true from (numericMixedCheck_eq b8006).symm.trans (by decide +kernel : numericMixedCheck b8006 = true), Bool.true_or]

def b8007 : Bucket := ([5324, 355, 1328], [[7, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8007 : b8007.2.all (fun w => decide (numericShortKey w = b8007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8007 : (mixedCheck b8007 || distinguishes numericPairs b8007) = true := by
  rw [show mixedCheck b8007 = true from (numericMixedCheck_eq b8007).symm.trans (by decide +kernel : numericMixedCheck b8007 = true), Bool.true_or]

def b8008 : Bucket := ([5324, 359, 1350], [[8, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8008 : b8008.2.all (fun w => decide (numericShortKey w = b8008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8008 : (mixedCheck b8008 || distinguishes numericPairs b8008) = true := by
  rw [show mixedCheck b8008 = true from (numericMixedCheck_eq b8008).symm.trans (by decide +kernel : numericMixedCheck b8008 = true), Bool.true_or]

def b8009 : Bucket := ([5325, 363, 1369], [[9, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8009 : b8009.2.all (fun w => decide (numericShortKey w = b8009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8009 : (mixedCheck b8009 || distinguishes numericPairs b8009) = true := by
  rw [show mixedCheck b8009 = true from (numericMixedCheck_eq b8009).symm.trans (by decide +kernel : numericMixedCheck b8009 = true), Bool.true_or]

def b8010 : Bucket := ([5325, 369, 1414], [[8, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8010 : b8010.2.all (fun w => decide (numericShortKey w = b8010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8010 : (mixedCheck b8010 || distinguishes numericPairs b8010) = true := by
  rw [show mixedCheck b8010 = true from (numericMixedCheck_eq b8010).symm.trans (by decide +kernel : numericMixedCheck b8010 = true), Bool.true_or]

def b8011 : Bucket := ([5326, 354, 1314], [[9, 7, 4, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 2, 2, 2, 1, 1]])

private theorem hs8011 : b8011.2.all (fun w => decide (numericShortKey w = b8011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8011 : (mixedCheck b8011 || distinguishes numericPairs b8011) = true := by
  rw [show mixedCheck b8011 = true from (numericMixedCheck_eq b8011).symm.trans (by decide +kernel : numericMixedCheck b8011 = true), Bool.true_or]

def b8012 : Bucket := ([5327, 358, 1345], [[8, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8012 : b8012.2.all (fun w => decide (numericShortKey w = b8012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8012 : (mixedCheck b8012 || distinguishes numericPairs b8012) = true := by
  rw [show mixedCheck b8012 = true from (numericMixedCheck_eq b8012).symm.trans (by decide +kernel : numericMixedCheck b8012 = true), Bool.true_or]

def b8013 : Bucket := ([5327, 363, 1372], [[8, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8013 : b8013.2.all (fun w => decide (numericShortKey w = b8013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8013 : (mixedCheck b8013 || distinguishes numericPairs b8013) = true := by
  rw [show mixedCheck b8013 = true from (numericMixedCheck_eq b8013).symm.trans (by decide +kernel : numericMixedCheck b8013 = true), Bool.true_or]

def b8014 : Bucket := ([5327, 365, 1364], [[9, 9, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs8014 : b8014.2.all (fun w => decide (numericShortKey w = b8014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8014 : (mixedCheck b8014 || distinguishes numericPairs b8014) = true := by
  rw [show mixedCheck b8014 = true from (numericMixedCheck_eq b8014).symm.trans (by decide +kernel : numericMixedCheck b8014 = true), Bool.true_or]

def b8015 : Bucket := ([5328, 360, 1354], [[8, 8, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8015 : b8015.2.all (fun w => decide (numericShortKey w = b8015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8015 : (mixedCheck b8015 || distinguishes numericPairs b8015) = true := by
  rw [show mixedCheck b8015 = true from (numericMixedCheck_eq b8015).symm.trans (by decide +kernel : numericMixedCheck b8015 = true), Bool.true_or]

def b8016 : Bucket := ([5328, 361, 1364], [[7, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8016 : b8016.2.all (fun w => decide (numericShortKey w = b8016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8016 : (mixedCheck b8016 || distinguishes numericPairs b8016) = true := by
  rw [show mixedCheck b8016 = true from (numericMixedCheck_eq b8016).symm.trans (by decide +kernel : numericMixedCheck b8016 = true), Bool.true_or]

def b8017 : Bucket := ([5330, 354, 1313], [[9, 6, 5, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs8017 : b8017.2.all (fun w => decide (numericShortKey w = b8017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8017 : (mixedCheck b8017 || distinguishes numericPairs b8017) = true := by
  rw [show mixedCheck b8017 = true from (numericMixedCheck_eq b8017).symm.trans (by decide +kernel : numericMixedCheck b8017 = true), Bool.true_or]

def b8018 : Bucket := ([5330, 356, 1346], [[9, 5, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs8018 : b8018.2.all (fun w => decide (numericShortKey w = b8018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8018 : (mixedCheck b8018 || distinguishes numericPairs b8018) = true := by
  rw [show mixedCheck b8018 = true from (numericMixedCheck_eq b8018).symm.trans (by decide +kernel : numericMixedCheck b8018 = true), Bool.true_or]

def b8019 : Bucket := ([5330, 360, 1356], [[8, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8019 : b8019.2.all (fun w => decide (numericShortKey w = b8019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8019 : (mixedCheck b8019 || distinguishes numericPairs b8019) = true := by
  rw [show mixedCheck b8019 = true from (numericMixedCheck_eq b8019).symm.trans (by decide +kernel : numericMixedCheck b8019 = true), Bool.true_or]

def b8020 : Bucket := ([5330, 379, 1476], [[10, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8020 : b8020.2.all (fun w => decide (numericShortKey w = b8020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8020 : (mixedCheck b8020 || distinguishes numericPairs b8020) = true := by
  rw [show mixedCheck b8020 = true from (numericMixedCheck_eq b8020).symm.trans (by decide +kernel : numericMixedCheck b8020 = true), Bool.true_or]

def b8021 : Bucket := ([5331, 368, 1393], [[8, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8021 : b8021.2.all (fun w => decide (numericShortKey w = b8021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8021 : (mixedCheck b8021 || distinguishes numericPairs b8021) = true := by
  rw [show mixedCheck b8021 = true from (numericMixedCheck_eq b8021).symm.trans (by decide +kernel : numericMixedCheck b8021 = true), Bool.true_or]

def b8022 : Bucket := ([5332, 356, 1322], [[7, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8022 : b8022.2.all (fun w => decide (numericShortKey w = b8022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8022 : (mixedCheck b8022 || distinguishes numericPairs b8022) = true := by
  rw [show mixedCheck b8022 = true from (numericMixedCheck_eq b8022).symm.trans (by decide +kernel : numericMixedCheck b8022 = true), Bool.true_or]

def b8023 : Bucket := ([5332, 387, 1552], [[12, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8023 : b8023.2.all (fun w => decide (numericShortKey w = b8023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8023 : (mixedCheck b8023 || distinguishes numericPairs b8023) = true := by
  rw [show mixedCheck b8023 = true from (numericMixedCheck_eq b8023).symm.trans (by decide +kernel : numericMixedCheck b8023 = true), Bool.true_or]

def b8024 : Bucket := ([5334, 351, 1302], [[8, 7, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs8024 : b8024.2.all (fun w => decide (numericShortKey w = b8024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8024 : (mixedCheck b8024 || distinguishes numericPairs b8024) = true := by
  rw [show mixedCheck b8024 = true from (numericMixedCheck_eq b8024).symm.trans (by decide +kernel : numericMixedCheck b8024 = true), Bool.true_or]

def b8025 : Bucket := ([5334, 360, 1365], [[8, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8025 : b8025.2.all (fun w => decide (numericShortKey w = b8025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8025 : (mixedCheck b8025 || distinguishes numericPairs b8025) = true := by
  rw [show mixedCheck b8025 = true from (numericMixedCheck_eq b8025).symm.trans (by decide +kernel : numericMixedCheck b8025 = true), Bool.true_or]

def b8026 : Bucket := ([5335, 366, 1398], [[10, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8026 : b8026.2.all (fun w => decide (numericShortKey w = b8026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8026 : (mixedCheck b8026 || distinguishes numericPairs b8026) = true := by
  rw [show mixedCheck b8026 = true from (numericMixedCheck_eq b8026).symm.trans (by decide +kernel : numericMixedCheck b8026 = true), Bool.true_or]

def b8027 : Bucket := ([5335, 369, 1415], [[8, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8027 : b8027.2.all (fun w => decide (numericShortKey w = b8027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8027 : (mixedCheck b8027 || distinguishes numericPairs b8027) = true := by
  rw [show mixedCheck b8027 = true from (numericMixedCheck_eq b8027).symm.trans (by decide +kernel : numericMixedCheck b8027 = true), Bool.true_or]

def b8028 : Bucket := ([5335, 372, 1420], [[8, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8028 : b8028.2.all (fun w => decide (numericShortKey w = b8028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8028 : (mixedCheck b8028 || distinguishes numericPairs b8028) = true := by
  rw [show mixedCheck b8028 = true from (numericMixedCheck_eq b8028).symm.trans (by decide +kernel : numericMixedCheck b8028 = true), Bool.true_or]

def b8029 : Bucket := ([5336, 381, 1518], [[10, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8029 : b8029.2.all (fun w => decide (numericShortKey w = b8029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8029 : (mixedCheck b8029 || distinguishes numericPairs b8029) = true := by
  rw [show mixedCheck b8029 = true from (numericMixedCheck_eq b8029).symm.trans (by decide +kernel : numericMixedCheck b8029 = true), Bool.true_or]

def b8030 : Bucket := ([5337, 360, 1373], [[8, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8030 : b8030.2.all (fun w => decide (numericShortKey w = b8030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8030 : (mixedCheck b8030 || distinguishes numericPairs b8030) = true := by
  rw [show mixedCheck b8030 = true from (numericMixedCheck_eq b8030).symm.trans (by decide +kernel : numericMixedCheck b8030 = true), Bool.true_or]

def b8031 : Bucket := ([5337, 366, 1393], [[8, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8031 : b8031.2.all (fun w => decide (numericShortKey w = b8031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8031 : (mixedCheck b8031 || distinguishes numericPairs b8031) = true := by
  rw [show mixedCheck b8031 = true from (numericMixedCheck_eq b8031).symm.trans (by decide +kernel : numericMixedCheck b8031 = true), Bool.true_or]

def b8032 : Bucket := ([5337, 384, 1524], [[11, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8032 : b8032.2.all (fun w => decide (numericShortKey w = b8032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8032 : (mixedCheck b8032 || distinguishes numericPairs b8032) = true := by
  rw [show mixedCheck b8032 = true from (numericMixedCheck_eq b8032).symm.trans (by decide +kernel : numericMixedCheck b8032 = true), Bool.true_or]

def b8033 : Bucket := ([5338, 364, 1381], [[7, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8033 : b8033.2.all (fun w => decide (numericShortKey w = b8033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8033 : (mixedCheck b8033 || distinguishes numericPairs b8033) = true := by
  rw [show mixedCheck b8033 = true from (numericMixedCheck_eq b8033).symm.trans (by decide +kernel : numericMixedCheck b8033 = true), Bool.true_or]

def b8034 : Bucket := ([5338, 373, 1438], [[8, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8034 : b8034.2.all (fun w => decide (numericShortKey w = b8034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8034 : (mixedCheck b8034 || distinguishes numericPairs b8034) = true := by
  rw [show mixedCheck b8034 = true from (numericMixedCheck_eq b8034).symm.trans (by decide +kernel : numericMixedCheck b8034 = true), Bool.true_or]

def b8035 : Bucket := ([5339, 361, 1363], [[8, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8035 : b8035.2.all (fun w => decide (numericShortKey w = b8035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8035 : (mixedCheck b8035 || distinguishes numericPairs b8035) = true := by
  rw [show mixedCheck b8035 = true from (numericMixedCheck_eq b8035).symm.trans (by decide +kernel : numericMixedCheck b8035 = true), Bool.true_or]

def b8036 : Bucket := ([5340, 358, 1333], [[9, 7, 5, 3, 3, 3, 2, 2, 2], [9, 9, 6, 3, 3, 2, 2, 1, 1]])

private theorem hs8036 : b8036.2.all (fun w => decide (numericShortKey w = b8036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8036 : (mixedCheck b8036 || distinguishes numericPairs b8036) = true := by
  rw [show mixedCheck b8036 = true from (numericMixedCheck_eq b8036).symm.trans (by decide +kernel : numericMixedCheck b8036 = true), Bool.true_or]

def b8037 : Bucket := ([5340, 375, 1464], [[11, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8037 : b8037.2.all (fun w => decide (numericShortKey w = b8037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8037 : (mixedCheck b8037 || distinguishes numericPairs b8037) = true := by
  rw [show mixedCheck b8037 = true from (numericMixedCheck_eq b8037).symm.trans (by decide +kernel : numericMixedCheck b8037 = true), Bool.true_or]

def b8038 : Bucket := ([5342, 349, 1285], [[7, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8038 : b8038.2.all (fun w => decide (numericShortKey w = b8038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8038 : (mixedCheck b8038 || distinguishes numericPairs b8038) = true := by
  rw [show mixedCheck b8038 = true from (numericMixedCheck_eq b8038).symm.trans (by decide +kernel : numericMixedCheck b8038 = true), Bool.true_or]

def b8039 : Bucket := ([5343, 360, 1355], [[8, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8039 : b8039.2.all (fun w => decide (numericShortKey w = b8039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8039 : (mixedCheck b8039 || distinguishes numericPairs b8039) = true := by
  rw [show mixedCheck b8039 = true from (numericMixedCheck_eq b8039).symm.trans (by decide +kernel : numericMixedCheck b8039 = true), Bool.true_or]

def b8040 : Bucket := ([5343, 363, 1367], [[9, 9, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8040 : b8040.2.all (fun w => decide (numericShortKey w = b8040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8040 : (mixedCheck b8040 || distinguishes numericPairs b8040) = true := by
  rw [show mixedCheck b8040 = true from (numericMixedCheck_eq b8040).symm.trans (by decide +kernel : numericMixedCheck b8040 = true), Bool.true_or]

def b8041 : Bucket := ([5343, 366, 1403], [[9, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8041 : b8041.2.all (fun w => decide (numericShortKey w = b8041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8041 : (mixedCheck b8041 || distinguishes numericPairs b8041) = true := by
  rw [show mixedCheck b8041 = true from (numericMixedCheck_eq b8041).symm.trans (by decide +kernel : numericMixedCheck b8041 = true), Bool.true_or]

def b8042 : Bucket := ([5343, 378, 1502], [[11, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8042 : b8042.2.all (fun w => decide (numericShortKey w = b8042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8042 : (mixedCheck b8042 || distinguishes numericPairs b8042) = true := by
  rw [show mixedCheck b8042 = true from (numericMixedCheck_eq b8042).symm.trans (by decide +kernel : numericMixedCheck b8042 = true), Bool.true_or]

def b8043 : Bucket := ([5345, 369, 1403], [[8, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8043 : b8043.2.all (fun w => decide (numericShortKey w = b8043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8043 : (mixedCheck b8043 || distinguishes numericPairs b8043) = true := by
  rw [show mixedCheck b8043 = true from (numericMixedCheck_eq b8043).symm.trans (by decide +kernel : numericMixedCheck b8043 = true), Bool.true_or]

def b8044 : Bucket := ([5345, 385, 1530], [[12, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8044 : b8044.2.all (fun w => decide (numericShortKey w = b8044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8044 : (mixedCheck b8044 || distinguishes numericPairs b8044) = true := by
  rw [show mixedCheck b8044 = true from (numericMixedCheck_eq b8044).symm.trans (by decide +kernel : numericMixedCheck b8044 = true), Bool.true_or]

def b8045 : Bucket := ([5346, 349, 1290], [[8, 7, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs8045 : b8045.2.all (fun w => decide (numericShortKey w = b8045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8045 : (mixedCheck b8045 || distinguishes numericPairs b8045) = true := by
  rw [show mixedCheck b8045 = true from (numericMixedCheck_eq b8045).symm.trans (by decide +kernel : numericMixedCheck b8045 = true), Bool.true_or]

def b8046 : Bucket := ([5347, 348, 1267], [[8, 7, 5, 4, 3, 3, 3, 2, 1]])

private theorem hs8046 : b8046.2.all (fun w => decide (numericShortKey w = b8046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8046 : (mixedCheck b8046 || distinguishes numericPairs b8046) = true := by
  rw [show mixedCheck b8046 = true from (numericMixedCheck_eq b8046).symm.trans (by decide +kernel : numericMixedCheck b8046 = true), Bool.true_or]

def b8047 : Bucket := ([5348, 353, 1293], [[8, 8, 5, 4, 3, 3, 2, 2, 1]])

private theorem hs8047 : b8047.2.all (fun w => decide (numericShortKey w = b8047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8047 : (mixedCheck b8047 || distinguishes numericPairs b8047) = true := by
  rw [show mixedCheck b8047 = true from (numericMixedCheck_eq b8047).symm.trans (by decide +kernel : numericMixedCheck b8047 = true), Bool.true_or]

def b8048 : Bucket := ([5351, 360, 1346], [[9, 6, 5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs8048 : b8048.2.all (fun w => decide (numericShortKey w = b8048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8048 : (mixedCheck b8048 || distinguishes numericPairs b8048) = true := by
  rw [show mixedCheck b8048 = true from (numericMixedCheck_eq b8048).symm.trans (by decide +kernel : numericMixedCheck b8048 = true), Bool.true_or]

def b8049 : Bucket := ([5351, 368, 1409], [[10, 9, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8049 : b8049.2.all (fun w => decide (numericShortKey w = b8049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8049 : (mixedCheck b8049 || distinguishes numericPairs b8049) = true := by
  rw [show mixedCheck b8049 = true from (numericMixedCheck_eq b8049).symm.trans (by decide +kernel : numericMixedCheck b8049 = true), Bool.true_or]

def b8050 : Bucket := ([5351, 380, 1492], [[10, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8050 : b8050.2.all (fun w => decide (numericShortKey w = b8050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8050 : (mixedCheck b8050 || distinguishes numericPairs b8050) = true := by
  rw [show mixedCheck b8050 = true from (numericMixedCheck_eq b8050).symm.trans (by decide +kernel : numericMixedCheck b8050 = true), Bool.true_or]

def b8051 : Bucket := ([5354, 364, 1374], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8051 : b8051.2.all (fun w => decide (numericShortKey w = b8051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8051 : (mixedCheck b8051 || distinguishes numericPairs b8051) = true := by
  rw [show mixedCheck b8051 = true from (numericMixedCheck_eq b8051).symm.trans (by decide +kernel : numericMixedCheck b8051 = true), Bool.true_or]

def b8052 : Bucket := ([5354, 377, 1463], [[9, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8052 : b8052.2.all (fun w => decide (numericShortKey w = b8052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8052 : (mixedCheck b8052 || distinguishes numericPairs b8052) = true := by
  rw [show mixedCheck b8052 = true from (numericMixedCheck_eq b8052).symm.trans (by decide +kernel : numericMixedCheck b8052 = true), Bool.true_or]

def b8053 : Bucket := ([5354, 380, 1505], [[11, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8053 : b8053.2.all (fun w => decide (numericShortKey w = b8053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8053 : (mixedCheck b8053 || distinguishes numericPairs b8053) = true := by
  rw [show mixedCheck b8053 = true from (numericMixedCheck_eq b8053).symm.trans (by decide +kernel : numericMixedCheck b8053 = true), Bool.true_or]

def b8054 : Bucket := ([5356, 350, 1292], [[8, 6, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs8054 : b8054.2.all (fun w => decide (numericShortKey w = b8054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8054 : (mixedCheck b8054 || distinguishes numericPairs b8054) = true := by
  rw [show mixedCheck b8054 = true from (numericMixedCheck_eq b8054).symm.trans (by decide +kernel : numericMixedCheck b8054 = true), Bool.true_or]

def b8055 : Bucket := ([5356, 360, 1350], [[9, 8, 7, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8055 : b8055.2.all (fun w => decide (numericShortKey w = b8055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8055 : (mixedCheck b8055 || distinguishes numericPairs b8055) = true := by
  rw [show mixedCheck b8055 = true from (numericMixedCheck_eq b8055).symm.trans (by decide +kernel : numericMixedCheck b8055 = true), Bool.true_or]

def b8056 : Bucket := ([5357, 370, 1434], [[11, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8056 : b8056.2.all (fun w => decide (numericShortKey w = b8056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8056 : (mixedCheck b8056 || distinguishes numericPairs b8056) = true := by
  rw [show mixedCheck b8056 = true from (numericMixedCheck_eq b8056).symm.trans (by decide +kernel : numericMixedCheck b8056 = true), Bool.true_or]

def b8057 : Bucket := ([5358, 376, 1476], [[10, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8057 : b8057.2.all (fun w => decide (numericShortKey w = b8057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8057 : (mixedCheck b8057 || distinguishes numericPairs b8057) = true := by
  rw [show mixedCheck b8057 = true from (numericMixedCheck_eq b8057).symm.trans (by decide +kernel : numericMixedCheck b8057 = true), Bool.true_or]

def b8058 : Bucket := ([5360, 385, 1548], [[12, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8058 : b8058.2.all (fun w => decide (numericShortKey w = b8058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8058 : (mixedCheck b8058 || distinguishes numericPairs b8058) = true := by
  rw [show mixedCheck b8058 = true from (numericMixedCheck_eq b8058).symm.trans (by decide +kernel : numericMixedCheck b8058 = true), Bool.true_or]

def b8059 : Bucket := ([5361, 358, 1332], [[7, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8059 : b8059.2.all (fun w => decide (numericShortKey w = b8059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8059 : (mixedCheck b8059 || distinguishes numericPairs b8059) = true := by
  rw [show mixedCheck b8059 = true from (numericMixedCheck_eq b8059).symm.trans (by decide +kernel : numericMixedCheck b8059 = true), Bool.true_or]

def b8060 : Bucket := ([5361, 358, 1336], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8060 : b8060.2.all (fun w => decide (numericShortKey w = b8060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8060 : (mixedCheck b8060 || distinguishes numericPairs b8060) = true := by
  rw [show mixedCheck b8060 = true from (numericMixedCheck_eq b8060).symm.trans (by decide +kernel : numericMixedCheck b8060 = true), Bool.true_or]

def b8061 : Bucket := ([5361, 367, 1397], [[10, 6, 6, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8061 : b8061.2.all (fun w => decide (numericShortKey w = b8061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8061 : (mixedCheck b8061 || distinguishes numericPairs b8061) = true := by
  rw [show mixedCheck b8061 = true from (numericMixedCheck_eq b8061).symm.trans (by decide +kernel : numericMixedCheck b8061 = true), Bool.true_or]

def b8062 : Bucket := ([5362, 355, 1318], [[9, 7, 5, 3, 3, 3, 3, 2, 1], [9, 8, 7, 3, 3, 2, 2, 1, 1]])

private theorem hs8062 : b8062.2.all (fun w => decide (numericShortKey w = b8062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8062 : (mixedCheck b8062 || distinguishes numericPairs b8062) = true := by
  rw [show mixedCheck b8062 = true from (numericMixedCheck_eq b8062).symm.trans (by decide +kernel : numericMixedCheck b8062 = true), Bool.true_or]

def b8063 : Bucket := ([5362, 382, 1516], [[11, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8063 : b8063.2.all (fun w => decide (numericShortKey w = b8063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8063 : (mixedCheck b8063 || distinguishes numericPairs b8063) = true := by
  rw [show mixedCheck b8063 = true from (numericMixedCheck_eq b8063).symm.trans (by decide +kernel : numericMixedCheck b8063 = true), Bool.true_or]

def chunk62 : List Bucket := [b7936, b7937, b7938, b7939, b7940, b7941, b7942, b7943, b7944, b7945, b7946, b7947, b7948, b7949, b7950, b7951, b7952, b7953, b7954, b7955, b7956, b7957, b7958, b7959, b7960, b7961, b7962, b7963, b7964, b7965, b7966, b7967, b7968, b7969, b7970, b7971, b7972, b7973, b7974, b7975, b7976, b7977, b7978, b7979, b7980, b7981, b7982, b7983, b7984, b7985, b7986, b7987, b7988, b7989, b7990, b7991, b7992, b7993, b7994, b7995, b7996, b7997, b7998, b7999, b8000, b8001, b8002, b8003, b8004, b8005, b8006, b8007, b8008, b8009, b8010, b8011, b8012, b8013, b8014, b8015, b8016, b8017, b8018, b8019, b8020, b8021, b8022, b8023, b8024, b8025, b8026, b8027, b8028, b8029, b8030, b8031, b8032, b8033, b8034, b8035, b8036, b8037, b8038, b8039, b8040, b8041, b8042, b8043, b8044, b8045, b8046, b8047, b8048, b8049, b8050, b8051, b8052, b8053, b8054, b8055, b8056, b8057, b8058, b8059, b8060, b8061, b8062, b8063]

theorem chunk62_checks : chunk62.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk62, List.all_cons, List.all_nil, Bool.true_and, pass7936, pass7937, pass7938, pass7939, pass7940, pass7941, pass7942, pass7943, pass7944, pass7945, pass7946, pass7947, pass7948, pass7949, pass7950, pass7951, pass7952, pass7953, pass7954, pass7955, pass7956, pass7957, pass7958, pass7959, pass7960, pass7961, pass7962, pass7963, pass7964, pass7965, pass7966, pass7967, pass7968, pass7969, pass7970, pass7971, pass7972, pass7973, pass7974, pass7975, pass7976, pass7977, pass7978, pass7979, pass7980, pass7981, pass7982, pass7983, pass7984, pass7985, pass7986, pass7987, pass7988, pass7989, pass7990, pass7991, pass7992, pass7993, pass7994, pass7995, pass7996, pass7997, pass7998, pass7999, pass8000, pass8001, pass8002, pass8003, pass8004, pass8005, pass8006, pass8007, pass8008, pass8009, pass8010, pass8011, pass8012, pass8013, pass8014, pass8015, pass8016, pass8017, pass8018, pass8019, pass8020, pass8021, pass8022, pass8023, pass8024, pass8025, pass8026, pass8027, pass8028, pass8029, pass8030, pass8031, pass8032, pass8033, pass8034, pass8035, pass8036, pass8037, pass8038, pass8039, pass8040, pass8041, pass8042, pass8043, pass8044, pass8045, pass8046, pass8047, pass8048, pass8049, pass8050, pass8051, pass8052, pass8053, pass8054, pass8055, pass8056, pass8057, pass8058, pass8059, pass8060, pass8061, pass8062, pass8063]

theorem chunk62_keys : chunk62.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk62, List.all_cons, List.all_nil, Bool.true_and, hs7936, hs7937, hs7938, hs7939, hs7940, hs7941, hs7942, hs7943, hs7944, hs7945, hs7946, hs7947, hs7948, hs7949, hs7950, hs7951, hs7952, hs7953, hs7954, hs7955, hs7956, hs7957, hs7958, hs7959, hs7960, hs7961, hs7962, hs7963, hs7964, hs7965, hs7966, hs7967, hs7968, hs7969, hs7970, hs7971, hs7972, hs7973, hs7974, hs7975, hs7976, hs7977, hs7978, hs7979, hs7980, hs7981, hs7982, hs7983, hs7984, hs7985, hs7986, hs7987, hs7988, hs7989, hs7990, hs7991, hs7992, hs7993, hs7994, hs7995, hs7996, hs7997, hs7998, hs7999, hs8000, hs8001, hs8002, hs8003, hs8004, hs8005, hs8006, hs8007, hs8008, hs8009, hs8010, hs8011, hs8012, hs8013, hs8014, hs8015, hs8016, hs8017, hs8018, hs8019, hs8020, hs8021, hs8022, hs8023, hs8024, hs8025, hs8026, hs8027, hs8028, hs8029, hs8030, hs8031, hs8032, hs8033, hs8034, hs8035, hs8036, hs8037, hs8038, hs8039, hs8040, hs8041, hs8042, hs8043, hs8044, hs8045, hs8046, hs8047, hs8048, hs8049, hs8050, hs8051, hs8052, hs8053, hs8054, hs8055, hs8056, hs8057, hs8058, hs8059, hs8060, hs8061, hs8062, hs8063]

end AllDiagrams.NumericCompact36
