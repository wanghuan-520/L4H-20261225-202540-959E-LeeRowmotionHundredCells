import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12928 : Bucket := ([9016, 432, 1925], [[11, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12928 : b12928.2.all (fun w => decide (numericShortKey w = b12928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12928 : (mixedCheck b12928 || distinguishes numericPairs b12928) = true := by
  rw [show mixedCheck b12928 = true from (numericMixedCheck_eq b12928).symm.trans (by decide +kernel : numericMixedCheck b12928 = true), Bool.true_or]

private theorem pass12928 : (mixedCheck b12928 || distinguishes numericPairs b12928 || distinguishes area38Feature b12928) = true := by
  rw [baseline12928, Bool.true_or]

def b12929 : Bucket := ([9020, 431, 1915], [[12, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12929 : b12929.2.all (fun w => decide (numericShortKey w = b12929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12929 : (mixedCheck b12929 || distinguishes numericPairs b12929) = true := by
  rw [show mixedCheck b12929 = true from (numericMixedCheck_eq b12929).symm.trans (by decide +kernel : numericMixedCheck b12929 = true), Bool.true_or]

private theorem pass12929 : (mixedCheck b12929 || distinguishes numericPairs b12929 || distinguishes area38Feature b12929) = true := by
  rw [baseline12929, Bool.true_or]

def b12930 : Bucket := ([9026, 424, 1857], [[10, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12930 : b12930.2.all (fun w => decide (numericShortKey w = b12930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12930 : (mixedCheck b12930 || distinguishes numericPairs b12930) = true := by
  rw [show mixedCheck b12930 = true from (numericMixedCheck_eq b12930).symm.trans (by decide +kernel : numericMixedCheck b12930 = true), Bool.true_or]

private theorem pass12930 : (mixedCheck b12930 || distinguishes numericPairs b12930 || distinguishes area38Feature b12930) = true := by
  rw [baseline12930, Bool.true_or]

def b12931 : Bucket := ([9035, 414, 1767], [[9, 8, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12931 : b12931.2.all (fun w => decide (numericShortKey w = b12931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12931 : (mixedCheck b12931 || distinguishes numericPairs b12931) = true := by
  rw [show mixedCheck b12931 = true from (numericMixedCheck_eq b12931).symm.trans (by decide +kernel : numericMixedCheck b12931 = true), Bool.true_or]

private theorem pass12931 : (mixedCheck b12931 || distinguishes numericPairs b12931 || distinguishes area38Feature b12931) = true := by
  rw [baseline12931, Bool.true_or]

def b12932 : Bucket := ([9046, 421, 1841], [[11, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12932 : b12932.2.all (fun w => decide (numericShortKey w = b12932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12932 : (mixedCheck b12932 || distinguishes numericPairs b12932) = true := by
  rw [show mixedCheck b12932 = true from (numericMixedCheck_eq b12932).symm.trans (by decide +kernel : numericMixedCheck b12932 = true), Bool.true_or]

private theorem pass12932 : (mixedCheck b12932 || distinguishes numericPairs b12932 || distinguishes area38Feature b12932) = true := by
  rw [baseline12932, Bool.true_or]

def b12933 : Bucket := ([9050, 415, 1770], [[10, 7, 5, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12933 : b12933.2.all (fun w => decide (numericShortKey w = b12933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12933 : (mixedCheck b12933 || distinguishes numericPairs b12933) = true := by
  rw [show mixedCheck b12933 = true from (numericMixedCheck_eq b12933).symm.trans (by decide +kernel : numericMixedCheck b12933 = true), Bool.true_or]

private theorem pass12933 : (mixedCheck b12933 || distinguishes numericPairs b12933 || distinguishes area38Feature b12933) = true := by
  rw [baseline12933, Bool.true_or]

def b12934 : Bucket := ([9054, 418, 1812], [[10, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12934 : b12934.2.all (fun w => decide (numericShortKey w = b12934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12934 : (mixedCheck b12934 || distinguishes numericPairs b12934) = true := by
  rw [show mixedCheck b12934 = true from (numericMixedCheck_eq b12934).symm.trans (by decide +kernel : numericMixedCheck b12934 = true), Bool.true_or]

private theorem pass12934 : (mixedCheck b12934 || distinguishes numericPairs b12934 || distinguishes area38Feature b12934) = true := by
  rw [baseline12934, Bool.true_or]

def b12935 : Bucket := ([9055, 410, 1748], [[9, 7, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12935 : b12935.2.all (fun w => decide (numericShortKey w = b12935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12935 : (mixedCheck b12935 || distinguishes numericPairs b12935) = true := by
  rw [show mixedCheck b12935 = true from (numericMixedCheck_eq b12935).symm.trans (by decide +kernel : numericMixedCheck b12935 = true), Bool.true_or]

private theorem pass12935 : (mixedCheck b12935 || distinguishes numericPairs b12935 || distinguishes area38Feature b12935) = true := by
  rw [baseline12935, Bool.true_or]

def b12936 : Bucket := ([9056, 414, 1764], [[9, 7, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12936 : b12936.2.all (fun w => decide (numericShortKey w = b12936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12936 : (mixedCheck b12936 || distinguishes numericPairs b12936) = true := by
  rw [show mixedCheck b12936 = true from (numericMixedCheck_eq b12936).symm.trans (by decide +kernel : numericMixedCheck b12936 = true), Bool.true_or]

private theorem pass12936 : (mixedCheck b12936 || distinguishes numericPairs b12936 || distinguishes area38Feature b12936) = true := by
  rw [baseline12936, Bool.true_or]

def b12937 : Bucket := ([9060, 428, 1897], [[11, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12937 : b12937.2.all (fun w => decide (numericShortKey w = b12937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12937 : (mixedCheck b12937 || distinguishes numericPairs b12937) = true := by
  rw [show mixedCheck b12937 = true from (numericMixedCheck_eq b12937).symm.trans (by decide +kernel : numericMixedCheck b12937 = true), Bool.true_or]

private theorem pass12937 : (mixedCheck b12937 || distinguishes numericPairs b12937 || distinguishes area38Feature b12937) = true := by
  rw [baseline12937, Bool.true_or]

def b12938 : Bucket := ([9067, 413, 1768], [[10, 7, 5, 5, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs12938 : b12938.2.all (fun w => decide (numericShortKey w = b12938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12938 : (mixedCheck b12938 || distinguishes numericPairs b12938) = true := by
  rw [show mixedCheck b12938 = true from (numericMixedCheck_eq b12938).symm.trans (by decide +kernel : numericMixedCheck b12938 = true), Bool.true_or]

private theorem pass12938 : (mixedCheck b12938 || distinguishes numericPairs b12938 || distinguishes area38Feature b12938) = true := by
  rw [baseline12938, Bool.true_or]

def b12939 : Bucket := ([9067, 424, 1866], [[11, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12939 : b12939.2.all (fun w => decide (numericShortKey w = b12939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12939 : (mixedCheck b12939 || distinguishes numericPairs b12939) = true := by
  rw [show mixedCheck b12939 = true from (numericMixedCheck_eq b12939).symm.trans (by decide +kernel : numericMixedCheck b12939 = true), Bool.true_or]

private theorem pass12939 : (mixedCheck b12939 || distinguishes numericPairs b12939 || distinguishes area38Feature b12939) = true := by
  rw [baseline12939, Bool.true_or]

def b12940 : Bucket := ([9072, 414, 1788], [[10, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12940 : b12940.2.all (fun w => decide (numericShortKey w = b12940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12940 : (mixedCheck b12940 || distinguishes numericPairs b12940) = true := by
  rw [show mixedCheck b12940 = true from (numericMixedCheck_eq b12940).symm.trans (by decide +kernel : numericMixedCheck b12940 = true), Bool.true_or]

private theorem pass12940 : (mixedCheck b12940 || distinguishes numericPairs b12940 || distinguishes area38Feature b12940) = true := by
  rw [baseline12940, Bool.true_or]

def b12941 : Bucket := ([9078, 424, 1863], [[10, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12941 : b12941.2.all (fun w => decide (numericShortKey w = b12941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12941 : (mixedCheck b12941 || distinguishes numericPairs b12941) = true := by
  rw [show mixedCheck b12941 = true from (numericMixedCheck_eq b12941).symm.trans (by decide +kernel : numericMixedCheck b12941 = true), Bool.true_or]

private theorem pass12941 : (mixedCheck b12941 || distinguishes numericPairs b12941 || distinguishes area38Feature b12941) = true := by
  rw [baseline12941, Bool.true_or]

def b12942 : Bucket := ([9083, 433, 1935], [[12, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12942 : b12942.2.all (fun w => decide (numericShortKey w = b12942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12942 : (mixedCheck b12942 || distinguishes numericPairs b12942) = true := by
  rw [show mixedCheck b12942 = true from (numericMixedCheck_eq b12942).symm.trans (by decide +kernel : numericMixedCheck b12942 = true), Bool.true_or]

private theorem pass12942 : (mixedCheck b12942 || distinguishes numericPairs b12942 || distinguishes area38Feature b12942) = true := by
  rw [baseline12942, Bool.true_or]

def b12943 : Bucket := ([9085, 422, 1833], [[10, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12943 : b12943.2.all (fun w => decide (numericShortKey w = b12943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12943 : (mixedCheck b12943 || distinguishes numericPairs b12943) = true := by
  rw [show mixedCheck b12943 = true from (numericMixedCheck_eq b12943).symm.trans (by decide +kernel : numericMixedCheck b12943 = true), Bool.true_or]

private theorem pass12943 : (mixedCheck b12943 || distinguishes numericPairs b12943 || distinguishes area38Feature b12943) = true := by
  rw [baseline12943, Bool.true_or]

def b12944 : Bucket := ([9086, 421, 1843], [[11, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12944 : b12944.2.all (fun w => decide (numericShortKey w = b12944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12944 : (mixedCheck b12944 || distinguishes numericPairs b12944) = true := by
  rw [show mixedCheck b12944 = true from (numericMixedCheck_eq b12944).symm.trans (by decide +kernel : numericMixedCheck b12944 = true), Bool.true_or]

private theorem pass12944 : (mixedCheck b12944 || distinguishes numericPairs b12944 || distinguishes area38Feature b12944) = true := by
  rw [baseline12944, Bool.true_or]

def b12945 : Bucket := ([9088, 413, 1770], [[10, 7, 5, 4, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs12945 : b12945.2.all (fun w => decide (numericShortKey w = b12945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12945 : (mixedCheck b12945 || distinguishes numericPairs b12945) = true := by
  rw [show mixedCheck b12945 = true from (numericMixedCheck_eq b12945).symm.trans (by decide +kernel : numericMixedCheck b12945 = true), Bool.true_or]

private theorem pass12945 : (mixedCheck b12945 || distinguishes numericPairs b12945 || distinguishes area38Feature b12945) = true := by
  rw [baseline12945, Bool.true_or]

def b12946 : Bucket := ([9097, 414, 1767], [[9, 8, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12946 : b12946.2.all (fun w => decide (numericShortKey w = b12946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12946 : (mixedCheck b12946 || distinguishes numericPairs b12946) = true := by
  rw [show mixedCheck b12946 = true from (numericMixedCheck_eq b12946).symm.trans (by decide +kernel : numericMixedCheck b12946 = true), Bool.true_or]

private theorem pass12946 : (mixedCheck b12946 || distinguishes numericPairs b12946 || distinguishes area38Feature b12946) = true := by
  rw [baseline12946, Bool.true_or]

def b12947 : Bucket := ([9098, 426, 1878], [[11, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12947 : b12947.2.all (fun w => decide (numericShortKey w = b12947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12947 : (mixedCheck b12947 || distinguishes numericPairs b12947) = true := by
  rw [show mixedCheck b12947 = true from (numericMixedCheck_eq b12947).symm.trans (by decide +kernel : numericMixedCheck b12947 = true), Bool.true_or]

private theorem pass12947 : (mixedCheck b12947 || distinguishes numericPairs b12947 || distinguishes area38Feature b12947) = true := by
  rw [baseline12947, Bool.true_or]

def b12948 : Bucket := ([9100, 422, 1847], [[10, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12948 : b12948.2.all (fun w => decide (numericShortKey w = b12948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12948 : (mixedCheck b12948 || distinguishes numericPairs b12948) = true := by
  rw [show mixedCheck b12948 = true from (numericMixedCheck_eq b12948).symm.trans (by decide +kernel : numericMixedCheck b12948 = true), Bool.true_or]

private theorem pass12948 : (mixedCheck b12948 || distinguishes numericPairs b12948 || distinguishes area38Feature b12948) = true := by
  rw [baseline12948, Bool.true_or]

def b12949 : Bucket := ([9106, 411, 1760], [[10, 7, 5, 5, 3, 3, 2, 1, 1, 1], [10, 7, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs12949 : b12949.2.all (fun w => decide (numericShortKey w = b12949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12949 : (mixedCheck b12949 || distinguishes numericPairs b12949) = true := by
  rw [show mixedCheck b12949 = true from (numericMixedCheck_eq b12949).symm.trans (by decide +kernel : numericMixedCheck b12949 = true), Bool.true_or]

private theorem pass12949 : (mixedCheck b12949 || distinguishes numericPairs b12949 || distinguishes area38Feature b12949) = true := by
  rw [baseline12949, Bool.true_or]

def b12950 : Bucket := ([9113, 418, 1807], [[10, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12950 : b12950.2.all (fun w => decide (numericShortKey w = b12950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12950 : (mixedCheck b12950 || distinguishes numericPairs b12950) = true := by
  rw [show mixedCheck b12950 = true from (numericMixedCheck_eq b12950).symm.trans (by decide +kernel : numericMixedCheck b12950 = true), Bool.true_or]

private theorem pass12950 : (mixedCheck b12950 || distinguishes numericPairs b12950 || distinguishes area38Feature b12950) = true := by
  rw [baseline12950, Bool.true_or]

def b12951 : Bucket := ([9116, 434, 1941], [[12, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12951 : b12951.2.all (fun w => decide (numericShortKey w = b12951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12951 : (mixedCheck b12951 || distinguishes numericPairs b12951) = true := by
  rw [show mixedCheck b12951 = true from (numericMixedCheck_eq b12951).symm.trans (by decide +kernel : numericMixedCheck b12951 = true), Bool.true_or]

private theorem pass12951 : (mixedCheck b12951 || distinguishes numericPairs b12951 || distinguishes area38Feature b12951) = true := by
  rw [baseline12951, Bool.true_or]

def b12952 : Bucket := ([9119, 430, 1908], [[11, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12952 : b12952.2.all (fun w => decide (numericShortKey w = b12952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12952 : (mixedCheck b12952 || distinguishes numericPairs b12952) = true := by
  rw [show mixedCheck b12952 = true from (numericMixedCheck_eq b12952).symm.trans (by decide +kernel : numericMixedCheck b12952 = true), Bool.true_or]

private theorem pass12952 : (mixedCheck b12952 || distinguishes numericPairs b12952 || distinguishes area38Feature b12952) = true := by
  rw [baseline12952, Bool.true_or]

def b12953 : Bucket := ([9124, 420, 1829], [[10, 7, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12953 : b12953.2.all (fun w => decide (numericShortKey w = b12953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12953 : (mixedCheck b12953 || distinguishes numericPairs b12953) = true := by
  rw [show mixedCheck b12953 = true from (numericMixedCheck_eq b12953).symm.trans (by decide +kernel : numericMixedCheck b12953 = true), Bool.true_or]

private theorem pass12953 : (mixedCheck b12953 || distinguishes numericPairs b12953 || distinguishes area38Feature b12953) = true := by
  rw [baseline12953, Bool.true_or]

def b12954 : Bucket := ([9134, 416, 1780], [[9, 8, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12954 : b12954.2.all (fun w => decide (numericShortKey w = b12954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12954 : (mixedCheck b12954 || distinguishes numericPairs b12954) = true := by
  rw [show mixedCheck b12954 = true from (numericMixedCheck_eq b12954).symm.trans (by decide +kernel : numericMixedCheck b12954 = true), Bool.true_or]

private theorem pass12954 : (mixedCheck b12954 || distinguishes numericPairs b12954 || distinguishes area38Feature b12954) = true := by
  rw [baseline12954, Bool.true_or]

def b12955 : Bucket := ([9157, 429, 1906], [[11, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12955 : b12955.2.all (fun w => decide (numericShortKey w = b12955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12955 : (mixedCheck b12955 || distinguishes numericPairs b12955) = true := by
  rw [show mixedCheck b12955 = true from (numericMixedCheck_eq b12955).symm.trans (by decide +kernel : numericMixedCheck b12955 = true), Bool.true_or]

private theorem pass12955 : (mixedCheck b12955 || distinguishes numericPairs b12955 || distinguishes area38Feature b12955) = true := by
  rw [baseline12955, Bool.true_or]

def b12956 : Bucket := ([9159, 425, 1873], [[10, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12956 : b12956.2.all (fun w => decide (numericShortKey w = b12956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12956 : (mixedCheck b12956 || distinguishes numericPairs b12956) = true := by
  rw [show mixedCheck b12956 = true from (numericMixedCheck_eq b12956).symm.trans (by decide +kernel : numericMixedCheck b12956 = true), Bool.true_or]

private theorem pass12956 : (mixedCheck b12956 || distinguishes numericPairs b12956 || distinguishes area38Feature b12956) = true := by
  rw [baseline12956, Bool.true_or]

def b12957 : Bucket := ([9179, 420, 1815], [[9, 8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12957 : b12957.2.all (fun w => decide (numericShortKey w = b12957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12957 : (mixedCheck b12957 || distinguishes numericPairs b12957) = true := by
  rw [show mixedCheck b12957 = true from (numericMixedCheck_eq b12957).symm.trans (by decide +kernel : numericMixedCheck b12957 = true), Bool.true_or]

private theorem pass12957 : (mixedCheck b12957 || distinguishes numericPairs b12957 || distinguishes area38Feature b12957) = true := by
  rw [baseline12957, Bool.true_or]

def b12958 : Bucket := ([9179, 426, 1871], [[10, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12958 : b12958.2.all (fun w => decide (numericShortKey w = b12958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12958 : (mixedCheck b12958 || distinguishes numericPairs b12958) = true := by
  rw [show mixedCheck b12958 = true from (numericMixedCheck_eq b12958).symm.trans (by decide +kernel : numericMixedCheck b12958 = true), Bool.true_or]

private theorem pass12958 : (mixedCheck b12958 || distinguishes numericPairs b12958 || distinguishes area38Feature b12958) = true := by
  rw [baseline12958, Bool.true_or]

def b12959 : Bucket := ([9200, 412, 1761], [[9, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12959 : b12959.2.all (fun w => decide (numericShortKey w = b12959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12959 : (mixedCheck b12959 || distinguishes numericPairs b12959) = true := by
  rw [show mixedCheck b12959 = true from (numericMixedCheck_eq b12959).symm.trans (by decide +kernel : numericMixedCheck b12959 = true), Bool.true_or]

private theorem pass12959 : (mixedCheck b12959 || distinguishes numericPairs b12959 || distinguishes area38Feature b12959) = true := by
  rw [baseline12959, Bool.true_or]

def b12960 : Bucket := ([9203, 427, 1878], [[10, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12960 : b12960.2.all (fun w => decide (numericShortKey w = b12960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12960 : (mixedCheck b12960 || distinguishes numericPairs b12960) = true := by
  rw [show mixedCheck b12960 = true from (numericMixedCheck_eq b12960).symm.trans (by decide +kernel : numericMixedCheck b12960 = true), Bool.true_or]

private theorem pass12960 : (mixedCheck b12960 || distinguishes numericPairs b12960 || distinguishes area38Feature b12960) = true := by
  rw [baseline12960, Bool.true_or]

def b12961 : Bucket := ([9212, 423, 1862], [[11, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12961 : b12961.2.all (fun w => decide (numericShortKey w = b12961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12961 : (mixedCheck b12961 || distinguishes numericPairs b12961) = true := by
  rw [show mixedCheck b12961 = true from (numericMixedCheck_eq b12961).symm.trans (by decide +kernel : numericMixedCheck b12961 = true), Bool.true_or]

private theorem pass12961 : (mixedCheck b12961 || distinguishes numericPairs b12961 || distinguishes area38Feature b12961) = true := by
  rw [baseline12961, Bool.true_or]

def b12962 : Bucket := ([9218, 422, 1843], [[10, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12962 : b12962.2.all (fun w => decide (numericShortKey w = b12962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12962 : (mixedCheck b12962 || distinguishes numericPairs b12962) = true := by
  rw [show mixedCheck b12962 = true from (numericMixedCheck_eq b12962).symm.trans (by decide +kernel : numericMixedCheck b12962 = true), Bool.true_or]

private theorem pass12962 : (mixedCheck b12962 || distinguishes numericPairs b12962 || distinguishes area38Feature b12962) = true := by
  rw [baseline12962, Bool.true_or]

def b12963 : Bucket := ([9230, 426, 1882], [[11, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12963 : b12963.2.all (fun w => decide (numericShortKey w = b12963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12963 : (mixedCheck b12963 || distinguishes numericPairs b12963) = true := by
  rw [show mixedCheck b12963 = true from (numericMixedCheck_eq b12963).symm.trans (by decide +kernel : numericMixedCheck b12963 = true), Bool.true_or]

private theorem pass12963 : (mixedCheck b12963 || distinguishes numericPairs b12963 || distinguishes area38Feature b12963) = true := by
  rw [baseline12963, Bool.true_or]

def b12964 : Bucket := ([9236, 424, 1855], [[10, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12964 : b12964.2.all (fun w => decide (numericShortKey w = b12964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12964 : (mixedCheck b12964 || distinguishes numericPairs b12964) = true := by
  rw [show mixedCheck b12964 = true from (numericMixedCheck_eq b12964).symm.trans (by decide +kernel : numericMixedCheck b12964 = true), Bool.true_or]

private theorem pass12964 : (mixedCheck b12964 || distinguishes numericPairs b12964 || distinguishes area38Feature b12964) = true := by
  rw [baseline12964, Bool.true_or]

def b12965 : Bucket := ([9254, 421, 1837], [[9, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12965 : b12965.2.all (fun w => decide (numericShortKey w = b12965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12965 : (mixedCheck b12965 || distinguishes numericPairs b12965) = true := by
  rw [show mixedCheck b12965 = true from (numericMixedCheck_eq b12965).symm.trans (by decide +kernel : numericMixedCheck b12965 = true), Bool.true_or]

private theorem pass12965 : (mixedCheck b12965 || distinguishes numericPairs b12965 || distinguishes area38Feature b12965) = true := by
  rw [baseline12965, Bool.true_or]

def b12966 : Bucket := ([9255, 429, 1901], [[10, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12966 : b12966.2.all (fun w => decide (numericShortKey w = b12966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12966 : (mixedCheck b12966 || distinguishes numericPairs b12966) = true := by
  rw [show mixedCheck b12966 = true from (numericMixedCheck_eq b12966).symm.trans (by decide +kernel : numericMixedCheck b12966 = true), Bool.true_or]

private theorem pass12966 : (mixedCheck b12966 || distinguishes numericPairs b12966 || distinguishes area38Feature b12966) = true := by
  rw [baseline12966, Bool.true_or]

def b12967 : Bucket := ([9257, 425, 1877], [[11, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12967 : b12967.2.all (fun w => decide (numericShortKey w = b12967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12967 : (mixedCheck b12967 || distinguishes numericPairs b12967) = true := by
  rw [show mixedCheck b12967 = true from (numericMixedCheck_eq b12967).symm.trans (by decide +kernel : numericMixedCheck b12967 = true), Bool.true_or]

private theorem pass12967 : (mixedCheck b12967 || distinguishes numericPairs b12967 || distinguishes area38Feature b12967) = true := by
  rw [baseline12967, Bool.true_or]

def b12968 : Bucket := ([9278, 430, 1918], [[11, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12968 : b12968.2.all (fun w => decide (numericShortKey w = b12968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12968 : (mixedCheck b12968 || distinguishes numericPairs b12968) = true := by
  rw [show mixedCheck b12968 = true from (numericMixedCheck_eq b12968).symm.trans (by decide +kernel : numericMixedCheck b12968 = true), Bool.true_or]

private theorem pass12968 : (mixedCheck b12968 || distinguishes numericPairs b12968 || distinguishes area38Feature b12968) = true := by
  rw [baseline12968, Bool.true_or]

def b12969 : Bucket := ([9283, 414, 1773], [[9, 7, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12969 : b12969.2.all (fun w => decide (numericShortKey w = b12969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12969 : (mixedCheck b12969 || distinguishes numericPairs b12969) = true := by
  rw [show mixedCheck b12969 = true from (numericMixedCheck_eq b12969).symm.trans (by decide +kernel : numericMixedCheck b12969 = true), Bool.true_or]

private theorem pass12969 : (mixedCheck b12969 || distinguishes numericPairs b12969 || distinguishes area38Feature b12969) = true := by
  rw [baseline12969, Bool.true_or]

def b12970 : Bucket := ([9293, 418, 1813], [[10, 8, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12970 : b12970.2.all (fun w => decide (numericShortKey w = b12970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12970 : (mixedCheck b12970 || distinguishes numericPairs b12970) = true := by
  rw [show mixedCheck b12970 = true from (numericMixedCheck_eq b12970).symm.trans (by decide +kernel : numericMixedCheck b12970 = true), Bool.true_or]

private theorem pass12970 : (mixedCheck b12970 || distinguishes numericPairs b12970 || distinguishes area38Feature b12970) = true := by
  rw [baseline12970, Bool.true_or]

def b12971 : Bucket := ([9304, 411, 1763], [[10, 7, 5, 4, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs12971 : b12971.2.all (fun w => decide (numericShortKey w = b12971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12971 : (mixedCheck b12971 || distinguishes numericPairs b12971) = true := by
  rw [show mixedCheck b12971 = true from (numericMixedCheck_eq b12971).symm.trans (by decide +kernel : numericMixedCheck b12971 = true), Bool.true_or]

private theorem pass12971 : (mixedCheck b12971 || distinguishes numericPairs b12971 || distinguishes area38Feature b12971) = true := by
  rw [baseline12971, Bool.true_or]

def b12972 : Bucket := ([9305, 430, 1920], [[11, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12972 : b12972.2.all (fun w => decide (numericShortKey w = b12972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12972 : (mixedCheck b12972 || distinguishes numericPairs b12972) = true := by
  rw [show mixedCheck b12972 = true from (numericMixedCheck_eq b12972).symm.trans (by decide +kernel : numericMixedCheck b12972 = true), Bool.true_or]

private theorem pass12972 : (mixedCheck b12972 || distinguishes numericPairs b12972 || distinguishes area38Feature b12972) = true := by
  rw [baseline12972, Bool.true_or]

def b12973 : Bucket := ([9321, 418, 1807], [[9, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12973 : b12973.2.all (fun w => decide (numericShortKey w = b12973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12973 : (mixedCheck b12973 || distinguishes numericPairs b12973) = true := by
  rw [show mixedCheck b12973 = true from (numericMixedCheck_eq b12973).symm.trans (by decide +kernel : numericMixedCheck b12973 = true), Bool.true_or]

private theorem pass12973 : (mixedCheck b12973 || distinguishes numericPairs b12973 || distinguishes area38Feature b12973) = true := by
  rw [baseline12973, Bool.true_or]

def b12974 : Bucket := ([9389, 416, 1805], [[9, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12974 : b12974.2.all (fun w => decide (numericShortKey w = b12974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12974 : (mixedCheck b12974 || distinguishes numericPairs b12974) = true := by
  rw [show mixedCheck b12974 = true from (numericMixedCheck_eq b12974).symm.trans (by decide +kernel : numericMixedCheck b12974 = true), Bool.true_or]

private theorem pass12974 : (mixedCheck b12974 || distinguishes numericPairs b12974 || distinguishes area38Feature b12974) = true := by
  rw [baseline12974, Bool.true_or]

def b12975 : Bucket := ([9404, 423, 1848], [[9, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12975 : b12975.2.all (fun w => decide (numericShortKey w = b12975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12975 : (mixedCheck b12975 || distinguishes numericPairs b12975) = true := by
  rw [show mixedCheck b12975 = true from (numericMixedCheck_eq b12975).symm.trans (by decide +kernel : numericMixedCheck b12975 = true), Bool.true_or]

private theorem pass12975 : (mixedCheck b12975 || distinguishes numericPairs b12975 || distinguishes area38Feature b12975) = true := by
  rw [baseline12975, Bool.true_or]

def b12976 : Bucket := ([9407, 426, 1883], [[10, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12976 : b12976.2.all (fun w => decide (numericShortKey w = b12976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12976 : (mixedCheck b12976 || distinguishes numericPairs b12976) = true := by
  rw [show mixedCheck b12976 = true from (numericMixedCheck_eq b12976).symm.trans (by decide +kernel : numericMixedCheck b12976 = true), Bool.true_or]

private theorem pass12976 : (mixedCheck b12976 || distinguishes numericPairs b12976 || distinguishes area38Feature b12976) = true := by
  rw [baseline12976, Bool.true_or]

def b12977 : Bucket := ([9432, 418, 1816], [[9, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12977 : b12977.2.all (fun w => decide (numericShortKey w = b12977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12977 : (mixedCheck b12977 || distinguishes numericPairs b12977) = true := by
  rw [show mixedCheck b12977 = true from (numericMixedCheck_eq b12977).symm.trans (by decide +kernel : numericMixedCheck b12977 = true), Bool.true_or]

private theorem pass12977 : (mixedCheck b12977 || distinguishes numericPairs b12977 || distinguishes area38Feature b12977) = true := by
  rw [baseline12977, Bool.true_or]

def b12978 : Bucket := ([9447, 418, 1824], [[10, 7, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12978 : b12978.2.all (fun w => decide (numericShortKey w = b12978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12978 : (mixedCheck b12978 || distinguishes numericPairs b12978) = true := by
  rw [show mixedCheck b12978 = true from (numericMixedCheck_eq b12978).symm.trans (by decide +kernel : numericMixedCheck b12978 = true), Bool.true_or]

private theorem pass12978 : (mixedCheck b12978 || distinguishes numericPairs b12978 || distinguishes area38Feature b12978) = true := by
  rw [baseline12978, Bool.true_or]

def b12979 : Bucket := ([9453, 418, 1825], [[10, 7, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12979 : b12979.2.all (fun w => decide (numericShortKey w = b12979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12979 : (mixedCheck b12979 || distinguishes numericPairs b12979) = true := by
  rw [show mixedCheck b12979 = true from (numericMixedCheck_eq b12979).symm.trans (by decide +kernel : numericMixedCheck b12979 = true), Bool.true_or]

private theorem pass12979 : (mixedCheck b12979 || distinguishes numericPairs b12979 || distinguishes area38Feature b12979) = true := by
  rw [baseline12979, Bool.true_or]

def b12980 : Bucket := ([9473, 427, 1893], [[10, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12980 : b12980.2.all (fun w => decide (numericShortKey w = b12980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12980 : (mixedCheck b12980 || distinguishes numericPairs b12980) = true := by
  rw [show mixedCheck b12980 = true from (numericMixedCheck_eq b12980).symm.trans (by decide +kernel : numericMixedCheck b12980 = true), Bool.true_or]

private theorem pass12980 : (mixedCheck b12980 || distinguishes numericPairs b12980 || distinguishes area38Feature b12980) = true := by
  rw [baseline12980, Bool.true_or]

def b12981 : Bucket := ([9482, 422, 1859], [[10, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12981 : b12981.2.all (fun w => decide (numericShortKey w = b12981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12981 : (mixedCheck b12981 || distinguishes numericPairs b12981) = true := by
  rw [show mixedCheck b12981 = true from (numericMixedCheck_eq b12981).symm.trans (by decide +kernel : numericMixedCheck b12981 = true), Bool.true_or]

private theorem pass12981 : (mixedCheck b12981 || distinguishes numericPairs b12981 || distinguishes area38Feature b12981) = true := by
  rw [baseline12981, Bool.true_or]

def b12982 : Bucket := ([9490, 417, 1799], [[10, 8, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12982 : b12982.2.all (fun w => decide (numericShortKey w = b12982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12982 : (mixedCheck b12982 || distinguishes numericPairs b12982) = true := by
  rw [show mixedCheck b12982 = true from (numericMixedCheck_eq b12982).symm.trans (by decide +kernel : numericMixedCheck b12982 = true), Bool.true_or]

private theorem pass12982 : (mixedCheck b12982 || distinguishes numericPairs b12982 || distinguishes area38Feature b12982) = true := by
  rw [baseline12982, Bool.true_or]

def b12983 : Bucket := ([9493, 415, 1789], [[10, 7, 6, 4, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12983 : b12983.2.all (fun w => decide (numericShortKey w = b12983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12983 : (mixedCheck b12983 || distinguishes numericPairs b12983) = true := by
  rw [show mixedCheck b12983 = true from (numericMixedCheck_eq b12983).symm.trans (by decide +kernel : numericMixedCheck b12983 = true), Bool.true_or]

private theorem pass12983 : (mixedCheck b12983 || distinguishes numericPairs b12983 || distinguishes area38Feature b12983) = true := by
  rw [baseline12983, Bool.true_or]

def b12984 : Bucket := ([9514, 413, 1780], [[10, 7, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12984 : b12984.2.all (fun w => decide (numericShortKey w = b12984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12984 : (mixedCheck b12984 || distinguishes numericPairs b12984) = true := by
  rw [show mixedCheck b12984 = true from (numericMixedCheck_eq b12984).symm.trans (by decide +kernel : numericMixedCheck b12984 = true), Bool.true_or]

private theorem pass12984 : (mixedCheck b12984 || distinguishes numericPairs b12984 || distinguishes area38Feature b12984) = true := by
  rw [baseline12984, Bool.true_or]

def b12985 : Bucket := ([9516, 427, 1894], [[11, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12985 : b12985.2.all (fun w => decide (numericShortKey w = b12985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12985 : (mixedCheck b12985 || distinguishes numericPairs b12985) = true := by
  rw [show mixedCheck b12985 = true from (numericMixedCheck_eq b12985).symm.trans (by decide +kernel : numericMixedCheck b12985 = true), Bool.true_or]

private theorem pass12985 : (mixedCheck b12985 || distinguishes numericPairs b12985 || distinguishes area38Feature b12985) = true := by
  rw [baseline12985, Bool.true_or]

def b12986 : Bucket := ([9552, 423, 1868], [[11, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12986 : b12986.2.all (fun w => decide (numericShortKey w = b12986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12986 : (mixedCheck b12986 || distinguishes numericPairs b12986) = true := by
  rw [show mixedCheck b12986 = true from (numericMixedCheck_eq b12986).symm.trans (by decide +kernel : numericMixedCheck b12986 = true), Bool.true_or]

private theorem pass12986 : (mixedCheck b12986 || distinguishes numericPairs b12986 || distinguishes area38Feature b12986) = true := by
  rw [baseline12986, Bool.true_or]

def b12987 : Bucket := ([9557, 414, 1785], [[9, 7, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12987 : b12987.2.all (fun w => decide (numericShortKey w = b12987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12987 : (mixedCheck b12987 || distinguishes numericPairs b12987) = true := by
  rw [show mixedCheck b12987 = true from (numericMixedCheck_eq b12987).symm.trans (by decide +kernel : numericMixedCheck b12987 = true), Bool.true_or]

private theorem pass12987 : (mixedCheck b12987 || distinguishes numericPairs b12987 || distinguishes area38Feature b12987) = true := by
  rw [baseline12987, Bool.true_or]

def b12988 : Bucket := ([9599, 418, 1827], [[10, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12988 : b12988.2.all (fun w => decide (numericShortKey w = b12988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12988 : (mixedCheck b12988 || distinguishes numericPairs b12988) = true := by
  rw [show mixedCheck b12988 = true from (numericMixedCheck_eq b12988).symm.trans (by decide +kernel : numericMixedCheck b12988 = true), Bool.true_or]

private theorem pass12988 : (mixedCheck b12988 || distinguishes numericPairs b12988 || distinguishes area38Feature b12988) = true := by
  rw [baseline12988, Bool.true_or]

def b12989 : Bucket := ([9617, 420, 1833], [[9, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12989 : b12989.2.all (fun w => decide (numericShortKey w = b12989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12989 : (mixedCheck b12989 || distinguishes numericPairs b12989) = true := by
  rw [show mixedCheck b12989 = true from (numericMixedCheck_eq b12989).symm.trans (by decide +kernel : numericMixedCheck b12989 = true), Bool.true_or]

private theorem pass12989 : (mixedCheck b12989 || distinguishes numericPairs b12989 || distinguishes area38Feature b12989) = true := by
  rw [baseline12989, Bool.true_or]

def b12990 : Bucket := ([9617, 431, 1933], [[11, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12990 : b12990.2.all (fun w => decide (numericShortKey w = b12990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12990 : (mixedCheck b12990 || distinguishes numericPairs b12990) = true := by
  rw [show mixedCheck b12990 = true from (numericMixedCheck_eq b12990).symm.trans (by decide +kernel : numericMixedCheck b12990 = true), Bool.true_or]

private theorem pass12990 : (mixedCheck b12990 || distinguishes numericPairs b12990 || distinguishes area38Feature b12990) = true := by
  rw [baseline12990, Bool.true_or]

def b12991 : Bucket := ([9641, 429, 1915], [[11, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12991 : b12991.2.all (fun w => decide (numericShortKey w = b12991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12991 : (mixedCheck b12991 || distinguishes numericPairs b12991) = true := by
  rw [show mixedCheck b12991 = true from (numericMixedCheck_eq b12991).symm.trans (by decide +kernel : numericMixedCheck b12991 = true), Bool.true_or]

private theorem pass12991 : (mixedCheck b12991 || distinguishes numericPairs b12991 || distinguishes area38Feature b12991) = true := by
  rw [baseline12991, Bool.true_or]

def b12992 : Bucket := ([9670, 415, 1795], [[10, 7, 5, 4, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12992 : b12992.2.all (fun w => decide (numericShortKey w = b12992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12992 : (mixedCheck b12992 || distinguishes numericPairs b12992) = true := by
  rw [show mixedCheck b12992 = true from (numericMixedCheck_eq b12992).symm.trans (by decide +kernel : numericMixedCheck b12992 = true), Bool.true_or]

private theorem pass12992 : (mixedCheck b12992 || distinguishes numericPairs b12992 || distinguishes area38Feature b12992) = true := by
  rw [baseline12992, Bool.true_or]

def b12993 : Bucket := ([9674, 425, 1883], [[11, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12993 : b12993.2.all (fun w => decide (numericShortKey w = b12993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12993 : (mixedCheck b12993 || distinguishes numericPairs b12993) = true := by
  rw [show mixedCheck b12993 = true from (numericMixedCheck_eq b12993).symm.trans (by decide +kernel : numericMixedCheck b12993 = true), Bool.true_or]

private theorem pass12993 : (mixedCheck b12993 || distinguishes numericPairs b12993 || distinguishes area38Feature b12993) = true := by
  rw [baseline12993, Bool.true_or]

def b12994 : Bucket := ([9680, 424, 1877], [[10, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12994 : b12994.2.all (fun w => decide (numericShortKey w = b12994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12994 : (mixedCheck b12994 || distinguishes numericPairs b12994) = true := by
  rw [show mixedCheck b12994 = true from (numericMixedCheck_eq b12994).symm.trans (by decide +kernel : numericMixedCheck b12994 = true), Bool.true_or]

private theorem pass12994 : (mixedCheck b12994 || distinguishes numericPairs b12994 || distinguishes area38Feature b12994) = true := by
  rw [baseline12994, Bool.true_or]

def b12995 : Bucket := ([9731, 429, 1920], [[11, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12995 : b12995.2.all (fun w => decide (numericShortKey w = b12995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12995 : (mixedCheck b12995 || distinguishes numericPairs b12995) = true := by
  rw [show mixedCheck b12995 = true from (numericMixedCheck_eq b12995).symm.trans (by decide +kernel : numericMixedCheck b12995 = true), Bool.true_or]

private theorem pass12995 : (mixedCheck b12995 || distinguishes numericPairs b12995 || distinguishes area38Feature b12995) = true := by
  rw [baseline12995, Bool.true_or]

def b12996 : Bucket := ([9894, 420, 1846], [[10, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12996 : b12996.2.all (fun w => decide (numericShortKey w = b12996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12996 : (mixedCheck b12996 || distinguishes numericPairs b12996) = true := by
  rw [show mixedCheck b12996 = true from (numericMixedCheck_eq b12996).symm.trans (by decide +kernel : numericMixedCheck b12996 = true), Bool.true_or]

private theorem pass12996 : (mixedCheck b12996 || distinguishes numericPairs b12996 || distinguishes area38Feature b12996) = true := by
  rw [baseline12996, Bool.true_or]

def b12997 : Bucket := ([9897, 422, 1857], [[10, 8, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12997 : b12997.2.all (fun w => decide (numericShortKey w = b12997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12997 : (mixedCheck b12997 || distinguishes numericPairs b12997) = true := by
  rw [show mixedCheck b12997 = true from (numericMixedCheck_eq b12997).symm.trans (by decide +kernel : numericMixedCheck b12997 = true), Bool.true_or]

private theorem pass12997 : (mixedCheck b12997 || distinguishes numericPairs b12997 || distinguishes area38Feature b12997) = true := by
  rw [baseline12997, Bool.true_or]

def b12998 : Bucket := ([9931, 420, 1849], [[10, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12998 : b12998.2.all (fun w => decide (numericShortKey w = b12998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12998 : (mixedCheck b12998 || distinguishes numericPairs b12998) = true := by
  rw [show mixedCheck b12998 = true from (numericMixedCheck_eq b12998).symm.trans (by decide +kernel : numericMixedCheck b12998 = true), Bool.true_or]

private theorem pass12998 : (mixedCheck b12998 || distinguishes numericPairs b12998 || distinguishes area38Feature b12998) = true := by
  rw [baseline12998, Bool.true_or]

def b12999 : Bucket := ([10043, 422, 1863], [[10, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12999 : b12999.2.all (fun w => decide (numericShortKey w = b12999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12999 : (mixedCheck b12999 || distinguishes numericPairs b12999) = true := by
  rw [show mixedCheck b12999 = true from (numericMixedCheck_eq b12999).symm.trans (by decide +kernel : numericMixedCheck b12999 = true), Bool.true_or]

private theorem pass12999 : (mixedCheck b12999 || distinguishes numericPairs b12999 || distinguishes area38Feature b12999) = true := by
  rw [baseline12999, Bool.true_or]

def b13000 : Bucket := ([10094, 426, 1899], [[10, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs13000 : b13000.2.all (fun w => decide (numericShortKey w = b13000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline13000 : (mixedCheck b13000 || distinguishes numericPairs b13000) = true := by
  rw [show mixedCheck b13000 = true from (numericMixedCheck_eq b13000).symm.trans (by decide +kernel : numericMixedCheck b13000 = true), Bool.true_or]

private theorem pass13000 : (mixedCheck b13000 || distinguishes numericPairs b13000 || distinguishes area38Feature b13000) = true := by
  rw [baseline13000, Bool.true_or]

def b13001 : Bucket := ([10324, 427, 1916], [[11, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs13001 : b13001.2.all (fun w => decide (numericShortKey w = b13001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline13001 : (mixedCheck b13001 || distinguishes numericPairs b13001) = true := by
  rw [show mixedCheck b13001 = true from (numericMixedCheck_eq b13001).symm.trans (by decide +kernel : numericMixedCheck b13001 = true), Bool.true_or]

private theorem pass13001 : (mixedCheck b13001 || distinguishes numericPairs b13001 || distinguishes area38Feature b13001) = true := by
  rw [baseline13001, Bool.true_or]

def chunk101 : List Bucket := [b12928, b12929, b12930, b12931, b12932, b12933, b12934, b12935, b12936, b12937, b12938, b12939, b12940, b12941, b12942, b12943, b12944, b12945, b12946, b12947, b12948, b12949, b12950, b12951, b12952, b12953, b12954, b12955, b12956, b12957, b12958, b12959, b12960, b12961, b12962, b12963, b12964, b12965, b12966, b12967, b12968, b12969, b12970, b12971, b12972, b12973, b12974, b12975, b12976, b12977, b12978, b12979, b12980, b12981, b12982, b12983, b12984, b12985, b12986, b12987, b12988, b12989, b12990, b12991, b12992, b12993, b12994, b12995, b12996, b12997, b12998, b12999, b13000, b13001]

theorem chunk101_checks : chunk101.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk101, List.all_cons, List.all_nil, Bool.true_and, pass12928, pass12929, pass12930, pass12931, pass12932, pass12933, pass12934, pass12935, pass12936, pass12937, pass12938, pass12939, pass12940, pass12941, pass12942, pass12943, pass12944, pass12945, pass12946, pass12947, pass12948, pass12949, pass12950, pass12951, pass12952, pass12953, pass12954, pass12955, pass12956, pass12957, pass12958, pass12959, pass12960, pass12961, pass12962, pass12963, pass12964, pass12965, pass12966, pass12967, pass12968, pass12969, pass12970, pass12971, pass12972, pass12973, pass12974, pass12975, pass12976, pass12977, pass12978, pass12979, pass12980, pass12981, pass12982, pass12983, pass12984, pass12985, pass12986, pass12987, pass12988, pass12989, pass12990, pass12991, pass12992, pass12993, pass12994, pass12995, pass12996, pass12997, pass12998, pass12999, pass13000, pass13001]

theorem chunk101_keys : chunk101.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk101, List.all_cons, List.all_nil, Bool.true_and, hs12928, hs12929, hs12930, hs12931, hs12932, hs12933, hs12934, hs12935, hs12936, hs12937, hs12938, hs12939, hs12940, hs12941, hs12942, hs12943, hs12944, hs12945, hs12946, hs12947, hs12948, hs12949, hs12950, hs12951, hs12952, hs12953, hs12954, hs12955, hs12956, hs12957, hs12958, hs12959, hs12960, hs12961, hs12962, hs12963, hs12964, hs12965, hs12966, hs12967, hs12968, hs12969, hs12970, hs12971, hs12972, hs12973, hs12974, hs12975, hs12976, hs12977, hs12978, hs12979, hs12980, hs12981, hs12982, hs12983, hs12984, hs12985, hs12986, hs12987, hs12988, hs12989, hs12990, hs12991, hs12992, hs12993, hs12994, hs12995, hs12996, hs12997, hs12998, hs12999, hs13000, hs13001]

end AllDiagrams.NumericCompact38
