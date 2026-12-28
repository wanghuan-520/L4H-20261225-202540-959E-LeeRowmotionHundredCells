import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1920 : Bucket := ([2397, 344, 977], [[6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1920 : b1920.2.all (fun w => decide (numericShortKey w = b1920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1920 : (mixedCheck b1920 || distinguishes numericPairs b1920) = true := by
  rw [show mixedCheck b1920 = true from (numericMixedCheck_eq b1920).symm.trans (by decide +kernel : numericMixedCheck b1920 = true), Bool.true_or]

private theorem pass1920 : (mixedCheck b1920 || distinguishes numericPairs b1920 || distinguishes (singletonReturnSignature [32]) b1920) = true := by
  rw [baseline1920, Bool.true_or]

def b1921 : Bucket := ([2399, 385, 1238], [[12, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1921 : b1921.2.all (fun w => decide (numericShortKey w = b1921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1921 : (mixedCheck b1921 || distinguishes numericPairs b1921) = true := by
  rw [show mixedCheck b1921 = true from (numericMixedCheck_eq b1921).symm.trans (by decide +kernel : numericMixedCheck b1921 = true), Bool.true_or]

private theorem pass1921 : (mixedCheck b1921 || distinguishes numericPairs b1921 || distinguishes (singletonReturnSignature [32]) b1921) = true := by
  rw [baseline1921, Bool.true_or]

def b1922 : Bucket := ([2400, 300, 819], [[7, 6, 6, 6, 5, 5, 2], [7, 7, 6, 6, 6, 4, 1]])

private theorem hs1922 : b1922.2.all (fun w => decide (numericShortKey w = b1922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1922 : (mixedCheck b1922 || distinguishes numericPairs b1922) = true := by
  rw [show mixedCheck b1922 = true from (numericMixedCheck_eq b1922).symm.trans (by decide +kernel : numericMixedCheck b1922 = true), Bool.true_or]

private theorem pass1922 : (mixedCheck b1922 || distinguishes numericPairs b1922 || distinguishes (singletonReturnSignature [32]) b1922) = true := by
  rw [baseline1922, Bool.true_or]

def b1923 : Bucket := ([2400, 366, 1066], [[11, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1923 : b1923.2.all (fun w => decide (numericShortKey w = b1923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1923 : (mixedCheck b1923 || distinguishes numericPairs b1923) = true := by
  rw [show mixedCheck b1923 = true from (numericMixedCheck_eq b1923).symm.trans (by decide +kernel : numericMixedCheck b1923 = true), Bool.true_or]

private theorem pass1923 : (mixedCheck b1923 || distinguishes numericPairs b1923 || distinguishes (singletonReturnSignature [32]) b1923) = true := by
  rw [baseline1923, Bool.true_or]

def b1924 : Bucket := ([2401, 352, 1001], [[5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1924 : b1924.2.all (fun w => decide (numericShortKey w = b1924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1924 : (mixedCheck b1924 || distinguishes numericPairs b1924) = true := by
  rw [show mixedCheck b1924 = true from (numericMixedCheck_eq b1924).symm.trans (by decide +kernel : numericMixedCheck b1924 = true), Bool.true_or]

private theorem pass1924 : (mixedCheck b1924 || distinguishes numericPairs b1924 || distinguishes (singletonReturnSignature [32]) b1924) = true := by
  rw [baseline1924, Bool.true_or]

def b1925 : Bucket := ([2402, 354, 1110], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1925 : b1925.2.all (fun w => decide (numericShortKey w = b1925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1925 : (mixedCheck b1925 || distinguishes numericPairs b1925) = true := by
  rw [show mixedCheck b1925 = true from (numericMixedCheck_eq b1925).symm.trans (by decide +kernel : numericMixedCheck b1925 = true), Bool.true_or]

private theorem pass1925 : (mixedCheck b1925 || distinguishes numericPairs b1925 || distinguishes (singletonReturnSignature [32]) b1925) = true := by
  rw [baseline1925, Bool.true_or]

def b1926 : Bucket := ([2403, 310, 855], [[6, 6, 5, 5, 5, 4, 3, 3]])

private theorem hs1926 : b1926.2.all (fun w => decide (numericShortKey w = b1926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1926 : (mixedCheck b1926 || distinguishes numericPairs b1926) = true := by
  rw [show mixedCheck b1926 = true from (numericMixedCheck_eq b1926).symm.trans (by decide +kernel : numericMixedCheck b1926 = true), Bool.true_or]

private theorem pass1926 : (mixedCheck b1926 || distinguishes numericPairs b1926 || distinguishes (singletonReturnSignature [32]) b1926) = true := by
  rw [baseline1926, Bool.true_or]

def b1927 : Bucket := ([2403, 315, 893], [[5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1927 : b1927.2.all (fun w => decide (numericShortKey w = b1927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1927 : (mixedCheck b1927 || distinguishes numericPairs b1927) = true := by
  rw [show mixedCheck b1927 = true from (numericMixedCheck_eq b1927).symm.trans (by decide +kernel : numericMixedCheck b1927 = true), Bool.true_or]

private theorem pass1927 : (mixedCheck b1927 || distinguishes numericPairs b1927 || distinguishes (singletonReturnSignature [32]) b1927) = true := by
  rw [baseline1927, Bool.true_or]

def b1928 : Bucket := ([2403, 355, 1115], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1928 : b1928.2.all (fun w => decide (numericShortKey w = b1928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1928 : (mixedCheck b1928 || distinguishes numericPairs b1928) = true := by
  rw [show mixedCheck b1928 = true from (numericMixedCheck_eq b1928).symm.trans (by decide +kernel : numericMixedCheck b1928 = true), Bool.true_or]

private theorem pass1928 : (mixedCheck b1928 || distinguishes numericPairs b1928 || distinguishes (singletonReturnSignature [32]) b1928) = true := by
  rw [baseline1928, Bool.true_or]

def b1929 : Bucket := ([2404, 365, 1092], [[10, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1929 : b1929.2.all (fun w => decide (numericShortKey w = b1929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1929 : (mixedCheck b1929 || distinguishes numericPairs b1929) = true := by
  rw [show mixedCheck b1929 = true from (numericMixedCheck_eq b1929).symm.trans (by decide +kernel : numericMixedCheck b1929 = true), Bool.true_or]

private theorem pass1929 : (mixedCheck b1929 || distinguishes numericPairs b1929 || distinguishes (singletonReturnSignature [32]) b1929) = true := by
  rw [baseline1929, Bool.true_or]

def b1930 : Bucket := ([2405, 368, 1114], [[9, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1930 : b1930.2.all (fun w => decide (numericShortKey w = b1930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1930 : (mixedCheck b1930 || distinguishes numericPairs b1930) = true := by
  rw [show mixedCheck b1930 = true from (numericMixedCheck_eq b1930).symm.trans (by decide +kernel : numericMixedCheck b1930 = true), Bool.true_or]

private theorem pass1930 : (mixedCheck b1930 || distinguishes numericPairs b1930 || distinguishes (singletonReturnSignature [32]) b1930) = true := by
  rw [baseline1930, Bool.true_or]

def b1931 : Bucket := ([2405, 381, 1194], [[12, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1931 : b1931.2.all (fun w => decide (numericShortKey w = b1931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1931 : (mixedCheck b1931 || distinguishes numericPairs b1931) = true := by
  rw [show mixedCheck b1931 = true from (numericMixedCheck_eq b1931).symm.trans (by decide +kernel : numericMixedCheck b1931 = true), Bool.true_or]

private theorem pass1931 : (mixedCheck b1931 || distinguishes numericPairs b1931 || distinguishes (singletonReturnSignature [32]) b1931) = true := by
  rw [baseline1931, Bool.true_or]

def b1932 : Bucket := ([2405, 387, 1200], [[13, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1932 : b1932.2.all (fun w => decide (numericShortKey w = b1932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1932 : (mixedCheck b1932 || distinguishes numericPairs b1932) = true := by
  rw [show mixedCheck b1932 = true from (numericMixedCheck_eq b1932).symm.trans (by decide +kernel : numericMixedCheck b1932 = true), Bool.true_or]

private theorem pass1932 : (mixedCheck b1932 || distinguishes numericPairs b1932 || distinguishes (singletonReturnSignature [32]) b1932) = true := by
  rw [baseline1932, Bool.true_or]

def b1933 : Bucket := ([2408, 365, 1010], [[8, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1933 : b1933.2.all (fun w => decide (numericShortKey w = b1933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1933 : (mixedCheck b1933 || distinguishes numericPairs b1933) = true := by
  rw [show mixedCheck b1933 = true from (numericMixedCheck_eq b1933).symm.trans (by decide +kernel : numericMixedCheck b1933 = true), Bool.true_or]

private theorem pass1933 : (mixedCheck b1933 || distinguishes numericPairs b1933 || distinguishes (singletonReturnSignature [32]) b1933) = true := by
  rw [baseline1933, Bool.true_or]

def b1934 : Bucket := ([2410, 364, 1090], [[9, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1934 : b1934.2.all (fun w => decide (numericShortKey w = b1934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1934 : (mixedCheck b1934 || distinguishes numericPairs b1934) = true := by
  rw [show mixedCheck b1934 = true from (numericMixedCheck_eq b1934).symm.trans (by decide +kernel : numericMixedCheck b1934 = true), Bool.true_or]

private theorem pass1934 : (mixedCheck b1934 || distinguishes numericPairs b1934 || distinguishes (singletonReturnSignature [32]) b1934) = true := by
  rw [baseline1934, Bool.true_or]

def b1935 : Bucket := ([2411, 326, 957], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1935 : b1935.2.all (fun w => decide (numericShortKey w = b1935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1935 : (mixedCheck b1935 || distinguishes numericPairs b1935) = true := by
  rw [show mixedCheck b1935 = true from (numericMixedCheck_eq b1935).symm.trans (by decide +kernel : numericMixedCheck b1935 = true), Bool.true_or]

private theorem pass1935 : (mixedCheck b1935 || distinguishes numericPairs b1935 || distinguishes (singletonReturnSignature [32]) b1935) = true := by
  rw [baseline1935, Bool.true_or]

def b1936 : Bucket := ([2411, 353, 1004], [[5, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1936 : b1936.2.all (fun w => decide (numericShortKey w = b1936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1936 : (mixedCheck b1936 || distinguishes numericPairs b1936) = true := by
  rw [show mixedCheck b1936 = true from (numericMixedCheck_eq b1936).symm.trans (by decide +kernel : numericMixedCheck b1936 = true), Bool.true_or]

private theorem pass1936 : (mixedCheck b1936 || distinguishes numericPairs b1936 || distinguishes (singletonReturnSignature [32]) b1936) = true := by
  rw [baseline1936, Bool.true_or]

def b1937 : Bucket := ([2412, 378, 1151], [[10, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1937 : b1937.2.all (fun w => decide (numericShortKey w = b1937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1937 : (mixedCheck b1937 || distinguishes numericPairs b1937) = true := by
  rw [show mixedCheck b1937 = true from (numericMixedCheck_eq b1937).symm.trans (by decide +kernel : numericMixedCheck b1937 = true), Bool.true_or]

private theorem pass1937 : (mixedCheck b1937 || distinguishes numericPairs b1937 || distinguishes (singletonReturnSignature [32]) b1937) = true := by
  rw [baseline1937, Bool.true_or]

def b1938 : Bucket := ([2414, 313, 871], [[6, 6, 6, 6, 5, 4, 2, 2]])

private theorem hs1938 : b1938.2.all (fun w => decide (numericShortKey w = b1938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1938 : (mixedCheck b1938 || distinguishes numericPairs b1938) = true := by
  rw [show mixedCheck b1938 = true from (numericMixedCheck_eq b1938).symm.trans (by decide +kernel : numericMixedCheck b1938 = true), Bool.true_or]

private theorem pass1938 : (mixedCheck b1938 || distinguishes numericPairs b1938 || distinguishes (singletonReturnSignature [32]) b1938) = true := by
  rw [baseline1938, Bool.true_or]

def b1939 : Bucket := ([2414, 317, 867], [[6, 6, 6, 6, 4, 3, 3, 3]])

private theorem hs1939 : b1939.2.all (fun w => decide (numericShortKey w = b1939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1939 : (mixedCheck b1939 || distinguishes numericPairs b1939) = true := by
  rw [show mixedCheck b1939 = true from (numericMixedCheck_eq b1939).symm.trans (by decide +kernel : numericMixedCheck b1939 = true), Bool.true_or]

private theorem pass1939 : (mixedCheck b1939 || distinguishes numericPairs b1939 || distinguishes (singletonReturnSignature [32]) b1939) = true := by
  rw [baseline1939, Bool.true_or]

def b1940 : Bucket := ([2414, 340, 966], [[6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1940 : b1940.2.all (fun w => decide (numericShortKey w = b1940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1940 : (mixedCheck b1940 || distinguishes numericPairs b1940) = true := by
  rw [show mixedCheck b1940 = true from (numericMixedCheck_eq b1940).symm.trans (by decide +kernel : numericMixedCheck b1940 = true), Bool.true_or]

private theorem pass1940 : (mixedCheck b1940 || distinguishes numericPairs b1940 || distinguishes (singletonReturnSignature [32]) b1940) = true := by
  rw [baseline1940, Bool.true_or]

def b1941 : Bucket := ([2415, 315, 894], [[5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1941 : b1941.2.all (fun w => decide (numericShortKey w = b1941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1941 : (mixedCheck b1941 || distinguishes numericPairs b1941) = true := by
  rw [show mixedCheck b1941 = true from (numericMixedCheck_eq b1941).symm.trans (by decide +kernel : numericMixedCheck b1941 = true), Bool.true_or]

private theorem pass1941 : (mixedCheck b1941 || distinguishes numericPairs b1941 || distinguishes (singletonReturnSignature [32]) b1941) = true := by
  rw [baseline1941, Bool.true_or]

def b1942 : Bucket := ([2415, 342, 955], [[5, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1942 : b1942.2.all (fun w => decide (numericShortKey w = b1942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1942 : (mixedCheck b1942 || distinguishes numericPairs b1942) = true := by
  rw [show mixedCheck b1942 = true from (numericMixedCheck_eq b1942).symm.trans (by decide +kernel : numericMixedCheck b1942 = true), Bool.true_or]

private theorem pass1942 : (mixedCheck b1942 || distinguishes numericPairs b1942 || distinguishes (singletonReturnSignature [32]) b1942) = true := by
  rw [baseline1942, Bool.true_or]

def b1943 : Bucket := ([2416, 315, 855], [[7, 7, 7, 4, 4, 4, 4], [7, 7, 7, 7, 3, 3, 3]])

private theorem hs1943 : b1943.2.all (fun w => decide (numericShortKey w = b1943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1943 : (mixedCheck b1943 || distinguishes numericPairs b1943) = true := by
  rw [show mixedCheck b1943 = true from (numericMixedCheck_eq b1943).symm.trans (by decide +kernel : numericMixedCheck b1943 = true), Bool.true_or]

private theorem pass1943 : (mixedCheck b1943 || distinguishes numericPairs b1943 || distinguishes (singletonReturnSignature [32]) b1943) = true := by
  rw [baseline1943, Bool.true_or]

def b1944 : Bucket := ([2416, 320, 898], [[5, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs1944 : b1944.2.all (fun w => decide (numericShortKey w = b1944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1944 : (mixedCheck b1944 || distinguishes numericPairs b1944) = true := by
  rw [show mixedCheck b1944 = true from (numericMixedCheck_eq b1944).symm.trans (by decide +kernel : numericMixedCheck b1944 = true), Bool.true_or]

private theorem pass1944 : (mixedCheck b1944 || distinguishes numericPairs b1944 || distinguishes (singletonReturnSignature [32]) b1944) = true := by
  rw [baseline1944, Bool.true_or]

def b1945 : Bucket := ([2416, 325, 920], [[5, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1945 : b1945.2.all (fun w => decide (numericShortKey w = b1945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1945 : (mixedCheck b1945 || distinguishes numericPairs b1945) = true := by
  rw [show mixedCheck b1945 = true from (numericMixedCheck_eq b1945).symm.trans (by decide +kernel : numericMixedCheck b1945 = true), Bool.true_or]

private theorem pass1945 : (mixedCheck b1945 || distinguishes numericPairs b1945 || distinguishes (singletonReturnSignature [32]) b1945) = true := by
  rw [baseline1945, Bool.true_or]

def b1946 : Bucket := ([2416, 340, 970], [[5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1946 : b1946.2.all (fun w => decide (numericShortKey w = b1946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1946 : (mixedCheck b1946 || distinguishes numericPairs b1946) = true := by
  rw [show mixedCheck b1946 = true from (numericMixedCheck_eq b1946).symm.trans (by decide +kernel : numericMixedCheck b1946 = true), Bool.true_or]

private theorem pass1946 : (mixedCheck b1946 || distinguishes numericPairs b1946 || distinguishes (singletonReturnSignature [32]) b1946) = true := by
  rw [baseline1946, Bool.true_or]

def b1947 : Bucket := ([2418, 352, 1113], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1947 : b1947.2.all (fun w => decide (numericShortKey w = b1947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1947 : (mixedCheck b1947 || distinguishes numericPairs b1947) = true := by
  rw [show mixedCheck b1947 = true from (numericMixedCheck_eq b1947).symm.trans (by decide +kernel : numericMixedCheck b1947 = true), Bool.true_or]

private theorem pass1947 : (mixedCheck b1947 || distinguishes numericPairs b1947 || distinguishes (singletonReturnSignature [32]) b1947) = true := by
  rw [baseline1947, Bool.true_or]

def b1948 : Bucket := ([2419, 311, 893], [[5, 5, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs1948 : b1948.2.all (fun w => decide (numericShortKey w = b1948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1948 : (mixedCheck b1948 || distinguishes numericPairs b1948) = true := by
  rw [show mixedCheck b1948 = true from (numericMixedCheck_eq b1948).symm.trans (by decide +kernel : numericMixedCheck b1948 = true), Bool.true_or]

private theorem pass1948 : (mixedCheck b1948 || distinguishes numericPairs b1948 || distinguishes (singletonReturnSignature [32]) b1948) = true := by
  rw [baseline1948, Bool.true_or]

def b1949 : Bucket := ([2419, 356, 1040], [[7, 7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1949 : b1949.2.all (fun w => decide (numericShortKey w = b1949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1949 : (mixedCheck b1949 || distinguishes numericPairs b1949) = true := by
  rw [show mixedCheck b1949 = true from (numericMixedCheck_eq b1949).symm.trans (by decide +kernel : numericMixedCheck b1949 = true), Bool.true_or]

private theorem pass1949 : (mixedCheck b1949 || distinguishes numericPairs b1949 || distinguishes (singletonReturnSignature [32]) b1949) = true := by
  rw [baseline1949, Bool.true_or]

def b1950 : Bucket := ([2419, 361, 1075], [[9, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1950 : b1950.2.all (fun w => decide (numericShortKey w = b1950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1950 : (mixedCheck b1950 || distinguishes numericPairs b1950) = true := by
  rw [show mixedCheck b1950 = true from (numericMixedCheck_eq b1950).symm.trans (by decide +kernel : numericMixedCheck b1950 = true), Bool.true_or]

private theorem pass1950 : (mixedCheck b1950 || distinguishes numericPairs b1950 || distinguishes (singletonReturnSignature [32]) b1950) = true := by
  rw [baseline1950, Bool.true_or]

def b1951 : Bucket := ([2419, 361, 1096], [[8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1951 : b1951.2.all (fun w => decide (numericShortKey w = b1951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1951 : (mixedCheck b1951 || distinguishes numericPairs b1951) = true := by
  rw [show mixedCheck b1951 = true from (numericMixedCheck_eq b1951).symm.trans (by decide +kernel : numericMixedCheck b1951 = true), Bool.true_or]

private theorem pass1951 : (mixedCheck b1951 || distinguishes numericPairs b1951 || distinguishes (singletonReturnSignature [32]) b1951) = true := by
  rw [baseline1951, Bool.true_or]

def b1952 : Bucket := ([2420, 315, 905], [[5, 5, 5, 4, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs1952 : b1952.2.all (fun w => decide (numericShortKey w = b1952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1952 : (mixedCheck b1952 || distinguishes numericPairs b1952) = true := by
  rw [show mixedCheck b1952 = true from (numericMixedCheck_eq b1952).symm.trans (by decide +kernel : numericMixedCheck b1952 = true), Bool.true_or]

private theorem pass1952 : (mixedCheck b1952 || distinguishes numericPairs b1952 || distinguishes (singletonReturnSignature [32]) b1952) = true := by
  rw [baseline1952, Bool.true_or]

def b1953 : Bucket := ([2420, 357, 1125], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1953 : b1953.2.all (fun w => decide (numericShortKey w = b1953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1953 : (mixedCheck b1953 || distinguishes numericPairs b1953) = true := by
  rw [show mixedCheck b1953 = true from (numericMixedCheck_eq b1953).symm.trans (by decide +kernel : numericMixedCheck b1953 = true), Bool.true_or]

private theorem pass1953 : (mixedCheck b1953 || distinguishes numericPairs b1953 || distinguishes (singletonReturnSignature [32]) b1953) = true := by
  rw [baseline1953, Bool.true_or]

def b1954 : Bucket := ([2421, 356, 1127], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1954 : b1954.2.all (fun w => decide (numericShortKey w = b1954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1954 : (mixedCheck b1954 || distinguishes numericPairs b1954) = true := by
  rw [show mixedCheck b1954 = true from (numericMixedCheck_eq b1954).symm.trans (by decide +kernel : numericMixedCheck b1954 = true), Bool.true_or]

private theorem pass1954 : (mixedCheck b1954 || distinguishes numericPairs b1954 || distinguishes (singletonReturnSignature [32]) b1954) = true := by
  rw [baseline1954, Bool.true_or]

def b1955 : Bucket := ([2422, 369, 1175], [[9, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1955 : b1955.2.all (fun w => decide (numericShortKey w = b1955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1955 : (mixedCheck b1955 || distinguishes numericPairs b1955) = true := by
  rw [show mixedCheck b1955 = true from (numericMixedCheck_eq b1955).symm.trans (by decide +kernel : numericMixedCheck b1955 = true), Bool.true_or]

private theorem pass1955 : (mixedCheck b1955 || distinguishes numericPairs b1955 || distinguishes (singletonReturnSignature [32]) b1955) = true := by
  rw [baseline1955, Bool.true_or]

def b1956 : Bucket := ([2424, 366, 1120], [[12, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1956 : b1956.2.all (fun w => decide (numericShortKey w = b1956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1956 : (mixedCheck b1956 || distinguishes numericPairs b1956) = true := by
  rw [show mixedCheck b1956 = true from (numericMixedCheck_eq b1956).symm.trans (by decide +kernel : numericMixedCheck b1956 = true), Bool.true_or]

private theorem pass1956 : (mixedCheck b1956 || distinguishes numericPairs b1956 || distinguishes (singletonReturnSignature [32]) b1956) = true := by
  rw [baseline1956, Bool.true_or]

def b1957 : Bucket := ([2425, 341, 1066], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1957 : b1957.2.all (fun w => decide (numericShortKey w = b1957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1957 : (mixedCheck b1957 || distinguishes numericPairs b1957) = true := by
  rw [show mixedCheck b1957 = true from (numericMixedCheck_eq b1957).symm.trans (by decide +kernel : numericMixedCheck b1957 = true), Bool.true_or]

private theorem pass1957 : (mixedCheck b1957 || distinguishes numericPairs b1957 || distinguishes (singletonReturnSignature [32]) b1957) = true := by
  rw [baseline1957, Bool.true_or]

def b1958 : Bucket := ([2425, 351, 1084], [[10, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1958 : b1958.2.all (fun w => decide (numericShortKey w = b1958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1958 : (mixedCheck b1958 || distinguishes numericPairs b1958) = true := by
  rw [show mixedCheck b1958 = true from (numericMixedCheck_eq b1958).symm.trans (by decide +kernel : numericMixedCheck b1958 = true), Bool.true_or]

private theorem pass1958 : (mixedCheck b1958 || distinguishes numericPairs b1958 || distinguishes (singletonReturnSignature [32]) b1958) = true := by
  rw [baseline1958, Bool.true_or]

def b1959 : Bucket := ([2426, 342, 1070], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1959 : b1959.2.all (fun w => decide (numericShortKey w = b1959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1959 : (mixedCheck b1959 || distinguishes numericPairs b1959) = true := by
  rw [show mixedCheck b1959 = true from (numericMixedCheck_eq b1959).symm.trans (by decide +kernel : numericMixedCheck b1959 = true), Bool.true_or]

private theorem pass1959 : (mixedCheck b1959 || distinguishes numericPairs b1959 || distinguishes (singletonReturnSignature [32]) b1959) = true := by
  rw [baseline1959, Bool.true_or]

def b1960 : Bucket := ([2426, 381, 1152], [[13, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1960 : b1960.2.all (fun w => decide (numericShortKey w = b1960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1960 : (mixedCheck b1960 || distinguishes numericPairs b1960) = true := by
  rw [show mixedCheck b1960 = true from (numericMixedCheck_eq b1960).symm.trans (by decide +kernel : numericMixedCheck b1960 = true), Bool.true_or]

private theorem pass1960 : (mixedCheck b1960 || distinguishes numericPairs b1960 || distinguishes (singletonReturnSignature [32]) b1960) = true := by
  rw [baseline1960, Bool.true_or]

def b1961 : Bucket := ([2427, 360, 1028], [[7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1961 : b1961.2.all (fun w => decide (numericShortKey w = b1961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1961 : (mixedCheck b1961 || distinguishes numericPairs b1961) = true := by
  rw [show mixedCheck b1961 = true from (numericMixedCheck_eq b1961).symm.trans (by decide +kernel : numericMixedCheck b1961 = true), Bool.true_or]

private theorem pass1961 : (mixedCheck b1961 || distinguishes numericPairs b1961 || distinguishes (singletonReturnSignature [32]) b1961) = true := by
  rw [baseline1961, Bool.true_or]

def b1962 : Bucket := ([2428, 303, 834], [[7, 6, 6, 5, 5, 5, 3], [7, 7, 7, 6, 6, 3, 1]])

private theorem hs1962 : b1962.2.all (fun w => decide (numericShortKey w = b1962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1962 : (mixedCheck b1962 || distinguishes numericPairs b1962) = true := by
  rw [show mixedCheck b1962 = true from (numericMixedCheck_eq b1962).symm.trans (by decide +kernel : numericMixedCheck b1962 = true), Bool.true_or]

private theorem pass1962 : (mixedCheck b1962 || distinguishes numericPairs b1962 || distinguishes (singletonReturnSignature [32]) b1962) = true := by
  rw [baseline1962, Bool.true_or]

def b1963 : Bucket := ([2428, 331, 981], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1963 : b1963.2.all (fun w => decide (numericShortKey w = b1963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1963 : (mixedCheck b1963 || distinguishes numericPairs b1963) = true := by
  rw [show mixedCheck b1963 = true from (numericMixedCheck_eq b1963).symm.trans (by decide +kernel : numericMixedCheck b1963 = true), Bool.true_or]

private theorem pass1963 : (mixedCheck b1963 || distinguishes numericPairs b1963 || distinguishes (singletonReturnSignature [32]) b1963) = true := by
  rw [baseline1963, Bool.true_or]

def b1964 : Bucket := ([2429, 351, 988], [[5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1964 : b1964.2.all (fun w => decide (numericShortKey w = b1964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1964 : (mixedCheck b1964 || distinguishes numericPairs b1964) = true := by
  rw [show mixedCheck b1964 = true from (numericMixedCheck_eq b1964).symm.trans (by decide +kernel : numericMixedCheck b1964 = true), Bool.true_or]

private theorem pass1964 : (mixedCheck b1964 || distinguishes numericPairs b1964 || distinguishes (singletonReturnSignature [32]) b1964) = true := by
  rw [baseline1964, Bool.true_or]

def b1965 : Bucket := ([2430, 305, 835], [[7, 6, 6, 5, 5, 4, 4], [7, 7, 7, 7, 5, 3, 1]])

private theorem hs1965 : b1965.2.all (fun w => decide (numericShortKey w = b1965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1965 : (mixedCheck b1965 || distinguishes numericPairs b1965) = true := by
  rw [show mixedCheck b1965 = true from (numericMixedCheck_eq b1965).symm.trans (by decide +kernel : numericMixedCheck b1965 = true), Bool.true_or]

private theorem pass1965 : (mixedCheck b1965 || distinguishes numericPairs b1965 || distinguishes (singletonReturnSignature [32]) b1965) = true := by
  rw [baseline1965, Bool.true_or]

def b1966 : Bucket := ([2430, 341, 984], [[5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1966 : b1966.2.all (fun w => decide (numericShortKey w = b1966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1966 : (mixedCheck b1966 || distinguishes numericPairs b1966) = true := by
  rw [show mixedCheck b1966 = true from (numericMixedCheck_eq b1966).symm.trans (by decide +kernel : numericMixedCheck b1966 = true), Bool.true_or]

private theorem pass1966 : (mixedCheck b1966 || distinguishes numericPairs b1966 || distinguishes (singletonReturnSignature [32]) b1966) = true := by
  rw [baseline1966, Bool.true_or]

def b1967 : Bucket := ([2430, 373, 1163], [[11, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1967 : b1967.2.all (fun w => decide (numericShortKey w = b1967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1967 : (mixedCheck b1967 || distinguishes numericPairs b1967) = true := by
  rw [show mixedCheck b1967 = true from (numericMixedCheck_eq b1967).symm.trans (by decide +kernel : numericMixedCheck b1967 = true), Bool.true_or]

private theorem pass1967 : (mixedCheck b1967 || distinguishes numericPairs b1967 || distinguishes (singletonReturnSignature [32]) b1967) = true := by
  rw [baseline1967, Bool.true_or]

def b1968 : Bucket := ([2430, 382, 1142], [[11, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1968 : b1968.2.all (fun w => decide (numericShortKey w = b1968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1968 : (mixedCheck b1968 || distinguishes numericPairs b1968) = true := by
  rw [show mixedCheck b1968 = true from (numericMixedCheck_eq b1968).symm.trans (by decide +kernel : numericMixedCheck b1968 = true), Bool.true_or]

private theorem pass1968 : (mixedCheck b1968 || distinguishes numericPairs b1968 || distinguishes (singletonReturnSignature [32]) b1968) = true := by
  rw [baseline1968, Bool.true_or]

def b1969 : Bucket := ([2431, 366, 1109], [[10, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1969 : b1969.2.all (fun w => decide (numericShortKey w = b1969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1969 : (mixedCheck b1969 || distinguishes numericPairs b1969) = true := by
  rw [show mixedCheck b1969 = true from (numericMixedCheck_eq b1969).symm.trans (by decide +kernel : numericMixedCheck b1969 = true), Bool.true_or]

private theorem pass1969 : (mixedCheck b1969 || distinguishes numericPairs b1969 || distinguishes (singletonReturnSignature [32]) b1969) = true := by
  rw [baseline1969, Bool.true_or]

def b1970 : Bucket := ([2432, 307, 855], [[7, 7, 5, 5, 5, 5, 3], [7, 7, 7, 6, 6, 2, 2]])

private theorem hs1970 : b1970.2.all (fun w => decide (numericShortKey w = b1970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1970 : (mixedCheck b1970 || distinguishes numericPairs b1970) = true := by
  rw [show mixedCheck b1970 = true from (numericMixedCheck_eq b1970).symm.trans (by decide +kernel : numericMixedCheck b1970 = true), Bool.true_or]

private theorem pass1970 : (mixedCheck b1970 || distinguishes numericPairs b1970 || distinguishes (singletonReturnSignature [32]) b1970) = true := by
  rw [baseline1970, Bool.true_or]

def b1971 : Bucket := ([2432, 363, 1092], [[9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1971 : b1971.2.all (fun w => decide (numericShortKey w = b1971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1971 : (mixedCheck b1971 || distinguishes numericPairs b1971) = true := by
  rw [show mixedCheck b1971 = true from (numericMixedCheck_eq b1971).symm.trans (by decide +kernel : numericMixedCheck b1971 = true), Bool.true_or]

private theorem pass1971 : (mixedCheck b1971 || distinguishes numericPairs b1971 || distinguishes (singletonReturnSignature [32]) b1971) = true := by
  rw [baseline1971, Bool.true_or]

def b1972 : Bucket := ([2433, 352, 1003], [[8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1972 : b1972.2.all (fun w => decide (numericShortKey w = b1972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1972 : (mixedCheck b1972 || distinguishes numericPairs b1972) = true := by
  rw [show mixedCheck b1972 = true from (numericMixedCheck_eq b1972).symm.trans (by decide +kernel : numericMixedCheck b1972 = true), Bool.true_or]

private theorem pass1972 : (mixedCheck b1972 || distinguishes numericPairs b1972 || distinguishes (singletonReturnSignature [32]) b1972) = true := by
  rw [baseline1972, Bool.true_or]

def b1973 : Bucket := ([2435, 326, 967], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1973 : b1973.2.all (fun w => decide (numericShortKey w = b1973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1973 : (mixedCheck b1973 || distinguishes numericPairs b1973) = true := by
  rw [show mixedCheck b1973 = true from (numericMixedCheck_eq b1973).symm.trans (by decide +kernel : numericMixedCheck b1973 = true), Bool.true_or]

private theorem pass1973 : (mixedCheck b1973 || distinguishes numericPairs b1973 || distinguishes (singletonReturnSignature [32]) b1973) = true := by
  rw [baseline1973, Bool.true_or]

def b1974 : Bucket := ([2435, 346, 1000], [[5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1974 : b1974.2.all (fun w => decide (numericShortKey w = b1974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1974 : (mixedCheck b1974 || distinguishes numericPairs b1974) = true := by
  rw [show mixedCheck b1974 = true from (numericMixedCheck_eq b1974).symm.trans (by decide +kernel : numericMixedCheck b1974 = true), Bool.true_or]

private theorem pass1974 : (mixedCheck b1974 || distinguishes numericPairs b1974 || distinguishes (singletonReturnSignature [32]) b1974) = true := by
  rw [baseline1974, Bool.true_or]

def b1975 : Bucket := ([2436, 309, 857], [[7, 7, 5, 5, 5, 4, 4], [7, 7, 7, 7, 5, 2, 2]])

private theorem hs1975 : b1975.2.all (fun w => decide (numericShortKey w = b1975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1975 : (mixedCheck b1975 || distinguishes numericPairs b1975) = true := by
  rw [show mixedCheck b1975 = true from (numericMixedCheck_eq b1975).symm.trans (by decide +kernel : numericMixedCheck b1975 = true), Bool.true_or]

private theorem pass1975 : (mixedCheck b1975 || distinguishes numericPairs b1975 || distinguishes (singletonReturnSignature [32]) b1975) = true := by
  rw [baseline1975, Bool.true_or]

def b1976 : Bucket := ([2436, 322, 920], [[5, 5, 5, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs1976 : b1976.2.all (fun w => decide (numericShortKey w = b1976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1976 : (mixedCheck b1976 || distinguishes numericPairs b1976) = true := by
  rw [show mixedCheck b1976 = true from (numericMixedCheck_eq b1976).symm.trans (by decide +kernel : numericMixedCheck b1976 = true), Bool.true_or]

private theorem pass1976 : (mixedCheck b1976 || distinguishes numericPairs b1976 || distinguishes (singletonReturnSignature [32]) b1976) = true := by
  rw [baseline1976, Bool.true_or]

def b1977 : Bucket := ([2437, 317, 918], [[6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs1977 : b1977.2.all (fun w => decide (numericShortKey w = b1977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1977 : (mixedCheck b1977 || distinguishes numericPairs b1977) = true := by
  rw [show mixedCheck b1977 = true from (numericMixedCheck_eq b1977).symm.trans (by decide +kernel : numericMixedCheck b1977 = true), Bool.true_or]

private theorem pass1977 : (mixedCheck b1977 || distinguishes numericPairs b1977 || distinguishes (singletonReturnSignature [32]) b1977) = true := by
  rw [baseline1977, Bool.true_or]

def b1978 : Bucket := ([2438, 344, 980], [[5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1978 : b1978.2.all (fun w => decide (numericShortKey w = b1978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1978 : (mixedCheck b1978 || distinguishes numericPairs b1978) = true := by
  rw [show mixedCheck b1978 = true from (numericMixedCheck_eq b1978).symm.trans (by decide +kernel : numericMixedCheck b1978 = true), Bool.true_or]

private theorem pass1978 : (mixedCheck b1978 || distinguishes numericPairs b1978 || distinguishes (singletonReturnSignature [32]) b1978) = true := by
  rw [baseline1978, Bool.true_or]

def b1979 : Bucket := ([2439, 316, 876], [[6, 6, 6, 5, 5, 3, 3, 3]])

private theorem hs1979 : b1979.2.all (fun w => decide (numericShortKey w = b1979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1979 : (mixedCheck b1979 || distinguishes numericPairs b1979) = true := by
  rw [show mixedCheck b1979 = true from (numericMixedCheck_eq b1979).symm.trans (by decide +kernel : numericMixedCheck b1979 = true), Bool.true_or]

private theorem pass1979 : (mixedCheck b1979 || distinguishes numericPairs b1979 || distinguishes (singletonReturnSignature [32]) b1979) = true := by
  rw [baseline1979, Bool.true_or]

def b1980 : Bucket := ([2439, 355, 1126], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1980 : b1980.2.all (fun w => decide (numericShortKey w = b1980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1980 : (mixedCheck b1980 || distinguishes numericPairs b1980) = true := by
  rw [show mixedCheck b1980 = true from (numericMixedCheck_eq b1980).symm.trans (by decide +kernel : numericMixedCheck b1980 = true), Bool.true_or]

private theorem pass1980 : (mixedCheck b1980 || distinguishes numericPairs b1980 || distinguishes (singletonReturnSignature [32]) b1980) = true := by
  rw [baseline1980, Bool.true_or]

def b1981 : Bucket := ([2440, 356, 1111], [[8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1981 : b1981.2.all (fun w => decide (numericShortKey w = b1981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1981 : (mixedCheck b1981 || distinguishes numericPairs b1981) = true := by
  rw [show mixedCheck b1981 = true from (numericMixedCheck_eq b1981).symm.trans (by decide +kernel : numericMixedCheck b1981 = true), Bool.true_or]

private theorem pass1981 : (mixedCheck b1981 || distinguishes numericPairs b1981 || distinguishes (singletonReturnSignature [32]) b1981) = true := by
  rw [baseline1981, Bool.true_or]

def b1982 : Bucket := ([2440, 378, 1144], [[10, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1982 : b1982.2.all (fun w => decide (numericShortKey w = b1982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1982 : (mixedCheck b1982 || distinguishes numericPairs b1982) = true := by
  rw [show mixedCheck b1982 = true from (numericMixedCheck_eq b1982).symm.trans (by decide +kernel : numericMixedCheck b1982 = true), Bool.true_or]

private theorem pass1982 : (mixedCheck b1982 || distinguishes numericPairs b1982 || distinguishes (singletonReturnSignature [32]) b1982) = true := by
  rw [baseline1982, Bool.true_or]

def b1983 : Bucket := ([2440, 382, 1150], [[11, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1983 : b1983.2.all (fun w => decide (numericShortKey w = b1983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1983 : (mixedCheck b1983 || distinguishes numericPairs b1983) = true := by
  rw [show mixedCheck b1983 = true from (numericMixedCheck_eq b1983).symm.trans (by decide +kernel : numericMixedCheck b1983 = true), Bool.true_or]

private theorem pass1983 : (mixedCheck b1983 || distinguishes numericPairs b1983 || distinguishes (singletonReturnSignature [32]) b1983) = true := by
  rw [baseline1983, Bool.true_or]

def b1984 : Bucket := ([2442, 301, 843], [[6, 6, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs1984 : b1984.2.all (fun w => decide (numericShortKey w = b1984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1984 : (mixedCheck b1984 || distinguishes numericPairs b1984) = true := by
  rw [show mixedCheck b1984 = true from (numericMixedCheck_eq b1984).symm.trans (by decide +kernel : numericMixedCheck b1984 = true), Bool.true_or]

private theorem pass1984 : (mixedCheck b1984 || distinguishes numericPairs b1984 || distinguishes (singletonReturnSignature [32]) b1984) = true := by
  rw [baseline1984, Bool.true_or]

def b1985 : Bucket := ([2442, 346, 1092], [[9, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs1985 : b1985.2.all (fun w => decide (numericShortKey w = b1985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1985 : (mixedCheck b1985 || distinguishes numericPairs b1985) = true := by
  rw [show mixedCheck b1985 = true from (numericMixedCheck_eq b1985).symm.trans (by decide +kernel : numericMixedCheck b1985 = true), Bool.true_or]

private theorem pass1985 : (mixedCheck b1985 || distinguishes numericPairs b1985 || distinguishes (singletonReturnSignature [32]) b1985) = true := by
  rw [baseline1985, Bool.true_or]

def b1986 : Bucket := ([2442, 347, 975], [[5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1986 : b1986.2.all (fun w => decide (numericShortKey w = b1986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1986 : (mixedCheck b1986 || distinguishes numericPairs b1986) = true := by
  rw [show mixedCheck b1986 = true from (numericMixedCheck_eq b1986).symm.trans (by decide +kernel : numericMixedCheck b1986 = true), Bool.true_or]

private theorem pass1986 : (mixedCheck b1986 || distinguishes numericPairs b1986 || distinguishes (singletonReturnSignature [32]) b1986) = true := by
  rw [baseline1986, Bool.true_or]

def b1987 : Bucket := ([2442, 376, 1137], [[12, 11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1987 : b1987.2.all (fun w => decide (numericShortKey w = b1987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1987 : (mixedCheck b1987 || distinguishes numericPairs b1987) = true := by
  rw [show mixedCheck b1987 = true from (numericMixedCheck_eq b1987).symm.trans (by decide +kernel : numericMixedCheck b1987 = true), Bool.true_or]

private theorem pass1987 : (mixedCheck b1987 || distinguishes numericPairs b1987 || distinguishes (singletonReturnSignature [32]) b1987) = true := by
  rw [baseline1987, Bool.true_or]

def b1988 : Bucket := ([2444, 331, 964], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1988 : b1988.2.all (fun w => decide (numericShortKey w = b1988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1988 : (mixedCheck b1988 || distinguishes numericPairs b1988) = true := by
  rw [show mixedCheck b1988 = true from (numericMixedCheck_eq b1988).symm.trans (by decide +kernel : numericMixedCheck b1988 = true), Bool.true_or]

private theorem pass1988 : (mixedCheck b1988 || distinguishes numericPairs b1988 || distinguishes (singletonReturnSignature [32]) b1988) = true := by
  rw [baseline1988, Bool.true_or]

def b1989 : Bucket := ([2444, 342, 972], [[5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1989 : b1989.2.all (fun w => decide (numericShortKey w = b1989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1989 : (mixedCheck b1989 || distinguishes numericPairs b1989) = true := by
  rw [show mixedCheck b1989 = true from (numericMixedCheck_eq b1989).symm.trans (by decide +kernel : numericMixedCheck b1989 = true), Bool.true_or]

private theorem pass1989 : (mixedCheck b1989 || distinguishes numericPairs b1989 || distinguishes (singletonReturnSignature [32]) b1989) = true := by
  rw [baseline1989, Bool.true_or]

def b1990 : Bucket := ([2445, 313, 891], [[5, 5, 4, 4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs1990 : b1990.2.all (fun w => decide (numericShortKey w = b1990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1990 : (mixedCheck b1990 || distinguishes numericPairs b1990) = true := by
  rw [show mixedCheck b1990 = true from (numericMixedCheck_eq b1990).symm.trans (by decide +kernel : numericMixedCheck b1990 = true), Bool.true_or]

private theorem pass1990 : (mixedCheck b1990 || distinguishes numericPairs b1990 || distinguishes (singletonReturnSignature [32]) b1990) = true := by
  rw [baseline1990, Bool.true_or]

def b1991 : Bucket := ([2445, 343, 1084], [[8, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1991 : b1991.2.all (fun w => decide (numericShortKey w = b1991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1991 : (mixedCheck b1991 || distinguishes numericPairs b1991) = true := by
  rw [show mixedCheck b1991 = true from (numericMixedCheck_eq b1991).symm.trans (by decide +kernel : numericMixedCheck b1991 = true), Bool.true_or]

private theorem pass1991 : (mixedCheck b1991 || distinguishes numericPairs b1991 || distinguishes (singletonReturnSignature [32]) b1991) = true := by
  rw [baseline1991, Bool.true_or]

def b1992 : Bucket := ([2445, 380, 1127], [[11, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1992 : b1992.2.all (fun w => decide (numericShortKey w = b1992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1992 : (mixedCheck b1992 || distinguishes numericPairs b1992) = true := by
  rw [show mixedCheck b1992 = true from (numericMixedCheck_eq b1992).symm.trans (by decide +kernel : numericMixedCheck b1992 = true), Bool.true_or]

private theorem pass1992 : (mixedCheck b1992 || distinguishes numericPairs b1992 || distinguishes (singletonReturnSignature [32]) b1992) = true := by
  rw [baseline1992, Bool.true_or]

def b1993 : Bucket := ([2448, 312, 889], [[5, 5, 4, 4, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs1993 : b1993.2.all (fun w => decide (numericShortKey w = b1993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1993 : (mixedCheck b1993 || distinguishes numericPairs b1993) = true := by
  rw [show mixedCheck b1993 = true from (numericMixedCheck_eq b1993).symm.trans (by decide +kernel : numericMixedCheck b1993 = true), Bool.true_or]

private theorem pass1993 : (mixedCheck b1993 || distinguishes numericPairs b1993 || distinguishes (singletonReturnSignature [32]) b1993) = true := by
  rw [baseline1993, Bool.true_or]

def b1994 : Bucket := ([2448, 318, 904], [[5, 4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs1994 : b1994.2.all (fun w => decide (numericShortKey w = b1994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1994 : (mixedCheck b1994 || distinguishes numericPairs b1994) = true := by
  rw [show mixedCheck b1994 = true from (numericMixedCheck_eq b1994).symm.trans (by decide +kernel : numericMixedCheck b1994 = true), Bool.true_or]

private theorem pass1994 : (mixedCheck b1994 || distinguishes numericPairs b1994 || distinguishes (singletonReturnSignature [32]) b1994) = true := by
  rw [baseline1994, Bool.true_or]

def b1995 : Bucket := ([2448, 360, 1012], [[8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1995 : b1995.2.all (fun w => decide (numericShortKey w = b1995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1995 : (mixedCheck b1995 || distinguishes numericPairs b1995) = true := by
  rw [show mixedCheck b1995 = true from (numericMixedCheck_eq b1995).symm.trans (by decide +kernel : numericMixedCheck b1995 = true), Bool.true_or]

private theorem pass1995 : (mixedCheck b1995 || distinguishes numericPairs b1995 || distinguishes (singletonReturnSignature [32]) b1995) = true := by
  rw [baseline1995, Bool.true_or]

def b1996 : Bucket := ([2449, 341, 981], [[5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1996 : b1996.2.all (fun w => decide (numericShortKey w = b1996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1996 : (mixedCheck b1996 || distinguishes numericPairs b1996) = true := by
  rw [show mixedCheck b1996 = true from (numericMixedCheck_eq b1996).symm.trans (by decide +kernel : numericMixedCheck b1996 = true), Bool.true_or]

private theorem pass1996 : (mixedCheck b1996 || distinguishes numericPairs b1996 || distinguishes (singletonReturnSignature [32]) b1996) = true := by
  rw [baseline1996, Bool.true_or]

def b1997 : Bucket := ([2449, 367, 1099], [[9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1997 : b1997.2.all (fun w => decide (numericShortKey w = b1997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1997 : (mixedCheck b1997 || distinguishes numericPairs b1997) = true := by
  rw [show mixedCheck b1997 = true from (numericMixedCheck_eq b1997).symm.trans (by decide +kernel : numericMixedCheck b1997 = true), Bool.true_or]

private theorem pass1997 : (mixedCheck b1997 || distinguishes numericPairs b1997 || distinguishes (singletonReturnSignature [32]) b1997) = true := by
  rw [baseline1997, Bool.true_or]

def b1998 : Bucket := ([2450, 346, 1082], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1998 : b1998.2.all (fun w => decide (numericShortKey w = b1998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1998 : (mixedCheck b1998 || distinguishes numericPairs b1998) = true := by
  rw [show mixedCheck b1998 = true from (numericMixedCheck_eq b1998).symm.trans (by decide +kernel : numericMixedCheck b1998 = true), Bool.true_or]

private theorem pass1998 : (mixedCheck b1998 || distinguishes numericPairs b1998 || distinguishes (singletonReturnSignature [32]) b1998) = true := by
  rw [baseline1998, Bool.true_or]

def b1999 : Bucket := ([2451, 325, 944], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1999 : b1999.2.all (fun w => decide (numericShortKey w = b1999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1999 : (mixedCheck b1999 || distinguishes numericPairs b1999) = true := by
  rw [show mixedCheck b1999 = true from (numericMixedCheck_eq b1999).symm.trans (by decide +kernel : numericMixedCheck b1999 = true), Bool.true_or]

private theorem pass1999 : (mixedCheck b1999 || distinguishes numericPairs b1999 || distinguishes (singletonReturnSignature [32]) b1999) = true := by
  rw [baseline1999, Bool.true_or]

def b2000 : Bucket := ([2451, 352, 1030], [[5, 5, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2000 : b2000.2.all (fun w => decide (numericShortKey w = b2000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2000 : (mixedCheck b2000 || distinguishes numericPairs b2000) = true := by
  rw [show mixedCheck b2000 = true from (numericMixedCheck_eq b2000).symm.trans (by decide +kernel : numericMixedCheck b2000 = true), Bool.true_or]

private theorem pass2000 : (mixedCheck b2000 || distinguishes numericPairs b2000 || distinguishes (singletonReturnSignature [32]) b2000) = true := by
  rw [baseline2000, Bool.true_or]

def b2001 : Bucket := ([2452, 329, 979], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2001 : b2001.2.all (fun w => decide (numericShortKey w = b2001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2001 : (mixedCheck b2001 || distinguishes numericPairs b2001) = true := by
  rw [show mixedCheck b2001 = true from (numericMixedCheck_eq b2001).symm.trans (by decide +kernel : numericMixedCheck b2001 = true), Bool.true_or]

private theorem pass2001 : (mixedCheck b2001 || distinguishes numericPairs b2001 || distinguishes (singletonReturnSignature [32]) b2001) = true := by
  rw [baseline2001, Bool.true_or]

def b2002 : Bucket := ([2454, 322, 914], [[5, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2002 : b2002.2.all (fun w => decide (numericShortKey w = b2002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2002 : (mixedCheck b2002 || distinguishes numericPairs b2002) = true := by
  rw [show mixedCheck b2002 = true from (numericMixedCheck_eq b2002).symm.trans (by decide +kernel : numericMixedCheck b2002 = true), Bool.true_or]

private theorem pass2002 : (mixedCheck b2002 || distinguishes numericPairs b2002 || distinguishes (singletonReturnSignature [32]) b2002) = true := by
  rw [baseline2002, Bool.true_or]

def b2003 : Bucket := ([2454, 362, 1144], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2003 : b2003.2.all (fun w => decide (numericShortKey w = b2003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2003 : (mixedCheck b2003 || distinguishes numericPairs b2003) = true := by
  rw [show mixedCheck b2003 = true from (numericMixedCheck_eq b2003).symm.trans (by decide +kernel : numericMixedCheck b2003 = true), Bool.true_or]

private theorem pass2003 : (mixedCheck b2003 || distinguishes numericPairs b2003 || distinguishes (singletonReturnSignature [32]) b2003) = true := by
  rw [baseline2003, Bool.true_or]

def b2004 : Bucket := ([2455, 332, 999], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2004 : b2004.2.all (fun w => decide (numericShortKey w = b2004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2004 : (mixedCheck b2004 || distinguishes numericPairs b2004) = true := by
  rw [show mixedCheck b2004 = true from (numericMixedCheck_eq b2004).symm.trans (by decide +kernel : numericMixedCheck b2004 = true), Bool.true_or]

private theorem pass2004 : (mixedCheck b2004 || distinguishes numericPairs b2004 || distinguishes (singletonReturnSignature [32]) b2004) = true := by
  rw [baseline2004, Bool.true_or]

def b2005 : Bucket := ([2455, 355, 1127], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2005 : b2005.2.all (fun w => decide (numericShortKey w = b2005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2005 : (mixedCheck b2005 || distinguishes numericPairs b2005) = true := by
  rw [show mixedCheck b2005 = true from (numericMixedCheck_eq b2005).symm.trans (by decide +kernel : numericMixedCheck b2005 = true), Bool.true_or]

private theorem pass2005 : (mixedCheck b2005 || distinguishes numericPairs b2005 || distinguishes (singletonReturnSignature [32]) b2005) = true := by
  rw [baseline2005, Bool.true_or]

def b2006 : Bucket := ([2455, 393, 1270], [[14, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2006 : b2006.2.all (fun w => decide (numericShortKey w = b2006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2006 : (mixedCheck b2006 || distinguishes numericPairs b2006) = true := by
  rw [show mixedCheck b2006 = true from (numericMixedCheck_eq b2006).symm.trans (by decide +kernel : numericMixedCheck b2006 = true), Bool.true_or]

private theorem pass2006 : (mixedCheck b2006 || distinguishes numericPairs b2006 || distinguishes (singletonReturnSignature [32]) b2006) = true := by
  rw [baseline2006, Bool.true_or]

def b2007 : Bucket := ([2456, 316, 910], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2007 : b2007.2.all (fun w => decide (numericShortKey w = b2007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2007 : (mixedCheck b2007 || distinguishes numericPairs b2007) = true := by
  rw [show mixedCheck b2007 = true from (numericMixedCheck_eq b2007).symm.trans (by decide +kernel : numericMixedCheck b2007 = true), Bool.true_or]

private theorem pass2007 : (mixedCheck b2007 || distinguishes numericPairs b2007 || distinguishes (singletonReturnSignature [32]) b2007) = true := by
  rw [baseline2007, Bool.true_or]

def b2008 : Bucket := ([2456, 342, 1076], [[8, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2008 : b2008.2.all (fun w => decide (numericShortKey w = b2008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2008 : (mixedCheck b2008 || distinguishes numericPairs b2008) = true := by
  rw [show mixedCheck b2008 = true from (numericMixedCheck_eq b2008).symm.trans (by decide +kernel : numericMixedCheck b2008 = true), Bool.true_or]

private theorem pass2008 : (mixedCheck b2008 || distinguishes numericPairs b2008 || distinguishes (singletonReturnSignature [32]) b2008) = true := by
  rw [baseline2008, Bool.true_or]

def b2009 : Bucket := ([2456, 355, 1010], [[5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2009 : b2009.2.all (fun w => decide (numericShortKey w = b2009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2009 : (mixedCheck b2009 || distinguishes numericPairs b2009) = true := by
  rw [show mixedCheck b2009 = true from (numericMixedCheck_eq b2009).symm.trans (by decide +kernel : numericMixedCheck b2009 = true), Bool.true_or]

private theorem pass2009 : (mixedCheck b2009 || distinguishes numericPairs b2009 || distinguishes (singletonReturnSignature [32]) b2009) = true := by
  rw [baseline2009, Bool.true_or]

def b2010 : Bucket := ([2456, 368, 1120], [[8, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2010 : b2010.2.all (fun w => decide (numericShortKey w = b2010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2010 : (mixedCheck b2010 || distinguishes numericPairs b2010) = true := by
  rw [show mixedCheck b2010 = true from (numericMixedCheck_eq b2010).symm.trans (by decide +kernel : numericMixedCheck b2010 = true), Bool.true_or]

private theorem pass2010 : (mixedCheck b2010 || distinguishes numericPairs b2010 || distinguishes (singletonReturnSignature [32]) b2010) = true := by
  rw [baseline2010, Bool.true_or]

def b2011 : Bucket := ([2458, 352, 1078], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2011 : b2011.2.all (fun w => decide (numericShortKey w = b2011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2011 : (mixedCheck b2011 || distinguishes numericPairs b2011) = true := by
  rw [show mixedCheck b2011 = true from (numericMixedCheck_eq b2011).symm.trans (by decide +kernel : numericMixedCheck b2011 = true), Bool.true_or]

private theorem pass2011 : (mixedCheck b2011 || distinguishes numericPairs b2011 || distinguishes (singletonReturnSignature [32]) b2011) = true := by
  rw [baseline2011, Bool.true_or]

def b2012 : Bucket := ([2458, 390, 1270], [[13, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2012 : b2012.2.all (fun w => decide (numericShortKey w = b2012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2012 : (mixedCheck b2012 || distinguishes numericPairs b2012) = true := by
  rw [show mixedCheck b2012 = true from (numericMixedCheck_eq b2012).symm.trans (by decide +kernel : numericMixedCheck b2012 = true), Bool.true_or]

private theorem pass2012 : (mixedCheck b2012 || distinguishes numericPairs b2012 || distinguishes (singletonReturnSignature [32]) b2012) = true := by
  rw [baseline2012, Bool.true_or]

def b2013 : Bucket := ([2459, 316, 882], [[6, 6, 6, 6, 5, 3, 3, 2]])

private theorem hs2013 : b2013.2.all (fun w => decide (numericShortKey w = b2013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2013 : (mixedCheck b2013 || distinguishes numericPairs b2013) = true := by
  rw [show mixedCheck b2013 = true from (numericMixedCheck_eq b2013).symm.trans (by decide +kernel : numericMixedCheck b2013 = true), Bool.true_or]

private theorem pass2013 : (mixedCheck b2013 || distinguishes numericPairs b2013 || distinguishes (singletonReturnSignature [32]) b2013) = true := by
  rw [baseline2013, Bool.true_or]

def b2014 : Bucket := ([2459, 341, 1070], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2014 : b2014.2.all (fun w => decide (numericShortKey w = b2014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2014 : (mixedCheck b2014 || distinguishes numericPairs b2014) = true := by
  rw [show mixedCheck b2014 = true from (numericMixedCheck_eq b2014).symm.trans (by decide +kernel : numericMixedCheck b2014 = true), Bool.true_or]

private theorem pass2014 : (mixedCheck b2014 || distinguishes numericPairs b2014 || distinguishes (singletonReturnSignature [32]) b2014) = true := by
  rw [baseline2014, Bool.true_or]

def b2015 : Bucket := ([2459, 359, 1027], [[8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2015 : b2015.2.all (fun w => decide (numericShortKey w = b2015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2015 : (mixedCheck b2015 || distinguishes numericPairs b2015) = true := by
  rw [show mixedCheck b2015 = true from (numericMixedCheck_eq b2015).symm.trans (by decide +kernel : numericMixedCheck b2015 = true), Bool.true_or]

private theorem pass2015 : (mixedCheck b2015 || distinguishes numericPairs b2015 || distinguishes (singletonReturnSignature [32]) b2015) = true := by
  rw [baseline2015, Bool.true_or]

def b2016 : Bucket := ([2460, 297, 822], [[7, 5, 5, 5, 5, 5, 4, 1]])

private theorem hs2016 : b2016.2.all (fun w => decide (numericShortKey w = b2016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2016 : (mixedCheck b2016 || distinguishes numericPairs b2016) = true := by
  rw [show mixedCheck b2016 = true from (numericMixedCheck_eq b2016).symm.trans (by decide +kernel : numericMixedCheck b2016 = true), Bool.true_or]

private theorem pass2016 : (mixedCheck b2016 || distinguishes numericPairs b2016 || distinguishes (singletonReturnSignature [32]) b2016) = true := by
  rw [baseline2016, Bool.true_or]

def b2017 : Bucket := ([2460, 308, 896], [[8, 4, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs2017 : b2017.2.all (fun w => decide (numericShortKey w = b2017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2017 : (mixedCheck b2017 || distinguishes numericPairs b2017) = true := by
  rw [show mixedCheck b2017 = true from (numericMixedCheck_eq b2017).symm.trans (by decide +kernel : numericMixedCheck b2017 = true), Bool.true_or]

private theorem pass2017 : (mixedCheck b2017 || distinguishes numericPairs b2017 || distinguishes (singletonReturnSignature [32]) b2017) = true := by
  rw [baseline2017, Bool.true_or]

def b2018 : Bucket := ([2460, 354, 1126], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2018 : b2018.2.all (fun w => decide (numericShortKey w = b2018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2018 : (mixedCheck b2018 || distinguishes numericPairs b2018) = true := by
  rw [show mixedCheck b2018 = true from (numericMixedCheck_eq b2018).symm.trans (by decide +kernel : numericMixedCheck b2018 = true), Bool.true_or]

private theorem pass2018 : (mixedCheck b2018 || distinguishes numericPairs b2018 || distinguishes (singletonReturnSignature [32]) b2018) = true := by
  rw [baseline2018, Bool.true_or]

def b2019 : Bucket := ([2461, 355, 1027], [[9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2019 : b2019.2.all (fun w => decide (numericShortKey w = b2019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2019 : (mixedCheck b2019 || distinguishes numericPairs b2019) = true := by
  rw [show mixedCheck b2019 = true from (numericMixedCheck_eq b2019).symm.trans (by decide +kernel : numericMixedCheck b2019 = true), Bool.true_or]

private theorem pass2019 : (mixedCheck b2019 || distinguishes numericPairs b2019 || distinguishes (singletonReturnSignature [32]) b2019) = true := by
  rw [baseline2019, Bool.true_or]

def b2020 : Bucket := ([2461, 386, 1167], [[14, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2020 : b2020.2.all (fun w => decide (numericShortKey w = b2020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2020 : (mixedCheck b2020 || distinguishes numericPairs b2020) = true := by
  rw [show mixedCheck b2020 = true from (numericMixedCheck_eq b2020).symm.trans (by decide +kernel : numericMixedCheck b2020 = true), Bool.true_or]

private theorem pass2020 : (mixedCheck b2020 || distinguishes numericPairs b2020 || distinguishes (singletonReturnSignature [32]) b2020) = true := by
  rw [baseline2020, Bool.true_or]

def b2021 : Bucket := ([2465, 336, 994], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2021 : b2021.2.all (fun w => decide (numericShortKey w = b2021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2021 : (mixedCheck b2021 || distinguishes numericPairs b2021) = true := by
  rw [show mixedCheck b2021 = true from (numericMixedCheck_eq b2021).symm.trans (by decide +kernel : numericMixedCheck b2021 = true), Bool.true_or]

private theorem pass2021 : (mixedCheck b2021 || distinguishes numericPairs b2021 || distinguishes (singletonReturnSignature [32]) b2021) = true := by
  rw [baseline2021, Bool.true_or]

def b2022 : Bucket := ([2465, 351, 1100], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2022 : b2022.2.all (fun w => decide (numericShortKey w = b2022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2022 : (mixedCheck b2022 || distinguishes numericPairs b2022) = true := by
  rw [show mixedCheck b2022 = true from (numericMixedCheck_eq b2022).symm.trans (by decide +kernel : numericMixedCheck b2022 = true), Bool.true_or]

private theorem pass2022 : (mixedCheck b2022 || distinguishes numericPairs b2022 || distinguishes (singletonReturnSignature [32]) b2022) = true := by
  rw [baseline2022, Bool.true_or]

def b2023 : Bucket := ([2465, 381, 1150], [[10, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2023 : b2023.2.all (fun w => decide (numericShortKey w = b2023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2023 : (mixedCheck b2023 || distinguishes numericPairs b2023) = true := by
  rw [show mixedCheck b2023 = true from (numericMixedCheck_eq b2023).symm.trans (by decide +kernel : numericMixedCheck b2023 = true), Bool.true_or]

private theorem pass2023 : (mixedCheck b2023 || distinguishes numericPairs b2023 || distinguishes (singletonReturnSignature [32]) b2023) = true := by
  rw [baseline2023, Bool.true_or]

def b2024 : Bucket := ([2466, 322, 922], [[5, 5, 5, 5, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2024 : b2024.2.all (fun w => decide (numericShortKey w = b2024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2024 : (mixedCheck b2024 || distinguishes numericPairs b2024) = true := by
  rw [show mixedCheck b2024 = true from (numericMixedCheck_eq b2024).symm.trans (by decide +kernel : numericMixedCheck b2024 = true), Bool.true_or]

private theorem pass2024 : (mixedCheck b2024 || distinguishes numericPairs b2024 || distinguishes (singletonReturnSignature [32]) b2024) = true := by
  rw [baseline2024, Bool.true_or]

def b2025 : Bucket := ([2466, 337, 1017], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2025 : b2025.2.all (fun w => decide (numericShortKey w = b2025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2025 : (mixedCheck b2025 || distinguishes numericPairs b2025) = true := by
  rw [show mixedCheck b2025 = true from (numericMixedCheck_eq b2025).symm.trans (by decide +kernel : numericMixedCheck b2025 = true), Bool.true_or]

private theorem pass2025 : (mixedCheck b2025 || distinguishes numericPairs b2025 || distinguishes (singletonReturnSignature [32]) b2025) = true := by
  rw [baseline2025, Bool.true_or]

def b2026 : Bucket := ([2466, 343, 1019], [[5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2026 : b2026.2.all (fun w => decide (numericShortKey w = b2026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2026 : (mixedCheck b2026 || distinguishes numericPairs b2026) = true := by
  rw [show mixedCheck b2026 = true from (numericMixedCheck_eq b2026).symm.trans (by decide +kernel : numericMixedCheck b2026 = true), Bool.true_or]

private theorem pass2026 : (mixedCheck b2026 || distinguishes numericPairs b2026 || distinguishes (singletonReturnSignature [32]) b2026) = true := by
  rw [baseline2026, Bool.true_or]

def b2027 : Bucket := ([2466, 355, 1035], [[5, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2027 : b2027.2.all (fun w => decide (numericShortKey w = b2027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2027 : (mixedCheck b2027 || distinguishes numericPairs b2027) = true := by
  rw [show mixedCheck b2027 = true from (numericMixedCheck_eq b2027).symm.trans (by decide +kernel : numericMixedCheck b2027 = true), Bool.true_or]

private theorem pass2027 : (mixedCheck b2027 || distinguishes numericPairs b2027 || distinguishes (singletonReturnSignature [32]) b2027) = true := by
  rw [baseline2027, Bool.true_or]

def b2028 : Bucket := ([2466, 376, 1172], [[10, 10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2028 : b2028.2.all (fun w => decide (numericShortKey w = b2028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2028 : (mixedCheck b2028 || distinguishes numericPairs b2028) = true := by
  rw [show mixedCheck b2028 = true from (numericMixedCheck_eq b2028).symm.trans (by decide +kernel : numericMixedCheck b2028 = true), Bool.true_or]

private theorem pass2028 : (mixedCheck b2028 || distinguishes numericPairs b2028 || distinguishes (singletonReturnSignature [32]) b2028) = true := by
  rw [baseline2028, Bool.true_or]

def b2029 : Bucket := ([2467, 350, 1089], [[9, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2029 : b2029.2.all (fun w => decide (numericShortKey w = b2029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2029 : (mixedCheck b2029 || distinguishes numericPairs b2029) = true := by
  rw [show mixedCheck b2029 = true from (numericMixedCheck_eq b2029).symm.trans (by decide +kernel : numericMixedCheck b2029 = true), Bool.true_or]

private theorem pass2029 : (mixedCheck b2029 || distinguishes numericPairs b2029 || distinguishes (singletonReturnSignature [32]) b2029) = true := by
  rw [baseline2029, Bool.true_or]

def b2030 : Bucket := ([2467, 352, 1016], [[5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2030 : b2030.2.all (fun w => decide (numericShortKey w = b2030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2030 : (mixedCheck b2030 || distinguishes numericPairs b2030) = true := by
  rw [show mixedCheck b2030 = true from (numericMixedCheck_eq b2030).symm.trans (by decide +kernel : numericMixedCheck b2030 = true), Bool.true_or]

private theorem pass2030 : (mixedCheck b2030 || distinguishes numericPairs b2030 || distinguishes (singletonReturnSignature [32]) b2030) = true := by
  rw [baseline2030, Bool.true_or]

def b2031 : Bucket := ([2467, 361, 1148], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2031 : b2031.2.all (fun w => decide (numericShortKey w = b2031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2031 : (mixedCheck b2031 || distinguishes numericPairs b2031) = true := by
  rw [show mixedCheck b2031 = true from (numericMixedCheck_eq b2031).symm.trans (by decide +kernel : numericMixedCheck b2031 = true), Bool.true_or]

private theorem pass2031 : (mixedCheck b2031 || distinguishes numericPairs b2031 || distinguishes (singletonReturnSignature [32]) b2031) = true := by
  rw [baseline2031, Bool.true_or]

def b2032 : Bucket := ([2467, 367, 1127], [[12, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2032 : b2032.2.all (fun w => decide (numericShortKey w = b2032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2032 : (mixedCheck b2032 || distinguishes numericPairs b2032) = true := by
  rw [show mixedCheck b2032 = true from (numericMixedCheck_eq b2032).symm.trans (by decide +kernel : numericMixedCheck b2032 = true), Bool.true_or]

private theorem pass2032 : (mixedCheck b2032 || distinguishes numericPairs b2032 || distinguishes (singletonReturnSignature [32]) b2032) = true := by
  rw [baseline2032, Bool.true_or]

def b2033 : Bucket := ([2468, 321, 917], [[5, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2033 : b2033.2.all (fun w => decide (numericShortKey w = b2033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2033 : (mixedCheck b2033 || distinguishes numericPairs b2033) = true := by
  rw [show mixedCheck b2033 = true from (numericMixedCheck_eq b2033).symm.trans (by decide +kernel : numericMixedCheck b2033 = true), Bool.true_or]

private theorem pass2033 : (mixedCheck b2033 || distinguishes numericPairs b2033 || distinguishes (singletonReturnSignature [32]) b2033) = true := by
  rw [baseline2033, Bool.true_or]

def b2034 : Bucket := ([2468, 330, 980], [[8, 8, 8, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs2034 : b2034.2.all (fun w => decide (numericShortKey w = b2034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2034 : (mixedCheck b2034 || distinguishes numericPairs b2034) = true := by
  rw [show mixedCheck b2034 = true from (numericMixedCheck_eq b2034).symm.trans (by decide +kernel : numericMixedCheck b2034 = true), Bool.true_or]

private theorem pass2034 : (mixedCheck b2034 || distinguishes numericPairs b2034 || distinguishes (singletonReturnSignature [32]) b2034) = true := by
  rw [baseline2034, Bool.true_or]

def b2035 : Bucket := ([2469, 342, 1000], [[6, 6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2035 : b2035.2.all (fun w => decide (numericShortKey w = b2035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2035 : (mixedCheck b2035 || distinguishes numericPairs b2035) = true := by
  rw [show mixedCheck b2035 = true from (numericMixedCheck_eq b2035).symm.trans (by decide +kernel : numericMixedCheck b2035 = true), Bool.true_or]

private theorem pass2035 : (mixedCheck b2035 || distinguishes numericPairs b2035 || distinguishes (singletonReturnSignature [32]) b2035) = true := by
  rw [baseline2035, Bool.true_or]

def b2036 : Bucket := ([2471, 316, 899], [[5, 5, 4, 4, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs2036 : b2036.2.all (fun w => decide (numericShortKey w = b2036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2036 : (mixedCheck b2036 || distinguishes numericPairs b2036) = true := by
  rw [show mixedCheck b2036 = true from (numericMixedCheck_eq b2036).symm.trans (by decide +kernel : numericMixedCheck b2036 = true), Bool.true_or]

private theorem pass2036 : (mixedCheck b2036 || distinguishes numericPairs b2036 || distinguishes (singletonReturnSignature [32]) b2036) = true := by
  rw [baseline2036, Bool.true_or]

def b2037 : Bucket := ([2471, 319, 923], [[5, 5, 5, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs2037 : b2037.2.all (fun w => decide (numericShortKey w = b2037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2037 : (mixedCheck b2037 || distinguishes numericPairs b2037) = true := by
  rw [show mixedCheck b2037 = true from (numericMixedCheck_eq b2037).symm.trans (by decide +kernel : numericMixedCheck b2037 = true), Bool.true_or]

private theorem pass2037 : (mixedCheck b2037 || distinguishes numericPairs b2037 || distinguishes (singletonReturnSignature [32]) b2037) = true := by
  rw [baseline2037, Bool.true_or]

def b2038 : Bucket := ([2471, 347, 1090], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2038 : b2038.2.all (fun w => decide (numericShortKey w = b2038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2038 : (mixedCheck b2038 || distinguishes numericPairs b2038) = true := by
  rw [show mixedCheck b2038 = true from (numericMixedCheck_eq b2038).symm.trans (by decide +kernel : numericMixedCheck b2038 = true), Bool.true_or]

private theorem pass2038 : (mixedCheck b2038 || distinguishes numericPairs b2038 || distinguishes (singletonReturnSignature [32]) b2038) = true := by
  rw [baseline2038, Bool.true_or]

def b2039 : Bucket := ([2471, 354, 1089], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2039 : b2039.2.all (fun w => decide (numericShortKey w = b2039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2039 : (mixedCheck b2039 || distinguishes numericPairs b2039) = true := by
  rw [show mixedCheck b2039 = true from (numericMixedCheck_eq b2039).symm.trans (by decide +kernel : numericMixedCheck b2039 = true), Bool.true_or]

private theorem pass2039 : (mixedCheck b2039 || distinguishes numericPairs b2039 || distinguishes (singletonReturnSignature [32]) b2039) = true := by
  rw [baseline2039, Bool.true_or]

def b2040 : Bucket := ([2471, 356, 1030], [[5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2040 : b2040.2.all (fun w => decide (numericShortKey w = b2040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2040 : (mixedCheck b2040 || distinguishes numericPairs b2040) = true := by
  rw [show mixedCheck b2040 = true from (numericMixedCheck_eq b2040).symm.trans (by decide +kernel : numericMixedCheck b2040 = true), Bool.true_or]

private theorem pass2040 : (mixedCheck b2040 || distinguishes numericPairs b2040 || distinguishes (singletonReturnSignature [32]) b2040) = true := by
  rw [baseline2040, Bool.true_or]

def b2041 : Bucket := ([2471, 367, 1166], [[9, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2041 : b2041.2.all (fun w => decide (numericShortKey w = b2041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2041 : (mixedCheck b2041 || distinguishes numericPairs b2041) = true := by
  rw [show mixedCheck b2041 = true from (numericMixedCheck_eq b2041).symm.trans (by decide +kernel : numericMixedCheck b2041 = true), Bool.true_or]

private theorem pass2041 : (mixedCheck b2041 || distinguishes numericPairs b2041 || distinguishes (singletonReturnSignature [32]) b2041) = true := by
  rw [baseline2041, Bool.true_or]

def b2042 : Bucket := ([2471, 379, 1166], [[10, 10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2042 : b2042.2.all (fun w => decide (numericShortKey w = b2042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2042 : (mixedCheck b2042 || distinguishes numericPairs b2042) = true := by
  rw [show mixedCheck b2042 = true from (numericMixedCheck_eq b2042).symm.trans (by decide +kernel : numericMixedCheck b2042 = true), Bool.true_or]

private theorem pass2042 : (mixedCheck b2042 || distinguishes numericPairs b2042 || distinguishes (singletonReturnSignature [32]) b2042) = true := by
  rw [baseline2042, Bool.true_or]

def b2043 : Bucket := ([2472, 361, 1145], [[11, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2], [11, 11, 7, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2043 : b2043.2.all (fun w => decide (numericShortKey w = b2043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2043 : (mixedCheck b2043 || distinguishes numericPairs b2043) = true := by
  rw [show mixedCheck b2043 = true from (numericMixedCheck_eq b2043).symm.trans (by decide +kernel : numericMixedCheck b2043 = true), Bool.true_or]

private theorem pass2043 : (mixedCheck b2043 || distinguishes numericPairs b2043 || distinguishes (singletonReturnSignature [32]) b2043) = true := by
  rw [baseline2043, Bool.true_or]

def b2044 : Bucket := ([2474, 319, 918], [[5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2044 : b2044.2.all (fun w => decide (numericShortKey w = b2044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2044 : (mixedCheck b2044 || distinguishes numericPairs b2044) = true := by
  rw [show mixedCheck b2044 = true from (numericMixedCheck_eq b2044).symm.trans (by decide +kernel : numericMixedCheck b2044 = true), Bool.true_or]

private theorem pass2044 : (mixedCheck b2044 || distinguishes numericPairs b2044 || distinguishes (singletonReturnSignature [32]) b2044) = true := by
  rw [baseline2044, Bool.true_or]

def b2045 : Bucket := ([2475, 387, 1230], [[13, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2045 : b2045.2.all (fun w => decide (numericShortKey w = b2045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2045 : (mixedCheck b2045 || distinguishes numericPairs b2045) = true := by
  rw [show mixedCheck b2045 = true from (numericMixedCheck_eq b2045).symm.trans (by decide +kernel : numericMixedCheck b2045 = true), Bool.true_or]

private theorem pass2045 : (mixedCheck b2045 || distinguishes numericPairs b2045 || distinguishes (singletonReturnSignature [32]) b2045) = true := by
  rw [baseline2045, Bool.true_or]

def b2046 : Bucket := ([2475, 391, 1234], [[14, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2046 : b2046.2.all (fun w => decide (numericShortKey w = b2046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2046 : (mixedCheck b2046 || distinguishes numericPairs b2046) = true := by
  rw [show mixedCheck b2046 = true from (numericMixedCheck_eq b2046).symm.trans (by decide +kernel : numericMixedCheck b2046 = true), Bool.true_or]

private theorem pass2046 : (mixedCheck b2046 || distinguishes numericPairs b2046 || distinguishes (singletonReturnSignature [32]) b2046) = true := by
  rw [baseline2046, Bool.true_or]

def b2047 : Bucket := ([2476, 320, 914], [[5, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2047 : b2047.2.all (fun w => decide (numericShortKey w = b2047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2047 : (mixedCheck b2047 || distinguishes numericPairs b2047) = true := by
  rw [show mixedCheck b2047 = true from (numericMixedCheck_eq b2047).symm.trans (by decide +kernel : numericMixedCheck b2047 = true), Bool.true_or]

private theorem pass2047 : (mixedCheck b2047 || distinguishes numericPairs b2047 || distinguishes (singletonReturnSignature [32]) b2047) = true := by
  rw [baseline2047, Bool.true_or]

def chunk15 : List Bucket := [b1920, b1921, b1922, b1923, b1924, b1925, b1926, b1927, b1928, b1929, b1930, b1931, b1932, b1933, b1934, b1935, b1936, b1937, b1938, b1939, b1940, b1941, b1942, b1943, b1944, b1945, b1946, b1947, b1948, b1949, b1950, b1951, b1952, b1953, b1954, b1955, b1956, b1957, b1958, b1959, b1960, b1961, b1962, b1963, b1964, b1965, b1966, b1967, b1968, b1969, b1970, b1971, b1972, b1973, b1974, b1975, b1976, b1977, b1978, b1979, b1980, b1981, b1982, b1983, b1984, b1985, b1986, b1987, b1988, b1989, b1990, b1991, b1992, b1993, b1994, b1995, b1996, b1997, b1998, b1999, b2000, b2001, b2002, b2003, b2004, b2005, b2006, b2007, b2008, b2009, b2010, b2011, b2012, b2013, b2014, b2015, b2016, b2017, b2018, b2019, b2020, b2021, b2022, b2023, b2024, b2025, b2026, b2027, b2028, b2029, b2030, b2031, b2032, b2033, b2034, b2035, b2036, b2037, b2038, b2039, b2040, b2041, b2042, b2043, b2044, b2045, b2046, b2047]

theorem chunk15_checks : chunk15.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk15, List.all_cons, List.all_nil, Bool.true_and, pass1920, pass1921, pass1922, pass1923, pass1924, pass1925, pass1926, pass1927, pass1928, pass1929, pass1930, pass1931, pass1932, pass1933, pass1934, pass1935, pass1936, pass1937, pass1938, pass1939, pass1940, pass1941, pass1942, pass1943, pass1944, pass1945, pass1946, pass1947, pass1948, pass1949, pass1950, pass1951, pass1952, pass1953, pass1954, pass1955, pass1956, pass1957, pass1958, pass1959, pass1960, pass1961, pass1962, pass1963, pass1964, pass1965, pass1966, pass1967, pass1968, pass1969, pass1970, pass1971, pass1972, pass1973, pass1974, pass1975, pass1976, pass1977, pass1978, pass1979, pass1980, pass1981, pass1982, pass1983, pass1984, pass1985, pass1986, pass1987, pass1988, pass1989, pass1990, pass1991, pass1992, pass1993, pass1994, pass1995, pass1996, pass1997, pass1998, pass1999, pass2000, pass2001, pass2002, pass2003, pass2004, pass2005, pass2006, pass2007, pass2008, pass2009, pass2010, pass2011, pass2012, pass2013, pass2014, pass2015, pass2016, pass2017, pass2018, pass2019, pass2020, pass2021, pass2022, pass2023, pass2024, pass2025, pass2026, pass2027, pass2028, pass2029, pass2030, pass2031, pass2032, pass2033, pass2034, pass2035, pass2036, pass2037, pass2038, pass2039, pass2040, pass2041, pass2042, pass2043, pass2044, pass2045, pass2046, pass2047]

theorem chunk15_keys : chunk15.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk15, List.all_cons, List.all_nil, Bool.true_and, hs1920, hs1921, hs1922, hs1923, hs1924, hs1925, hs1926, hs1927, hs1928, hs1929, hs1930, hs1931, hs1932, hs1933, hs1934, hs1935, hs1936, hs1937, hs1938, hs1939, hs1940, hs1941, hs1942, hs1943, hs1944, hs1945, hs1946, hs1947, hs1948, hs1949, hs1950, hs1951, hs1952, hs1953, hs1954, hs1955, hs1956, hs1957, hs1958, hs1959, hs1960, hs1961, hs1962, hs1963, hs1964, hs1965, hs1966, hs1967, hs1968, hs1969, hs1970, hs1971, hs1972, hs1973, hs1974, hs1975, hs1976, hs1977, hs1978, hs1979, hs1980, hs1981, hs1982, hs1983, hs1984, hs1985, hs1986, hs1987, hs1988, hs1989, hs1990, hs1991, hs1992, hs1993, hs1994, hs1995, hs1996, hs1997, hs1998, hs1999, hs2000, hs2001, hs2002, hs2003, hs2004, hs2005, hs2006, hs2007, hs2008, hs2009, hs2010, hs2011, hs2012, hs2013, hs2014, hs2015, hs2016, hs2017, hs2018, hs2019, hs2020, hs2021, hs2022, hs2023, hs2024, hs2025, hs2026, hs2027, hs2028, hs2029, hs2030, hs2031, hs2032, hs2033, hs2034, hs2035, hs2036, hs2037, hs2038, hs2039, hs2040, hs2041, hs2042, hs2043, hs2044, hs2045, hs2046, hs2047]

end AllDiagrams.NumericCompact37
