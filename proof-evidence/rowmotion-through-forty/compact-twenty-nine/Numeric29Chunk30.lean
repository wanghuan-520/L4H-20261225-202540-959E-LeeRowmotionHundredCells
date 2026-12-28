import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1920 : Bucket := ([1675, 221, 609], [[7, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1920 : b1920.2.all (fun w => decide (numericShortKey w = b1920.1)) = true := by decide +kernel

private theorem baseline1920 : (mixedCheck b1920 || distinguishes numericPairs b1920) = true := by
  rw [show mixedCheck b1920 = true from (numericMixedCheck_eq b1920).symm.trans (by decide +kernel : numericMixedCheck b1920 = true), Bool.true_or]

private theorem pass1920 : (mixedCheck b1920 || distinguishes numericPairs b1920 || distinguishes (singletonReturnKey 10) b1920) = true := by
  rw [baseline1920, Bool.true_or]

def b1921 : Bucket := ([1675, 229, 634], [[8, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1921 : b1921.2.all (fun w => decide (numericShortKey w = b1921.1)) = true := by decide +kernel

private theorem baseline1921 : (mixedCheck b1921 || distinguishes numericPairs b1921) = true := by
  rw [show mixedCheck b1921 = true from (numericMixedCheck_eq b1921).symm.trans (by decide +kernel : numericMixedCheck b1921 = true), Bool.true_or]

private theorem pass1921 : (mixedCheck b1921 || distinguishes numericPairs b1921 || distinguishes (singletonReturnKey 10) b1921) = true := by
  rw [baseline1921, Bool.true_or]

def b1922 : Bucket := ([1676, 228, 620], [[6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1922 : b1922.2.all (fun w => decide (numericShortKey w = b1922.1)) = true := by decide +kernel

private theorem baseline1922 : (mixedCheck b1922 || distinguishes numericPairs b1922) = true := by
  rw [show mixedCheck b1922 = true from (numericMixedCheck_eq b1922).symm.trans (by decide +kernel : numericMixedCheck b1922 = true), Bool.true_or]

private theorem pass1922 : (mixedCheck b1922 || distinguishes numericPairs b1922 || distinguishes (singletonReturnKey 10) b1922) = true := by
  rw [baseline1922, Bool.true_or]

def b1923 : Bucket := ([1677, 215, 570], [[7, 6, 5, 3, 3, 3, 1, 1]])

private theorem hs1923 : b1923.2.all (fun w => decide (numericShortKey w = b1923.1)) = true := by decide +kernel

private theorem baseline1923 : (mixedCheck b1923 || distinguishes numericPairs b1923) = true := by
  rw [show mixedCheck b1923 = true from (numericMixedCheck_eq b1923).symm.trans (by decide +kernel : numericMixedCheck b1923 = true), Bool.true_or]

private theorem pass1923 : (mixedCheck b1923 || distinguishes numericPairs b1923 || distinguishes (singletonReturnKey 10) b1923) = true := by
  rw [baseline1923, Bool.true_or]

def b1924 : Bucket := ([1677, 230, 629], [[8, 8, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1924 : b1924.2.all (fun w => decide (numericShortKey w = b1924.1)) = true := by decide +kernel

private theorem baseline1924 : (mixedCheck b1924 || distinguishes numericPairs b1924) = true := by
  rw [show mixedCheck b1924 = true from (numericMixedCheck_eq b1924).symm.trans (by decide +kernel : numericMixedCheck b1924 = true), Bool.true_or]

private theorem pass1924 : (mixedCheck b1924 || distinguishes numericPairs b1924 || distinguishes (singletonReturnKey 10) b1924) = true := by
  rw [baseline1924, Bool.true_or]

def b1925 : Bucket := ([1678, 220, 584], [[7, 7, 5, 3, 2, 2, 2, 1]])

private theorem hs1925 : b1925.2.all (fun w => decide (numericShortKey w = b1925.1)) = true := by decide +kernel

private theorem baseline1925 : (mixedCheck b1925 || distinguishes numericPairs b1925) = true := by
  rw [show mixedCheck b1925 = true from (numericMixedCheck_eq b1925).symm.trans (by decide +kernel : numericMixedCheck b1925 = true), Bool.true_or]

private theorem pass1925 : (mixedCheck b1925 || distinguishes numericPairs b1925 || distinguishes (singletonReturnKey 10) b1925) = true := by
  rw [baseline1925, Bool.true_or]

def b1926 : Bucket := ([1679, 219, 587], [[6, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1926 : b1926.2.all (fun w => decide (numericShortKey w = b1926.1)) = true := by decide +kernel

private theorem baseline1926 : (mixedCheck b1926 || distinguishes numericPairs b1926) = true := by
  rw [show mixedCheck b1926 = true from (numericMixedCheck_eq b1926).symm.trans (by decide +kernel : numericMixedCheck b1926 = true), Bool.true_or]

private theorem pass1926 : (mixedCheck b1926 || distinguishes numericPairs b1926 || distinguishes (singletonReturnKey 10) b1926) = true := by
  rw [baseline1926, Bool.true_or]

def b1927 : Bucket := ([1679, 223, 615], [[8, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs1927 : b1927.2.all (fun w => decide (numericShortKey w = b1927.1)) = true := by decide +kernel

private theorem baseline1927 : (mixedCheck b1927 || distinguishes numericPairs b1927) = true := by
  rw [show mixedCheck b1927 = true from (numericMixedCheck_eq b1927).symm.trans (by decide +kernel : numericMixedCheck b1927 = true), Bool.true_or]

private theorem pass1927 : (mixedCheck b1927 || distinguishes numericPairs b1927 || distinguishes (singletonReturnKey 10) b1927) = true := by
  rw [baseline1927, Bool.true_or]

def b1928 : Bucket := ([1680, 221, 596], [[8, 5, 4, 4, 2, 2, 2, 2], [8, 8, 4, 4, 2, 1, 1, 1]])

private theorem hs1928 : b1928.2.all (fun w => decide (numericShortKey w = b1928.1)) = true := by decide +kernel

private theorem baseline1928 : (mixedCheck b1928 || distinguishes numericPairs b1928) = true := by
  rw [show mixedCheck b1928 = true from (numericMixedCheck_eq b1928).symm.trans (by decide +kernel : numericMixedCheck b1928 = true), Bool.true_or]

private theorem pass1928 : (mixedCheck b1928 || distinguishes numericPairs b1928 || distinguishes (singletonReturnKey 10) b1928) = true := by
  rw [baseline1928, Bool.true_or]

def b1929 : Bucket := ([1681, 222, 601], [[6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1929 : b1929.2.all (fun w => decide (numericShortKey w = b1929.1)) = true := by decide +kernel

private theorem baseline1929 : (mixedCheck b1929 || distinguishes numericPairs b1929) = true := by
  rw [show mixedCheck b1929 = true from (numericMixedCheck_eq b1929).symm.trans (by decide +kernel : numericMixedCheck b1929 = true), Bool.true_or]

private theorem pass1929 : (mixedCheck b1929 || distinguishes numericPairs b1929 || distinguishes (singletonReturnKey 10) b1929) = true := by
  rw [baseline1929, Bool.true_or]

def b1930 : Bucket := ([1681, 222, 608], [[7, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs1930 : b1930.2.all (fun w => decide (numericShortKey w = b1930.1)) = true := by decide +kernel

private theorem baseline1930 : (mixedCheck b1930 || distinguishes numericPairs b1930) = true := by
  rw [show mixedCheck b1930 = true from (numericMixedCheck_eq b1930).symm.trans (by decide +kernel : numericMixedCheck b1930 = true), Bool.true_or]

private theorem pass1930 : (mixedCheck b1930 || distinguishes numericPairs b1930 || distinguishes (singletonReturnKey 10) b1930) = true := by
  rw [baseline1930, Bool.true_or]

def b1931 : Bucket := ([1681, 226, 617], [[7, 7, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs1931 : b1931.2.all (fun w => decide (numericShortKey w = b1931.1)) = true := by decide +kernel

private theorem baseline1931 : (mixedCheck b1931 || distinguishes numericPairs b1931) = true := by
  rw [show mixedCheck b1931 = true from (numericMixedCheck_eq b1931).symm.trans (by decide +kernel : numericMixedCheck b1931 = true), Bool.true_or]

private theorem pass1931 : (mixedCheck b1931 || distinguishes numericPairs b1931 || distinguishes (singletonReturnKey 10) b1931) = true := by
  rw [baseline1931, Bool.true_or]

def b1932 : Bucket := ([1683, 231, 636], [[7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1932 : b1932.2.all (fun w => decide (numericShortKey w = b1932.1)) = true := by decide +kernel

private theorem baseline1932 : (mixedCheck b1932 || distinguishes numericPairs b1932) = true := by
  rw [show mixedCheck b1932 = true from (numericMixedCheck_eq b1932).symm.trans (by decide +kernel : numericMixedCheck b1932 = true), Bool.true_or]

private theorem pass1932 : (mixedCheck b1932 || distinguishes numericPairs b1932 || distinguishes (singletonReturnKey 10) b1932) = true := by
  rw [baseline1932, Bool.true_or]

def b1933 : Bucket := ([1685, 221, 599], [[7, 7, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs1933 : b1933.2.all (fun w => decide (numericShortKey w = b1933.1)) = true := by decide +kernel

private theorem baseline1933 : (mixedCheck b1933 || distinguishes numericPairs b1933) = true := by
  rw [show mixedCheck b1933 = true from (numericMixedCheck_eq b1933).symm.trans (by decide +kernel : numericMixedCheck b1933 = true), Bool.true_or]

private theorem pass1933 : (mixedCheck b1933 || distinguishes numericPairs b1933 || distinguishes (singletonReturnKey 10) b1933) = true := by
  rw [baseline1933, Bool.true_or]

def b1934 : Bucket := ([1685, 221, 609], [[7, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs1934 : b1934.2.all (fun w => decide (numericShortKey w = b1934.1)) = true := by decide +kernel

private theorem baseline1934 : (mixedCheck b1934 || distinguishes numericPairs b1934) = true := by
  rw [show mixedCheck b1934 = true from (numericMixedCheck_eq b1934).symm.trans (by decide +kernel : numericMixedCheck b1934 = true), Bool.true_or]

private theorem pass1934 : (mixedCheck b1934 || distinguishes numericPairs b1934 || distinguishes (singletonReturnKey 10) b1934) = true := by
  rw [baseline1934, Bool.true_or]

def b1935 : Bucket := ([1687, 230, 640], [[7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1935 : b1935.2.all (fun w => decide (numericShortKey w = b1935.1)) = true := by decide +kernel

private theorem baseline1935 : (mixedCheck b1935 || distinguishes numericPairs b1935) = true := by
  rw [show mixedCheck b1935 = true from (numericMixedCheck_eq b1935).symm.trans (by decide +kernel : numericMixedCheck b1935 = true), Bool.true_or]

private theorem pass1935 : (mixedCheck b1935 || distinguishes numericPairs b1935 || distinguishes (singletonReturnKey 10) b1935) = true := by
  rw [baseline1935, Bool.true_or]

def b1936 : Bucket := ([1687, 235, 655], [[8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1936 : b1936.2.all (fun w => decide (numericShortKey w = b1936.1)) = true := by decide +kernel

private theorem baseline1936 : (mixedCheck b1936 || distinguishes numericPairs b1936) = true := by
  rw [show mixedCheck b1936 = true from (numericMixedCheck_eq b1936).symm.trans (by decide +kernel : numericMixedCheck b1936 = true), Bool.true_or]

private theorem pass1936 : (mixedCheck b1936 || distinguishes numericPairs b1936 || distinguishes (singletonReturnKey 10) b1936) = true := by
  rw [baseline1936, Bool.true_or]

def b1937 : Bucket := ([1688, 235, 673], [[9, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1937 : b1937.2.all (fun w => decide (numericShortKey w = b1937.1)) = true := by decide +kernel

private theorem baseline1937 : (mixedCheck b1937 || distinguishes numericPairs b1937) = true := by
  rw [show mixedCheck b1937 = true from (numericMixedCheck_eq b1937).symm.trans (by decide +kernel : numericMixedCheck b1937 = true), Bool.true_or]

private theorem pass1937 : (mixedCheck b1937 || distinguishes numericPairs b1937 || distinguishes (singletonReturnKey 10) b1937) = true := by
  rw [baseline1937, Bool.true_or]

def b1938 : Bucket := ([1689, 221, 609], [[7, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1938 : b1938.2.all (fun w => decide (numericShortKey w = b1938.1)) = true := by decide +kernel

private theorem baseline1938 : (mixedCheck b1938 || distinguishes numericPairs b1938) = true := by
  rw [show mixedCheck b1938 = true from (numericMixedCheck_eq b1938).symm.trans (by decide +kernel : numericMixedCheck b1938 = true), Bool.true_or]

private theorem pass1938 : (mixedCheck b1938 || distinguishes numericPairs b1938 || distinguishes (singletonReturnKey 10) b1938) = true := by
  rw [baseline1938, Bool.true_or]

def b1939 : Bucket := ([1689, 222, 598], [[8, 5, 5, 3, 2, 2, 2, 2], [8, 8, 4, 3, 3, 1, 1, 1]])

private theorem hs1939 : b1939.2.all (fun w => decide (numericShortKey w = b1939.1)) = true := by decide +kernel

private theorem baseline1939 : (mixedCheck b1939 || distinguishes numericPairs b1939) = true := by
  rw [show mixedCheck b1939 = true from (numericMixedCheck_eq b1939).symm.trans (by decide +kernel : numericMixedCheck b1939 = true), Bool.true_or]

private theorem pass1939 : (mixedCheck b1939 || distinguishes numericPairs b1939 || distinguishes (singletonReturnKey 10) b1939) = true := by
  rw [baseline1939, Bool.true_or]

def b1940 : Bucket := ([1689, 227, 615], [[6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1940 : b1940.2.all (fun w => decide (numericShortKey w = b1940.1)) = true := by decide +kernel

private theorem baseline1940 : (mixedCheck b1940 || distinguishes numericPairs b1940) = true := by
  rw [show mixedCheck b1940 = true from (numericMixedCheck_eq b1940).symm.trans (by decide +kernel : numericMixedCheck b1940 = true), Bool.true_or]

private theorem pass1940 : (mixedCheck b1940 || distinguishes numericPairs b1940 || distinguishes (singletonReturnKey 10) b1940) = true := by
  rw [baseline1940, Bool.true_or]

def b1941 : Bucket := ([1689, 232, 646], [[8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1941 : b1941.2.all (fun w => decide (numericShortKey w = b1941.1)) = true := by decide +kernel

private theorem baseline1941 : (mixedCheck b1941 || distinguishes numericPairs b1941) = true := by
  rw [show mixedCheck b1941 = true from (numericMixedCheck_eq b1941).symm.trans (by decide +kernel : numericMixedCheck b1941 = true), Bool.true_or]

private theorem pass1941 : (mixedCheck b1941 || distinguishes numericPairs b1941 || distinguishes (singletonReturnKey 10) b1941) = true := by
  rw [baseline1941, Bool.true_or]

def b1942 : Bucket := ([1689, 234, 652], [[8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1942 : b1942.2.all (fun w => decide (numericShortKey w = b1942.1)) = true := by decide +kernel

private theorem baseline1942 : (mixedCheck b1942 || distinguishes numericPairs b1942) = true := by
  rw [show mixedCheck b1942 = true from (numericMixedCheck_eq b1942).symm.trans (by decide +kernel : numericMixedCheck b1942 = true), Bool.true_or]

private theorem pass1942 : (mixedCheck b1942 || distinguishes numericPairs b1942 || distinguishes (singletonReturnKey 10) b1942) = true := by
  rw [baseline1942, Bool.true_or]

def b1943 : Bucket := ([1690, 228, 622], [[8, 8, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1943 : b1943.2.all (fun w => decide (numericShortKey w = b1943.1)) = true := by decide +kernel

private theorem baseline1943 : (mixedCheck b1943 || distinguishes numericPairs b1943) = true := by
  rw [show mixedCheck b1943 = true from (numericMixedCheck_eq b1943).symm.trans (by decide +kernel : numericMixedCheck b1943 = true), Bool.true_or]

private theorem pass1943 : (mixedCheck b1943 || distinguishes numericPairs b1943 || distinguishes (singletonReturnKey 10) b1943) = true := by
  rw [baseline1943, Bool.true_or]

def b1944 : Bucket := ([1691, 223, 600], [[7, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1944 : b1944.2.all (fun w => decide (numericShortKey w = b1944.1)) = true := by decide +kernel

private theorem baseline1944 : (mixedCheck b1944 || distinguishes numericPairs b1944) = true := by
  rw [show mixedCheck b1944 = true from (numericMixedCheck_eq b1944).symm.trans (by decide +kernel : numericMixedCheck b1944 = true), Bool.true_or]

private theorem pass1944 : (mixedCheck b1944 || distinguishes numericPairs b1944 || distinguishes (singletonReturnKey 10) b1944) = true := by
  rw [baseline1944, Bool.true_or]

def b1945 : Bucket := ([1691, 225, 614], [[6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1945 : b1945.2.all (fun w => decide (numericShortKey w = b1945.1)) = true := by decide +kernel

private theorem baseline1945 : (mixedCheck b1945 || distinguishes numericPairs b1945) = true := by
  rw [show mixedCheck b1945 = true from (numericMixedCheck_eq b1945).symm.trans (by decide +kernel : numericMixedCheck b1945 = true), Bool.true_or]

private theorem pass1945 : (mixedCheck b1945 || distinguishes numericPairs b1945 || distinguishes (singletonReturnKey 10) b1945) = true := by
  rw [baseline1945, Bool.true_or]

def b1946 : Bucket := ([1691, 227, 624], [[7, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1946 : b1946.2.all (fun w => decide (numericShortKey w = b1946.1)) = true := by decide +kernel

private theorem baseline1946 : (mixedCheck b1946 || distinguishes numericPairs b1946) = true := by
  rw [show mixedCheck b1946 = true from (numericMixedCheck_eq b1946).symm.trans (by decide +kernel : numericMixedCheck b1946 = true), Bool.true_or]

private theorem pass1946 : (mixedCheck b1946 || distinguishes numericPairs b1946 || distinguishes (singletonReturnKey 10) b1946) = true := by
  rw [baseline1946, Bool.true_or]

def b1947 : Bucket := ([1691, 231, 646], [[8, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1947 : b1947.2.all (fun w => decide (numericShortKey w = b1947.1)) = true := by decide +kernel

private theorem baseline1947 : (mixedCheck b1947 || distinguishes numericPairs b1947) = true := by
  rw [show mixedCheck b1947 = true from (numericMixedCheck_eq b1947).symm.trans (by decide +kernel : numericMixedCheck b1947 = true), Bool.true_or]

private theorem pass1947 : (mixedCheck b1947 || distinguishes numericPairs b1947 || distinguishes (singletonReturnKey 10) b1947) = true := by
  rw [baseline1947, Bool.true_or]

def b1948 : Bucket := ([1692, 235, 658], [[9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1948 : b1948.2.all (fun w => decide (numericShortKey w = b1948.1)) = true := by decide +kernel

private theorem baseline1948 : (mixedCheck b1948 || distinguishes numericPairs b1948) = true := by
  rw [show mixedCheck b1948 = true from (numericMixedCheck_eq b1948).symm.trans (by decide +kernel : numericMixedCheck b1948 = true), Bool.true_or]

private theorem pass1948 : (mixedCheck b1948 || distinguishes numericPairs b1948 || distinguishes (singletonReturnKey 10) b1948) = true := by
  rw [baseline1948, Bool.true_or]

def b1949 : Bucket := ([1693, 221, 597], [[6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs1949 : b1949.2.all (fun w => decide (numericShortKey w = b1949.1)) = true := by decide +kernel

private theorem baseline1949 : (mixedCheck b1949 || distinguishes numericPairs b1949) = true := by
  rw [show mixedCheck b1949 = true from (numericMixedCheck_eq b1949).symm.trans (by decide +kernel : numericMixedCheck b1949 = true), Bool.true_or]

private theorem pass1949 : (mixedCheck b1949 || distinguishes numericPairs b1949 || distinguishes (singletonReturnKey 10) b1949) = true := by
  rw [baseline1949, Bool.true_or]

def b1950 : Bucket := ([1693, 240, 683], [[10, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1950 : b1950.2.all (fun w => decide (numericShortKey w = b1950.1)) = true := by decide +kernel

private theorem baseline1950 : (mixedCheck b1950 || distinguishes numericPairs b1950) = true := by
  rw [show mixedCheck b1950 = true from (numericMixedCheck_eq b1950).symm.trans (by decide +kernel : numericMixedCheck b1950 = true), Bool.true_or]

private theorem pass1950 : (mixedCheck b1950 || distinguishes numericPairs b1950 || distinguishes (singletonReturnKey 10) b1950) = true := by
  rw [baseline1950, Bool.true_or]

def b1951 : Bucket := ([1695, 236, 654], [[8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1951 : b1951.2.all (fun w => decide (numericShortKey w = b1951.1)) = true := by decide +kernel

private theorem baseline1951 : (mixedCheck b1951 || distinguishes numericPairs b1951) = true := by
  rw [show mixedCheck b1951 = true from (numericMixedCheck_eq b1951).symm.trans (by decide +kernel : numericMixedCheck b1951 = true), Bool.true_or]

private theorem pass1951 : (mixedCheck b1951 || distinguishes numericPairs b1951 || distinguishes (singletonReturnKey 10) b1951) = true := by
  rw [baseline1951, Bool.true_or]

def b1952 : Bucket := ([1697, 218, 584], [[7, 7, 4, 4, 3, 2, 1, 1]])

private theorem hs1952 : b1952.2.all (fun w => decide (numericShortKey w = b1952.1)) = true := by decide +kernel

private theorem baseline1952 : (mixedCheck b1952 || distinguishes numericPairs b1952) = true := by
  rw [show mixedCheck b1952 = true from (numericMixedCheck_eq b1952).symm.trans (by decide +kernel : numericMixedCheck b1952 = true), Bool.true_or]

private theorem pass1952 : (mixedCheck b1952 || distinguishes numericPairs b1952 || distinguishes (singletonReturnKey 10) b1952) = true := by
  rw [baseline1952, Bool.true_or]

def b1953 : Bucket := ([1697, 223, 621], [[8, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs1953 : b1953.2.all (fun w => decide (numericShortKey w = b1953.1)) = true := by decide +kernel

private theorem baseline1953 : (mixedCheck b1953 || distinguishes numericPairs b1953) = true := by
  rw [show mixedCheck b1953 = true from (numericMixedCheck_eq b1953).symm.trans (by decide +kernel : numericMixedCheck b1953 = true), Bool.true_or]

private theorem pass1953 : (mixedCheck b1953 || distinguishes numericPairs b1953 || distinguishes (singletonReturnKey 10) b1953) = true := by
  rw [baseline1953, Bool.true_or]

def b1954 : Bucket := ([1697, 237, 679], [[10, 4, 4, 2, 2, 2, 2, 1, 1, 1], [10, 7, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1954 : b1954.2.all (fun w => decide (numericShortKey w = b1954.1)) = true := by decide +kernel

private theorem baseline1954 : (mixedCheck b1954 || distinguishes numericPairs b1954) = true := by
  rw [show mixedCheck b1954 = true from (numericMixedCheck_eq b1954).symm.trans (by decide +kernel : numericMixedCheck b1954 = true), Bool.true_or]

private theorem pass1954 : (mixedCheck b1954 || distinguishes numericPairs b1954 || distinguishes (singletonReturnKey 10) b1954) = true := by
  rw [baseline1954, Bool.true_or]

def b1955 : Bucket := ([1698, 226, 618], [[7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1955 : b1955.2.all (fun w => decide (numericShortKey w = b1955.1)) = true := by decide +kernel

private theorem baseline1955 : (mixedCheck b1955 || distinguishes numericPairs b1955) = true := by
  rw [show mixedCheck b1955 = true from (numericMixedCheck_eq b1955).symm.trans (by decide +kernel : numericMixedCheck b1955 = true), Bool.true_or]

private theorem pass1955 : (mixedCheck b1955 || distinguishes numericPairs b1955 || distinguishes (singletonReturnKey 10) b1955) = true := by
  rw [baseline1955, Bool.true_or]

def b1956 : Bucket := ([1699, 220, 586], [[7, 7, 4, 3, 3, 2, 2, 1]])

private theorem hs1956 : b1956.2.all (fun w => decide (numericShortKey w = b1956.1)) = true := by decide +kernel

private theorem baseline1956 : (mixedCheck b1956 || distinguishes numericPairs b1956) = true := by
  rw [show mixedCheck b1956 = true from (numericMixedCheck_eq b1956).symm.trans (by decide +kernel : numericMixedCheck b1956 = true), Bool.true_or]

private theorem pass1956 : (mixedCheck b1956 || distinguishes numericPairs b1956 || distinguishes (singletonReturnKey 10) b1956) = true := by
  rw [baseline1956, Bool.true_or]

def b1957 : Bucket := ([1700, 229, 646], [[9, 4, 4, 4, 2, 2, 2, 1, 1], [9, 7, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs1957 : b1957.2.all (fun w => decide (numericShortKey w = b1957.1)) = true := by decide +kernel

private theorem baseline1957 : (mixedCheck b1957 || distinguishes numericPairs b1957) = true := by
  rw [show mixedCheck b1957 = true from (numericMixedCheck_eq b1957).symm.trans (by decide +kernel : numericMixedCheck b1957 = true), Bool.true_or]

private theorem pass1957 : (mixedCheck b1957 || distinguishes numericPairs b1957 || distinguishes (singletonReturnKey 10) b1957) = true := by
  rw [baseline1957, Bool.true_or]

def b1958 : Bucket := ([1700, 236, 672], [[9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1958 : b1958.2.all (fun w => decide (numericShortKey w = b1958.1)) = true := by decide +kernel

private theorem baseline1958 : (mixedCheck b1958 || distinguishes numericPairs b1958) = true := by
  rw [show mixedCheck b1958 = true from (numericMixedCheck_eq b1958).symm.trans (by decide +kernel : numericMixedCheck b1958 = true), Bool.true_or]

private theorem pass1958 : (mixedCheck b1958 || distinguishes numericPairs b1958 || distinguishes (singletonReturnKey 10) b1958) = true := by
  rw [baseline1958, Bool.true_or]

def b1959 : Bucket := ([1700, 238, 685], [[9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1959 : b1959.2.all (fun w => decide (numericShortKey w = b1959.1)) = true := by decide +kernel

private theorem baseline1959 : (mixedCheck b1959 || distinguishes numericPairs b1959) = true := by
  rw [show mixedCheck b1959 = true from (numericMixedCheck_eq b1959).symm.trans (by decide +kernel : numericMixedCheck b1959 = true), Bool.true_or]

private theorem pass1959 : (mixedCheck b1959 || distinguishes numericPairs b1959 || distinguishes (singletonReturnKey 10) b1959) = true := by
  rw [baseline1959, Bool.true_or]

def b1960 : Bucket := ([1701, 216, 575], [[7, 6, 4, 3, 3, 3, 2, 1]])

private theorem hs1960 : b1960.2.all (fun w => decide (numericShortKey w = b1960.1)) = true := by decide +kernel

private theorem baseline1960 : (mixedCheck b1960 || distinguishes numericPairs b1960) = true := by
  rw [show mixedCheck b1960 = true from (numericMixedCheck_eq b1960).symm.trans (by decide +kernel : numericMixedCheck b1960 = true), Bool.true_or]

private theorem pass1960 : (mixedCheck b1960 || distinguishes numericPairs b1960 || distinguishes (singletonReturnKey 10) b1960) = true := by
  rw [baseline1960, Bool.true_or]

def b1961 : Bucket := ([1701, 227, 624], [[7, 7, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs1961 : b1961.2.all (fun w => decide (numericShortKey w = b1961.1)) = true := by decide +kernel

private theorem baseline1961 : (mixedCheck b1961 || distinguishes numericPairs b1961) = true := by
  rw [show mixedCheck b1961 = true from (numericMixedCheck_eq b1961).symm.trans (by decide +kernel : numericMixedCheck b1961 = true), Bool.true_or]

private theorem pass1961 : (mixedCheck b1961 || distinguishes numericPairs b1961 || distinguishes (singletonReturnKey 10) b1961) = true := by
  rw [baseline1961, Bool.true_or]

def b1962 : Bucket := ([1701, 227, 631], [[7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1962 : b1962.2.all (fun w => decide (numericShortKey w = b1962.1)) = true := by decide +kernel

private theorem baseline1962 : (mixedCheck b1962 || distinguishes numericPairs b1962) = true := by
  rw [show mixedCheck b1962 = true from (numericMixedCheck_eq b1962).symm.trans (by decide +kernel : numericMixedCheck b1962 = true), Bool.true_or]

private theorem pass1962 : (mixedCheck b1962 || distinguishes numericPairs b1962 || distinguishes (singletonReturnKey 10) b1962) = true := by
  rw [baseline1962, Bool.true_or]

def b1963 : Bucket := ([1701, 236, 678], [[10, 4, 4, 3, 3, 1, 1, 1, 1, 1], [10, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1963 : b1963.2.all (fun w => decide (numericShortKey w = b1963.1)) = true := by decide +kernel

private theorem baseline1963 : (mixedCheck b1963 || distinguishes numericPairs b1963) = true := by
  rw [show mixedCheck b1963 = true from (numericMixedCheck_eq b1963).symm.trans (by decide +kernel : numericMixedCheck b1963 = true), Bool.true_or]

private theorem pass1963 : (mixedCheck b1963 || distinguishes numericPairs b1963 || distinguishes (singletonReturnKey 10) b1963) = true := by
  rw [baseline1963, Bool.true_or]

def b1964 : Bucket := ([1701, 238, 676], [[9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1964 : b1964.2.all (fun w => decide (numericShortKey w = b1964.1)) = true := by decide +kernel

private theorem baseline1964 : (mixedCheck b1964 || distinguishes numericPairs b1964) = true := by
  rw [show mixedCheck b1964 = true from (numericMixedCheck_eq b1964).symm.trans (by decide +kernel : numericMixedCheck b1964 = true), Bool.true_or]

private theorem pass1964 : (mixedCheck b1964 || distinguishes numericPairs b1964 || distinguishes (singletonReturnKey 10) b1964) = true := by
  rw [baseline1964, Bool.true_or]

def b1965 : Bucket := ([1702, 227, 627], [[7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1965 : b1965.2.all (fun w => decide (numericShortKey w = b1965.1)) = true := by decide +kernel

private theorem baseline1965 : (mixedCheck b1965 || distinguishes numericPairs b1965) = true := by
  rw [show mixedCheck b1965 = true from (numericMixedCheck_eq b1965).symm.trans (by decide +kernel : numericMixedCheck b1965 = true), Bool.true_or]

private theorem pass1965 : (mixedCheck b1965 || distinguishes numericPairs b1965 || distinguishes (singletonReturnKey 10) b1965) = true := by
  rw [baseline1965, Bool.true_or]

def b1966 : Bucket := ([1703, 225, 620], [[8, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs1966 : b1966.2.all (fun w => decide (numericShortKey w = b1966.1)) = true := by decide +kernel

private theorem baseline1966 : (mixedCheck b1966 || distinguishes numericPairs b1966) = true := by
  rw [show mixedCheck b1966 = true from (numericMixedCheck_eq b1966).symm.trans (by decide +kernel : numericMixedCheck b1966 = true), Bool.true_or]

private theorem pass1966 : (mixedCheck b1966 || distinguishes numericPairs b1966 || distinguishes (singletonReturnKey 10) b1966) = true := by
  rw [baseline1966, Bool.true_or]

def b1967 : Bucket := ([1703, 241, 687], [[11, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], [11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1967 : b1967.2.all (fun w => decide (numericShortKey w = b1967.1)) = true := by decide +kernel

private theorem baseline1967 : (mixedCheck b1967 || distinguishes numericPairs b1967) = true := by
  rw [show mixedCheck b1967 = true from (numericMixedCheck_eq b1967).symm.trans (by decide +kernel : numericMixedCheck b1967 = true), Bool.true_or]

private theorem pass1967 : (mixedCheck b1967 || distinguishes numericPairs b1967 || distinguishes (singletonReturnKey 10) b1967) = true := by
  rw [baseline1967, Bool.true_or]

def b1968 : Bucket := ([1704, 218, 586], [[7, 7, 5, 4, 2, 2, 1, 1]])

private theorem hs1968 : b1968.2.all (fun w => decide (numericShortKey w = b1968.1)) = true := by decide +kernel

private theorem baseline1968 : (mixedCheck b1968 || distinguishes numericPairs b1968) = true := by
  rw [show mixedCheck b1968 = true from (numericMixedCheck_eq b1968).symm.trans (by decide +kernel : numericMixedCheck b1968 = true), Bool.true_or]

private theorem pass1968 : (mixedCheck b1968 || distinguishes numericPairs b1968 || distinguishes (singletonReturnKey 10) b1968) = true := by
  rw [baseline1968, Bool.true_or]

def b1969 : Bucket := ([1704, 218, 592], [[7, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs1969 : b1969.2.all (fun w => decide (numericShortKey w = b1969.1)) = true := by decide +kernel

private theorem baseline1969 : (mixedCheck b1969 || distinguishes numericPairs b1969) = true := by
  rw [show mixedCheck b1969 = true from (numericMixedCheck_eq b1969).symm.trans (by decide +kernel : numericMixedCheck b1969 = true), Bool.true_or]

private theorem pass1969 : (mixedCheck b1969 || distinguishes numericPairs b1969 || distinguishes (singletonReturnKey 10) b1969) = true := by
  rw [baseline1969, Bool.true_or]

def b1970 : Bucket := ([1705, 228, 625], [[8, 8, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs1970 : b1970.2.all (fun w => decide (numericShortKey w = b1970.1)) = true := by decide +kernel

private theorem baseline1970 : (mixedCheck b1970 || distinguishes numericPairs b1970) = true := by
  rw [show mixedCheck b1970 = true from (numericMixedCheck_eq b1970).symm.trans (by decide +kernel : numericMixedCheck b1970 = true), Bool.true_or]

private theorem pass1970 : (mixedCheck b1970 || distinguishes numericPairs b1970 || distinguishes (singletonReturnKey 10) b1970) = true := by
  rw [baseline1970, Bool.true_or]

def b1971 : Bucket := ([1706, 240, 691], [[10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1971 : b1971.2.all (fun w => decide (numericShortKey w = b1971.1)) = true := by decide +kernel

private theorem baseline1971 : (mixedCheck b1971 || distinguishes numericPairs b1971) = true := by
  rw [show mixedCheck b1971 = true from (numericMixedCheck_eq b1971).symm.trans (by decide +kernel : numericMixedCheck b1971 = true), Bool.true_or]

private theorem pass1971 : (mixedCheck b1971 || distinguishes numericPairs b1971 || distinguishes (singletonReturnKey 10) b1971) = true := by
  rw [baseline1971, Bool.true_or]

def b1972 : Bucket := ([1708, 232, 650], [[9, 7, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1972 : b1972.2.all (fun w => decide (numericShortKey w = b1972.1)) = true := by decide +kernel

private theorem baseline1972 : (mixedCheck b1972 || distinguishes numericPairs b1972) = true := by
  rw [show mixedCheck b1972 = true from (numericMixedCheck_eq b1972).symm.trans (by decide +kernel : numericMixedCheck b1972 = true), Bool.true_or]

private theorem pass1972 : (mixedCheck b1972 || distinguishes numericPairs b1972 || distinguishes (singletonReturnKey 10) b1972) = true := by
  rw [baseline1972, Bool.true_or]

def b1973 : Bucket := ([1708, 233, 646], [[9, 8, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1973 : b1973.2.all (fun w => decide (numericShortKey w = b1973.1)) = true := by decide +kernel

private theorem baseline1973 : (mixedCheck b1973 || distinguishes numericPairs b1973) = true := by
  rw [show mixedCheck b1973 = true from (numericMixedCheck_eq b1973).symm.trans (by decide +kernel : numericMixedCheck b1973 = true), Bool.true_or]

private theorem pass1973 : (mixedCheck b1973 || distinguishes numericPairs b1973 || distinguishes (singletonReturnKey 10) b1973) = true := by
  rw [baseline1973, Bool.true_or]

def b1974 : Bucket := ([1709, 215, 582], [[7, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs1974 : b1974.2.all (fun w => decide (numericShortKey w = b1974.1)) = true := by decide +kernel

private theorem baseline1974 : (mixedCheck b1974 || distinguishes numericPairs b1974) = true := by
  rw [show mixedCheck b1974 = true from (numericMixedCheck_eq b1974).symm.trans (by decide +kernel : numericMixedCheck b1974 = true), Bool.true_or]

private theorem pass1974 : (mixedCheck b1974 || distinguishes numericPairs b1974 || distinguishes (singletonReturnKey 10) b1974) = true := by
  rw [baseline1974, Bool.true_or]

def b1975 : Bucket := ([1709, 228, 638], [[7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1975 : b1975.2.all (fun w => decide (numericShortKey w = b1975.1)) = true := by decide +kernel

private theorem baseline1975 : (mixedCheck b1975 || distinguishes numericPairs b1975) = true := by
  rw [show mixedCheck b1975 = true from (numericMixedCheck_eq b1975).symm.trans (by decide +kernel : numericMixedCheck b1975 = true), Bool.true_or]

private theorem pass1975 : (mixedCheck b1975 || distinguishes numericPairs b1975 || distinguishes (singletonReturnKey 10) b1975) = true := by
  rw [baseline1975, Bool.true_or]

def b1976 : Bucket := ([1710, 225, 628], [[7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1976 : b1976.2.all (fun w => decide (numericShortKey w = b1976.1)) = true := by decide +kernel

private theorem baseline1976 : (mixedCheck b1976 || distinguishes numericPairs b1976) = true := by
  rw [show mixedCheck b1976 = true from (numericMixedCheck_eq b1976).symm.trans (by decide +kernel : numericMixedCheck b1976 = true), Bool.true_or]

private theorem pass1976 : (mixedCheck b1976 || distinguishes numericPairs b1976 || distinguishes (singletonReturnKey 10) b1976) = true := by
  rw [baseline1976, Bool.true_or]

def b1977 : Bucket := ([1710, 229, 640], [[9, 4, 4, 3, 2, 2, 2, 2, 1], [9, 8, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs1977 : b1977.2.all (fun w => decide (numericShortKey w = b1977.1)) = true := by decide +kernel

private theorem baseline1977 : (mixedCheck b1977 || distinguishes numericPairs b1977) = true := by
  rw [show mixedCheck b1977 = true from (numericMixedCheck_eq b1977).symm.trans (by decide +kernel : numericMixedCheck b1977 = true), Bool.true_or]

private theorem pass1977 : (mixedCheck b1977 || distinguishes numericPairs b1977 || distinguishes (singletonReturnKey 10) b1977) = true := by
  rw [baseline1977, Bool.true_or]

def b1978 : Bucket := ([1710, 232, 658], [[8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1978 : b1978.2.all (fun w => decide (numericShortKey w = b1978.1)) = true := by decide +kernel

private theorem baseline1978 : (mixedCheck b1978 || distinguishes numericPairs b1978) = true := by
  rw [show mixedCheck b1978 = true from (numericMixedCheck_eq b1978).symm.trans (by decide +kernel : numericMixedCheck b1978 = true), Bool.true_or]

private theorem pass1978 : (mixedCheck b1978 || distinguishes numericPairs b1978 || distinguishes (singletonReturnKey 10) b1978) = true := by
  rw [baseline1978, Bool.true_or]

def b1979 : Bucket := ([1710, 236, 680], [[9, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1979 : b1979.2.all (fun w => decide (numericShortKey w = b1979.1)) = true := by decide +kernel

private theorem baseline1979 : (mixedCheck b1979 || distinguishes numericPairs b1979) = true := by
  rw [show mixedCheck b1979 = true from (numericMixedCheck_eq b1979).symm.trans (by decide +kernel : numericMixedCheck b1979 = true), Bool.true_or]

private theorem pass1979 : (mixedCheck b1979 || distinguishes numericPairs b1979 || distinguishes (singletonReturnKey 10) b1979) = true := by
  rw [baseline1979, Bool.true_or]

def b1980 : Bucket := ([1711, 240, 685], [[10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1980 : b1980.2.all (fun w => decide (numericShortKey w = b1980.1)) = true := by decide +kernel

private theorem baseline1980 : (mixedCheck b1980 || distinguishes numericPairs b1980) = true := by
  rw [show mixedCheck b1980 = true from (numericMixedCheck_eq b1980).symm.trans (by decide +kernel : numericMixedCheck b1980 = true), Bool.true_or]

private theorem pass1980 : (mixedCheck b1980 || distinguishes numericPairs b1980 || distinguishes (singletonReturnKey 10) b1980) = true := by
  rw [baseline1980, Bool.true_or]

def b1981 : Bucket := ([1712, 238, 668], [[9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1981 : b1981.2.all (fun w => decide (numericShortKey w = b1981.1)) = true := by decide +kernel

private theorem baseline1981 : (mixedCheck b1981 || distinguishes numericPairs b1981) = true := by
  rw [show mixedCheck b1981 = true from (numericMixedCheck_eq b1981).symm.trans (by decide +kernel : numericMixedCheck b1981 = true), Bool.true_or]

private theorem pass1981 : (mixedCheck b1981 || distinguishes numericPairs b1981 || distinguishes (singletonReturnKey 10) b1981) = true := by
  rw [baseline1981, Bool.true_or]

def b1982 : Bucket := ([1712, 241, 686], [[11, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], [11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1982 : b1982.2.all (fun w => decide (numericShortKey w = b1982.1)) = true := by decide +kernel

private theorem baseline1982 : (mixedCheck b1982 || distinguishes numericPairs b1982) = true := by
  rw [show mixedCheck b1982 = true from (numericMixedCheck_eq b1982).symm.trans (by decide +kernel : numericMixedCheck b1982 = true), Bool.true_or]

private theorem pass1982 : (mixedCheck b1982 || distinguishes numericPairs b1982 || distinguishes (singletonReturnKey 10) b1982) = true := by
  rw [baseline1982, Bool.true_or]

def b1983 : Bucket := ([1713, 218, 588], [[6, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs1983 : b1983.2.all (fun w => decide (numericShortKey w = b1983.1)) = true := by decide +kernel

private theorem baseline1983 : (mixedCheck b1983 || distinguishes numericPairs b1983) = true := by
  rw [show mixedCheck b1983 = true from (numericMixedCheck_eq b1983).symm.trans (by decide +kernel : numericMixedCheck b1983 = true), Bool.true_or]

private theorem pass1983 : (mixedCheck b1983 || distinguishes numericPairs b1983 || distinguishes (singletonReturnKey 10) b1983) = true := by
  rw [baseline1983, Bool.true_or]

def chunk30 : List Bucket := [b1920, b1921, b1922, b1923, b1924, b1925, b1926, b1927, b1928, b1929, b1930, b1931, b1932, b1933, b1934, b1935, b1936, b1937, b1938, b1939, b1940, b1941, b1942, b1943, b1944, b1945, b1946, b1947, b1948, b1949, b1950, b1951, b1952, b1953, b1954, b1955, b1956, b1957, b1958, b1959, b1960, b1961, b1962, b1963, b1964, b1965, b1966, b1967, b1968, b1969, b1970, b1971, b1972, b1973, b1974, b1975, b1976, b1977, b1978, b1979, b1980, b1981, b1982, b1983]

theorem chunk30_checks : chunk30.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, Bool.true_and, pass1920, pass1921, pass1922, pass1923, pass1924, pass1925, pass1926, pass1927, pass1928, pass1929, pass1930, pass1931, pass1932, pass1933, pass1934, pass1935, pass1936, pass1937, pass1938, pass1939, pass1940, pass1941, pass1942, pass1943, pass1944, pass1945, pass1946, pass1947, pass1948, pass1949, pass1950, pass1951, pass1952, pass1953, pass1954, pass1955, pass1956, pass1957, pass1958, pass1959, pass1960, pass1961, pass1962, pass1963, pass1964, pass1965, pass1966, pass1967, pass1968, pass1969, pass1970, pass1971, pass1972, pass1973, pass1974, pass1975, pass1976, pass1977, pass1978, pass1979, pass1980, pass1981, pass1982, pass1983]

theorem chunk30_keys : chunk30.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, Bool.true_and, hs1920, hs1921, hs1922, hs1923, hs1924, hs1925, hs1926, hs1927, hs1928, hs1929, hs1930, hs1931, hs1932, hs1933, hs1934, hs1935, hs1936, hs1937, hs1938, hs1939, hs1940, hs1941, hs1942, hs1943, hs1944, hs1945, hs1946, hs1947, hs1948, hs1949, hs1950, hs1951, hs1952, hs1953, hs1954, hs1955, hs1956, hs1957, hs1958, hs1959, hs1960, hs1961, hs1962, hs1963, hs1964, hs1965, hs1966, hs1967, hs1968, hs1969, hs1970, hs1971, hs1972, hs1973, hs1974, hs1975, hs1976, hs1977, hs1978, hs1979, hs1980, hs1981, hs1982, hs1983]

end AllDiagrams.NumericCompact29
