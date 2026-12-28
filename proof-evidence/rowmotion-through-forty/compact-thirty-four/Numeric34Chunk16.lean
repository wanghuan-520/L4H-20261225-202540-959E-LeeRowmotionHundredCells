import PeriodPrefix

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2048 : Bucket := ([2103, 324, 974], [[10, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2048 : b2048.2.all (fun w => decide (numericShortKey w = b2048.1)) = true := by decide +kernel

private theorem pass2048 : (mixedCheck b2048 || distinguishes numericPairs b2048) = true := by
  rw [show mixedCheck b2048 = true from (numericMixedCheck_eq b2048).symm.trans (by decide +kernel : numericMixedCheck b2048 = true), Bool.true_or]

def b2049 : Bucket := ([2104, 310, 859], [[7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2049 : b2049.2.all (fun w => decide (numericShortKey w = b2049.1)) = true := by decide +kernel

private theorem pass2049 : (mixedCheck b2049 || distinguishes numericPairs b2049) = true := by
  rw [show mixedCheck b2049 = true from (numericMixedCheck_eq b2049).symm.trans (by decide +kernel : numericMixedCheck b2049 = true), Bool.true_or]

def b2050 : Bucket := ([2105, 277, 785], [[8, 4, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs2050 : b2050.2.all (fun w => decide (numericShortKey w = b2050.1)) = true := by decide +kernel

private theorem pass2050 : (mixedCheck b2050 || distinguishes numericPairs b2050) = true := by
  rw [show mixedCheck b2050 = true from (numericMixedCheck_eq b2050).symm.trans (by decide +kernel : numericMixedCheck b2050 = true), Bool.true_or]

def b2051 : Bucket := ([2105, 290, 840], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2051 : b2051.2.all (fun w => decide (numericShortKey w = b2051.1)) = true := by decide +kernel

private theorem pass2051 : (mixedCheck b2051 || distinguishes numericPairs b2051) = true := by
  rw [show mixedCheck b2051 = true from (numericMixedCheck_eq b2051).symm.trans (by decide +kernel : numericMixedCheck b2051 = true), Bool.true_or]

def b2052 : Bucket := ([2105, 321, 986], [[10, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2052 : b2052.2.all (fun w => decide (numericShortKey w = b2052.1)) = true := by decide +kernel

private theorem pass2052 : (mixedCheck b2052 || distinguishes numericPairs b2052) = true := by
  rw [show mixedCheck b2052 = true from (numericMixedCheck_eq b2052).symm.trans (by decide +kernel : numericMixedCheck b2052 = true), Bool.true_or]

def b2053 : Bucket := ([2106, 324, 934], [[12, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2053 : b2053.2.all (fun w => decide (numericShortKey w = b2053.1)) = true := by decide +kernel

private theorem pass2053 : (mixedCheck b2053 || distinguishes numericPairs b2053) = true := by
  rw [show mixedCheck b2053 = true from (numericMixedCheck_eq b2053).symm.trans (by decide +kernel : numericMixedCheck b2053 = true), Bool.true_or]

def b2054 : Bucket := ([2107, 281, 802], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2054 : b2054.2.all (fun w => decide (numericShortKey w = b2054.1)) = true := by decide +kernel

private theorem pass2054 : (mixedCheck b2054 || distinguishes numericPairs b2054) = true := by
  rw [show mixedCheck b2054 = true from (numericMixedCheck_eq b2054).symm.trans (by decide +kernel : numericMixedCheck b2054 = true), Bool.true_or]

def b2055 : Bucket := ([2107, 306, 874], [[7, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2055 : b2055.2.all (fun w => decide (numericShortKey w = b2055.1)) = true := by decide +kernel

private theorem pass2055 : (mixedCheck b2055 || distinguishes numericPairs b2055) = true := by
  rw [show mixedCheck b2055 = true from (numericMixedCheck_eq b2055).symm.trans (by decide +kernel : numericMixedCheck b2055 = true), Bool.true_or]

def b2056 : Bucket := ([2107, 322, 952], [[9, 9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2056 : b2056.2.all (fun w => decide (numericShortKey w = b2056.1)) = true := by decide +kernel

private theorem pass2056 : (mixedCheck b2056 || distinguishes numericPairs b2056) = true := by
  rw [show mixedCheck b2056 = true from (numericMixedCheck_eq b2056).symm.trans (by decide +kernel : numericMixedCheck b2056 = true), Bool.true_or]

def b2057 : Bucket := ([2107, 327, 1025], [[12, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2057 : b2057.2.all (fun w => decide (numericShortKey w = b2057.1)) = true := by decide +kernel

private theorem pass2057 : (mixedCheck b2057 || distinguishes numericPairs b2057) = true := by
  rw [show mixedCheck b2057 = true from (numericMixedCheck_eq b2057).symm.trans (by decide +kernel : numericMixedCheck b2057 = true), Bool.true_or]

def b2058 : Bucket := ([2109, 289, 826], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2058 : b2058.2.all (fun w => decide (numericShortKey w = b2058.1)) = true := by decide +kernel

private theorem pass2058 : (mixedCheck b2058 || distinguishes numericPairs b2058) = true := by
  rw [show mixedCheck b2058 = true from (numericMixedCheck_eq b2058).symm.trans (by decide +kernel : numericMixedCheck b2058 = true), Bool.true_or]

def b2059 : Bucket := ([2109, 301, 923], [[8, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2059 : b2059.2.all (fun w => decide (numericShortKey w = b2059.1)) = true := by decide +kernel

private theorem pass2059 : (mixedCheck b2059 || distinguishes numericPairs b2059) = true := by
  rw [show mixedCheck b2059 = true from (numericMixedCheck_eq b2059).symm.trans (by decide +kernel : numericMixedCheck b2059 = true), Bool.true_or]

def b2060 : Bucket := ([2109, 307, 884], [[8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2060 : b2060.2.all (fun w => decide (numericShortKey w = b2060.1)) = true := by decide +kernel

private theorem pass2060 : (mixedCheck b2060 || distinguishes numericPairs b2060) = true := by
  rw [show mixedCheck b2060 = true from (numericMixedCheck_eq b2060).symm.trans (by decide +kernel : numericMixedCheck b2060 = true), Bool.true_or]

def b2061 : Bucket := ([2109, 328, 987], [[12, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2061 : b2061.2.all (fun w => decide (numericShortKey w = b2061.1)) = true := by decide +kernel

private theorem pass2061 : (mixedCheck b2061 || distinguishes numericPairs b2061) = true := by
  rw [show mixedCheck b2061 = true from (numericMixedCheck_eq b2061).symm.trans (by decide +kernel : numericMixedCheck b2061 = true), Bool.true_or]

def b2062 : Bucket := ([2111, 287, 817], [[5, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2062 : b2062.2.all (fun w => decide (numericShortKey w = b2062.1)) = true := by decide +kernel

private theorem pass2062 : (mixedCheck b2062 || distinguishes numericPairs b2062) = true := by
  rw [show mixedCheck b2062 = true from (numericMixedCheck_eq b2062).symm.trans (by decide +kernel : numericMixedCheck b2062 = true), Bool.true_or]

def b2063 : Bucket := ([2113, 278, 785], [[6, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2063 : b2063.2.all (fun w => decide (numericShortKey w = b2063.1)) = true := by decide +kernel

private theorem pass2063 : (mixedCheck b2063 || distinguishes numericPairs b2063) = true := by
  rw [show mixedCheck b2063 = true from (numericMixedCheck_eq b2063).symm.trans (by decide +kernel : numericMixedCheck b2063 = true), Bool.true_or]

def b2064 : Bucket := ([2113, 316, 952], [[9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2064 : b2064.2.all (fun w => decide (numericShortKey w = b2064.1)) = true := by decide +kernel

private theorem pass2064 : (mixedCheck b2064 || distinguishes numericPairs b2064) = true := by
  rw [show mixedCheck b2064 = true from (numericMixedCheck_eq b2064).symm.trans (by decide +kernel : numericMixedCheck b2064 = true), Bool.true_or]

def b2065 : Bucket := ([2114, 281, 791], [[5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2065 : b2065.2.all (fun w => decide (numericShortKey w = b2065.1)) = true := by decide +kernel

private theorem pass2065 : (mixedCheck b2065 || distinguishes numericPairs b2065) = true := by
  rw [show mixedCheck b2065 = true from (numericMixedCheck_eq b2065).symm.trans (by decide +kernel : numericMixedCheck b2065 = true), Bool.true_or]

def b2066 : Bucket := ([2114, 305, 877], [[6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2066 : b2066.2.all (fun w => decide (numericShortKey w = b2066.1)) = true := by decide +kernel

private theorem pass2066 : (mixedCheck b2066 || distinguishes numericPairs b2066) = true := by
  rw [show mixedCheck b2066 = true from (numericMixedCheck_eq b2066).symm.trans (by decide +kernel : numericMixedCheck b2066 = true), Bool.true_or]

def b2067 : Bucket := ([2115, 320, 980], [[10, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2067 : b2067.2.all (fun w => decide (numericShortKey w = b2067.1)) = true := by decide +kernel

private theorem pass2067 : (mixedCheck b2067 || distinguishes numericPairs b2067) = true := by
  rw [show mixedCheck b2067 = true from (numericMixedCheck_eq b2067).symm.trans (by decide +kernel : numericMixedCheck b2067 = true), Bool.true_or]

def b2068 : Bucket := ([2116, 279, 744], [[7, 7, 7, 4, 3, 3, 3]])

private theorem hs2068 : b2068.2.all (fun w => decide (numericShortKey w = b2068.1)) = true := by decide +kernel

private theorem pass2068 : (mixedCheck b2068 || distinguishes numericPairs b2068) = true := by
  rw [show mixedCheck b2068 = true from (numericMixedCheck_eq b2068).symm.trans (by decide +kernel : numericMixedCheck b2068 = true), Bool.true_or]

def b2069 : Bucket := ([2116, 290, 820], [[5, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2069 : b2069.2.all (fun w => decide (numericShortKey w = b2069.1)) = true := by decide +kernel

private theorem pass2069 : (mixedCheck b2069 || distinguishes numericPairs b2069) = true := by
  rw [show mixedCheck b2069 = true from (numericMixedCheck_eq b2069).symm.trans (by decide +kernel : numericMixedCheck b2069 = true), Bool.true_or]

def b2070 : Bucket := ([2116, 293, 853], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2070 : b2070.2.all (fun w => decide (numericShortKey w = b2070.1)) = true := by decide +kernel

private theorem pass2070 : (mixedCheck b2070 || distinguishes numericPairs b2070) = true := by
  rw [show mixedCheck b2070 = true from (numericMixedCheck_eq b2070).symm.trans (by decide +kernel : numericMixedCheck b2070 = true), Bool.true_or]

def b2071 : Bucket := ([2117, 281, 780], [[5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs2071 : b2071.2.all (fun w => decide (numericShortKey w = b2071.1)) = true := by decide +kernel

private theorem pass2071 : (mixedCheck b2071 || distinguishes numericPairs b2071) = true := by
  rw [show mixedCheck b2071 = true from (numericMixedCheck_eq b2071).symm.trans (by decide +kernel : numericMixedCheck b2071 = true), Bool.true_or]

def b2072 : Bucket := ([2118, 274, 780], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2072 : b2072.2.all (fun w => decide (numericShortKey w = b2072.1)) = true := by decide +kernel

private theorem pass2072 : (mixedCheck b2072 || distinguishes numericPairs b2072) = true := by
  rw [show mixedCheck b2072 = true from (numericMixedCheck_eq b2072).symm.trans (by decide +kernel : numericMixedCheck b2072 = true), Bool.true_or]

def b2073 : Bucket := ([2118, 305, 938], [[9, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2073 : b2073.2.all (fun w => decide (numericShortKey w = b2073.1)) = true := by decide +kernel

private theorem pass2073 : (mixedCheck b2073 || distinguishes numericPairs b2073) = true := by
  rw [show mixedCheck b2073 = true from (numericMixedCheck_eq b2073).symm.trans (by decide +kernel : numericMixedCheck b2073 = true), Bool.true_or]

def b2074 : Bucket := ([2119, 307, 887], [[7, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2074 : b2074.2.all (fun w => decide (numericShortKey w = b2074.1)) = true := by decide +kernel

private theorem pass2074 : (mixedCheck b2074 || distinguishes numericPairs b2074) = true := by
  rw [show mixedCheck b2074 = true from (numericMixedCheck_eq b2074).symm.trans (by decide +kernel : numericMixedCheck b2074 = true), Bool.true_or]

def b2075 : Bucket := ([2120, 274, 744], [[7, 7, 5, 4, 4, 4, 3], [7, 7, 7, 6, 3, 2, 2]])

private theorem hs2075 : b2075.2.all (fun w => decide (numericShortKey w = b2075.1)) = true := by decide +kernel

private theorem pass2075 : (mixedCheck b2075 || distinguishes numericPairs b2075) = true := by
  rw [show mixedCheck b2075 = true from (numericMixedCheck_eq b2075).symm.trans (by decide +kernel : numericMixedCheck b2075 = true), Bool.true_or]

def b2076 : Bucket := ([2120, 275, 759], [[6, 6, 6, 6, 4, 3, 1, 1, 1]])

private theorem hs2076 : b2076.2.all (fun w => decide (numericShortKey w = b2076.1)) = true := by decide +kernel

private theorem pass2076 : (mixedCheck b2076 || distinguishes numericPairs b2076) = true := by
  rw [show mixedCheck b2076 = true from (numericMixedCheck_eq b2076).symm.trans (by decide +kernel : numericMixedCheck b2076 = true), Bool.true_or]

def b2077 : Bucket := ([2120, 280, 760], [[6, 6, 6, 3, 3, 3, 3, 3, 1]])

private theorem hs2077 : b2077.2.all (fun w => decide (numericShortKey w = b2077.1)) = true := by decide +kernel

private theorem pass2077 : (mixedCheck b2077 || distinguishes numericPairs b2077) = true := by
  rw [show mixedCheck b2077 = true from (numericMixedCheck_eq b2077).symm.trans (by decide +kernel : numericMixedCheck b2077 = true), Bool.true_or]

def b2078 : Bucket := ([2121, 296, 850], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2078 : b2078.2.all (fun w => decide (numericShortKey w = b2078.1)) = true := by decide +kernel

private theorem pass2078 : (mixedCheck b2078 || distinguishes numericPairs b2078) = true := by
  rw [show mixedCheck b2078 = true from (numericMixedCheck_eq b2078).symm.trans (by decide +kernel : numericMixedCheck b2078 = true), Bool.true_or]

def b2079 : Bucket := ([2122, 299, 835], [[6, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2079 : b2079.2.all (fun w => decide (numericShortKey w = b2079.1)) = true := by decide +kernel

private theorem pass2079 : (mixedCheck b2079 || distinguishes numericPairs b2079) = true := by
  rw [show mixedCheck b2079 = true from (numericMixedCheck_eq b2079).symm.trans (by decide +kernel : numericMixedCheck b2079 = true), Bool.true_or]

def b2080 : Bucket := ([2125, 277, 777], [[8, 5, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs2080 : b2080.2.all (fun w => decide (numericShortKey w = b2080.1)) = true := by decide +kernel

private theorem pass2080 : (mixedCheck b2080 || distinguishes numericPairs b2080) = true := by
  rw [show mixedCheck b2080 = true from (numericMixedCheck_eq b2080).symm.trans (by decide +kernel : numericMixedCheck b2080 = true), Bool.true_or]

def b2081 : Bucket := ([2125, 296, 870], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2081 : b2081.2.all (fun w => decide (numericShortKey w = b2081.1)) = true := by decide +kernel

private theorem pass2081 : (mixedCheck b2081 || distinguishes numericPairs b2081) = true := by
  rw [show mixedCheck b2081 = true from (numericMixedCheck_eq b2081).symm.trans (by decide +kernel : numericMixedCheck b2081 = true), Bool.true_or]

def b2082 : Bucket := ([2125, 305, 940], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2082 : b2082.2.all (fun w => decide (numericShortKey w = b2082.1)) = true := by decide +kernel

private theorem pass2082 : (mixedCheck b2082 || distinguishes numericPairs b2082) = true := by
  rw [show mixedCheck b2082 = true from (numericMixedCheck_eq b2082).symm.trans (by decide +kernel : numericMixedCheck b2082 = true), Bool.true_or]

def b2083 : Bucket := ([2125, 315, 904], [[7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2083 : b2083.2.all (fun w => decide (numericShortKey w = b2083.1)) = true := by decide +kernel

private theorem pass2083 : (mixedCheck b2083 || distinguishes numericPairs b2083) = true := by
  rw [show mixedCheck b2083 = true from (numericMixedCheck_eq b2083).symm.trans (by decide +kernel : numericMixedCheck b2083 = true), Bool.true_or]

def b2084 : Bucket := ([2125, 319, 952], [[9, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2084 : b2084.2.all (fun w => decide (numericShortKey w = b2084.1)) = true := by decide +kernel

private theorem pass2084 : (mixedCheck b2084 || distinguishes numericPairs b2084) = true := by
  rw [show mixedCheck b2084 = true from (numericMixedCheck_eq b2084).symm.trans (by decide +kernel : numericMixedCheck b2084 = true), Bool.true_or]

def b2085 : Bucket := ([2126, 284, 798], [[5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2085 : b2085.2.all (fun w => decide (numericShortKey w = b2085.1)) = true := by decide +kernel

private theorem pass2085 : (mixedCheck b2085 || distinguishes numericPairs b2085) = true := by
  rw [show mixedCheck b2085 = true from (numericMixedCheck_eq b2085).symm.trans (by decide +kernel : numericMixedCheck b2085 = true), Bool.true_or]

def b2086 : Bucket := ([2126, 305, 851], [[7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2086 : b2086.2.all (fun w => decide (numericShortKey w = b2086.1)) = true := by decide +kernel

private theorem pass2086 : (mixedCheck b2086 || distinguishes numericPairs b2086) = true := by
  rw [show mixedCheck b2086 = true from (numericMixedCheck_eq b2086).symm.trans (by decide +kernel : numericMixedCheck b2086 = true), Bool.true_or]

def b2087 : Bucket := ([2128, 266, 722], [[6, 5, 5, 5, 5, 4, 2, 1, 1]])

private theorem hs2087 : b2087.2.all (fun w => decide (numericShortKey w = b2087.1)) = true := by decide +kernel

private theorem pass2087 : (mixedCheck b2087 || distinguishes numericPairs b2087) = true := by
  rw [show mixedCheck b2087 = true from (numericMixedCheck_eq b2087).symm.trans (by decide +kernel : numericMixedCheck b2087 = true), Bool.true_or]

def b2088 : Bucket := ([2128, 324, 960], [[11, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2088 : b2088.2.all (fun w => decide (numericShortKey w = b2088.1)) = true := by decide +kernel

private theorem pass2088 : (mixedCheck b2088 || distinguishes numericPairs b2088) = true := by
  rw [show mixedCheck b2088 = true from (numericMixedCheck_eq b2088).symm.trans (by decide +kernel : numericMixedCheck b2088 = true), Bool.true_or]

def b2089 : Bucket := ([2130, 310, 955], [[8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2089 : b2089.2.all (fun w => decide (numericShortKey w = b2089.1)) = true := by decide +kernel

private theorem pass2089 : (mixedCheck b2089 || distinguishes numericPairs b2089) = true := by
  rw [show mixedCheck b2089 = true from (numericMixedCheck_eq b2089).symm.trans (by decide +kernel : numericMixedCheck b2089 = true), Bool.true_or]

def b2090 : Bucket := ([2131, 274, 762], [[6, 6, 6, 5, 5, 3, 1, 1, 1]])

private theorem hs2090 : b2090.2.all (fun w => decide (numericShortKey w = b2090.1)) = true := by decide +kernel

private theorem pass2090 : (mixedCheck b2090 || distinguishes numericPairs b2090) = true := by
  rw [show mixedCheck b2090 = true from (numericMixedCheck_eq b2090).symm.trans (by decide +kernel : numericMixedCheck b2090 = true), Bool.true_or]

def b2091 : Bucket := ([2134, 290, 820], [[5, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2091 : b2091.2.all (fun w => decide (numericShortKey w = b2091.1)) = true := by decide +kernel

private theorem pass2091 : (mixedCheck b2091 || distinguishes numericPairs b2091) = true := by
  rw [show mixedCheck b2091 = true from (numericMixedCheck_eq b2091).symm.trans (by decide +kernel : numericMixedCheck b2091 = true), Bool.true_or]

def b2092 : Bucket := ([2134, 324, 966], [[11, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2092 : b2092.2.all (fun w => decide (numericShortKey w = b2092.1)) = true := by decide +kernel

private theorem pass2092 : (mixedCheck b2092 || distinguishes numericPairs b2092) = true := by
  rw [show mixedCheck b2092 = true from (numericMixedCheck_eq b2092).symm.trans (by decide +kernel : numericMixedCheck b2092 = true), Bool.true_or]

def b2093 : Bucket := ([2135, 275, 765], [[6, 6, 6, 5, 4, 4, 1, 1, 1]])

private theorem hs2093 : b2093.2.all (fun w => decide (numericShortKey w = b2093.1)) = true := by decide +kernel

private theorem pass2093 : (mixedCheck b2093 || distinguishes numericPairs b2093) = true := by
  rw [show mixedCheck b2093 = true from (numericMixedCheck_eq b2093).symm.trans (by decide +kernel : numericMixedCheck b2093 = true), Bool.true_or]

def b2094 : Bucket := ([2135, 301, 842], [[6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2094 : b2094.2.all (fun w => decide (numericShortKey w = b2094.1)) = true := by decide +kernel

private theorem pass2094 : (mixedCheck b2094 || distinguishes numericPairs b2094) = true := by
  rw [show mixedCheck b2094 = true from (numericMixedCheck_eq b2094).symm.trans (by decide +kernel : numericMixedCheck b2094 = true), Bool.true_or]

def b2095 : Bucket := ([2135, 306, 867], [[7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2095 : b2095.2.all (fun w => decide (numericShortKey w = b2095.1)) = true := by decide +kernel

private theorem pass2095 : (mixedCheck b2095 || distinguishes numericPairs b2095) = true := by
  rw [show mixedCheck b2095 = true from (numericMixedCheck_eq b2095).symm.trans (by decide +kernel : numericMixedCheck b2095 = true), Bool.true_or]

def b2096 : Bucket := ([2135, 312, 886], [[7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2096 : b2096.2.all (fun w => decide (numericShortKey w = b2096.1)) = true := by decide +kernel

private theorem pass2096 : (mixedCheck b2096 || distinguishes numericPairs b2096) = true := by
  rw [show mixedCheck b2096 = true from (numericMixedCheck_eq b2096).symm.trans (by decide +kernel : numericMixedCheck b2096 = true), Bool.true_or]

def b2097 : Bucket := ([2136, 286, 801], [[5, 5, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2097 : b2097.2.all (fun w => decide (numericShortKey w = b2097.1)) = true := by decide +kernel

private theorem pass2097 : (mixedCheck b2097 || distinguishes numericPairs b2097) = true := by
  rw [show mixedCheck b2097 = true from (numericMixedCheck_eq b2097).symm.trans (by decide +kernel : numericMixedCheck b2097 = true), Bool.true_or]

def b2098 : Bucket := ([2136, 317, 944], [[10, 10, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2098 : b2098.2.all (fun w => decide (numericShortKey w = b2098.1)) = true := by decide +kernel

private theorem pass2098 : (mixedCheck b2098 || distinguishes numericPairs b2098) = true := by
  rw [show mixedCheck b2098 = true from (numericMixedCheck_eq b2098).symm.trans (by decide +kernel : numericMixedCheck b2098 = true), Bool.true_or]

def b2099 : Bucket := ([2137, 280, 795], [[5, 5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2099 : b2099.2.all (fun w => decide (numericShortKey w = b2099.1)) = true := by decide +kernel

private theorem pass2099 : (mixedCheck b2099 || distinguishes numericPairs b2099) = true := by
  rw [show mixedCheck b2099 = true from (numericMixedCheck_eq b2099).symm.trans (by decide +kernel : numericMixedCheck b2099 = true), Bool.true_or]

def b2100 : Bucket := ([2137, 294, 840], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2100 : b2100.2.all (fun w => decide (numericShortKey w = b2100.1)) = true := by decide +kernel

private theorem pass2100 : (mixedCheck b2100 || distinguishes numericPairs b2100) = true := by
  rw [show mixedCheck b2100 = true from (numericMixedCheck_eq b2100).symm.trans (by decide +kernel : numericMixedCheck b2100 = true), Bool.true_or]

def b2101 : Bucket := ([2137, 325, 979], [[12, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2101 : b2101.2.all (fun w => decide (numericShortKey w = b2101.1)) = true := by decide +kernel

private theorem pass2101 : (mixedCheck b2101 || distinguishes numericPairs b2101) = true := by
  rw [show mixedCheck b2101 = true from (numericMixedCheck_eq b2101).symm.trans (by decide +kernel : numericMixedCheck b2101 = true), Bool.true_or]

def b2102 : Bucket := ([2138, 311, 952], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2102 : b2102.2.all (fun w => decide (numericShortKey w = b2102.1)) = true := by decide +kernel

private theorem pass2102 : (mixedCheck b2102 || distinguishes numericPairs b2102) = true := by
  rw [show mixedCheck b2102 = true from (numericMixedCheck_eq b2102).symm.trans (by decide +kernel : numericMixedCheck b2102 = true), Bool.true_or]

def b2103 : Bucket := ([2138, 323, 1010], [[10, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2103 : b2103.2.all (fun w => decide (numericShortKey w = b2103.1)) = true := by decide +kernel

private theorem pass2103 : (mixedCheck b2103 || distinguishes numericPairs b2103) = true := by
  rw [show mixedCheck b2103 = true from (numericMixedCheck_eq b2103).symm.trans (by decide +kernel : numericMixedCheck b2103 = true), Bool.true_or]

def b2104 : Bucket := ([2139, 289, 824], [[5, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2104 : b2104.2.all (fun w => decide (numericShortKey w = b2104.1)) = true := by decide +kernel

private theorem pass2104 : (mixedCheck b2104 || distinguishes numericPairs b2104) = true := by
  rw [show mixedCheck b2104 = true from (numericMixedCheck_eq b2104).symm.trans (by decide +kernel : numericMixedCheck b2104 = true), Bool.true_or]

def b2105 : Bucket := ([2139, 313, 963], [[8, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2105 : b2105.2.all (fun w => decide (numericShortKey w = b2105.1)) = true := by decide +kernel

private theorem pass2105 : (mixedCheck b2105 || distinguishes numericPairs b2105) = true := by
  rw [show mixedCheck b2105 = true from (numericMixedCheck_eq b2105).symm.trans (by decide +kernel : numericMixedCheck b2105 = true), Bool.true_or]

def b2106 : Bucket := ([2139, 318, 988], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2106 : b2106.2.all (fun w => decide (numericShortKey w = b2106.1)) = true := by decide +kernel

private theorem pass2106 : (mixedCheck b2106 || distinguishes numericPairs b2106) = true := by
  rw [show mixedCheck b2106 = true from (numericMixedCheck_eq b2106).symm.trans (by decide +kernel : numericMixedCheck b2106 = true), Bool.true_or]

def b2107 : Bucket := ([2140, 303, 877], [[7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2107 : b2107.2.all (fun w => decide (numericShortKey w = b2107.1)) = true := by decide +kernel

private theorem pass2107 : (mixedCheck b2107 || distinguishes numericPairs b2107) = true := by
  rw [show mixedCheck b2107 = true from (numericMixedCheck_eq b2107).symm.trans (by decide +kernel : numericMixedCheck b2107 = true), Bool.true_or]

def b2108 : Bucket := ([2140, 314, 889], [[7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2108 : b2108.2.all (fun w => decide (numericShortKey w = b2108.1)) = true := by decide +kernel

private theorem pass2108 : (mixedCheck b2108 || distinguishes numericPairs b2108) = true := by
  rw [show mixedCheck b2108 = true from (numericMixedCheck_eq b2108).symm.trans (by decide +kernel : numericMixedCheck b2108 = true), Bool.true_or]

def b2109 : Bucket := ([2140, 324, 988], [[10, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2109 : b2109.2.all (fun w => decide (numericShortKey w = b2109.1)) = true := by decide +kernel

private theorem pass2109 : (mixedCheck b2109 || distinguishes numericPairs b2109) = true := by
  rw [show mixedCheck b2109 = true from (numericMixedCheck_eq b2109).symm.trans (by decide +kernel : numericMixedCheck b2109 = true), Bool.true_or]

def b2110 : Bucket := ([2141, 297, 868], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2110 : b2110.2.all (fun w => decide (numericShortKey w = b2110.1)) = true := by decide +kernel

private theorem pass2110 : (mixedCheck b2110 || distinguishes numericPairs b2110) = true := by
  rw [show mixedCheck b2110 = true from (numericMixedCheck_eq b2110).symm.trans (by decide +kernel : numericMixedCheck b2110 = true), Bool.true_or]

def b2111 : Bucket := ([2141, 320, 995], [[10, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2111 : b2111.2.all (fun w => decide (numericShortKey w = b2111.1)) = true := by decide +kernel

private theorem pass2111 : (mixedCheck b2111 || distinguishes numericPairs b2111) = true := by
  rw [show mixedCheck b2111 = true from (numericMixedCheck_eq b2111).symm.trans (by decide +kernel : numericMixedCheck b2111 = true), Bool.true_or]

def b2112 : Bucket := ([2142, 280, 791], [[6, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2112 : b2112.2.all (fun w => decide (numericShortKey w = b2112.1)) = true := by decide +kernel

private theorem pass2112 : (mixedCheck b2112 || distinguishes numericPairs b2112) = true := by
  rw [show mixedCheck b2112 = true from (numericMixedCheck_eq b2112).symm.trans (by decide +kernel : numericMixedCheck b2112 = true), Bool.true_or]

def b2113 : Bucket := ([2142, 325, 1006], [[11, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2113 : b2113.2.all (fun w => decide (numericShortKey w = b2113.1)) = true := by decide +kernel

private theorem pass2113 : (mixedCheck b2113 || distinguishes numericPairs b2113) = true := by
  rw [show mixedCheck b2113 = true from (numericMixedCheck_eq b2113).symm.trans (by decide +kernel : numericMixedCheck b2113 = true), Bool.true_or]

def b2114 : Bucket := ([2143, 290, 816], [[5, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2114 : b2114.2.all (fun w => decide (numericShortKey w = b2114.1)) = true := by decide +kernel

private theorem pass2114 : (mixedCheck b2114 || distinguishes numericPairs b2114) = true := by
  rw [show mixedCheck b2114 = true from (numericMixedCheck_eq b2114).symm.trans (by decide +kernel : numericMixedCheck b2114 = true), Bool.true_or]

def b2115 : Bucket := ([2143, 299, 880], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2115 : b2115.2.all (fun w => decide (numericShortKey w = b2115.1)) = true := by decide +kernel

private theorem pass2115 : (mixedCheck b2115 || distinguishes numericPairs b2115) = true := by
  rw [show mixedCheck b2115 = true from (numericMixedCheck_eq b2115).symm.trans (by decide +kernel : numericMixedCheck b2115 = true), Bool.true_or]

def b2116 : Bucket := ([2143, 328, 998], [[12, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2116 : b2116.2.all (fun w => decide (numericShortKey w = b2116.1)) = true := by decide +kernel

private theorem pass2116 : (mixedCheck b2116 || distinguishes numericPairs b2116) = true := by
  rw [show mixedCheck b2116 = true from (numericMixedCheck_eq b2116).symm.trans (by decide +kernel : numericMixedCheck b2116 = true), Bool.true_or]

def b2117 : Bucket := ([2144, 280, 785], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2117 : b2117.2.all (fun w => decide (numericShortKey w = b2117.1)) = true := by decide +kernel

private theorem pass2117 : (mixedCheck b2117 || distinguishes numericPairs b2117) = true := by
  rw [show mixedCheck b2117 = true from (numericMixedCheck_eq b2117).symm.trans (by decide +kernel : numericMixedCheck b2117 = true), Bool.true_or]

def b2118 : Bucket := ([2144, 280, 798], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2118 : b2118.2.all (fun w => decide (numericShortKey w = b2118.1)) = true := by decide +kernel

private theorem pass2118 : (mixedCheck b2118 || distinguishes numericPairs b2118) = true := by
  rw [show mixedCheck b2118 = true from (numericMixedCheck_eq b2118).symm.trans (by decide +kernel : numericMixedCheck b2118 = true), Bool.true_or]

def b2119 : Bucket := ([2145, 285, 800], [[5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2119 : b2119.2.all (fun w => decide (numericShortKey w = b2119.1)) = true := by decide +kernel

private theorem pass2119 : (mixedCheck b2119 || distinguishes numericPairs b2119) = true := by
  rw [show mixedCheck b2119 = true from (numericMixedCheck_eq b2119).symm.trans (by decide +kernel : numericMixedCheck b2119 = true), Bool.true_or]

def b2120 : Bucket := ([2145, 285, 815], [[5, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2120 : b2120.2.all (fun w => decide (numericShortKey w = b2120.1)) = true := by decide +kernel

private theorem pass2120 : (mixedCheck b2120 || distinguishes numericPairs b2120) = true := by
  rw [show mixedCheck b2120 = true from (numericMixedCheck_eq b2120).symm.trans (by decide +kernel : numericMixedCheck b2120 = true), Bool.true_or]

def b2121 : Bucket := ([2145, 296, 851], [[6, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2121 : b2121.2.all (fun w => decide (numericShortKey w = b2121.1)) = true := by decide +kernel

private theorem pass2121 : (mixedCheck b2121 || distinguishes numericPairs b2121) = true := by
  rw [show mixedCheck b2121 = true from (numericMixedCheck_eq b2121).symm.trans (by decide +kernel : numericMixedCheck b2121 = true), Bool.true_or]

def b2122 : Bucket := ([2145, 298, 837], [[6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2122 : b2122.2.all (fun w => decide (numericShortKey w = b2122.1)) = true := by decide +kernel

private theorem pass2122 : (mixedCheck b2122 || distinguishes numericPairs b2122) = true := by
  rw [show mixedCheck b2122 = true from (numericMixedCheck_eq b2122).symm.trans (by decide +kernel : numericMixedCheck b2122 = true), Bool.true_or]

def b2123 : Bucket := ([2145, 300, 825], [[6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2123 : b2123.2.all (fun w => decide (numericShortKey w = b2123.1)) = true := by decide +kernel

private theorem pass2123 : (mixedCheck b2123 || distinguishes numericPairs b2123) = true := by
  rw [show mixedCheck b2123 = true from (numericMixedCheck_eq b2123).symm.trans (by decide +kernel : numericMixedCheck b2123 = true), Bool.true_or]

def b2124 : Bucket := ([2145, 310, 873], [[7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2124 : b2124.2.all (fun w => decide (numericShortKey w = b2124.1)) = true := by decide +kernel

private theorem pass2124 : (mixedCheck b2124 || distinguishes numericPairs b2124) = true := by
  rw [show mixedCheck b2124 = true from (numericMixedCheck_eq b2124).symm.trans (by decide +kernel : numericMixedCheck b2124 = true), Bool.true_or]

def b2125 : Bucket := ([2145, 319, 916], [[8, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2125 : b2125.2.all (fun w => decide (numericShortKey w = b2125.1)) = true := by decide +kernel

private theorem pass2125 : (mixedCheck b2125 || distinguishes numericPairs b2125) = true := by
  rw [show mixedCheck b2125 = true from (numericMixedCheck_eq b2125).symm.trans (by decide +kernel : numericMixedCheck b2125 = true), Bool.true_or]

def b2126 : Bucket := ([2145, 324, 994], [[12, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2126 : b2126.2.all (fun w => decide (numericShortKey w = b2126.1)) = true := by decide +kernel

private theorem pass2126 : (mixedCheck b2126 || distinguishes numericPairs b2126) = true := by
  rw [show mixedCheck b2126 = true from (numericMixedCheck_eq b2126).symm.trans (by decide +kernel : numericMixedCheck b2126 = true), Bool.true_or]

def b2127 : Bucket := ([2146, 286, 805], [[5, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2127 : b2127.2.all (fun w => decide (numericShortKey w = b2127.1)) = true := by decide +kernel

private theorem pass2127 : (mixedCheck b2127 || distinguishes numericPairs b2127) = true := by
  rw [show mixedCheck b2127 = true from (numericMixedCheck_eq b2127).symm.trans (by decide +kernel : numericMixedCheck b2127 = true), Bool.true_or]

def b2128 : Bucket := ([2146, 319, 952], [[10, 10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2128 : b2128.2.all (fun w => decide (numericShortKey w = b2128.1)) = true := by decide +kernel

private theorem pass2128 : (mixedCheck b2128 || distinguishes numericPairs b2128) = true := by
  rw [show mixedCheck b2128 = true from (numericMixedCheck_eq b2128).symm.trans (by decide +kernel : numericMixedCheck b2128 = true), Bool.true_or]

def b2129 : Bucket := ([2146, 331, 998], [[13, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2129 : b2129.2.all (fun w => decide (numericShortKey w = b2129.1)) = true := by decide +kernel

private theorem pass2129 : (mixedCheck b2129 || distinguishes numericPairs b2129) = true := by
  rw [show mixedCheck b2129 = true from (numericMixedCheck_eq b2129).symm.trans (by decide +kernel : numericMixedCheck b2129 = true), Bool.true_or]

def b2130 : Bucket := ([2148, 309, 964], [[9, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2130 : b2130.2.all (fun w => decide (numericShortKey w = b2130.1)) = true := by decide +kernel

private theorem pass2130 : (mixedCheck b2130 || distinguishes numericPairs b2130) = true := by
  rw [show mixedCheck b2130 = true from (numericMixedCheck_eq b2130).symm.trans (by decide +kernel : numericMixedCheck b2130 = true), Bool.true_or]

def b2131 : Bucket := ([2148, 331, 1012], [[13, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2131 : b2131.2.all (fun w => decide (numericShortKey w = b2131.1)) = true := by decide +kernel

private theorem pass2131 : (mixedCheck b2131 || distinguishes numericPairs b2131) = true := by
  rw [show mixedCheck b2131 = true from (numericMixedCheck_eq b2131).symm.trans (by decide +kernel : numericMixedCheck b2131 = true), Bool.true_or]

def b2132 : Bucket := ([2149, 304, 851], [[6, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2132 : b2132.2.all (fun w => decide (numericShortKey w = b2132.1)) = true := by decide +kernel

private theorem pass2132 : (mixedCheck b2132 || distinguishes numericPairs b2132) = true := by
  rw [show mixedCheck b2132 = true from (numericMixedCheck_eq b2132).symm.trans (by decide +kernel : numericMixedCheck b2132 = true), Bool.true_or]

def b2133 : Bucket := ([2150, 275, 754], [[6, 6, 5, 5, 4, 3, 3, 2]])

private theorem hs2133 : b2133.2.all (fun w => decide (numericShortKey w = b2133.1)) = true := by decide +kernel

private theorem pass2133 : (mixedCheck b2133 || distinguishes numericPairs b2133) = true := by
  rw [show mixedCheck b2133 = true from (numericMixedCheck_eq b2133).symm.trans (by decide +kernel : numericMixedCheck b2133 = true), Bool.true_or]

def b2134 : Bucket := ([2150, 292, 851], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2134 : b2134.2.all (fun w => decide (numericShortKey w = b2134.1)) = true := by decide +kernel

private theorem pass2134 : (mixedCheck b2134 || distinguishes numericPairs b2134) = true := by
  rw [show mixedCheck b2134 = true from (numericMixedCheck_eq b2134).symm.trans (by decide +kernel : numericMixedCheck b2134 = true), Bool.true_or]

def b2135 : Bucket := ([2150, 310, 879], [[7, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2135 : b2135.2.all (fun w => decide (numericShortKey w = b2135.1)) = true := by decide +kernel

private theorem pass2135 : (mixedCheck b2135 || distinguishes numericPairs b2135) = true := by
  rw [show mixedCheck b2135 = true from (numericMixedCheck_eq b2135).symm.trans (by decide +kernel : numericMixedCheck b2135 = true), Bool.true_or]

def b2136 : Bucket := ([2150, 331, 1016], [[12, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2136 : b2136.2.all (fun w => decide (numericShortKey w = b2136.1)) = true := by decide +kernel

private theorem pass2136 : (mixedCheck b2136 || distinguishes numericPairs b2136) = true := by
  rw [show mixedCheck b2136 = true from (numericMixedCheck_eq b2136).symm.trans (by decide +kernel : numericMixedCheck b2136 = true), Bool.true_or]

def b2137 : Bucket := ([2151, 283, 800], [[5, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2137 : b2137.2.all (fun w => decide (numericShortKey w = b2137.1)) = true := by decide +kernel

private theorem pass2137 : (mixedCheck b2137 || distinguishes numericPairs b2137) = true := by
  rw [show mixedCheck b2137 = true from (numericMixedCheck_eq b2137).symm.trans (by decide +kernel : numericMixedCheck b2137 = true), Bool.true_or]

def b2138 : Bucket := ([2151, 303, 861], [[7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2138 : b2138.2.all (fun w => decide (numericShortKey w = b2138.1)) = true := by decide +kernel

private theorem pass2138 : (mixedCheck b2138 || distinguishes numericPairs b2138) = true := by
  rw [show mixedCheck b2138 = true from (numericMixedCheck_eq b2138).symm.trans (by decide +kernel : numericMixedCheck b2138 = true), Bool.true_or]

def b2139 : Bucket := ([2151, 311, 900], [[7, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2139 : b2139.2.all (fun w => decide (numericShortKey w = b2139.1)) = true := by decide +kernel

private theorem pass2139 : (mixedCheck b2139 || distinguishes numericPairs b2139) = true := by
  rw [show mixedCheck b2139 = true from (numericMixedCheck_eq b2139).symm.trans (by decide +kernel : numericMixedCheck b2139 = true), Bool.true_or]

def b2140 : Bucket := ([2152, 295, 863], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2140 : b2140.2.all (fun w => decide (numericShortKey w = b2140.1)) = true := by decide +kernel

private theorem pass2140 : (mixedCheck b2140 || distinguishes numericPairs b2140) = true := by
  rw [show mixedCheck b2140 = true from (numericMixedCheck_eq b2140).symm.trans (by decide +kernel : numericMixedCheck b2140 = true), Bool.true_or]

def b2141 : Bucket := ([2153, 312, 872], [[7, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2141 : b2141.2.all (fun w => decide (numericShortKey w = b2141.1)) = true := by decide +kernel

private theorem pass2141 : (mixedCheck b2141 || distinguishes numericPairs b2141) = true := by
  rw [show mixedCheck b2141 = true from (numericMixedCheck_eq b2141).symm.trans (by decide +kernel : numericMixedCheck b2141 = true), Bool.true_or]

def b2142 : Bucket := ([2153, 312, 966], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2142 : b2142.2.all (fun w => decide (numericShortKey w = b2142.1)) = true := by decide +kernel

private theorem pass2142 : (mixedCheck b2142 || distinguishes numericPairs b2142) = true := by
  rw [show mixedCheck b2142 = true from (numericMixedCheck_eq b2142).symm.trans (by decide +kernel : numericMixedCheck b2142 = true), Bool.true_or]

def b2143 : Bucket := ([2153, 312, 973], [[10, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2143 : b2143.2.all (fun w => decide (numericShortKey w = b2143.1)) = true := by decide +kernel

private theorem pass2143 : (mixedCheck b2143 || distinguishes numericPairs b2143) = true := by
  rw [show mixedCheck b2143 = true from (numericMixedCheck_eq b2143).symm.trans (by decide +kernel : numericMixedCheck b2143 = true), Bool.true_or]

def b2144 : Bucket := ([2154, 320, 974], [[8, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2144 : b2144.2.all (fun w => decide (numericShortKey w = b2144.1)) = true := by decide +kernel

private theorem pass2144 : (mixedCheck b2144 || distinguishes numericPairs b2144) = true := by
  rw [show mixedCheck b2144 = true from (numericMixedCheck_eq b2144).symm.trans (by decide +kernel : numericMixedCheck b2144 = true), Bool.true_or]

def b2145 : Bucket := ([2158, 287, 811], [[5, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2145 : b2145.2.all (fun w => decide (numericShortKey w = b2145.1)) = true := by decide +kernel

private theorem pass2145 : (mixedCheck b2145 || distinguishes numericPairs b2145) = true := by
  rw [show mixedCheck b2145 = true from (numericMixedCheck_eq b2145).symm.trans (by decide +kernel : numericMixedCheck b2145 = true), Bool.true_or]

def b2146 : Bucket := ([2158, 303, 834], [[6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2146 : b2146.2.all (fun w => decide (numericShortKey w = b2146.1)) = true := by decide +kernel

private theorem pass2146 : (mixedCheck b2146 || distinguishes numericPairs b2146) = true := by
  rw [show mixedCheck b2146 = true from (numericMixedCheck_eq b2146).symm.trans (by decide +kernel : numericMixedCheck b2146 = true), Bool.true_or]

def b2147 : Bucket := ([2159, 269, 732], [[6, 5, 5, 5, 5, 3, 3, 1, 1]])

private theorem hs2147 : b2147.2.all (fun w => decide (numericShortKey w = b2147.1)) = true := by decide +kernel

private theorem pass2147 : (mixedCheck b2147 || distinguishes numericPairs b2147) = true := by
  rw [show mixedCheck b2147 = true from (numericMixedCheck_eq b2147).symm.trans (by decide +kernel : numericMixedCheck b2147 = true), Bool.true_or]

def b2148 : Bucket := ([2160, 283, 800], [[5, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2148 : b2148.2.all (fun w => decide (numericShortKey w = b2148.1)) = true := by decide +kernel

private theorem pass2148 : (mixedCheck b2148 || distinguishes numericPairs b2148) = true := by
  rw [show mixedCheck b2148 = true from (numericMixedCheck_eq b2148).symm.trans (by decide +kernel : numericMixedCheck b2148 = true), Bool.true_or]

def b2149 : Bucket := ([2160, 325, 981], [[11, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2149 : b2149.2.all (fun w => decide (numericShortKey w = b2149.1)) = true := by decide +kernel

private theorem pass2149 : (mixedCheck b2149 || distinguishes numericPairs b2149) = true := by
  rw [show mixedCheck b2149 = true from (numericMixedCheck_eq b2149).symm.trans (by decide +kernel : numericMixedCheck b2149 = true), Bool.true_or]

def b2150 : Bucket := ([2161, 296, 850], [[5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2150 : b2150.2.all (fun w => decide (numericShortKey w = b2150.1)) = true := by decide +kernel

private theorem pass2150 : (mixedCheck b2150 || distinguishes numericPairs b2150) = true := by
  rw [show mixedCheck b2150 = true from (numericMixedCheck_eq b2150).symm.trans (by decide +kernel : numericMixedCheck b2150 = true), Bool.true_or]

def b2151 : Bucket := ([2161, 303, 876], [[5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2151 : b2151.2.all (fun w => decide (numericShortKey w = b2151.1)) = true := by decide +kernel

private theorem pass2151 : (mixedCheck b2151 || distinguishes numericPairs b2151) = true := by
  rw [show mixedCheck b2151 = true from (numericMixedCheck_eq b2151).symm.trans (by decide +kernel : numericMixedCheck b2151 = true), Bool.true_or]

def b2152 : Bucket := ([2161, 304, 835], [[6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2152 : b2152.2.all (fun w => decide (numericShortKey w = b2152.1)) = true := by decide +kernel

private theorem pass2152 : (mixedCheck b2152 || distinguishes numericPairs b2152) = true := by
  rw [show mixedCheck b2152 = true from (numericMixedCheck_eq b2152).symm.trans (by decide +kernel : numericMixedCheck b2152 = true), Bool.true_or]

def b2153 : Bucket := ([2162, 289, 821], [[5, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2153 : b2153.2.all (fun w => decide (numericShortKey w = b2153.1)) = true := by decide +kernel

private theorem pass2153 : (mixedCheck b2153 || distinguishes numericPairs b2153) = true := by
  rw [show mixedCheck b2153 = true from (numericMixedCheck_eq b2153).symm.trans (by decide +kernel : numericMixedCheck b2153 = true), Bool.true_or]

def b2154 : Bucket := ([2162, 296, 847], [[6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2154 : b2154.2.all (fun w => decide (numericShortKey w = b2154.1)) = true := by decide +kernel

private theorem pass2154 : (mixedCheck b2154 || distinguishes numericPairs b2154) = true := by
  rw [show mixedCheck b2154 = true from (numericMixedCheck_eq b2154).symm.trans (by decide +kernel : numericMixedCheck b2154 = true), Bool.true_or]

def b2155 : Bucket := ([2162, 303, 846], [[6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2155 : b2155.2.all (fun w => decide (numericShortKey w = b2155.1)) = true := by decide +kernel

private theorem pass2155 : (mixedCheck b2155 || distinguishes numericPairs b2155) = true := by
  rw [show mixedCheck b2155 = true from (numericMixedCheck_eq b2155).symm.trans (by decide +kernel : numericMixedCheck b2155 = true), Bool.true_or]

def b2156 : Bucket := ([2162, 307, 878], [[6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2156 : b2156.2.all (fun w => decide (numericShortKey w = b2156.1)) = true := by decide +kernel

private theorem pass2156 : (mixedCheck b2156 || distinguishes numericPairs b2156) = true := by
  rw [show mixedCheck b2156 = true from (numericMixedCheck_eq b2156).symm.trans (by decide +kernel : numericMixedCheck b2156 = true), Bool.true_or]

def b2157 : Bucket := ([2162, 317, 970], [[8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2157 : b2157.2.all (fun w => decide (numericShortKey w = b2157.1)) = true := by decide +kernel

private theorem pass2157 : (mixedCheck b2157 || distinguishes numericPairs b2157) = true := by
  rw [show mixedCheck b2157 = true from (numericMixedCheck_eq b2157).symm.trans (by decide +kernel : numericMixedCheck b2157 = true), Bool.true_or]

def b2158 : Bucket := ([2162, 328, 958], [[13, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2158 : b2158.2.all (fun w => decide (numericShortKey w = b2158.1)) = true := by decide +kernel

private theorem pass2158 : (mixedCheck b2158 || distinguishes numericPairs b2158) = true := by
  rw [show mixedCheck b2158 = true from (numericMixedCheck_eq b2158).symm.trans (by decide +kernel : numericMixedCheck b2158 = true), Bool.true_or]

def b2159 : Bucket := ([2164, 278, 791], [[6, 5, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2159 : b2159.2.all (fun w => decide (numericShortKey w = b2159.1)) = true := by decide +kernel

private theorem pass2159 : (mixedCheck b2159 || distinguishes numericPairs b2159) = true := by
  rw [show mixedCheck b2159 = true from (numericMixedCheck_eq b2159).symm.trans (by decide +kernel : numericMixedCheck b2159 = true), Bool.true_or]

def b2160 : Bucket := ([2165, 293, 856], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2160 : b2160.2.all (fun w => decide (numericShortKey w = b2160.1)) = true := by decide +kernel

private theorem pass2160 : (mixedCheck b2160 || distinguishes numericPairs b2160) = true := by
  rw [show mixedCheck b2160 = true from (numericMixedCheck_eq b2160).symm.trans (by decide +kernel : numericMixedCheck b2160 = true), Bool.true_or]

def b2161 : Bucket := ([2165, 295, 856], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2161 : b2161.2.all (fun w => decide (numericShortKey w = b2161.1)) = true := by decide +kernel

private theorem pass2161 : (mixedCheck b2161 || distinguishes numericPairs b2161) = true := by
  rw [show mixedCheck b2161 = true from (numericMixedCheck_eq b2161).symm.trans (by decide +kernel : numericMixedCheck b2161 = true), Bool.true_or]

def b2162 : Bucket := ([2165, 309, 961], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2162 : b2162.2.all (fun w => decide (numericShortKey w = b2162.1)) = true := by decide +kernel

private theorem pass2162 : (mixedCheck b2162 || distinguishes numericPairs b2162) = true := by
  rw [show mixedCheck b2162 = true from (numericMixedCheck_eq b2162).symm.trans (by decide +kernel : numericMixedCheck b2162 = true), Bool.true_or]

def b2163 : Bucket := ([2165, 317, 973], [[8, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2163 : b2163.2.all (fun w => decide (numericShortKey w = b2163.1)) = true := by decide +kernel

private theorem pass2163 : (mixedCheck b2163 || distinguishes numericPairs b2163) = true := by
  rw [show mixedCheck b2163 = true from (numericMixedCheck_eq b2163).symm.trans (by decide +kernel : numericMixedCheck b2163 = true), Bool.true_or]

def b2164 : Bucket := ([2165, 324, 966], [[10, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2164 : b2164.2.all (fun w => decide (numericShortKey w = b2164.1)) = true := by decide +kernel

private theorem pass2164 : (mixedCheck b2164 || distinguishes numericPairs b2164) = true := by
  rw [show mixedCheck b2164 = true from (numericMixedCheck_eq b2164).symm.trans (by decide +kernel : numericMixedCheck b2164 = true), Bool.true_or]

def b2165 : Bucket := ([2165, 324, 986], [[11, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2165 : b2165.2.all (fun w => decide (numericShortKey w = b2165.1)) = true := by decide +kernel

private theorem pass2165 : (mixedCheck b2165 || distinguishes numericPairs b2165) = true := by
  rw [show mixedCheck b2165 = true from (numericMixedCheck_eq b2165).symm.trans (by decide +kernel : numericMixedCheck b2165 = true), Bool.true_or]

def b2166 : Bucket := ([2166, 271, 744], [[6, 5, 4, 4, 4, 3, 3, 3, 2]])

private theorem hs2166 : b2166.2.all (fun w => decide (numericShortKey w = b2166.1)) = true := by decide +kernel

private theorem pass2166 : (mixedCheck b2166 || distinguishes numericPairs b2166) = true := by
  rw [show mixedCheck b2166 = true from (numericMixedCheck_eq b2166).symm.trans (by decide +kernel : numericMixedCheck b2166 = true), Bool.true_or]

def b2167 : Bucket := ([2166, 282, 804], [[5, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2167 : b2167.2.all (fun w => decide (numericShortKey w = b2167.1)) = true := by decide +kernel

private theorem pass2167 : (mixedCheck b2167 || distinguishes numericPairs b2167) = true := by
  rw [show mixedCheck b2167 = true from (numericMixedCheck_eq b2167).symm.trans (by decide +kernel : numericMixedCheck b2167 = true), Bool.true_or]

def b2168 : Bucket := ([2166, 322, 1001], [[11, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2168 : b2168.2.all (fun w => decide (numericShortKey w = b2168.1)) = true := by decide +kernel

private theorem pass2168 : (mixedCheck b2168 || distinguishes numericPairs b2168) = true := by
  rw [show mixedCheck b2168 = true from (numericMixedCheck_eq b2168).symm.trans (by decide +kernel : numericMixedCheck b2168 = true), Bool.true_or]

def b2169 : Bucket := ([2167, 278, 766], [[6, 6, 6, 5, 4, 3, 2, 2]])

private theorem hs2169 : b2169.2.all (fun w => decide (numericShortKey w = b2169.1)) = true := by decide +kernel

private theorem pass2169 : (mixedCheck b2169 || distinguishes numericPairs b2169) = true := by
  rw [show mixedCheck b2169 = true from (numericMixedCheck_eq b2169).symm.trans (by decide +kernel : numericMixedCheck b2169 = true), Bool.true_or]

def b2170 : Bucket := ([2167, 284, 820], [[8, 4, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs2170 : b2170.2.all (fun w => decide (numericShortKey w = b2170.1)) = true := by decide +kernel

private theorem pass2170 : (mixedCheck b2170 || distinguishes numericPairs b2170) = true := by
  rw [show mixedCheck b2170 = true from (numericMixedCheck_eq b2170).symm.trans (by decide +kernel : numericMixedCheck b2170 = true), Bool.true_or]

def b2171 : Bucket := ([2167, 319, 994], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2171 : b2171.2.all (fun w => decide (numericShortKey w = b2171.1)) = true := by decide +kernel

private theorem pass2171 : (mixedCheck b2171 || distinguishes numericPairs b2171) = true := by
  rw [show mixedCheck b2171 = true from (numericMixedCheck_eq b2171).symm.trans (by decide +kernel : numericMixedCheck b2171 = true), Bool.true_or]

def b2172 : Bucket := ([2169, 325, 1009], [[11, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2172 : b2172.2.all (fun w => decide (numericShortKey w = b2172.1)) = true := by decide +kernel

private theorem pass2172 : (mixedCheck b2172 || distinguishes numericPairs b2172) = true := by
  rw [show mixedCheck b2172 = true from (numericMixedCheck_eq b2172).symm.trans (by decide +kernel : numericMixedCheck b2172 = true), Bool.true_or]

def b2173 : Bucket := ([2170, 322, 973], [[9, 9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2173 : b2173.2.all (fun w => decide (numericShortKey w = b2173.1)) = true := by decide +kernel

private theorem pass2173 : (mixedCheck b2173 || distinguishes numericPairs b2173) = true := by
  rw [show mixedCheck b2173 = true from (numericMixedCheck_eq b2173).symm.trans (by decide +kernel : numericMixedCheck b2173 = true), Bool.true_or]

def b2174 : Bucket := ([2170, 330, 1000], [[12, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2174 : b2174.2.all (fun w => decide (numericShortKey w = b2174.1)) = true := by decide +kernel

private theorem pass2174 : (mixedCheck b2174 || distinguishes numericPairs b2174) = true := by
  rw [show mixedCheck b2174 = true from (numericMixedCheck_eq b2174).symm.trans (by decide +kernel : numericMixedCheck b2174 = true), Bool.true_or]

def b2175 : Bucket := ([2170, 331, 1034], [[12, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2175 : b2175.2.all (fun w => decide (numericShortKey w = b2175.1)) = true := by decide +kernel

private theorem pass2175 : (mixedCheck b2175 || distinguishes numericPairs b2175) = true := by
  rw [show mixedCheck b2175 = true from (numericMixedCheck_eq b2175).symm.trans (by decide +kernel : numericMixedCheck b2175 = true), Bool.true_or]

def chunk16 : List Bucket := [b2048, b2049, b2050, b2051, b2052, b2053, b2054, b2055, b2056, b2057, b2058, b2059, b2060, b2061, b2062, b2063, b2064, b2065, b2066, b2067, b2068, b2069, b2070, b2071, b2072, b2073, b2074, b2075, b2076, b2077, b2078, b2079, b2080, b2081, b2082, b2083, b2084, b2085, b2086, b2087, b2088, b2089, b2090, b2091, b2092, b2093, b2094, b2095, b2096, b2097, b2098, b2099, b2100, b2101, b2102, b2103, b2104, b2105, b2106, b2107, b2108, b2109, b2110, b2111, b2112, b2113, b2114, b2115, b2116, b2117, b2118, b2119, b2120, b2121, b2122, b2123, b2124, b2125, b2126, b2127, b2128, b2129, b2130, b2131, b2132, b2133, b2134, b2135, b2136, b2137, b2138, b2139, b2140, b2141, b2142, b2143, b2144, b2145, b2146, b2147, b2148, b2149, b2150, b2151, b2152, b2153, b2154, b2155, b2156, b2157, b2158, b2159, b2160, b2161, b2162, b2163, b2164, b2165, b2166, b2167, b2168, b2169, b2170, b2171, b2172, b2173, b2174, b2175]

theorem chunk16_checks : chunk16.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, Bool.true_and, pass2048, pass2049, pass2050, pass2051, pass2052, pass2053, pass2054, pass2055, pass2056, pass2057, pass2058, pass2059, pass2060, pass2061, pass2062, pass2063, pass2064, pass2065, pass2066, pass2067, pass2068, pass2069, pass2070, pass2071, pass2072, pass2073, pass2074, pass2075, pass2076, pass2077, pass2078, pass2079, pass2080, pass2081, pass2082, pass2083, pass2084, pass2085, pass2086, pass2087, pass2088, pass2089, pass2090, pass2091, pass2092, pass2093, pass2094, pass2095, pass2096, pass2097, pass2098, pass2099, pass2100, pass2101, pass2102, pass2103, pass2104, pass2105, pass2106, pass2107, pass2108, pass2109, pass2110, pass2111, pass2112, pass2113, pass2114, pass2115, pass2116, pass2117, pass2118, pass2119, pass2120, pass2121, pass2122, pass2123, pass2124, pass2125, pass2126, pass2127, pass2128, pass2129, pass2130, pass2131, pass2132, pass2133, pass2134, pass2135, pass2136, pass2137, pass2138, pass2139, pass2140, pass2141, pass2142, pass2143, pass2144, pass2145, pass2146, pass2147, pass2148, pass2149, pass2150, pass2151, pass2152, pass2153, pass2154, pass2155, pass2156, pass2157, pass2158, pass2159, pass2160, pass2161, pass2162, pass2163, pass2164, pass2165, pass2166, pass2167, pass2168, pass2169, pass2170, pass2171, pass2172, pass2173, pass2174, pass2175]

theorem chunk16_keys : chunk16.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk16, List.all_cons, List.all_nil, Bool.true_and, hs2048, hs2049, hs2050, hs2051, hs2052, hs2053, hs2054, hs2055, hs2056, hs2057, hs2058, hs2059, hs2060, hs2061, hs2062, hs2063, hs2064, hs2065, hs2066, hs2067, hs2068, hs2069, hs2070, hs2071, hs2072, hs2073, hs2074, hs2075, hs2076, hs2077, hs2078, hs2079, hs2080, hs2081, hs2082, hs2083, hs2084, hs2085, hs2086, hs2087, hs2088, hs2089, hs2090, hs2091, hs2092, hs2093, hs2094, hs2095, hs2096, hs2097, hs2098, hs2099, hs2100, hs2101, hs2102, hs2103, hs2104, hs2105, hs2106, hs2107, hs2108, hs2109, hs2110, hs2111, hs2112, hs2113, hs2114, hs2115, hs2116, hs2117, hs2118, hs2119, hs2120, hs2121, hs2122, hs2123, hs2124, hs2125, hs2126, hs2127, hs2128, hs2129, hs2130, hs2131, hs2132, hs2133, hs2134, hs2135, hs2136, hs2137, hs2138, hs2139, hs2140, hs2141, hs2142, hs2143, hs2144, hs2145, hs2146, hs2147, hs2148, hs2149, hs2150, hs2151, hs2152, hs2153, hs2154, hs2155, hs2156, hs2157, hs2158, hs2159, hs2160, hs2161, hs2162, hs2163, hs2164, hs2165, hs2166, hs2167, hs2168, hs2169, hs2170, hs2171, hs2172, hs2173, hs2174, hs2175]

end AllDiagrams.NumericCompact34
