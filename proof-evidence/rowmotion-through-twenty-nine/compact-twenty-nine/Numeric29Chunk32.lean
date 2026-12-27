import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2048 : Bucket := ([1772, 232, 655], [[7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2048 : b2048.2.all (fun w => decide (numericShortKey w = b2048.1)) = true := by decide +kernel

private theorem baseline2048 : (mixedCheck b2048 || distinguishes numericPairs b2048) = true := by
  rw [show mixedCheck b2048 = true from (numericMixedCheck_eq b2048).symm.trans (by decide +kernel : numericMixedCheck b2048 = true), Bool.true_or]

private theorem pass2048 : (mixedCheck b2048 || distinguishes numericPairs b2048 || distinguishes (singletonReturnKey 10) b2048) = true := by
  rw [baseline2048, Bool.true_or]

def b2049 : Bucket := ([1772, 235, 678], [[9, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2049 : b2049.2.all (fun w => decide (numericShortKey w = b2049.1)) = true := by decide +kernel

private theorem baseline2049 : (mixedCheck b2049 || distinguishes numericPairs b2049) = true := by
  rw [show mixedCheck b2049 = true from (numericMixedCheck_eq b2049).symm.trans (by decide +kernel : numericMixedCheck b2049 = true), Bool.true_or]

private theorem pass2049 : (mixedCheck b2049 || distinguishes numericPairs b2049 || distinguishes (singletonReturnKey 10) b2049) = true := by
  rw [baseline2049, Bool.true_or]

def b2050 : Bucket := ([1773, 218, 599], [[8, 5, 4, 4, 3, 3, 1, 1], [8, 6, 6, 4, 2, 1, 1, 1]])

private theorem hs2050 : b2050.2.all (fun w => decide (numericShortKey w = b2050.1)) = true := by decide +kernel

private theorem baseline2050 : (mixedCheck b2050 || distinguishes numericPairs b2050) = true := by
  rw [show mixedCheck b2050 = true from (numericMixedCheck_eq b2050).symm.trans (by decide +kernel : numericMixedCheck b2050 = true), Bool.true_or]

private theorem pass2050 : (mixedCheck b2050 || distinguishes numericPairs b2050 || distinguishes (singletonReturnKey 10) b2050) = true := by
  rw [baseline2050, Bool.true_or]

def b2051 : Bucket := ([1774, 221, 601], [[7, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs2051 : b2051.2.all (fun w => decide (numericShortKey w = b2051.1)) = true := by decide +kernel

private theorem baseline2051 : (mixedCheck b2051 || distinguishes numericPairs b2051) = true := by
  rw [show mixedCheck b2051 = true from (numericMixedCheck_eq b2051).symm.trans (by decide +kernel : numericMixedCheck b2051 = true), Bool.true_or]

private theorem pass2051 : (mixedCheck b2051 || distinguishes numericPairs b2051 || distinguishes (singletonReturnKey 10) b2051) = true := by
  rw [baseline2051, Bool.true_or]

def b2052 : Bucket := ([1774, 230, 650], [[7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2052 : b2052.2.all (fun w => decide (numericShortKey w = b2052.1)) = true := by decide +kernel

private theorem baseline2052 : (mixedCheck b2052 || distinguishes numericPairs b2052) = true := by
  rw [show mixedCheck b2052 = true from (numericMixedCheck_eq b2052).symm.trans (by decide +kernel : numericMixedCheck b2052 = true), Bool.true_or]

private theorem pass2052 : (mixedCheck b2052 || distinguishes numericPairs b2052 || distinguishes (singletonReturnKey 10) b2052) = true := by
  rw [baseline2052, Bool.true_or]

def b2053 : Bucket := ([1775, 231, 651], [[9, 5, 4, 2, 2, 2, 2, 2, 1], [9, 8, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2053 : b2053.2.all (fun w => decide (numericShortKey w = b2053.1)) = true := by decide +kernel

private theorem baseline2053 : (mixedCheck b2053 || distinguishes numericPairs b2053) = true := by
  rw [show mixedCheck b2053 = true from (numericMixedCheck_eq b2053).symm.trans (by decide +kernel : numericMixedCheck b2053 = true), Bool.true_or]

private theorem pass2053 : (mixedCheck b2053 || distinguishes numericPairs b2053 || distinguishes (singletonReturnKey 10) b2053) = true := by
  rw [baseline2053, Bool.true_or]

def b2054 : Bucket := ([1775, 236, 674], [[8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2054 : b2054.2.all (fun w => decide (numericShortKey w = b2054.1)) = true := by decide +kernel

private theorem baseline2054 : (mixedCheck b2054 || distinguishes numericPairs b2054) = true := by
  rw [show mixedCheck b2054 = true from (numericMixedCheck_eq b2054).symm.trans (by decide +kernel : numericMixedCheck b2054 = true), Bool.true_or]

private theorem pass2054 : (mixedCheck b2054 || distinguishes numericPairs b2054 || distinguishes (singletonReturnKey 10) b2054) = true := by
  rw [baseline2054, Bool.true_or]

def b2055 : Bucket := ([1777, 233, 661], [[9, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2055 : b2055.2.all (fun w => decide (numericShortKey w = b2055.1)) = true := by decide +kernel

private theorem baseline2055 : (mixedCheck b2055 || distinguishes numericPairs b2055) = true := by
  rw [show mixedCheck b2055 = true from (numericMixedCheck_eq b2055).symm.trans (by decide +kernel : numericMixedCheck b2055 = true), Bool.true_or]

private theorem pass2055 : (mixedCheck b2055 || distinguishes numericPairs b2055 || distinguishes (singletonReturnKey 10) b2055) = true := by
  rw [baseline2055, Bool.true_or]

def b2056 : Bucket := ([1779, 231, 658], [[8, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2056 : b2056.2.all (fun w => decide (numericShortKey w = b2056.1)) = true := by decide +kernel

private theorem baseline2056 : (mixedCheck b2056 || distinguishes numericPairs b2056) = true := by
  rw [show mixedCheck b2056 = true from (numericMixedCheck_eq b2056).symm.trans (by decide +kernel : numericMixedCheck b2056 = true), Bool.true_or]

private theorem pass2056 : (mixedCheck b2056 || distinguishes numericPairs b2056 || distinguishes (singletonReturnKey 10) b2056) = true := by
  rw [baseline2056, Bool.true_or]

def b2057 : Bucket := ([1779, 232, 645], [[7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2057 : b2057.2.all (fun w => decide (numericShortKey w = b2057.1)) = true := by decide +kernel

private theorem baseline2057 : (mixedCheck b2057 || distinguishes numericPairs b2057) = true := by
  rw [show mixedCheck b2057 = true from (numericMixedCheck_eq b2057).symm.trans (by decide +kernel : numericMixedCheck b2057 = true), Bool.true_or]

private theorem pass2057 : (mixedCheck b2057 || distinguishes numericPairs b2057 || distinguishes (singletonReturnKey 10) b2057) = true := by
  rw [baseline2057, Bool.true_or]

def b2058 : Bucket := ([1780, 226, 640], [[7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2058 : b2058.2.all (fun w => decide (numericShortKey w = b2058.1)) = true := by decide +kernel

private theorem baseline2058 : (mixedCheck b2058 || distinguishes numericPairs b2058) = true := by
  rw [show mixedCheck b2058 = true from (numericMixedCheck_eq b2058).symm.trans (by decide +kernel : numericMixedCheck b2058 = true), Bool.true_or]

private theorem pass2058 : (mixedCheck b2058 || distinguishes numericPairs b2058 || distinguishes (singletonReturnKey 10) b2058) = true := by
  rw [baseline2058, Bool.true_or]

def b2059 : Bucket := ([1781, 232, 665], [[9, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2059 : b2059.2.all (fun w => decide (numericShortKey w = b2059.1)) = true := by decide +kernel

private theorem baseline2059 : (mixedCheck b2059 || distinguishes numericPairs b2059) = true := by
  rw [show mixedCheck b2059 = true from (numericMixedCheck_eq b2059).symm.trans (by decide +kernel : numericMixedCheck b2059 = true), Bool.true_or]

private theorem pass2059 : (mixedCheck b2059 || distinguishes numericPairs b2059 || distinguishes (singletonReturnKey 10) b2059) = true := by
  rw [baseline2059, Bool.true_or]

def b2060 : Bucket := ([1783, 231, 652], [[7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2060 : b2060.2.all (fun w => decide (numericShortKey w = b2060.1)) = true := by decide +kernel

private theorem baseline2060 : (mixedCheck b2060 || distinguishes numericPairs b2060) = true := by
  rw [show mixedCheck b2060 = true from (numericMixedCheck_eq b2060).symm.trans (by decide +kernel : numericMixedCheck b2060 = true), Bool.true_or]

private theorem pass2060 : (mixedCheck b2060 || distinguishes numericPairs b2060 || distinguishes (singletonReturnKey 10) b2060) = true := by
  rw [baseline2060, Bool.true_or]

def b2061 : Bucket := ([1784, 221, 609], [[7, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs2061 : b2061.2.all (fun w => decide (numericShortKey w = b2061.1)) = true := by decide +kernel

private theorem baseline2061 : (mixedCheck b2061 || distinguishes numericPairs b2061) = true := by
  rw [show mixedCheck b2061 = true from (numericMixedCheck_eq b2061).symm.trans (by decide +kernel : numericMixedCheck b2061 = true), Bool.true_or]

private theorem pass2061 : (mixedCheck b2061 || distinguishes numericPairs b2061 || distinguishes (singletonReturnKey 10) b2061) = true := by
  rw [baseline2061, Bool.true_or]

def b2062 : Bucket := ([1785, 222, 610], [[8, 5, 4, 3, 3, 2, 2, 2], [8, 8, 5, 3, 2, 1, 1, 1]])

private theorem hs2062 : b2062.2.all (fun w => decide (numericShortKey w = b2062.1)) = true := by decide +kernel

private theorem baseline2062 : (mixedCheck b2062 || distinguishes numericPairs b2062) = true := by
  rw [show mixedCheck b2062 = true from (numericMixedCheck_eq b2062).symm.trans (by decide +kernel : numericMixedCheck b2062 = true), Bool.true_or]

private theorem pass2062 : (mixedCheck b2062 || distinguishes numericPairs b2062 || distinguishes (singletonReturnKey 10) b2062) = true := by
  rw [baseline2062, Bool.true_or]

def b2063 : Bucket := ([1785, 233, 671], [[8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2063 : b2063.2.all (fun w => decide (numericShortKey w = b2063.1)) = true := by decide +kernel

private theorem baseline2063 : (mixedCheck b2063 || distinguishes numericPairs b2063) = true := by
  rw [show mixedCheck b2063 = true from (numericMixedCheck_eq b2063).symm.trans (by decide +kernel : numericMixedCheck b2063 = true), Bool.true_or]

private theorem pass2063 : (mixedCheck b2063 || distinguishes numericPairs b2063 || distinguishes (singletonReturnKey 10) b2063) = true := by
  rw [baseline2063, Bool.true_or]

def b2064 : Bucket := ([1785, 240, 700], [[10, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2064 : b2064.2.all (fun w => decide (numericShortKey w = b2064.1)) = true := by decide +kernel

private theorem baseline2064 : (mixedCheck b2064 || distinguishes numericPairs b2064) = true := by
  rw [show mixedCheck b2064 = true from (numericMixedCheck_eq b2064).symm.trans (by decide +kernel : numericMixedCheck b2064 = true), Bool.true_or]

private theorem pass2064 : (mixedCheck b2064 || distinguishes numericPairs b2064 || distinguishes (singletonReturnKey 10) b2064) = true := by
  rw [baseline2064, Bool.true_or]

def b2065 : Bucket := ([1787, 235, 666], [[8, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2065 : b2065.2.all (fun w => decide (numericShortKey w = b2065.1)) = true := by decide +kernel

private theorem baseline2065 : (mixedCheck b2065 || distinguishes numericPairs b2065) = true := by
  rw [show mixedCheck b2065 = true from (numericMixedCheck_eq b2065).symm.trans (by decide +kernel : numericMixedCheck b2065 = true), Bool.true_or]

private theorem pass2065 : (mixedCheck b2065 || distinguishes numericPairs b2065 || distinguishes (singletonReturnKey 10) b2065) = true := by
  rw [baseline2065, Bool.true_or]

def b2066 : Bucket := ([1788, 227, 641], [[7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2066 : b2066.2.all (fun w => decide (numericShortKey w = b2066.1)) = true := by decide +kernel

private theorem baseline2066 : (mixedCheck b2066 || distinguishes numericPairs b2066) = true := by
  rw [show mixedCheck b2066 = true from (numericMixedCheck_eq b2066).symm.trans (by decide +kernel : numericMixedCheck b2066 = true), Bool.true_or]

private theorem pass2066 : (mixedCheck b2066 || distinguishes numericPairs b2066 || distinguishes (singletonReturnKey 10) b2066) = true := by
  rw [baseline2066, Bool.true_or]

def b2067 : Bucket := ([1789, 227, 639], [[7, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2067 : b2067.2.all (fun w => decide (numericShortKey w = b2067.1)) = true := by decide +kernel

private theorem baseline2067 : (mixedCheck b2067 || distinguishes numericPairs b2067) = true := by
  rw [show mixedCheck b2067 = true from (numericMixedCheck_eq b2067).symm.trans (by decide +kernel : numericMixedCheck b2067 = true), Bool.true_or]

private theorem pass2067 : (mixedCheck b2067 || distinguishes numericPairs b2067 || distinguishes (singletonReturnKey 10) b2067) = true := by
  rw [baseline2067, Bool.true_or]

def b2068 : Bucket := ([1790, 229, 639], [[7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2068 : b2068.2.all (fun w => decide (numericShortKey w = b2068.1)) = true := by decide +kernel

private theorem baseline2068 : (mixedCheck b2068 || distinguishes numericPairs b2068) = true := by
  rw [show mixedCheck b2068 = true from (numericMixedCheck_eq b2068).symm.trans (by decide +kernel : numericMixedCheck b2068 = true), Bool.true_or]

private theorem pass2068 : (mixedCheck b2068 || distinguishes numericPairs b2068 || distinguishes (singletonReturnKey 10) b2068) = true := by
  rw [baseline2068, Bool.true_or]

def b2069 : Bucket := ([1790, 232, 664], [[9, 5, 5, 2, 2, 2, 2, 1, 1], [9, 7, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2069 : b2069.2.all (fun w => decide (numericShortKey w = b2069.1)) = true := by decide +kernel

private theorem baseline2069 : (mixedCheck b2069 || distinguishes numericPairs b2069) = true := by
  rw [show mixedCheck b2069 = true from (numericMixedCheck_eq b2069).symm.trans (by decide +kernel : numericMixedCheck b2069 = true), Bool.true_or]

private theorem pass2069 : (mixedCheck b2069 || distinguishes numericPairs b2069 || distinguishes (singletonReturnKey 10) b2069) = true := by
  rw [baseline2069, Bool.true_or]

def b2070 : Bucket := ([1791, 226, 631], [[7, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2070 : b2070.2.all (fun w => decide (numericShortKey w = b2070.1)) = true := by decide +kernel

private theorem baseline2070 : (mixedCheck b2070 || distinguishes numericPairs b2070) = true := by
  rw [show mixedCheck b2070 = true from (numericMixedCheck_eq b2070).symm.trans (by decide +kernel : numericMixedCheck b2070 = true), Bool.true_or]

private theorem pass2070 : (mixedCheck b2070 || distinguishes numericPairs b2070 || distinguishes (singletonReturnKey 10) b2070) = true := by
  rw [baseline2070, Bool.true_or]

def b2071 : Bucket := ([1793, 218, 593], [[7, 6, 4, 4, 3, 2, 2, 1]])

private theorem hs2071 : b2071.2.all (fun w => decide (numericShortKey w = b2071.1)) = true := by decide +kernel

private theorem baseline2071 : (mixedCheck b2071 || distinguishes numericPairs b2071) = true := by
  rw [show mixedCheck b2071 = true from (numericMixedCheck_eq b2071).symm.trans (by decide +kernel : numericMixedCheck b2071 = true), Bool.true_or]

private theorem pass2071 : (mixedCheck b2071 || distinguishes numericPairs b2071 || distinguishes (singletonReturnKey 10) b2071) = true := by
  rw [baseline2071, Bool.true_or]

def b2072 : Bucket := ([1793, 222, 616], [[8, 5, 5, 4, 2, 2, 2, 1], [8, 7, 4, 4, 3, 1, 1, 1]])

private theorem hs2072 : b2072.2.all (fun w => decide (numericShortKey w = b2072.1)) = true := by decide +kernel

private theorem baseline2072 : (mixedCheck b2072 || distinguishes numericPairs b2072) = true := by
  rw [show mixedCheck b2072 = true from (numericMixedCheck_eq b2072).symm.trans (by decide +kernel : numericMixedCheck b2072 = true), Bool.true_or]

private theorem pass2072 : (mixedCheck b2072 || distinguishes numericPairs b2072 || distinguishes (singletonReturnKey 10) b2072) = true := by
  rw [baseline2072, Bool.true_or]

def b2073 : Bucket := ([1794, 228, 637], [[8, 6, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2073 : b2073.2.all (fun w => decide (numericShortKey w = b2073.1)) = true := by decide +kernel

private theorem baseline2073 : (mixedCheck b2073 || distinguishes numericPairs b2073) = true := by
  rw [show mixedCheck b2073 = true from (numericMixedCheck_eq b2073).symm.trans (by decide +kernel : numericMixedCheck b2073 = true), Bool.true_or]

private theorem pass2073 : (mixedCheck b2073 || distinguishes numericPairs b2073 || distinguishes (singletonReturnKey 10) b2073) = true := by
  rw [baseline2073, Bool.true_or]

def b2074 : Bucket := ([1794, 231, 652], [[8, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2074 : b2074.2.all (fun w => decide (numericShortKey w = b2074.1)) = true := by decide +kernel

private theorem baseline2074 : (mixedCheck b2074 || distinguishes numericPairs b2074) = true := by
  rw [show mixedCheck b2074 = true from (numericMixedCheck_eq b2074).symm.trans (by decide +kernel : numericMixedCheck b2074 = true), Bool.true_or]

private theorem pass2074 : (mixedCheck b2074 || distinguishes numericPairs b2074 || distinguishes (singletonReturnKey 10) b2074) = true := by
  rw [baseline2074, Bool.true_or]

def b2075 : Bucket := ([1796, 233, 657], [[9, 7, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2075 : b2075.2.all (fun w => decide (numericShortKey w = b2075.1)) = true := by decide +kernel

private theorem baseline2075 : (mixedCheck b2075 || distinguishes numericPairs b2075) = true := by
  rw [show mixedCheck b2075 = true from (numericMixedCheck_eq b2075).symm.trans (by decide +kernel : numericMixedCheck b2075 = true), Bool.true_or]

private theorem pass2075 : (mixedCheck b2075 || distinguishes numericPairs b2075 || distinguishes (singletonReturnKey 10) b2075) = true := by
  rw [baseline2075, Bool.true_or]

def b2076 : Bucket := ([1797, 230, 653], [[8, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2076 : b2076.2.all (fun w => decide (numericShortKey w = b2076.1)) = true := by decide +kernel

private theorem baseline2076 : (mixedCheck b2076 || distinguishes numericPairs b2076) = true := by
  rw [show mixedCheck b2076 = true from (numericMixedCheck_eq b2076).symm.trans (by decide +kernel : numericMixedCheck b2076 = true), Bool.true_or]

private theorem pass2076 : (mixedCheck b2076 || distinguishes numericPairs b2076 || distinguishes (singletonReturnKey 10) b2076) = true := by
  rw [baseline2076, Bool.true_or]

def b2077 : Bucket := ([1797, 233, 660], [[7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2077 : b2077.2.all (fun w => decide (numericShortKey w = b2077.1)) = true := by decide +kernel

private theorem baseline2077 : (mixedCheck b2077 || distinguishes numericPairs b2077) = true := by
  rw [show mixedCheck b2077 = true from (numericMixedCheck_eq b2077).symm.trans (by decide +kernel : numericMixedCheck b2077 = true), Bool.true_or]

private theorem pass2077 : (mixedCheck b2077 || distinguishes numericPairs b2077 || distinguishes (singletonReturnKey 10) b2077) = true := by
  rw [baseline2077, Bool.true_or]

def b2078 : Bucket := ([1800, 237, 685], [[9, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2078 : b2078.2.all (fun w => decide (numericShortKey w = b2078.1)) = true := by decide +kernel

private theorem baseline2078 : (mixedCheck b2078 || distinguishes numericPairs b2078) = true := by
  rw [show mixedCheck b2078 = true from (numericMixedCheck_eq b2078).symm.trans (by decide +kernel : numericMixedCheck b2078 = true), Bool.true_or]

private theorem pass2078 : (mixedCheck b2078 || distinguishes numericPairs b2078 || distinguishes (singletonReturnKey 10) b2078) = true := by
  rw [baseline2078, Bool.true_or]

def b2079 : Bucket := ([1801, 219, 595], [[7, 6, 5, 3, 3, 2, 2, 1]])

private theorem hs2079 : b2079.2.all (fun w => decide (numericShortKey w = b2079.1)) = true := by decide +kernel

private theorem baseline2079 : (mixedCheck b2079 || distinguishes numericPairs b2079) = true := by
  rw [show mixedCheck b2079 = true from (numericMixedCheck_eq b2079).symm.trans (by decide +kernel : numericMixedCheck b2079 = true), Bool.true_or]

private theorem pass2079 : (mixedCheck b2079 || distinguishes numericPairs b2079 || distinguishes (singletonReturnKey 10) b2079) = true := by
  rw [baseline2079, Bool.true_or]

def b2080 : Bucket := ([1803, 223, 618], [[6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2080 : b2080.2.all (fun w => decide (numericShortKey w = b2080.1)) = true := by decide +kernel

private theorem baseline2080 : (mixedCheck b2080 || distinguishes numericPairs b2080) = true := by
  rw [show mixedCheck b2080 = true from (numericMixedCheck_eq b2080).symm.trans (by decide +kernel : numericMixedCheck b2080 = true), Bool.true_or]

private theorem pass2080 : (mixedCheck b2080 || distinguishes numericPairs b2080 || distinguishes (singletonReturnKey 10) b2080) = true := by
  rw [baseline2080, Bool.true_or]

def b2081 : Bucket := ([1803, 229, 646], [[8, 7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2081 : b2081.2.all (fun w => decide (numericShortKey w = b2081.1)) = true := by decide +kernel

private theorem baseline2081 : (mixedCheck b2081 || distinguishes numericPairs b2081) = true := by
  rw [show mixedCheck b2081 = true from (numericMixedCheck_eq b2081).symm.trans (by decide +kernel : numericMixedCheck b2081 = true), Bool.true_or]

private theorem pass2081 : (mixedCheck b2081 || distinguishes numericPairs b2081 || distinguishes (singletonReturnKey 10) b2081) = true := by
  rw [baseline2081, Bool.true_or]

def b2082 : Bucket := ([1804, 240, 694], [[10, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2082 : b2082.2.all (fun w => decide (numericShortKey w = b2082.1)) = true := by decide +kernel

private theorem baseline2082 : (mixedCheck b2082 || distinguishes numericPairs b2082) = true := by
  rw [show mixedCheck b2082 = true from (numericMixedCheck_eq b2082).symm.trans (by decide +kernel : numericMixedCheck b2082 = true), Bool.true_or]

private theorem pass2082 : (mixedCheck b2082 || distinguishes numericPairs b2082 || distinguishes (singletonReturnKey 10) b2082) = true := by
  rw [baseline2082, Bool.true_or]

def b2083 : Bucket := ([1805, 224, 634], [[8, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs2083 : b2083.2.all (fun w => decide (numericShortKey w = b2083.1)) = true := by decide +kernel

private theorem baseline2083 : (mixedCheck b2083 || distinguishes numericPairs b2083) = true := by
  rw [show mixedCheck b2083 = true from (numericMixedCheck_eq b2083).symm.trans (by decide +kernel : numericMixedCheck b2083 = true), Bool.true_or]

private theorem pass2083 : (mixedCheck b2083 || distinguishes numericPairs b2083 || distinguishes (singletonReturnKey 10) b2083) = true := by
  rw [baseline2083, Bool.true_or]

def b2084 : Bucket := ([1805, 225, 625], [[7, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2084 : b2084.2.all (fun w => decide (numericShortKey w = b2084.1)) = true := by decide +kernel

private theorem baseline2084 : (mixedCheck b2084 || distinguishes numericPairs b2084) = true := by
  rw [show mixedCheck b2084 = true from (numericMixedCheck_eq b2084).symm.trans (by decide +kernel : numericMixedCheck b2084 = true), Bool.true_or]

private theorem pass2084 : (mixedCheck b2084 || distinguishes numericPairs b2084 || distinguishes (singletonReturnKey 10) b2084) = true := by
  rw [baseline2084, Bool.true_or]

def b2085 : Bucket := ([1808, 238, 692], [[9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2085 : b2085.2.all (fun w => decide (numericShortKey w = b2085.1)) = true := by decide +kernel

private theorem baseline2085 : (mixedCheck b2085 || distinguishes numericPairs b2085) = true := by
  rw [show mixedCheck b2085 = true from (numericMixedCheck_eq b2085).symm.trans (by decide +kernel : numericMixedCheck b2085 = true), Bool.true_or]

private theorem pass2085 : (mixedCheck b2085 || distinguishes numericPairs b2085 || distinguishes (singletonReturnKey 10) b2085) = true := by
  rw [baseline2085, Bool.true_or]

def b2086 : Bucket := ([1809, 234, 673], [[8, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2086 : b2086.2.all (fun w => decide (numericShortKey w = b2086.1)) = true := by decide +kernel

private theorem baseline2086 : (mixedCheck b2086 || distinguishes numericPairs b2086) = true := by
  rw [show mixedCheck b2086 = true from (numericMixedCheck_eq b2086).symm.trans (by decide +kernel : numericMixedCheck b2086 = true), Bool.true_or]

private theorem pass2086 : (mixedCheck b2086 || distinguishes numericPairs b2086 || distinguishes (singletonReturnKey 10) b2086) = true := by
  rw [baseline2086, Bool.true_or]

def b2087 : Bucket := ([1811, 220, 607], [[8, 5, 4, 3, 3, 3, 2, 1], [8, 7, 6, 3, 2, 1, 1, 1]])

private theorem hs2087 : b2087.2.all (fun w => decide (numericShortKey w = b2087.1)) = true := by decide +kernel

private theorem baseline2087 : (mixedCheck b2087 || distinguishes numericPairs b2087) = true := by
  rw [show mixedCheck b2087 = true from (numericMixedCheck_eq b2087).symm.trans (by decide +kernel : numericMixedCheck b2087 = true), Bool.true_or]

private theorem pass2087 : (mixedCheck b2087 || distinguishes numericPairs b2087 || distinguishes (singletonReturnKey 10) b2087) = true := by
  rw [baseline2087, Bool.true_or]

def b2088 : Bucket := ([1812, 237, 691], [[9, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2088 : b2088.2.all (fun w => decide (numericShortKey w = b2088.1)) = true := by decide +kernel

private theorem baseline2088 : (mixedCheck b2088 || distinguishes numericPairs b2088) = true := by
  rw [show mixedCheck b2088 = true from (numericMixedCheck_eq b2088).symm.trans (by decide +kernel : numericMixedCheck b2088 = true), Bool.true_or]

private theorem pass2088 : (mixedCheck b2088 || distinguishes numericPairs b2088 || distinguishes (singletonReturnKey 10) b2088) = true := by
  rw [baseline2088, Bool.true_or]

def b2089 : Bucket := ([1814, 221, 611], [[7, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs2089 : b2089.2.all (fun w => decide (numericShortKey w = b2089.1)) = true := by decide +kernel

private theorem baseline2089 : (mixedCheck b2089 || distinguishes numericPairs b2089) = true := by
  rw [show mixedCheck b2089 = true from (numericMixedCheck_eq b2089).symm.trans (by decide +kernel : numericMixedCheck b2089 = true), Bool.true_or]

private theorem pass2089 : (mixedCheck b2089 || distinguishes numericPairs b2089 || distinguishes (singletonReturnKey 10) b2089) = true := by
  rw [baseline2089, Bool.true_or]

def b2090 : Bucket := ([1814, 230, 646], [[8, 7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2090 : b2090.2.all (fun w => decide (numericShortKey w = b2090.1)) = true := by decide +kernel

private theorem baseline2090 : (mixedCheck b2090 || distinguishes numericPairs b2090) = true := by
  rw [show mixedCheck b2090 = true from (numericMixedCheck_eq b2090).symm.trans (by decide +kernel : numericMixedCheck b2090 = true), Bool.true_or]

private theorem pass2090 : (mixedCheck b2090 || distinguishes numericPairs b2090 || distinguishes (singletonReturnKey 10) b2090) = true := by
  rw [baseline2090, Bool.true_or]

def b2091 : Bucket := ([1816, 230, 649], [[7, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2091 : b2091.2.all (fun w => decide (numericShortKey w = b2091.1)) = true := by decide +kernel

private theorem baseline2091 : (mixedCheck b2091 || distinguishes numericPairs b2091) = true := by
  rw [show mixedCheck b2091 = true from (numericMixedCheck_eq b2091).symm.trans (by decide +kernel : numericMixedCheck b2091 = true), Bool.true_or]

private theorem pass2091 : (mixedCheck b2091 || distinguishes numericPairs b2091 || distinguishes (singletonReturnKey 10) b2091) = true := by
  rw [baseline2091, Bool.true_or]

def b2092 : Bucket := ([1817, 237, 685], [[10, 4, 3, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2092 : b2092.2.all (fun w => decide (numericShortKey w = b2092.1)) = true := by decide +kernel

private theorem baseline2092 : (mixedCheck b2092 || distinguishes numericPairs b2092) = true := by
  rw [show mixedCheck b2092 = true from (numericMixedCheck_eq b2092).symm.trans (by decide +kernel : numericMixedCheck b2092 = true), Bool.true_or]

private theorem pass2092 : (mixedCheck b2092 || distinguishes numericPairs b2092 || distinguishes (singletonReturnKey 10) b2092) = true := by
  rw [baseline2092, Bool.true_or]

def b2093 : Bucket := ([1819, 235, 679], [[8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2093 : b2093.2.all (fun w => decide (numericShortKey w = b2093.1)) = true := by decide +kernel

private theorem baseline2093 : (mixedCheck b2093 || distinguishes numericPairs b2093) = true := by
  rw [show mixedCheck b2093 = true from (numericMixedCheck_eq b2093).symm.trans (by decide +kernel : numericMixedCheck b2093 = true), Bool.true_or]

private theorem pass2093 : (mixedCheck b2093 || distinguishes numericPairs b2093 || distinguishes (singletonReturnKey 10) b2093) = true := by
  rw [baseline2093, Bool.true_or]

def b2094 : Bucket := ([1820, 230, 660], [[9, 4, 4, 3, 3, 2, 2, 1, 1], [9, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs2094 : b2094.2.all (fun w => decide (numericShortKey w = b2094.1)) = true := by decide +kernel

private theorem baseline2094 : (mixedCheck b2094 || distinguishes numericPairs b2094) = true := by
  rw [show mixedCheck b2094 = true from (numericMixedCheck_eq b2094).symm.trans (by decide +kernel : numericMixedCheck b2094 = true), Bool.true_or]

private theorem pass2094 : (mixedCheck b2094 || distinguishes numericPairs b2094 || distinguishes (singletonReturnKey 10) b2094) = true := by
  rw [baseline2094, Bool.true_or]

def b2095 : Bucket := ([1822, 238, 682], [[9, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2095 : b2095.2.all (fun w => decide (numericShortKey w = b2095.1)) = true := by decide +kernel

private theorem baseline2095 : (mixedCheck b2095 || distinguishes numericPairs b2095) = true := by
  rw [show mixedCheck b2095 = true from (numericMixedCheck_eq b2095).symm.trans (by decide +kernel : numericMixedCheck b2095 = true), Bool.true_or]

private theorem pass2095 : (mixedCheck b2095 || distinguishes numericPairs b2095 || distinguishes (singletonReturnKey 10) b2095) = true := by
  rw [baseline2095, Bool.true_or]

def b2096 : Bucket := ([1823, 229, 648], [[8, 6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs2096 : b2096.2.all (fun w => decide (numericShortKey w = b2096.1)) = true := by decide +kernel

private theorem baseline2096 : (mixedCheck b2096 || distinguishes numericPairs b2096) = true := by
  rw [show mixedCheck b2096 = true from (numericMixedCheck_eq b2096).symm.trans (by decide +kernel : numericMixedCheck b2096 = true), Bool.true_or]

private theorem pass2096 : (mixedCheck b2096 || distinguishes numericPairs b2096 || distinguishes (singletonReturnKey 10) b2096) = true := by
  rw [baseline2096, Bool.true_or]

def b2097 : Bucket := ([1823, 234, 677], [[9, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2097 : b2097.2.all (fun w => decide (numericShortKey w = b2097.1)) = true := by decide +kernel

private theorem baseline2097 : (mixedCheck b2097 || distinguishes numericPairs b2097) = true := by
  rw [show mixedCheck b2097 = true from (numericMixedCheck_eq b2097).symm.trans (by decide +kernel : numericMixedCheck b2097 = true), Bool.true_or]

private theorem pass2097 : (mixedCheck b2097 || distinguishes numericPairs b2097 || distinguishes (singletonReturnKey 10) b2097) = true := by
  rw [baseline2097, Bool.true_or]

def b2098 : Bucket := ([1823, 235, 667], [[8, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2098 : b2098.2.all (fun w => decide (numericShortKey w = b2098.1)) = true := by decide +kernel

private theorem baseline2098 : (mixedCheck b2098 || distinguishes numericPairs b2098) = true := by
  rw [show mixedCheck b2098 = true from (numericMixedCheck_eq b2098).symm.trans (by decide +kernel : numericMixedCheck b2098 = true), Bool.true_or]

private theorem pass2098 : (mixedCheck b2098 || distinguishes numericPairs b2098 || distinguishes (singletonReturnKey 10) b2098) = true := by
  rw [baseline2098, Bool.true_or]

def b2099 : Bucket := ([1824, 230, 647], [[8, 7, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2099 : b2099.2.all (fun w => decide (numericShortKey w = b2099.1)) = true := by decide +kernel

private theorem baseline2099 : (mixedCheck b2099 || distinguishes numericPairs b2099) = true := by
  rw [show mixedCheck b2099 = true from (numericMixedCheck_eq b2099).symm.trans (by decide +kernel : numericMixedCheck b2099 = true), Bool.true_or]

private theorem pass2099 : (mixedCheck b2099 || distinguishes numericPairs b2099 || distinguishes (singletonReturnKey 10) b2099) = true := by
  rw [baseline2099, Bool.true_or]

def b2100 : Bucket := ([1827, 234, 667], [[8, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2100 : b2100.2.all (fun w => decide (numericShortKey w = b2100.1)) = true := by decide +kernel

private theorem baseline2100 : (mixedCheck b2100 || distinguishes numericPairs b2100) = true := by
  rw [show mixedCheck b2100 = true from (numericMixedCheck_eq b2100).symm.trans (by decide +kernel : numericMixedCheck b2100 = true), Bool.true_or]

private theorem pass2100 : (mixedCheck b2100 || distinguishes numericPairs b2100 || distinguishes (singletonReturnKey 10) b2100) = true := by
  rw [baseline2100, Bool.true_or]

def b2101 : Bucket := ([1828, 242, 703], [[10, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2101 : b2101.2.all (fun w => decide (numericShortKey w = b2101.1)) = true := by decide +kernel

private theorem baseline2101 : (mixedCheck b2101 || distinguishes numericPairs b2101) = true := by
  rw [show mixedCheck b2101 = true from (numericMixedCheck_eq b2101).symm.trans (by decide +kernel : numericMixedCheck b2101 = true), Bool.true_or]

private theorem pass2101 : (mixedCheck b2101 || distinguishes numericPairs b2101 || distinguishes (singletonReturnKey 10) b2101) = true := by
  rw [baseline2101, Bool.true_or]

def b2102 : Bucket := ([1829, 229, 649], [[8, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs2102 : b2102.2.all (fun w => decide (numericShortKey w = b2102.1)) = true := by decide +kernel

private theorem baseline2102 : (mixedCheck b2102 || distinguishes numericPairs b2102) = true := by
  rw [show mixedCheck b2102 = true from (numericMixedCheck_eq b2102).symm.trans (by decide +kernel : numericMixedCheck b2102 = true), Bool.true_or]

private theorem pass2102 : (mixedCheck b2102 || distinguishes numericPairs b2102 || distinguishes (singletonReturnKey 10) b2102) = true := by
  rw [baseline2102, Bool.true_or]

def b2103 : Bucket := ([1829, 235, 679], [[9, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2103 : b2103.2.all (fun w => decide (numericShortKey w = b2103.1)) = true := by decide +kernel

private theorem baseline2103 : (mixedCheck b2103 || distinguishes numericPairs b2103) = true := by
  rw [show mixedCheck b2103 = true from (numericMixedCheck_eq b2103).symm.trans (by decide +kernel : numericMixedCheck b2103 = true), Bool.true_or]

private theorem pass2103 : (mixedCheck b2103 || distinguishes numericPairs b2103 || distinguishes (singletonReturnKey 10) b2103) = true := by
  rw [baseline2103, Bool.true_or]

def b2104 : Bucket := ([1832, 226, 625], [[7, 7, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs2104 : b2104.2.all (fun w => decide (numericShortKey w = b2104.1)) = true := by decide +kernel

private theorem baseline2104 : (mixedCheck b2104 || distinguishes numericPairs b2104) = true := by
  rw [show mixedCheck b2104 = true from (numericMixedCheck_eq b2104).symm.trans (by decide +kernel : numericMixedCheck b2104 = true), Bool.true_or]

private theorem pass2104 : (mixedCheck b2104 || distinguishes numericPairs b2104 || distinguishes (singletonReturnKey 10) b2104) = true := by
  rw [baseline2104, Bool.true_or]

def b2105 : Bucket := ([1832, 231, 658], [[7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2105 : b2105.2.all (fun w => decide (numericShortKey w = b2105.1)) = true := by decide +kernel

private theorem baseline2105 : (mixedCheck b2105 || distinguishes numericPairs b2105) = true := by
  rw [show mixedCheck b2105 = true from (numericMixedCheck_eq b2105).symm.trans (by decide +kernel : numericMixedCheck b2105 = true), Bool.true_or]

private theorem pass2105 : (mixedCheck b2105 || distinguishes numericPairs b2105 || distinguishes (singletonReturnKey 10) b2105) = true := by
  rw [baseline2105, Bool.true_or]

def b2106 : Bucket := ([1833, 232, 673], [[8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2106 : b2106.2.all (fun w => decide (numericShortKey w = b2106.1)) = true := by decide +kernel

private theorem baseline2106 : (mixedCheck b2106 || distinguishes numericPairs b2106) = true := by
  rw [show mixedCheck b2106 = true from (numericMixedCheck_eq b2106).symm.trans (by decide +kernel : numericMixedCheck b2106 = true), Bool.true_or]

private theorem pass2106 : (mixedCheck b2106 || distinguishes numericPairs b2106 || distinguishes (singletonReturnKey 10) b2106) = true := by
  rw [baseline2106, Bool.true_or]

def b2107 : Bucket := ([1834, 237, 682], [[8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2107 : b2107.2.all (fun w => decide (numericShortKey w = b2107.1)) = true := by decide +kernel

private theorem baseline2107 : (mixedCheck b2107 || distinguishes numericPairs b2107) = true := by
  rw [show mixedCheck b2107 = true from (numericMixedCheck_eq b2107).symm.trans (by decide +kernel : numericMixedCheck b2107 = true), Bool.true_or]

private theorem pass2107 : (mixedCheck b2107 || distinguishes numericPairs b2107 || distinguishes (singletonReturnKey 10) b2107) = true := by
  rw [baseline2107, Bool.true_or]

def b2108 : Bucket := ([1835, 235, 683], [[8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2108 : b2108.2.all (fun w => decide (numericShortKey w = b2108.1)) = true := by decide +kernel

private theorem baseline2108 : (mixedCheck b2108 || distinguishes numericPairs b2108) = true := by
  rw [show mixedCheck b2108 = true from (numericMixedCheck_eq b2108).symm.trans (by decide +kernel : numericMixedCheck b2108 = true), Bool.true_or]

private theorem pass2108 : (mixedCheck b2108 || distinguishes numericPairs b2108 || distinguishes (singletonReturnKey 10) b2108) = true := by
  rw [baseline2108, Bool.true_or]

def b2109 : Bucket := ([1835, 238, 692], [[9, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2109 : b2109.2.all (fun w => decide (numericShortKey w = b2109.1)) = true := by decide +kernel

private theorem baseline2109 : (mixedCheck b2109 || distinguishes numericPairs b2109) = true := by
  rw [show mixedCheck b2109 = true from (numericMixedCheck_eq b2109).symm.trans (by decide +kernel : numericMixedCheck b2109 = true), Bool.true_or]

private theorem pass2109 : (mixedCheck b2109 || distinguishes numericPairs b2109 || distinguishes (singletonReturnKey 10) b2109) = true := by
  rw [baseline2109, Bool.true_or]

def b2110 : Bucket := ([1836, 219, 607], [[7, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs2110 : b2110.2.all (fun w => decide (numericShortKey w = b2110.1)) = true := by decide +kernel

private theorem baseline2110 : (mixedCheck b2110 || distinguishes numericPairs b2110) = true := by
  rw [show mixedCheck b2110 = true from (numericMixedCheck_eq b2110).symm.trans (by decide +kernel : numericMixedCheck b2110 = true), Bool.true_or]

private theorem pass2110 : (mixedCheck b2110 || distinguishes numericPairs b2110 || distinguishes (singletonReturnKey 10) b2110) = true := by
  rw [baseline2110, Bool.true_or]

def b2111 : Bucket := ([1836, 228, 652], [[7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2111 : b2111.2.all (fun w => decide (numericShortKey w = b2111.1)) = true := by decide +kernel

private theorem baseline2111 : (mixedCheck b2111 || distinguishes numericPairs b2111) = true := by
  rw [show mixedCheck b2111 = true from (numericMixedCheck_eq b2111).symm.trans (by decide +kernel : numericMixedCheck b2111 = true), Bool.true_or]

private theorem pass2111 : (mixedCheck b2111 || distinguishes numericPairs b2111 || distinguishes (singletonReturnKey 10) b2111) = true := by
  rw [baseline2111, Bool.true_or]

def chunk32 : List Bucket := [b2048, b2049, b2050, b2051, b2052, b2053, b2054, b2055, b2056, b2057, b2058, b2059, b2060, b2061, b2062, b2063, b2064, b2065, b2066, b2067, b2068, b2069, b2070, b2071, b2072, b2073, b2074, b2075, b2076, b2077, b2078, b2079, b2080, b2081, b2082, b2083, b2084, b2085, b2086, b2087, b2088, b2089, b2090, b2091, b2092, b2093, b2094, b2095, b2096, b2097, b2098, b2099, b2100, b2101, b2102, b2103, b2104, b2105, b2106, b2107, b2108, b2109, b2110, b2111]

theorem chunk32_checks : chunk32.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, pass2048, pass2049, pass2050, pass2051, pass2052, pass2053, pass2054, pass2055, pass2056, pass2057, pass2058, pass2059, pass2060, pass2061, pass2062, pass2063, pass2064, pass2065, pass2066, pass2067, pass2068, pass2069, pass2070, pass2071, pass2072, pass2073, pass2074, pass2075, pass2076, pass2077, pass2078, pass2079, pass2080, pass2081, pass2082, pass2083, pass2084, pass2085, pass2086, pass2087, pass2088, pass2089, pass2090, pass2091, pass2092, pass2093, pass2094, pass2095, pass2096, pass2097, pass2098, pass2099, pass2100, pass2101, pass2102, pass2103, pass2104, pass2105, pass2106, pass2107, pass2108, pass2109, pass2110, pass2111]

theorem chunk32_keys : chunk32.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, hs2048, hs2049, hs2050, hs2051, hs2052, hs2053, hs2054, hs2055, hs2056, hs2057, hs2058, hs2059, hs2060, hs2061, hs2062, hs2063, hs2064, hs2065, hs2066, hs2067, hs2068, hs2069, hs2070, hs2071, hs2072, hs2073, hs2074, hs2075, hs2076, hs2077, hs2078, hs2079, hs2080, hs2081, hs2082, hs2083, hs2084, hs2085, hs2086, hs2087, hs2088, hs2089, hs2090, hs2091, hs2092, hs2093, hs2094, hs2095, hs2096, hs2097, hs2098, hs2099, hs2100, hs2101, hs2102, hs2103, hs2104, hs2105, hs2106, hs2107, hs2108, hs2109, hs2110, hs2111]

end AllDiagrams.NumericCompact29
