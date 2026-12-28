import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2240 : Bucket := ([2036, 229, 664], [[7, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2240 : b2240.2.all (fun w => decide (numericShortKey w = b2240.1)) = true := by decide +kernel

private theorem baseline2240 : (mixedCheck b2240 || distinguishes numericPairs b2240) = true := by
  rw [show mixedCheck b2240 = true from (numericMixedCheck_eq b2240).symm.trans (by decide +kernel : numericMixedCheck b2240 = true), Bool.true_or]

private theorem pass2240 : (mixedCheck b2240 || distinguishes numericPairs b2240 || distinguishes (singletonReturnKey 10) b2240) = true := by
  rw [baseline2240, Bool.true_or]

def b2241 : Bucket := ([2041, 237, 709], [[9, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2241 : b2241.2.all (fun w => decide (numericShortKey w = b2241.1)) = true := by decide +kernel

private theorem baseline2241 : (mixedCheck b2241 || distinguishes numericPairs b2241) = true := by
  rw [show mixedCheck b2241 = true from (numericMixedCheck_eq b2241).symm.trans (by decide +kernel : numericMixedCheck b2241 = true), Bool.true_or]

private theorem pass2241 : (mixedCheck b2241 || distinguishes numericPairs b2241 || distinguishes (singletonReturnKey 10) b2241) = true := by
  rw [baseline2241, Bool.true_or]

def b2242 : Bucket := ([2046, 227, 659], [[7, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2242 : b2242.2.all (fun w => decide (numericShortKey w = b2242.1)) = true := by decide +kernel

private theorem baseline2242 : (mixedCheck b2242 || distinguishes numericPairs b2242) = true := by
  rw [show mixedCheck b2242 = true from (numericMixedCheck_eq b2242).symm.trans (by decide +kernel : numericMixedCheck b2242 = true), Bool.true_or]

private theorem pass2242 : (mixedCheck b2242 || distinguishes numericPairs b2242 || distinguishes (singletonReturnKey 10) b2242) = true := by
  rw [baseline2242, Bool.true_or]

def b2243 : Bucket := ([2047, 230, 667], [[7, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2243 : b2243.2.all (fun w => decide (numericShortKey w = b2243.1)) = true := by decide +kernel

private theorem baseline2243 : (mixedCheck b2243 || distinguishes numericPairs b2243) = true := by
  rw [show mixedCheck b2243 = true from (numericMixedCheck_eq b2243).symm.trans (by decide +kernel : numericMixedCheck b2243 = true), Bool.true_or]

private theorem pass2243 : (mixedCheck b2243 || distinguishes numericPairs b2243 || distinguishes (singletonReturnKey 10) b2243) = true := by
  rw [baseline2243, Bool.true_or]

def b2244 : Bucket := ([2047, 231, 676], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2244 : b2244.2.all (fun w => decide (numericShortKey w = b2244.1)) = true := by decide +kernel

private theorem baseline2244 : (mixedCheck b2244 || distinguishes numericPairs b2244) = true := by
  rw [show mixedCheck b2244 = true from (numericMixedCheck_eq b2244).symm.trans (by decide +kernel : numericMixedCheck b2244 = true), Bool.true_or]

private theorem pass2244 : (mixedCheck b2244 || distinguishes numericPairs b2244 || distinguishes (singletonReturnKey 10) b2244) = true := by
  rw [baseline2244, Bool.true_or]

def b2245 : Bucket := ([2047, 234, 685], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2245 : b2245.2.all (fun w => decide (numericShortKey w = b2245.1)) = true := by decide +kernel

private theorem baseline2245 : (mixedCheck b2245 || distinguishes numericPairs b2245) = true := by
  rw [show mixedCheck b2245 = true from (numericMixedCheck_eq b2245).symm.trans (by decide +kernel : numericMixedCheck b2245 = true), Bool.true_or]

private theorem pass2245 : (mixedCheck b2245 || distinguishes numericPairs b2245 || distinguishes (singletonReturnKey 10) b2245) = true := by
  rw [baseline2245, Bool.true_or]

def b2246 : Bucket := ([2051, 233, 680], [[7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2246 : b2246.2.all (fun w => decide (numericShortKey w = b2246.1)) = true := by decide +kernel

private theorem baseline2246 : (mixedCheck b2246 || distinguishes numericPairs b2246) = true := by
  rw [show mixedCheck b2246 = true from (numericMixedCheck_eq b2246).symm.trans (by decide +kernel : numericMixedCheck b2246 = true), Bool.true_or]

private theorem pass2246 : (mixedCheck b2246 || distinguishes numericPairs b2246 || distinguishes (singletonReturnKey 10) b2246) = true := by
  rw [baseline2246, Bool.true_or]

def b2247 : Bucket := ([2053, 227, 663], [[8, 5, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs2247 : b2247.2.all (fun w => decide (numericShortKey w = b2247.1)) = true := by decide +kernel

private theorem baseline2247 : (mixedCheck b2247 || distinguishes numericPairs b2247) = true := by
  rw [show mixedCheck b2247 = true from (numericMixedCheck_eq b2247).symm.trans (by decide +kernel : numericMixedCheck b2247 = true), Bool.true_or]

private theorem pass2247 : (mixedCheck b2247 || distinguishes numericPairs b2247 || distinguishes (singletonReturnKey 10) b2247) = true := by
  rw [baseline2247, Bool.true_or]

def b2248 : Bucket := ([2058, 240, 725], [[9, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2248 : b2248.2.all (fun w => decide (numericShortKey w = b2248.1)) = true := by decide +kernel

private theorem baseline2248 : (mixedCheck b2248 || distinguishes numericPairs b2248) = true := by
  rw [show mixedCheck b2248 = true from (numericMixedCheck_eq b2248).symm.trans (by decide +kernel : numericMixedCheck b2248 = true), Bool.true_or]

private theorem pass2248 : (mixedCheck b2248 || distinguishes numericPairs b2248 || distinguishes (singletonReturnKey 10) b2248) = true := by
  rw [baseline2248, Bool.true_or]

def b2249 : Bucket := ([2059, 225, 648], [[8, 6, 5, 3, 3, 2, 1, 1]])

private theorem hs2249 : b2249.2.all (fun w => decide (numericShortKey w = b2249.1)) = true := by decide +kernel

private theorem baseline2249 : (mixedCheck b2249 || distinguishes numericPairs b2249) = true := by
  rw [show mixedCheck b2249 = true from (numericMixedCheck_eq b2249).symm.trans (by decide +kernel : numericMixedCheck b2249 = true), Bool.true_or]

private theorem pass2249 : (mixedCheck b2249 || distinguishes numericPairs b2249 || distinguishes (singletonReturnKey 10) b2249) = true := by
  rw [baseline2249, Bool.true_or]

def b2250 : Bucket := ([2069, 232, 687], [[8, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2250 : b2250.2.all (fun w => decide (numericShortKey w = b2250.1)) = true := by decide +kernel

private theorem baseline2250 : (mixedCheck b2250 || distinguishes numericPairs b2250) = true := by
  rw [show mixedCheck b2250 = true from (numericMixedCheck_eq b2250).symm.trans (by decide +kernel : numericMixedCheck b2250 = true), Bool.true_or]

private theorem pass2250 : (mixedCheck b2250 || distinguishes numericPairs b2250 || distinguishes (singletonReturnKey 10) b2250) = true := by
  rw [baseline2250, Bool.true_or]

def b2251 : Bucket := ([2075, 241, 730], [[10, 5, 3, 3, 2, 2, 1, 1, 1, 1], [10, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2251 : b2251.2.all (fun w => decide (numericShortKey w = b2251.1)) = true := by decide +kernel

private theorem baseline2251 : (mixedCheck b2251 || distinguishes numericPairs b2251) = true := by
  rw [show mixedCheck b2251 = true from (numericMixedCheck_eq b2251).symm.trans (by decide +kernel : numericMixedCheck b2251 = true), Bool.true_or]

private theorem pass2251 : (mixedCheck b2251 || distinguishes numericPairs b2251 || distinguishes (singletonReturnKey 10) b2251) = true := by
  rw [baseline2251, Bool.true_or]

def b2252 : Bucket := ([2083, 233, 691], [[8, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2252 : b2252.2.all (fun w => decide (numericShortKey w = b2252.1)) = true := by decide +kernel

private theorem baseline2252 : (mixedCheck b2252 || distinguishes numericPairs b2252) = true := by
  rw [show mixedCheck b2252 = true from (numericMixedCheck_eq b2252).symm.trans (by decide +kernel : numericMixedCheck b2252 = true), Bool.true_or]

private theorem pass2252 : (mixedCheck b2252 || distinguishes numericPairs b2252 || distinguishes (singletonReturnKey 10) b2252) = true := by
  rw [baseline2252, Bool.true_or]

def b2253 : Bucket := ([2089, 233, 687], [[8, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2253 : b2253.2.all (fun w => decide (numericShortKey w = b2253.1)) = true := by decide +kernel

private theorem baseline2253 : (mixedCheck b2253 || distinguishes numericPairs b2253) = true := by
  rw [show mixedCheck b2253 = true from (numericMixedCheck_eq b2253).symm.trans (by decide +kernel : numericMixedCheck b2253 = true), Bool.true_or]

private theorem pass2253 : (mixedCheck b2253 || distinguishes numericPairs b2253 || distinguishes (singletonReturnKey 10) b2253) = true := by
  rw [baseline2253, Bool.true_or]

def b2254 : Bucket := ([2100, 233, 695], [[9, 5, 4, 4, 2, 2, 1, 1, 1], [9, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs2254 : b2254.2.all (fun w => decide (numericShortKey w = b2254.1)) = true := by decide +kernel

private theorem baseline2254 : (mixedCheck b2254 || distinguishes numericPairs b2254) = true := by
  rw [show mixedCheck b2254 = true from (numericMixedCheck_eq b2254).symm.trans (by decide +kernel : numericMixedCheck b2254 = true), Bool.true_or]

private theorem pass2254 : (mixedCheck b2254 || distinguishes numericPairs b2254 || distinguishes (singletonReturnKey 10) b2254) = true := by
  rw [baseline2254, Bool.true_or]

def b2255 : Bucket := ([2103, 239, 723], [[9, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2255 : b2255.2.all (fun w => decide (numericShortKey w = b2255.1)) = true := by decide +kernel

private theorem baseline2255 : (mixedCheck b2255 || distinguishes numericPairs b2255) = true := by
  rw [show mixedCheck b2255 = true from (numericMixedCheck_eq b2255).symm.trans (by decide +kernel : numericMixedCheck b2255 = true), Bool.true_or]

private theorem pass2255 : (mixedCheck b2255 || distinguishes numericPairs b2255 || distinguishes (singletonReturnKey 10) b2255) = true := by
  rw [baseline2255, Bool.true_or]

def b2256 : Bucket := ([2109, 237, 705], [[8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2256 : b2256.2.all (fun w => decide (numericShortKey w = b2256.1)) = true := by decide +kernel

private theorem baseline2256 : (mixedCheck b2256 || distinguishes numericPairs b2256) = true := by
  rw [show mixedCheck b2256 = true from (numericMixedCheck_eq b2256).symm.trans (by decide +kernel : numericMixedCheck b2256 = true), Bool.true_or]

private theorem pass2256 : (mixedCheck b2256 || distinguishes numericPairs b2256 || distinguishes (singletonReturnKey 10) b2256) = true := by
  rw [baseline2256, Bool.true_or]

def b2257 : Bucket := ([2109, 239, 724], [[9, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2257 : b2257.2.all (fun w => decide (numericShortKey w = b2257.1)) = true := by decide +kernel

private theorem baseline2257 : (mixedCheck b2257 || distinguishes numericPairs b2257) = true := by
  rw [show mixedCheck b2257 = true from (numericMixedCheck_eq b2257).symm.trans (by decide +kernel : numericMixedCheck b2257 = true), Bool.true_or]

private theorem pass2257 : (mixedCheck b2257 || distinguishes numericPairs b2257 || distinguishes (singletonReturnKey 10) b2257) = true := by
  rw [baseline2257, Bool.true_or]

def b2258 : Bucket := ([2113, 230, 679], [[8, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs2258 : b2258.2.all (fun w => decide (numericShortKey w = b2258.1)) = true := by decide +kernel

private theorem baseline2258 : (mixedCheck b2258 || distinguishes numericPairs b2258) = true := by
  rw [show mixedCheck b2258 = true from (numericMixedCheck_eq b2258).symm.trans (by decide +kernel : numericMixedCheck b2258 = true), Bool.true_or]

private theorem pass2258 : (mixedCheck b2258 || distinguishes numericPairs b2258 || distinguishes (singletonReturnKey 10) b2258) = true := by
  rw [baseline2258, Bool.true_or]

def b2259 : Bucket := ([2115, 240, 725], [[9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2259 : b2259.2.all (fun w => decide (numericShortKey w = b2259.1)) = true := by decide +kernel

private theorem baseline2259 : (mixedCheck b2259 || distinguishes numericPairs b2259) = true := by
  rw [show mixedCheck b2259 = true from (numericMixedCheck_eq b2259).symm.trans (by decide +kernel : numericMixedCheck b2259 = true), Bool.true_or]

private theorem pass2259 : (mixedCheck b2259 || distinguishes numericPairs b2259 || distinguishes (singletonReturnKey 10) b2259) = true := by
  rw [baseline2259, Bool.true_or]

def b2260 : Bucket := ([2119, 229, 674], [[8, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs2260 : b2260.2.all (fun w => decide (numericShortKey w = b2260.1)) = true := by decide +kernel

private theorem baseline2260 : (mixedCheck b2260 || distinguishes numericPairs b2260) = true := by
  rw [show mixedCheck b2260 = true from (numericMixedCheck_eq b2260).symm.trans (by decide +kernel : numericMixedCheck b2260 = true), Bool.true_or]

private theorem pass2260 : (mixedCheck b2260 || distinguishes numericPairs b2260 || distinguishes (singletonReturnKey 10) b2260) = true := by
  rw [baseline2260, Bool.true_or]

def b2261 : Bucket := ([2120, 234, 701], [[9, 5, 5, 3, 2, 2, 1, 1, 1], [9, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs2261 : b2261.2.all (fun w => decide (numericShortKey w = b2261.1)) = true := by decide +kernel

private theorem baseline2261 : (mixedCheck b2261 || distinguishes numericPairs b2261) = true := by
  rw [show mixedCheck b2261 = true from (numericMixedCheck_eq b2261).symm.trans (by decide +kernel : numericMixedCheck b2261 = true), Bool.true_or]

private theorem pass2261 : (mixedCheck b2261 || distinguishes numericPairs b2261 || distinguishes (singletonReturnKey 10) b2261) = true := by
  rw [baseline2261, Bool.true_or]

def b2262 : Bucket := ([2141, 232, 683], [[8, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2262 : b2262.2.all (fun w => decide (numericShortKey w = b2262.1)) = true := by decide +kernel

private theorem baseline2262 : (mixedCheck b2262 || distinguishes numericPairs b2262) = true := by
  rw [show mixedCheck b2262 = true from (numericMixedCheck_eq b2262).symm.trans (by decide +kernel : numericMixedCheck b2262 = true), Bool.true_or]

private theorem pass2262 : (mixedCheck b2262 || distinguishes numericPairs b2262 || distinguishes (singletonReturnKey 10) b2262) = true := by
  rw [baseline2262, Bool.true_or]

def b2263 : Bucket := ([2157, 241, 735], [[10, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2263 : b2263.2.all (fun w => decide (numericShortKey w = b2263.1)) = true := by decide +kernel

private theorem baseline2263 : (mixedCheck b2263 || distinguishes numericPairs b2263) = true := by
  rw [show mixedCheck b2263 = true from (numericMixedCheck_eq b2263).symm.trans (by decide +kernel : numericMixedCheck b2263 = true), Bool.true_or]

private theorem pass2263 : (mixedCheck b2263 || distinguishes numericPairs b2263 || distinguishes (singletonReturnKey 10) b2263) = true := by
  rw [baseline2263, Bool.true_or]

def b2264 : Bucket := ([2171, 233, 699], [[8, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2264 : b2264.2.all (fun w => decide (numericShortKey w = b2264.1)) = true := by decide +kernel

private theorem baseline2264 : (mixedCheck b2264 || distinguishes numericPairs b2264) = true := by
  rw [show mixedCheck b2264 = true from (numericMixedCheck_eq b2264).symm.trans (by decide +kernel : numericMixedCheck b2264 = true), Bool.true_or]

private theorem pass2264 : (mixedCheck b2264 || distinguishes numericPairs b2264 || distinguishes (singletonReturnKey 10) b2264) = true := by
  rw [baseline2264, Bool.true_or]

def b2265 : Bucket := ([2187, 234, 703], [[8, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2265 : b2265.2.all (fun w => decide (numericShortKey w = b2265.1)) = true := by decide +kernel

private theorem baseline2265 : (mixedCheck b2265 || distinguishes numericPairs b2265) = true := by
  rw [show mixedCheck b2265 = true from (numericMixedCheck_eq b2265).symm.trans (by decide +kernel : numericMixedCheck b2265 = true), Bool.true_or]

private theorem pass2265 : (mixedCheck b2265 || distinguishes numericPairs b2265 || distinguishes (singletonReturnKey 10) b2265) = true := by
  rw [baseline2265, Bool.true_or]

def b2266 : Bucket := ([2187, 235, 706], [[9, 5, 4, 3, 2, 2, 2, 1, 1], [9, 7, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2266 : b2266.2.all (fun w => decide (numericShortKey w = b2266.1)) = true := by decide +kernel

private theorem baseline2266 : (mixedCheck b2266 || distinguishes numericPairs b2266) = true := by
  rw [show mixedCheck b2266 = true from (numericMixedCheck_eq b2266).symm.trans (by decide +kernel : numericMixedCheck b2266 = true), Bool.true_or]

private theorem pass2266 : (mixedCheck b2266 || distinguishes numericPairs b2266 || distinguishes (singletonReturnKey 10) b2266) = true := by
  rw [baseline2266, Bool.true_or]

def b2267 : Bucket := ([2188, 232, 688], [[8, 6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs2267 : b2267.2.all (fun w => decide (numericShortKey w = b2267.1)) = true := by decide +kernel

private theorem baseline2267 : (mixedCheck b2267 || distinguishes numericPairs b2267) = true := by
  rw [show mixedCheck b2267 = true from (numericMixedCheck_eq b2267).symm.trans (by decide +kernel : numericMixedCheck b2267 = true), Bool.true_or]

private theorem pass2267 : (mixedCheck b2267 || distinguishes numericPairs b2267 || distinguishes (singletonReturnKey 10) b2267) = true := by
  rw [baseline2267, Bool.true_or]

def b2268 : Bucket := ([2192, 231, 686], [[8, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs2268 : b2268.2.all (fun w => decide (numericShortKey w = b2268.1)) = true := by decide +kernel

private theorem baseline2268 : (mixedCheck b2268 || distinguishes numericPairs b2268) = true := by
  rw [show mixedCheck b2268 = true from (numericMixedCheck_eq b2268).symm.trans (by decide +kernel : numericMixedCheck b2268 = true), Bool.true_or]

private theorem pass2268 : (mixedCheck b2268 || distinguishes numericPairs b2268 || distinguishes (singletonReturnKey 10) b2268) = true := by
  rw [baseline2268, Bool.true_or]

def b2269 : Bucket := ([2193, 237, 717], [[8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2269 : b2269.2.all (fun w => decide (numericShortKey w = b2269.1)) = true := by decide +kernel

private theorem baseline2269 : (mixedCheck b2269 || distinguishes numericPairs b2269) = true := by
  rw [show mixedCheck b2269 = true from (numericMixedCheck_eq b2269).symm.trans (by decide +kernel : numericMixedCheck b2269 = true), Bool.true_or]

private theorem pass2269 : (mixedCheck b2269 || distinguishes numericPairs b2269 || distinguishes (singletonReturnKey 10) b2269) = true := by
  rw [baseline2269, Bool.true_or]

def b2270 : Bucket := ([2196, 234, 705], [[9, 5, 4, 3, 3, 2, 1, 1, 1], [9, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs2270 : b2270.2.all (fun w => decide (numericShortKey w = b2270.1)) = true := by decide +kernel

private theorem baseline2270 : (mixedCheck b2270 || distinguishes numericPairs b2270) = true := by
  rw [show mixedCheck b2270 = true from (numericMixedCheck_eq b2270).symm.trans (by decide +kernel : numericMixedCheck b2270 = true), Bool.true_or]

private theorem pass2270 : (mixedCheck b2270 || distinguishes numericPairs b2270 || distinguishes (singletonReturnKey 10) b2270) = true := by
  rw [baseline2270, Bool.true_or]

def b2271 : Bucket := ([2203, 231, 688], [[8, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs2271 : b2271.2.all (fun w => decide (numericShortKey w = b2271.1)) = true := by decide +kernel

private theorem baseline2271 : (mixedCheck b2271 || distinguishes numericPairs b2271) = true := by
  rw [show mixedCheck b2271 = true from (numericMixedCheck_eq b2271).symm.trans (by decide +kernel : numericMixedCheck b2271 = true), Bool.true_or]

private theorem pass2271 : (mixedCheck b2271 || distinguishes numericPairs b2271 || distinguishes (singletonReturnKey 10) b2271) = true := by
  rw [baseline2271, Bool.true_or]

def b2272 : Bucket := ([2249, 239, 731], [[9, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2272 : b2272.2.all (fun w => decide (numericShortKey w = b2272.1)) = true := by decide +kernel

private theorem baseline2272 : (mixedCheck b2272 || distinguishes numericPairs b2272) = true := by
  rw [show mixedCheck b2272 = true from (numericMixedCheck_eq b2272).symm.trans (by decide +kernel : numericMixedCheck b2272 = true), Bool.true_or]

private theorem pass2272 : (mixedCheck b2272 || distinguishes numericPairs b2272 || distinguishes (singletonReturnKey 10) b2272) = true := by
  rw [baseline2272, Bool.true_or]

def b2273 : Bucket := ([2276, 236, 716], [[8, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2273 : b2273.2.all (fun w => decide (numericShortKey w = b2273.1)) = true := by decide +kernel

private theorem baseline2273 : (mixedCheck b2273 || distinguishes numericPairs b2273) = true := by
  rw [show mixedCheck b2273 = true from (numericMixedCheck_eq b2273).symm.trans (by decide +kernel : numericMixedCheck b2273 = true), Bool.true_or]

private theorem pass2273 : (mixedCheck b2273 || distinguishes numericPairs b2273 || distinguishes (singletonReturnKey 10) b2273) = true := by
  rw [baseline2273, Bool.true_or]

def b2274 : Bucket := ([2277, 239, 735], [[9, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2274 : b2274.2.all (fun w => decide (numericShortKey w = b2274.1)) = true := by decide +kernel

private theorem baseline2274 : (mixedCheck b2274 || distinguishes numericPairs b2274) = true := by
  rw [show mixedCheck b2274 = true from (numericMixedCheck_eq b2274).symm.trans (by decide +kernel : numericMixedCheck b2274 = true), Bool.true_or]

private theorem pass2274 : (mixedCheck b2274 || distinguishes numericPairs b2274 || distinguishes (singletonReturnKey 10) b2274) = true := by
  rw [baseline2274, Bool.true_or]

def b2275 : Bucket := ([2351, 237, 728], [[9, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2275 : b2275.2.all (fun w => decide (numericShortKey w = b2275.1)) = true := by decide +kernel

private theorem baseline2275 : (mixedCheck b2275 || distinguishes numericPairs b2275) = true := by
  rw [show mixedCheck b2275 = true from (numericMixedCheck_eq b2275).symm.trans (by decide +kernel : numericMixedCheck b2275 = true), Bool.true_or]

private theorem pass2275 : (mixedCheck b2275 || distinguishes numericPairs b2275 || distinguishes (singletonReturnKey 10) b2275) = true := by
  rw [baseline2275, Bool.true_or]

def chunk35 : List Bucket := [b2240, b2241, b2242, b2243, b2244, b2245, b2246, b2247, b2248, b2249, b2250, b2251, b2252, b2253, b2254, b2255, b2256, b2257, b2258, b2259, b2260, b2261, b2262, b2263, b2264, b2265, b2266, b2267, b2268, b2269, b2270, b2271, b2272, b2273, b2274, b2275]

theorem chunk35_checks : chunk35.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, pass2240, pass2241, pass2242, pass2243, pass2244, pass2245, pass2246, pass2247, pass2248, pass2249, pass2250, pass2251, pass2252, pass2253, pass2254, pass2255, pass2256, pass2257, pass2258, pass2259, pass2260, pass2261, pass2262, pass2263, pass2264, pass2265, pass2266, pass2267, pass2268, pass2269, pass2270, pass2271, pass2272, pass2273, pass2274, pass2275]

theorem chunk35_keys : chunk35.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, hs2240, hs2241, hs2242, hs2243, hs2244, hs2245, hs2246, hs2247, hs2248, hs2249, hs2250, hs2251, hs2252, hs2253, hs2254, hs2255, hs2256, hs2257, hs2258, hs2259, hs2260, hs2261, hs2262, hs2263, hs2264, hs2265, hs2266, hs2267, hs2268, hs2269, hs2270, hs2271, hs2272, hs2273, hs2274, hs2275]

end AllDiagrams.NumericCompact29
