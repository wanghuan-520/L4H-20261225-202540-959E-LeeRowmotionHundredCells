import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2240 : Bucket := ([1885, 255, 733], [[9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2240 : b2240.2.all (fun w => decide (numericShortKey w = b2240.1)) = true := by decide +kernel

private theorem pass2240 : (mixedCheck b2240 || distinguishes numericPairs b2240) = true := by
  rw [show mixedCheck b2240 = true from (numericMixedCheck_eq b2240).symm.trans (by decide +kernel : numericMixedCheck b2240 = true), Bool.true_or]

def b2241 : Bucket := ([1887, 231, 628], [[7, 6, 6, 3, 3, 2, 2, 1]])

private theorem hs2241 : b2241.2.all (fun w => decide (numericShortKey w = b2241.1)) = true := by decide +kernel

private theorem pass2241 : (mixedCheck b2241 || distinguishes numericPairs b2241) = true := by
  rw [show mixedCheck b2241 = true from (numericMixedCheck_eq b2241).symm.trans (by decide +kernel : numericMixedCheck b2241 = true), Bool.true_or]

def b2242 : Bucket := ([1887, 245, 697], [[8, 8, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2242 : b2242.2.all (fun w => decide (numericShortKey w = b2242.1)) = true := by decide +kernel

private theorem pass2242 : (mixedCheck b2242 || distinguishes numericPairs b2242) = true := by
  rw [show mixedCheck b2242 = true from (numericMixedCheck_eq b2242).symm.trans (by decide +kernel : numericMixedCheck b2242 = true), Bool.true_or]

def b2243 : Bucket := ([1887, 248, 709], [[7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2243 : b2243.2.all (fun w => decide (numericShortKey w = b2243.1)) = true := by decide +kernel

private theorem pass2243 : (mixedCheck b2243 || distinguishes numericPairs b2243) = true := by
  rw [show mixedCheck b2243 = true from (numericMixedCheck_eq b2243).symm.trans (by decide +kernel : numericMixedCheck b2243 = true), Bool.true_or]

def b2244 : Bucket := ([1889, 236, 655], [[6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2244 : b2244.2.all (fun w => decide (numericShortKey w = b2244.1)) = true := by decide +kernel

private theorem pass2244 : (mixedCheck b2244 || distinguishes numericPairs b2244) = true := by
  rw [show mixedCheck b2244 = true from (numericMixedCheck_eq b2244).symm.trans (by decide +kernel : numericMixedCheck b2244 = true), Bool.true_or]

def b2245 : Bucket := ([1889, 242, 688], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2245 : b2245.2.all (fun w => decide (numericShortKey w = b2245.1)) = true := by decide +kernel

private theorem pass2245 : (mixedCheck b2245 || distinguishes numericPairs b2245) = true := by
  rw [show mixedCheck b2245 = true from (numericMixedCheck_eq b2245).symm.trans (by decide +kernel : numericMixedCheck b2245 = true), Bool.true_or]

def b2246 : Bucket := ([1889, 242, 702], [[8, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2246 : b2246.2.all (fun w => decide (numericShortKey w = b2246.1)) = true := by decide +kernel

private theorem pass2246 : (mixedCheck b2246 || distinguishes numericPairs b2246) = true := by
  rw [show mixedCheck b2246 = true from (numericMixedCheck_eq b2246).symm.trans (by decide +kernel : numericMixedCheck b2246 = true), Bool.true_or]

def b2247 : Bucket := ([1890, 242, 700], [[8, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2247 : b2247.2.all (fun w => decide (numericShortKey w = b2247.1)) = true := by decide +kernel

private theorem pass2247 : (mixedCheck b2247 || distinguishes numericPairs b2247) = true := by
  rw [show mixedCheck b2247 = true from (numericMixedCheck_eq b2247).symm.trans (by decide +kernel : numericMixedCheck b2247 = true), Bool.true_or]

def b2248 : Bucket := ([1890, 254, 754], [[10, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2248 : b2248.2.all (fun w => decide (numericShortKey w = b2248.1)) = true := by decide +kernel

private theorem pass2248 : (mixedCheck b2248 || distinguishes numericPairs b2248) = true := by
  rw [show mixedCheck b2248 = true from (numericMixedCheck_eq b2248).symm.trans (by decide +kernel : numericMixedCheck b2248 = true), Bool.true_or]

def b2249 : Bucket := ([1890, 255, 757], [[9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2249 : b2249.2.all (fun w => decide (numericShortKey w = b2249.1)) = true := by decide +kernel

private theorem pass2249 : (mixedCheck b2249 || distinguishes numericPairs b2249) = true := by
  rw [show mixedCheck b2249 = true from (numericMixedCheck_eq b2249).symm.trans (by decide +kernel : numericMixedCheck b2249 = true), Bool.true_or]

def b2250 : Bucket := ([1891, 241, 685], [[7, 7, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs2250 : b2250.2.all (fun w => decide (numericShortKey w = b2250.1)) = true := by decide +kernel

private theorem pass2250 : (mixedCheck b2250 || distinguishes numericPairs b2250) = true := by
  rw [show mixedCheck b2250 = true from (numericMixedCheck_eq b2250).symm.trans (by decide +kernel : numericMixedCheck b2250 = true), Bool.true_or]

def b2251 : Bucket := ([1892, 235, 655], [[6, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2251 : b2251.2.all (fun w => decide (numericShortKey w = b2251.1)) = true := by decide +kernel

private theorem pass2251 : (mixedCheck b2251 || distinguishes numericPairs b2251) = true := by
  rw [show mixedCheck b2251 = true from (numericMixedCheck_eq b2251).symm.trans (by decide +kernel : numericMixedCheck b2251 = true), Bool.true_or]

def b2252 : Bucket := ([1893, 228, 630], [[7, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs2252 : b2252.2.all (fun w => decide (numericShortKey w = b2252.1)) = true := by decide +kernel

private theorem pass2252 : (mixedCheck b2252 || distinguishes numericPairs b2252) = true := by
  rw [show mixedCheck b2252 = true from (numericMixedCheck_eq b2252).symm.trans (by decide +kernel : numericMixedCheck b2252 = true), Bool.true_or]

def b2253 : Bucket := ([1893, 237, 673], [[8, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2253 : b2253.2.all (fun w => decide (numericShortKey w = b2253.1)) = true := by decide +kernel

private theorem pass2253 : (mixedCheck b2253 || distinguishes numericPairs b2253) = true := by
  rw [show mixedCheck b2253 = true from (numericMixedCheck_eq b2253).symm.trans (by decide +kernel : numericMixedCheck b2253 = true), Bool.true_or]

def b2254 : Bucket := ([1893, 248, 712], [[8, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2254 : b2254.2.all (fun w => decide (numericShortKey w = b2254.1)) = true := by decide +kernel

private theorem pass2254 : (mixedCheck b2254 || distinguishes numericPairs b2254) = true := by
  rw [show mixedCheck b2254 = true from (numericMixedCheck_eq b2254).symm.trans (by decide +kernel : numericMixedCheck b2254 = true), Bool.true_or]

def b2255 : Bucket := ([1894, 259, 761], [[11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2255 : b2255.2.all (fun w => decide (numericShortKey w = b2255.1)) = true := by decide +kernel

private theorem pass2255 : (mixedCheck b2255 || distinguishes numericPairs b2255) = true := by
  rw [show mixedCheck b2255 = true from (numericMixedCheck_eq b2255).symm.trans (by decide +kernel : numericMixedCheck b2255 = true), Bool.true_or]

def b2256 : Bucket := ([1895, 239, 673], [[6, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2256 : b2256.2.all (fun w => decide (numericShortKey w = b2256.1)) = true := by decide +kernel

private theorem pass2256 : (mixedCheck b2256 || distinguishes numericPairs b2256) = true := by
  rw [show mixedCheck b2256 = true from (numericMixedCheck_eq b2256).symm.trans (by decide +kernel : numericMixedCheck b2256 = true), Bool.true_or]

def b2257 : Bucket := ([1895, 243, 691], [[7, 7, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2257 : b2257.2.all (fun w => decide (numericShortKey w = b2257.1)) = true := by decide +kernel

private theorem pass2257 : (mixedCheck b2257 || distinguishes numericPairs b2257) = true := by
  rw [show mixedCheck b2257 = true from (numericMixedCheck_eq b2257).symm.trans (by decide +kernel : numericMixedCheck b2257 = true), Bool.true_or]

def b2258 : Bucket := ([1895, 250, 728], [[8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2258 : b2258.2.all (fun w => decide (numericShortKey w = b2258.1)) = true := by decide +kernel

private theorem pass2258 : (mixedCheck b2258 || distinguishes numericPairs b2258) = true := by
  rw [show mixedCheck b2258 = true from (numericMixedCheck_eq b2258).symm.trans (by decide +kernel : numericMixedCheck b2258 = true), Bool.true_or]

def b2259 : Bucket := ([1895, 253, 751], [[9, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2259 : b2259.2.all (fun w => decide (numericShortKey w = b2259.1)) = true := by decide +kernel

private theorem pass2259 : (mixedCheck b2259 || distinguishes numericPairs b2259) = true := by
  rw [show mixedCheck b2259 = true from (numericMixedCheck_eq b2259).symm.trans (by decide +kernel : numericMixedCheck b2259 = true), Bool.true_or]

def b2260 : Bucket := ([1897, 244, 686], [[8, 8, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2260 : b2260.2.all (fun w => decide (numericShortKey w = b2260.1)) = true := by decide +kernel

private theorem pass2260 : (mixedCheck b2260 || distinguishes numericPairs b2260) = true := by
  rw [show mixedCheck b2260 = true from (numericMixedCheck_eq b2260).symm.trans (by decide +kernel : numericMixedCheck b2260 = true), Bool.true_or]

def b2261 : Bucket := ([1898, 241, 682], [[8, 6, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs2261 : b2261.2.all (fun w => decide (numericShortKey w = b2261.1)) = true := by decide +kernel

private theorem pass2261 : (mixedCheck b2261 || distinguishes numericPairs b2261) = true := by
  rw [show mixedCheck b2261 = true from (numericMixedCheck_eq b2261).symm.trans (by decide +kernel : numericMixedCheck b2261 = true), Bool.true_or]

def b2262 : Bucket := ([1898, 244, 708], [[9, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2262 : b2262.2.all (fun w => decide (numericShortKey w = b2262.1)) = true := by decide +kernel

private theorem pass2262 : (mixedCheck b2262 || distinguishes numericPairs b2262) = true := by
  rw [show mixedCheck b2262 = true from (numericMixedCheck_eq b2262).symm.trans (by decide +kernel : numericMixedCheck b2262 = true), Bool.true_or]

def b2263 : Bucket := ([1898, 247, 706], [[7, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2263 : b2263.2.all (fun w => decide (numericShortKey w = b2263.1)) = true := by decide +kernel

private theorem pass2263 : (mixedCheck b2263 || distinguishes numericPairs b2263) = true := by
  rw [show mixedCheck b2263 = true from (numericMixedCheck_eq b2263).symm.trans (by decide +kernel : numericMixedCheck b2263 = true), Bool.true_or]

def b2264 : Bucket := ([1899, 237, 661], [[7, 6, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2264 : b2264.2.all (fun w => decide (numericShortKey w = b2264.1)) = true := by decide +kernel

private theorem pass2264 : (mixedCheck b2264 || distinguishes numericPairs b2264) = true := by
  rw [show mixedCheck b2264 = true from (numericMixedCheck_eq b2264).symm.trans (by decide +kernel : numericMixedCheck b2264 = true), Bool.true_or]

def b2265 : Bucket := ([1899, 243, 691], [[8, 7, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2265 : b2265.2.all (fun w => decide (numericShortKey w = b2265.1)) = true := by decide +kernel

private theorem pass2265 : (mixedCheck b2265 || distinguishes numericPairs b2265) = true := by
  rw [show mixedCheck b2265 = true from (numericMixedCheck_eq b2265).symm.trans (by decide +kernel : numericMixedCheck b2265 = true), Bool.true_or]

def b2266 : Bucket := ([1899, 246, 700], [[8, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2266 : b2266.2.all (fun w => decide (numericShortKey w = b2266.1)) = true := by decide +kernel

private theorem pass2266 : (mixedCheck b2266 || distinguishes numericPairs b2266) = true := by
  rw [show mixedCheck b2266 = true from (numericMixedCheck_eq b2266).symm.trans (by decide +kernel : numericMixedCheck b2266 = true), Bool.true_or]

def b2267 : Bucket := ([1899, 251, 733], [[8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2267 : b2267.2.all (fun w => decide (numericShortKey w = b2267.1)) = true := by decide +kernel

private theorem pass2267 : (mixedCheck b2267 || distinguishes numericPairs b2267) = true := by
  rw [show mixedCheck b2267 = true from (numericMixedCheck_eq b2267).symm.trans (by decide +kernel : numericMixedCheck b2267 = true), Bool.true_or]

def b2268 : Bucket := ([1899, 258, 766], [[10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2268 : b2268.2.all (fun w => decide (numericShortKey w = b2268.1)) = true := by decide +kernel

private theorem pass2268 : (mixedCheck b2268 || distinguishes numericPairs b2268) = true := by
  rw [show mixedCheck b2268 = true from (numericMixedCheck_eq b2268).symm.trans (by decide +kernel : numericMixedCheck b2268 = true), Bool.true_or]

def b2269 : Bucket := ([1900, 232, 637], [[7, 6, 4, 4, 3, 2, 2, 2]])

private theorem hs2269 : b2269.2.all (fun w => decide (numericShortKey w = b2269.1)) = true := by decide +kernel

private theorem pass2269 : (mixedCheck b2269 || distinguishes numericPairs b2269) = true := by
  rw [show mixedCheck b2269 = true from (numericMixedCheck_eq b2269).symm.trans (by decide +kernel : numericMixedCheck b2269 = true), Bool.true_or]

def b2270 : Bucket := ([1900, 243, 688], [[9, 5, 3, 3, 2, 2, 2, 2, 2], [9, 9, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2270 : b2270.2.all (fun w => decide (numericShortKey w = b2270.1)) = true := by decide +kernel

private theorem pass2270 : (mixedCheck b2270 || distinguishes numericPairs b2270) = true := by
  rw [show mixedCheck b2270 = true from (numericMixedCheck_eq b2270).symm.trans (by decide +kernel : numericMixedCheck b2270 = true), Bool.true_or]

def b2271 : Bucket := ([1900, 244, 685], [[8, 8, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2271 : b2271.2.all (fun w => decide (numericShortKey w = b2271.1)) = true := by decide +kernel

private theorem pass2271 : (mixedCheck b2271 || distinguishes numericPairs b2271) = true := by
  rw [show mixedCheck b2271 = true from (numericMixedCheck_eq b2271).symm.trans (by decide +kernel : numericMixedCheck b2271 = true), Bool.true_or]

def b2272 : Bucket := ([1900, 249, 712], [[7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2272 : b2272.2.all (fun w => decide (numericShortKey w = b2272.1)) = true := by decide +kernel

private theorem pass2272 : (mixedCheck b2272 || distinguishes numericPairs b2272) = true := by
  rw [show mixedCheck b2272 = true from (numericMixedCheck_eq b2272).symm.trans (by decide +kernel : numericMixedCheck b2272 = true), Bool.true_or]

def b2273 : Bucket := ([1900, 253, 746], [[9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2273 : b2273.2.all (fun w => decide (numericShortKey w = b2273.1)) = true := by decide +kernel

private theorem pass2273 : (mixedCheck b2273 || distinguishes numericPairs b2273) = true := by
  rw [show mixedCheck b2273 = true from (numericMixedCheck_eq b2273).symm.trans (by decide +kernel : numericMixedCheck b2273 = true), Bool.true_or]

def b2274 : Bucket := ([1901, 230, 637], [[6, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs2274 : b2274.2.all (fun w => decide (numericShortKey w = b2274.1)) = true := by decide +kernel

private theorem pass2274 : (mixedCheck b2274 || distinguishes numericPairs b2274) = true := by
  rw [show mixedCheck b2274 = true from (numericMixedCheck_eq b2274).symm.trans (by decide +kernel : numericMixedCheck b2274 = true), Bool.true_or]

def b2275 : Bucket := ([1901, 241, 678], [[6, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2275 : b2275.2.all (fun w => decide (numericShortKey w = b2275.1)) = true := by decide +kernel

private theorem pass2275 : (mixedCheck b2275 || distinguishes numericPairs b2275) = true := by
  rw [show mixedCheck b2275 = true from (numericMixedCheck_eq b2275).symm.trans (by decide +kernel : numericMixedCheck b2275 = true), Bool.true_or]

def b2276 : Bucket := ([1901, 257, 757], [[10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2276 : b2276.2.all (fun w => decide (numericShortKey w = b2276.1)) = true := by decide +kernel

private theorem pass2276 : (mixedCheck b2276 || distinguishes numericPairs b2276) = true := by
  rw [show mixedCheck b2276 = true from (numericMixedCheck_eq b2276).symm.trans (by decide +kernel : numericMixedCheck b2276 = true), Bool.true_or]

def b2277 : Bucket := ([1902, 234, 646], [[7, 7, 5, 4, 2, 2, 2, 1]])

private theorem hs2277 : b2277.2.all (fun w => decide (numericShortKey w = b2277.1)) = true := by decide +kernel

private theorem pass2277 : (mixedCheck b2277 || distinguishes numericPairs b2277) = true := by
  rw [show mixedCheck b2277 = true from (numericMixedCheck_eq b2277).symm.trans (by decide +kernel : numericMixedCheck b2277 = true), Bool.true_or]

def b2278 : Bucket := ([1903, 235, 658], [[7, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs2278 : b2278.2.all (fun w => decide (numericShortKey w = b2278.1)) = true := by decide +kernel

private theorem pass2278 : (mixedCheck b2278 || distinguishes numericPairs b2278) = true := by
  rw [show mixedCheck b2278 = true from (numericMixedCheck_eq b2278).symm.trans (by decide +kernel : numericMixedCheck b2278 = true), Bool.true_or]

def b2279 : Bucket := ([1903, 259, 759], [[11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2279 : b2279.2.all (fun w => decide (numericShortKey w = b2279.1)) = true := by decide +kernel

private theorem pass2279 : (mixedCheck b2279 || distinguishes numericPairs b2279) = true := by
  rw [show mixedCheck b2279 = true from (numericMixedCheck_eq b2279).symm.trans (by decide +kernel : numericMixedCheck b2279 = true), Bool.true_or]

def b2280 : Bucket := ([1905, 233, 638], [[7, 6, 5, 3, 3, 2, 2, 2]])

private theorem hs2280 : b2280.2.all (fun w => decide (numericShortKey w = b2280.1)) = true := by decide +kernel

private theorem pass2280 : (mixedCheck b2280 || distinguishes numericPairs b2280) = true := by
  rw [show mixedCheck b2280 = true from (numericMixedCheck_eq b2280).symm.trans (by decide +kernel : numericMixedCheck b2280 = true), Bool.true_or]

def b2281 : Bucket := ([1905, 249, 708], [[8, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2281 : b2281.2.all (fun w => decide (numericShortKey w = b2281.1)) = true := by decide +kernel

private theorem pass2281 : (mixedCheck b2281 || distinguishes numericPairs b2281) = true := by
  rw [show mixedCheck b2281 = true from (numericMixedCheck_eq b2281).symm.trans (by decide +kernel : numericMixedCheck b2281 = true), Bool.true_or]

def b2282 : Bucket := ([1906, 240, 676], [[6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2282 : b2282.2.all (fun w => decide (numericShortKey w = b2282.1)) = true := by decide +kernel

private theorem pass2282 : (mixedCheck b2282 || distinguishes numericPairs b2282) = true := by
  rw [show mixedCheck b2282 = true from (numericMixedCheck_eq b2282).symm.trans (by decide +kernel : numericMixedCheck b2282 = true), Bool.true_or]

def b2283 : Bucket := ([1907, 236, 659], [[6, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2283 : b2283.2.all (fun w => decide (numericShortKey w = b2283.1)) = true := by decide +kernel

private theorem pass2283 : (mixedCheck b2283 || distinguishes numericPairs b2283) = true := by
  rw [show mixedCheck b2283 = true from (numericMixedCheck_eq b2283).symm.trans (by decide +kernel : numericMixedCheck b2283 = true), Bool.true_or]

def b2284 : Bucket := ([1907, 241, 676], [[6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2284 : b2284.2.all (fun w => decide (numericShortKey w = b2284.1)) = true := by decide +kernel

private theorem pass2284 : (mixedCheck b2284 || distinguishes numericPairs b2284) = true := by
  rw [show mixedCheck b2284 = true from (numericMixedCheck_eq b2284).symm.trans (by decide +kernel : numericMixedCheck b2284 = true), Bool.true_or]

def b2285 : Bucket := ([1907, 244, 689], [[7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2285 : b2285.2.all (fun w => decide (numericShortKey w = b2285.1)) = true := by decide +kernel

private theorem pass2285 : (mixedCheck b2285 || distinguishes numericPairs b2285) = true := by
  rw [show mixedCheck b2285 = true from (numericMixedCheck_eq b2285).symm.trans (by decide +kernel : numericMixedCheck b2285 = true), Bool.true_or]

def b2286 : Bucket := ([1907, 249, 729], [[8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2286 : b2286.2.all (fun w => decide (numericShortKey w = b2286.1)) = true := by decide +kernel

private theorem pass2286 : (mixedCheck b2286 || distinguishes numericPairs b2286) = true := by
  rw [show mixedCheck b2286 = true from (numericMixedCheck_eq b2286).symm.trans (by decide +kernel : numericMixedCheck b2286 = true), Bool.true_or]

def b2287 : Bucket := ([1907, 259, 765], [[11, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2287 : b2287.2.all (fun w => decide (numericShortKey w = b2287.1)) = true := by decide +kernel

private theorem pass2287 : (mixedCheck b2287 || distinguishes numericPairs b2287) = true := by
  rw [show mixedCheck b2287 = true from (numericMixedCheck_eq b2287).symm.trans (by decide +kernel : numericMixedCheck b2287 = true), Bool.true_or]

def b2288 : Bucket := ([1908, 245, 707], [[7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2288 : b2288.2.all (fun w => decide (numericShortKey w = b2288.1)) = true := by decide +kernel

private theorem pass2288 : (mixedCheck b2288 || distinguishes numericPairs b2288) = true := by
  rw [show mixedCheck b2288 = true from (numericMixedCheck_eq b2288).symm.trans (by decide +kernel : numericMixedCheck b2288 = true), Bool.true_or]

def b2289 : Bucket := ([1910, 246, 710], [[9, 5, 5, 2, 2, 2, 2, 2, 1], [9, 8, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2289 : b2289.2.all (fun w => decide (numericShortKey w = b2289.1)) = true := by decide +kernel

private theorem pass2289 : (mixedCheck b2289 || distinguishes numericPairs b2289) = true := by
  rw [show mixedCheck b2289 = true from (numericMixedCheck_eq b2289).symm.trans (by decide +kernel : numericMixedCheck b2289 = true), Bool.true_or]

def b2290 : Bucket := ([1911, 236, 648], [[7, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs2290 : b2290.2.all (fun w => decide (numericShortKey w = b2290.1)) = true := by decide +kernel

private theorem pass2290 : (mixedCheck b2290 || distinguishes numericPairs b2290) = true := by
  rw [show mixedCheck b2290 = true from (numericMixedCheck_eq b2290).symm.trans (by decide +kernel : numericMixedCheck b2290 = true), Bool.true_or]

def b2291 : Bucket := ([1911, 246, 716], [[9, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2291 : b2291.2.all (fun w => decide (numericShortKey w = b2291.1)) = true := by decide +kernel

private theorem pass2291 : (mixedCheck b2291 || distinguishes numericPairs b2291) = true := by
  rw [show mixedCheck b2291 = true from (numericMixedCheck_eq b2291).symm.trans (by decide +kernel : numericMixedCheck b2291 = true), Bool.true_or]

def b2292 : Bucket := ([1912, 246, 695], [[7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2292 : b2292.2.all (fun w => decide (numericShortKey w = b2292.1)) = true := by decide +kernel

private theorem pass2292 : (mixedCheck b2292 || distinguishes numericPairs b2292) = true := by
  rw [show mixedCheck b2292 = true from (numericMixedCheck_eq b2292).symm.trans (by decide +kernel : numericMixedCheck b2292 = true), Bool.true_or]

def b2293 : Bucket := ([1912, 247, 700], [[9, 7, 3, 2, 2, 2, 2, 2, 1], [9, 8, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2293 : b2293.2.all (fun w => decide (numericShortKey w = b2293.1)) = true := by decide +kernel

private theorem pass2293 : (mixedCheck b2293 || distinguishes numericPairs b2293) = true := by
  rw [show mixedCheck b2293 = true from (numericMixedCheck_eq b2293).symm.trans (by decide +kernel : numericMixedCheck b2293 = true), Bool.true_or]

def b2294 : Bucket := ([1913, 245, 700], [[7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2294 : b2294.2.all (fun w => decide (numericShortKey w = b2294.1)) = true := by decide +kernel

private theorem pass2294 : (mixedCheck b2294 || distinguishes numericPairs b2294) = true := by
  rw [show mixedCheck b2294 = true from (numericMixedCheck_eq b2294).symm.trans (by decide +kernel : numericMixedCheck b2294 = true), Bool.true_or]

def b2295 : Bucket := ([1914, 239, 682], [[7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1], [8, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs2295 : b2295.2.all (fun w => decide (numericShortKey w = b2295.1)) = true := by decide +kernel

private theorem pass2295 : (mixedCheck b2295 || distinguishes numericPairs b2295) = true := by
  have pass : numericMixedCheck b2295 = true :=
    numericMixedCheck_of_doubleton (a := [7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]) (b := [8, 5, 5, 5, 2, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1] [8, 5, 5, 5, 2, 1, 1, 1, 1, 1] 156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b2295, pass, Bool.true_or]

def b2296 : Bucket := ([1914, 256, 761], [[10, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2296 : b2296.2.all (fun w => decide (numericShortKey w = b2296.1)) = true := by decide +kernel

private theorem pass2296 : (mixedCheck b2296 || distinguishes numericPairs b2296) = true := by
  rw [show mixedCheck b2296 = true from (numericMixedCheck_eq b2296).symm.trans (by decide +kernel : numericMixedCheck b2296 = true), Bool.true_or]

def b2297 : Bucket := ([1915, 239, 683], [[7, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2297 : b2297.2.all (fun w => decide (numericShortKey w = b2297.1)) = true := by decide +kernel

private theorem pass2297 : (mixedCheck b2297 || distinguishes numericPairs b2297) = true := by
  rw [show mixedCheck b2297 = true from (numericMixedCheck_eq b2297).symm.trans (by decide +kernel : numericMixedCheck b2297 = true), Bool.true_or]

def b2298 : Bucket := ([1916, 243, 689], [[6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2298 : b2298.2.all (fun w => decide (numericShortKey w = b2298.1)) = true := by decide +kernel

private theorem pass2298 : (mixedCheck b2298 || distinguishes numericPairs b2298) = true := by
  rw [show mixedCheck b2298 = true from (numericMixedCheck_eq b2298).symm.trans (by decide +kernel : numericMixedCheck b2298 = true), Bool.true_or]

def b2299 : Bucket := ([1916, 254, 733], [[9, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2299 : b2299.2.all (fun w => decide (numericShortKey w = b2299.1)) = true := by decide +kernel

private theorem pass2299 : (mixedCheck b2299 || distinguishes numericPairs b2299) = true := by
  rw [show mixedCheck b2299 = true from (numericMixedCheck_eq b2299).symm.trans (by decide +kernel : numericMixedCheck b2299 = true), Bool.true_or]

def b2300 : Bucket := ([1917, 240, 677], [[6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2300 : b2300.2.all (fun w => decide (numericShortKey w = b2300.1)) = true := by decide +kernel

private theorem pass2300 : (mixedCheck b2300 || distinguishes numericPairs b2300) = true := by
  rw [show mixedCheck b2300 = true from (numericMixedCheck_eq b2300).symm.trans (by decide +kernel : numericMixedCheck b2300 = true), Bool.true_or]

def b2301 : Bucket := ([1917, 245, 697], [[7, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2301 : b2301.2.all (fun w => decide (numericShortKey w = b2301.1)) = true := by decide +kernel

private theorem pass2301 : (mixedCheck b2301 || distinguishes numericPairs b2301) = true := by
  rw [show mixedCheck b2301 = true from (numericMixedCheck_eq b2301).symm.trans (by decide +kernel : numericMixedCheck b2301 = true), Bool.true_or]

def b2302 : Bucket := ([1917, 252, 726], [[8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2302 : b2302.2.all (fun w => decide (numericShortKey w = b2302.1)) = true := by decide +kernel

private theorem pass2302 : (mixedCheck b2302 || distinguishes numericPairs b2302) = true := by
  rw [show mixedCheck b2302 = true from (numericMixedCheck_eq b2302).symm.trans (by decide +kernel : numericMixedCheck b2302 = true), Bool.true_or]

def b2303 : Bucket := ([1917, 255, 741], [[9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2303 : b2303.2.all (fun w => decide (numericShortKey w = b2303.1)) = true := by decide +kernel

private theorem pass2303 : (mixedCheck b2303 || distinguishes numericPairs b2303) = true := by
  rw [show mixedCheck b2303 = true from (numericMixedCheck_eq b2303).symm.trans (by decide +kernel : numericMixedCheck b2303 = true), Bool.true_or]

def chunk35 : List Bucket := [b2240, b2241, b2242, b2243, b2244, b2245, b2246, b2247, b2248, b2249, b2250, b2251, b2252, b2253, b2254, b2255, b2256, b2257, b2258, b2259, b2260, b2261, b2262, b2263, b2264, b2265, b2266, b2267, b2268, b2269, b2270, b2271, b2272, b2273, b2274, b2275, b2276, b2277, b2278, b2279, b2280, b2281, b2282, b2283, b2284, b2285, b2286, b2287, b2288, b2289, b2290, b2291, b2292, b2293, b2294, b2295, b2296, b2297, b2298, b2299, b2300, b2301, b2302, b2303]

theorem chunk35_checks : chunk35.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, pass2240, pass2241, pass2242, pass2243, pass2244, pass2245, pass2246, pass2247, pass2248, pass2249, pass2250, pass2251, pass2252, pass2253, pass2254, pass2255, pass2256, pass2257, pass2258, pass2259, pass2260, pass2261, pass2262, pass2263, pass2264, pass2265, pass2266, pass2267, pass2268, pass2269, pass2270, pass2271, pass2272, pass2273, pass2274, pass2275, pass2276, pass2277, pass2278, pass2279, pass2280, pass2281, pass2282, pass2283, pass2284, pass2285, pass2286, pass2287, pass2288, pass2289, pass2290, pass2291, pass2292, pass2293, pass2294, pass2295, pass2296, pass2297, pass2298, pass2299, pass2300, pass2301, pass2302, pass2303]

theorem chunk35_keys : chunk35.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, hs2240, hs2241, hs2242, hs2243, hs2244, hs2245, hs2246, hs2247, hs2248, hs2249, hs2250, hs2251, hs2252, hs2253, hs2254, hs2255, hs2256, hs2257, hs2258, hs2259, hs2260, hs2261, hs2262, hs2263, hs2264, hs2265, hs2266, hs2267, hs2268, hs2269, hs2270, hs2271, hs2272, hs2273, hs2274, hs2275, hs2276, hs2277, hs2278, hs2279, hs2280, hs2281, hs2282, hs2283, hs2284, hs2285, hs2286, hs2287, hs2288, hs2289, hs2290, hs2291, hs2292, hs2293, hs2294, hs2295, hs2296, hs2297, hs2298, hs2299, hs2300, hs2301, hs2302, hs2303]

end AllDiagrams.NumericCompact30
