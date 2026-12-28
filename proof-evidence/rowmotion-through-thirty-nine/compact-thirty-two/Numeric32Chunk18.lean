import SingletonReturn

namespace AllDiagrams.NumericCompact32

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2304 : Bucket := ([2033, 249, 680], [[7, 5, 5, 5, 3, 3, 3, 1]])

private theorem hs2304 : b2304.2.all (fun w => decide (numericShortKey w = b2304.1)) = true := by decide +kernel

private theorem baseline2304 : (mixedCheck b2304 || distinguishes numericPairs b2304) = true := by
  rw [show mixedCheck b2304 = true from (numericMixedCheck_eq b2304).symm.trans (by decide +kernel : numericMixedCheck b2304 = true), Bool.true_or]

private theorem pass2304 : (mixedCheck b2304 || distinguishes numericPairs b2304 || distinguishes (singletonReturnKey 26) b2304) = true := by
  rw [baseline2304, Bool.true_or]

def b2305 : Bucket := ([2033, 255, 722], [[6, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2305 : b2305.2.all (fun w => decide (numericShortKey w = b2305.1)) = true := by decide +kernel

private theorem baseline2305 : (mixedCheck b2305 || distinguishes numericPairs b2305) = true := by
  rw [show mixedCheck b2305 = true from (numericMixedCheck_eq b2305).symm.trans (by decide +kernel : numericMixedCheck b2305 = true), Bool.true_or]

private theorem pass2305 : (mixedCheck b2305 || distinguishes numericPairs b2305 || distinguishes (singletonReturnKey 26) b2305) = true := by
  rw [baseline2305, Bool.true_or]

def b2306 : Bucket := ([2033, 262, 751], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2306 : b2306.2.all (fun w => decide (numericShortKey w = b2306.1)) = true := by decide +kernel

private theorem baseline2306 : (mixedCheck b2306 || distinguishes numericPairs b2306) = true := by
  rw [show mixedCheck b2306 = true from (numericMixedCheck_eq b2306).symm.trans (by decide +kernel : numericMixedCheck b2306 = true), Bool.true_or]

private theorem pass2306 : (mixedCheck b2306 || distinguishes numericPairs b2306 || distinguishes (singletonReturnKey 26) b2306) = true := by
  rw [baseline2306, Bool.true_or]

def b2307 : Bucket := ([2034, 294, 897], [[11, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2307 : b2307.2.all (fun w => decide (numericShortKey w = b2307.1)) = true := by decide +kernel

private theorem baseline2307 : (mixedCheck b2307 || distinguishes numericPairs b2307) = true := by
  rw [show mixedCheck b2307 = true from (numericMixedCheck_eq b2307).symm.trans (by decide +kernel : numericMixedCheck b2307 = true), Bool.true_or]

private theorem pass2307 : (mixedCheck b2307 || distinguishes numericPairs b2307 || distinguishes (singletonReturnKey 26) b2307) = true := by
  rw [baseline2307, Bool.true_or]

def b2308 : Bucket := ([2037, 291, 894], [[11, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2308 : b2308.2.all (fun w => decide (numericShortKey w = b2308.1)) = true := by decide +kernel

private theorem baseline2308 : (mixedCheck b2308 || distinguishes numericPairs b2308) = true := by
  rw [show mixedCheck b2308 = true from (numericMixedCheck_eq b2308).symm.trans (by decide +kernel : numericMixedCheck b2308 = true), Bool.true_or]

private theorem pass2308 : (mixedCheck b2308 || distinguishes numericPairs b2308 || distinguishes (singletonReturnKey 26) b2308) = true := by
  rw [baseline2308, Bool.true_or]

def b2309 : Bucket := ([2039, 265, 752], [[6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2309 : b2309.2.all (fun w => decide (numericShortKey w = b2309.1)) = true := by decide +kernel

private theorem baseline2309 : (mixedCheck b2309 || distinguishes numericPairs b2309) = true := by
  rw [show mixedCheck b2309 = true from (numericMixedCheck_eq b2309).symm.trans (by decide +kernel : numericMixedCheck b2309 = true), Bool.true_or]

private theorem pass2309 : (mixedCheck b2309 || distinguishes numericPairs b2309 || distinguishes (singletonReturnKey 26) b2309) = true := by
  rw [baseline2309, Bool.true_or]

def b2310 : Bucket := ([2039, 267, 770], [[8, 7, 7, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2310 : b2310.2.all (fun w => decide (numericShortKey w = b2310.1)) = true := by decide +kernel

private theorem baseline2310 : (mixedCheck b2310 || distinguishes numericPairs b2310) = true := by
  rw [show mixedCheck b2310 = true from (numericMixedCheck_eq b2310).symm.trans (by decide +kernel : numericMixedCheck b2310 = true), Bool.true_or]

private theorem pass2310 : (mixedCheck b2310 || distinguishes numericPairs b2310 || distinguishes (singletonReturnKey 26) b2310) = true := by
  rw [baseline2310, Bool.true_or]

def b2311 : Bucket := ([2040, 260, 734], [[7, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2311 : b2311.2.all (fun w => decide (numericShortKey w = b2311.1)) = true := by decide +kernel

private theorem baseline2311 : (mixedCheck b2311 || distinguishes numericPairs b2311) = true := by
  rw [show mixedCheck b2311 = true from (numericMixedCheck_eq b2311).symm.trans (by decide +kernel : numericMixedCheck b2311 = true), Bool.true_or]

private theorem pass2311 : (mixedCheck b2311 || distinguishes numericPairs b2311 || distinguishes (singletonReturnKey 26) b2311) = true := by
  rw [baseline2311, Bool.true_or]

def b2312 : Bucket := ([2040, 266, 766], [[6, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2312 : b2312.2.all (fun w => decide (numericShortKey w = b2312.1)) = true := by decide +kernel

private theorem baseline2312 : (mixedCheck b2312 || distinguishes numericPairs b2312) = true := by
  rw [show mixedCheck b2312 = true from (numericMixedCheck_eq b2312).symm.trans (by decide +kernel : numericMixedCheck b2312 = true), Bool.true_or]

private theorem pass2312 : (mixedCheck b2312 || distinguishes numericPairs b2312 || distinguishes (singletonReturnKey 26) b2312) = true := by
  rw [baseline2312, Bool.true_or]

def b2313 : Bucket := ([2041, 282, 806], [[7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2313 : b2313.2.all (fun w => decide (numericShortKey w = b2313.1)) = true := by decide +kernel

private theorem baseline2313 : (mixedCheck b2313 || distinguishes numericPairs b2313) = true := by
  rw [show mixedCheck b2313 = true from (numericMixedCheck_eq b2313).symm.trans (by decide +kernel : numericMixedCheck b2313 = true), Bool.true_or]

private theorem pass2313 : (mixedCheck b2313 || distinguishes numericPairs b2313 || distinguishes (singletonReturnKey 26) b2313) = true := by
  rw [baseline2313, Bool.true_or]

def b2314 : Bucket := ([2042, 257, 705], [[7, 6, 6, 5, 2, 2, 2, 2]])

private theorem hs2314 : b2314.2.all (fun w => decide (numericShortKey w = b2314.1)) = true := by decide +kernel

private theorem baseline2314 : (mixedCheck b2314 || distinguishes numericPairs b2314) = true := by
  rw [show mixedCheck b2314 = true from (numericMixedCheck_eq b2314).symm.trans (by decide +kernel : numericMixedCheck b2314 = true), Bool.true_or]

private theorem pass2314 : (mixedCheck b2314 || distinguishes numericPairs b2314 || distinguishes (singletonReturnKey 26) b2314) = true := by
  rw [baseline2314, Bool.true_or]

def b2315 : Bucket := ([2042, 287, 842], [[10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2315 : b2315.2.all (fun w => decide (numericShortKey w = b2315.1)) = true := by decide +kernel

private theorem baseline2315 : (mixedCheck b2315 || distinguishes numericPairs b2315) = true := by
  rw [show mixedCheck b2315 = true from (numericMixedCheck_eq b2315).symm.trans (by decide +kernel : numericMixedCheck b2315 = true), Bool.true_or]

private theorem pass2315 : (mixedCheck b2315 || distinguishes numericPairs b2315 || distinguishes (singletonReturnKey 26) b2315) = true := by
  rw [baseline2315, Bool.true_or]

def b2316 : Bucket := ([2043, 279, 801], [[8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2316 : b2316.2.all (fun w => decide (numericShortKey w = b2316.1)) = true := by decide +kernel

private theorem baseline2316 : (mixedCheck b2316 || distinguishes numericPairs b2316) = true := by
  rw [show mixedCheck b2316 = true from (numericMixedCheck_eq b2316).symm.trans (by decide +kernel : numericMixedCheck b2316 = true), Bool.true_or]

private theorem pass2316 : (mixedCheck b2316 || distinguishes numericPairs b2316 || distinguishes (singletonReturnKey 26) b2316) = true := by
  rw [baseline2316, Bool.true_or]

def b2317 : Bucket := ([2045, 265, 764], [[6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2317 : b2317.2.all (fun w => decide (numericShortKey w = b2317.1)) = true := by decide +kernel

private theorem baseline2317 : (mixedCheck b2317 || distinguishes numericPairs b2317) = true := by
  rw [show mixedCheck b2317 = true from (numericMixedCheck_eq b2317).symm.trans (by decide +kernel : numericMixedCheck b2317 = true), Bool.true_or]

private theorem pass2317 : (mixedCheck b2317 || distinguishes numericPairs b2317 || distinguishes (singletonReturnKey 26) b2317) = true := by
  rw [baseline2317, Bool.true_or]

def b2318 : Bucket := ([2046, 258, 734], [[7, 4, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2318 : b2318.2.all (fun w => decide (numericShortKey w = b2318.1)) = true := by decide +kernel

private theorem baseline2318 : (mixedCheck b2318 || distinguishes numericPairs b2318) = true := by
  rw [show mixedCheck b2318 = true from (numericMixedCheck_eq b2318).symm.trans (by decide +kernel : numericMixedCheck b2318 = true), Bool.true_or]

private theorem pass2318 : (mixedCheck b2318 || distinguishes numericPairs b2318 || distinguishes (singletonReturnKey 26) b2318) = true := by
  rw [baseline2318, Bool.true_or]

def b2319 : Bucket := ([2047, 260, 738], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs2319 : b2319.2.all (fun w => decide (numericShortKey w = b2319.1)) = true := by decide +kernel

private theorem baseline2319 : (mixedCheck b2319 || distinguishes numericPairs b2319) = true := by
  rw [show mixedCheck b2319 = true from (numericMixedCheck_eq b2319).symm.trans (by decide +kernel : numericMixedCheck b2319 = true), Bool.true_or]

private theorem pass2319 : (mixedCheck b2319 || distinguishes numericPairs b2319 || distinguishes (singletonReturnKey 26) b2319) = true := by
  rw [baseline2319, Bool.true_or]

def b2320 : Bucket := ([2047, 276, 808], [[6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2320 : b2320.2.all (fun w => decide (numericShortKey w = b2320.1)) = true := by decide +kernel

private theorem baseline2320 : (mixedCheck b2320 || distinguishes numericPairs b2320) = true := by
  rw [show mixedCheck b2320 = true from (numericMixedCheck_eq b2320).symm.trans (by decide +kernel : numericMixedCheck b2320 = true), Bool.true_or]

private theorem pass2320 : (mixedCheck b2320 || distinguishes numericPairs b2320 || distinguishes (singletonReturnKey 26) b2320) = true := by
  rw [baseline2320, Bool.true_or]

def b2321 : Bucket := ([2047, 296, 908], [[12, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2321 : b2321.2.all (fun w => decide (numericShortKey w = b2321.1)) = true := by decide +kernel

private theorem baseline2321 : (mixedCheck b2321 || distinguishes numericPairs b2321) = true := by
  rw [show mixedCheck b2321 = true from (numericMixedCheck_eq b2321).symm.trans (by decide +kernel : numericMixedCheck b2321 = true), Bool.true_or]

private theorem pass2321 : (mixedCheck b2321 || distinguishes numericPairs b2321 || distinguishes (singletonReturnKey 26) b2321) = true := by
  rw [baseline2321, Bool.true_or]

def b2322 : Bucket := ([2048, 275, 770], [[8, 8, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2322 : b2322.2.all (fun w => decide (numericShortKey w = b2322.1)) = true := by decide +kernel

private theorem baseline2322 : (mixedCheck b2322 || distinguishes numericPairs b2322) = true := by
  rw [show mixedCheck b2322 = true from (numericMixedCheck_eq b2322).symm.trans (by decide +kernel : numericMixedCheck b2322 = true), Bool.true_or]

private theorem pass2322 : (mixedCheck b2322 || distinguishes numericPairs b2322 || distinguishes (singletonReturnKey 26) b2322) = true := by
  rw [baseline2322, Bool.true_or]

def b2323 : Bucket := ([2048, 287, 822], [[9, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2323 : b2323.2.all (fun w => decide (numericShortKey w = b2323.1)) = true := by decide +kernel

private theorem baseline2323 : (mixedCheck b2323 || distinguishes numericPairs b2323) = true := by
  rw [show mixedCheck b2323 = true from (numericMixedCheck_eq b2323).symm.trans (by decide +kernel : numericMixedCheck b2323 = true), Bool.true_or]

private theorem pass2323 : (mixedCheck b2323 || distinguishes numericPairs b2323 || distinguishes (singletonReturnKey 26) b2323) = true := by
  rw [baseline2323, Bool.true_or]

def b2324 : Bucket := ([2051, 258, 710], [[6, 5, 5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2324 : b2324.2.all (fun w => decide (numericShortKey w = b2324.1)) = true := by decide +kernel

private theorem baseline2324 : (mixedCheck b2324 || distinguishes numericPairs b2324) = true := by
  rw [show mixedCheck b2324 = true from (numericMixedCheck_eq b2324).symm.trans (by decide +kernel : numericMixedCheck b2324 = true), Bool.true_or]

private theorem pass2324 : (mixedCheck b2324 || distinguishes numericPairs b2324 || distinguishes (singletonReturnKey 26) b2324) = true := by
  rw [baseline2324, Bool.true_or]

def b2325 : Bucket := ([2051, 273, 795], [[6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2325 : b2325.2.all (fun w => decide (numericShortKey w = b2325.1)) = true := by decide +kernel

private theorem baseline2325 : (mixedCheck b2325 || distinguishes numericPairs b2325) = true := by
  rw [show mixedCheck b2325 = true from (numericMixedCheck_eq b2325).symm.trans (by decide +kernel : numericMixedCheck b2325 = true), Bool.true_or]

private theorem pass2325 : (mixedCheck b2325 || distinguishes numericPairs b2325 || distinguishes (singletonReturnKey 26) b2325) = true := by
  rw [baseline2325, Bool.true_or]

def b2326 : Bucket := ([2052, 252, 689], [[6, 5, 5, 5, 3, 3, 2, 2, 1]])

private theorem hs2326 : b2326.2.all (fun w => decide (numericShortKey w = b2326.1)) = true := by decide +kernel

private theorem baseline2326 : (mixedCheck b2326 || distinguishes numericPairs b2326) = true := by
  rw [show mixedCheck b2326 = true from (numericMixedCheck_eq b2326).symm.trans (by decide +kernel : numericMixedCheck b2326 = true), Bool.true_or]

private theorem pass2326 : (mixedCheck b2326 || distinguishes numericPairs b2326 || distinguishes (singletonReturnKey 26) b2326) = true := by
  rw [baseline2326, Bool.true_or]

def b2327 : Bucket := ([2055, 257, 715], [[6, 6, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs2327 : b2327.2.all (fun w => decide (numericShortKey w = b2327.1)) = true := by decide +kernel

private theorem baseline2327 : (mixedCheck b2327 || distinguishes numericPairs b2327) = true := by
  rw [show mixedCheck b2327 = true from (numericMixedCheck_eq b2327).symm.trans (by decide +kernel : numericMixedCheck b2327 = true), Bool.true_or]

private theorem pass2327 : (mixedCheck b2327 || distinguishes numericPairs b2327 || distinguishes (singletonReturnKey 26) b2327) = true := by
  rw [baseline2327, Bool.true_or]

def b2328 : Bucket := ([2055, 264, 760], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2328 : b2328.2.all (fun w => decide (numericShortKey w = b2328.1)) = true := by decide +kernel

private theorem baseline2328 : (mixedCheck b2328 || distinguishes numericPairs b2328) = true := by
  rw [show mixedCheck b2328 = true from (numericMixedCheck_eq b2328).symm.trans (by decide +kernel : numericMixedCheck b2328 = true), Bool.true_or]

private theorem pass2328 : (mixedCheck b2328 || distinguishes numericPairs b2328 || distinguishes (singletonReturnKey 26) b2328) = true := by
  rw [baseline2328, Bool.true_or]

def b2329 : Bucket := ([2055, 267, 772], [[8, 4, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs2329 : b2329.2.all (fun w => decide (numericShortKey w = b2329.1)) = true := by decide +kernel

private theorem baseline2329 : (mixedCheck b2329 || distinguishes numericPairs b2329) = true := by
  rw [show mixedCheck b2329 = true from (numericMixedCheck_eq b2329).symm.trans (by decide +kernel : numericMixedCheck b2329 = true), Bool.true_or]

private theorem pass2329 : (mixedCheck b2329 || distinguishes numericPairs b2329 || distinguishes (singletonReturnKey 26) b2329) = true := by
  rw [baseline2329, Bool.true_or]

def b2330 : Bucket := ([2056, 270, 780], [[9, 8, 7, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2330 : b2330.2.all (fun w => decide (numericShortKey w = b2330.1)) = true := by decide +kernel

private theorem baseline2330 : (mixedCheck b2330 || distinguishes numericPairs b2330) = true := by
  rw [show mixedCheck b2330 = true from (numericMixedCheck_eq b2330).symm.trans (by decide +kernel : numericMixedCheck b2330 = true), Bool.true_or]

private theorem pass2330 : (mixedCheck b2330 || distinguishes numericPairs b2330 || distinguishes (singletonReturnKey 26) b2330) = true := by
  rw [baseline2330, Bool.true_or]

def b2331 : Bucket := ([2056, 282, 802], [[7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2331 : b2331.2.all (fun w => decide (numericShortKey w = b2331.1)) = true := by decide +kernel

private theorem baseline2331 : (mixedCheck b2331 || distinguishes numericPairs b2331) = true := by
  rw [show mixedCheck b2331 = true from (numericMixedCheck_eq b2331).symm.trans (by decide +kernel : numericMixedCheck b2331 = true), Bool.true_or]

private theorem pass2331 : (mixedCheck b2331 || distinguishes numericPairs b2331 || distinguishes (singletonReturnKey 26) b2331) = true := by
  rw [baseline2331, Bool.true_or]

def b2332 : Bucket := ([2056, 282, 811], [[7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2332 : b2332.2.all (fun w => decide (numericShortKey w = b2332.1)) = true := by decide +kernel

private theorem baseline2332 : (mixedCheck b2332 || distinguishes numericPairs b2332) = true := by
  rw [show mixedCheck b2332 = true from (numericMixedCheck_eq b2332).symm.trans (by decide +kernel : numericMixedCheck b2332 = true), Bool.true_or]

private theorem pass2332 : (mixedCheck b2332 || distinguishes numericPairs b2332 || distinguishes (singletonReturnKey 26) b2332) = true := by
  rw [baseline2332, Bool.true_or]

def b2333 : Bucket := ([2057, 271, 778], [[6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2333 : b2333.2.all (fun w => decide (numericShortKey w = b2333.1)) = true := by decide +kernel

private theorem baseline2333 : (mixedCheck b2333 || distinguishes numericPairs b2333) = true := by
  rw [show mixedCheck b2333 = true from (numericMixedCheck_eq b2333).symm.trans (by decide +kernel : numericMixedCheck b2333 = true), Bool.true_or]

private theorem pass2333 : (mixedCheck b2333 || distinguishes numericPairs b2333 || distinguishes (singletonReturnKey 26) b2333) = true := by
  rw [baseline2333, Bool.true_or]

def b2334 : Bucket := ([2057, 296, 912], [[12, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2334 : b2334.2.all (fun w => decide (numericShortKey w = b2334.1)) = true := by decide +kernel

private theorem baseline2334 : (mixedCheck b2334 || distinguishes numericPairs b2334) = true := by
  rw [show mixedCheck b2334 = true from (numericMixedCheck_eq b2334).symm.trans (by decide +kernel : numericMixedCheck b2334 = true), Bool.true_or]

private theorem pass2334 : (mixedCheck b2334 || distinguishes numericPairs b2334 || distinguishes (singletonReturnKey 26) b2334) = true := by
  rw [baseline2334, Bool.true_or]

def b2335 : Bucket := ([2058, 273, 814], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2335 : b2335.2.all (fun w => decide (numericShortKey w = b2335.1)) = true := by decide +kernel

private theorem baseline2335 : (mixedCheck b2335 || distinguishes numericPairs b2335) = true := by
  rw [show mixedCheck b2335 = true from (numericMixedCheck_eq b2335).symm.trans (by decide +kernel : numericMixedCheck b2335 = true), Bool.true_or]

private theorem pass2335 : (mixedCheck b2335 || distinguishes numericPairs b2335 || distinguishes (singletonReturnKey 26) b2335) = true := by
  rw [baseline2335, Bool.true_or]

def b2336 : Bucket := ([2061, 271, 801], [[8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2336 : b2336.2.all (fun w => decide (numericShortKey w = b2336.1)) = true := by decide +kernel

private theorem baseline2336 : (mixedCheck b2336 || distinguishes numericPairs b2336) = true := by
  rw [show mixedCheck b2336 = true from (numericMixedCheck_eq b2336).symm.trans (by decide +kernel : numericMixedCheck b2336 = true), Bool.true_or]

private theorem pass2336 : (mixedCheck b2336 || distinguishes numericPairs b2336 || distinguishes (singletonReturnKey 26) b2336) = true := by
  rw [baseline2336, Bool.true_or]

def b2337 : Bucket := ([2062, 269, 751], [[6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2337 : b2337.2.all (fun w => decide (numericShortKey w = b2337.1)) = true := by decide +kernel

private theorem baseline2337 : (mixedCheck b2337 || distinguishes numericPairs b2337) = true := by
  rw [show mixedCheck b2337 = true from (numericMixedCheck_eq b2337).symm.trans (by decide +kernel : numericMixedCheck b2337 = true), Bool.true_or]

private theorem pass2337 : (mixedCheck b2337 || distinguishes numericPairs b2337 || distinguishes (singletonReturnKey 26) b2337) = true := by
  rw [baseline2337, Bool.true_or]

def b2338 : Bucket := ([2063, 260, 720], [[7, 5, 5, 5, 2, 2, 2, 2, 2]])

private theorem hs2338 : b2338.2.all (fun w => decide (numericShortKey w = b2338.1)) = true := by decide +kernel

private theorem baseline2338 : (mixedCheck b2338 || distinguishes numericPairs b2338) = true := by
  rw [show mixedCheck b2338 = true from (numericMixedCheck_eq b2338).symm.trans (by decide +kernel : numericMixedCheck b2338 = true), Bool.true_or]

private theorem pass2338 : (mixedCheck b2338 || distinguishes numericPairs b2338 || distinguishes (singletonReturnKey 26) b2338) = true := by
  rw [baseline2338, Bool.true_or]

def b2339 : Bucket := ([2063, 272, 808], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2339 : b2339.2.all (fun w => decide (numericShortKey w = b2339.1)) = true := by decide +kernel

private theorem baseline2339 : (mixedCheck b2339 || distinguishes numericPairs b2339) = true := by
  rw [show mixedCheck b2339 = true from (numericMixedCheck_eq b2339).symm.trans (by decide +kernel : numericMixedCheck b2339 = true), Bool.true_or]

private theorem pass2339 : (mixedCheck b2339 || distinguishes numericPairs b2339 || distinguishes (singletonReturnKey 26) b2339) = true := by
  rw [baseline2339, Bool.true_or]

def b2340 : Bucket := ([2063, 274, 787], [[6, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2340 : b2340.2.all (fun w => decide (numericShortKey w = b2340.1)) = true := by decide +kernel

private theorem baseline2340 : (mixedCheck b2340 || distinguishes numericPairs b2340) = true := by
  rw [show mixedCheck b2340 = true from (numericMixedCheck_eq b2340).symm.trans (by decide +kernel : numericMixedCheck b2340 = true), Bool.true_or]

private theorem pass2340 : (mixedCheck b2340 || distinguishes numericPairs b2340 || distinguishes (singletonReturnKey 26) b2340) = true := by
  rw [baseline2340, Bool.true_or]

def b2341 : Bucket := ([2065, 254, 698], [[6, 5, 5, 4, 3, 3, 2, 2, 2]])

private theorem hs2341 : b2341.2.all (fun w => decide (numericShortKey w = b2341.1)) = true := by decide +kernel

private theorem baseline2341 : (mixedCheck b2341 || distinguishes numericPairs b2341) = true := by
  rw [show mixedCheck b2341 = true from (numericMixedCheck_eq b2341).symm.trans (by decide +kernel : numericMixedCheck b2341 = true), Bool.true_or]

private theorem pass2341 : (mixedCheck b2341 || distinguishes numericPairs b2341 || distinguishes (singletonReturnKey 26) b2341) = true := by
  rw [baseline2341, Bool.true_or]

def b2342 : Bucket := ([2065, 260, 744], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs2342 : b2342.2.all (fun w => decide (numericShortKey w = b2342.1)) = true := by decide +kernel

private theorem baseline2342 : (mixedCheck b2342 || distinguishes numericPairs b2342) = true := by
  rw [show mixedCheck b2342 = true from (numericMixedCheck_eq b2342).symm.trans (by decide +kernel : numericMixedCheck b2342 = true), Bool.true_or]

private theorem pass2342 : (mixedCheck b2342 || distinguishes numericPairs b2342 || distinguishes (singletonReturnKey 26) b2342) = true := by
  rw [baseline2342, Bool.true_or]

def b2343 : Bucket := ([2065, 261, 749], [[8, 5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs2343 : b2343.2.all (fun w => decide (numericShortKey w = b2343.1)) = true := by decide +kernel

private theorem baseline2343 : (mixedCheck b2343 || distinguishes numericPairs b2343) = true := by
  rw [show mixedCheck b2343 = true from (numericMixedCheck_eq b2343).symm.trans (by decide +kernel : numericMixedCheck b2343 = true), Bool.true_or]

private theorem pass2343 : (mixedCheck b2343 || distinguishes numericPairs b2343 || distinguishes (singletonReturnKey 26) b2343) = true := by
  rw [baseline2343, Bool.true_or]

def b2344 : Bucket := ([2065, 273, 794], [[9, 9, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2344 : b2344.2.all (fun w => decide (numericShortKey w = b2344.1)) = true := by decide +kernel

private theorem baseline2344 : (mixedCheck b2344 || distinguishes numericPairs b2344) = true := by
  rw [show mixedCheck b2344 = true from (numericMixedCheck_eq b2344).symm.trans (by decide +kernel : numericMixedCheck b2344 = true), Bool.true_or]

private theorem pass2344 : (mixedCheck b2344 || distinguishes numericPairs b2344 || distinguishes (singletonReturnKey 26) b2344) = true := by
  rw [baseline2344, Bool.true_or]

def b2345 : Bucket := ([2066, 249, 693], [[6, 5, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs2345 : b2345.2.all (fun w => decide (numericShortKey w = b2345.1)) = true := by decide +kernel

private theorem baseline2345 : (mixedCheck b2345 || distinguishes numericPairs b2345) = true := by
  rw [show mixedCheck b2345 = true from (numericMixedCheck_eq b2345).symm.trans (by decide +kernel : numericMixedCheck b2345 = true), Bool.true_or]

private theorem pass2345 : (mixedCheck b2345 || distinguishes numericPairs b2345 || distinguishes (singletonReturnKey 26) b2345) = true := by
  rw [baseline2345, Bool.true_or]

def b2346 : Bucket := ([2066, 262, 748], [[6, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2346 : b2346.2.all (fun w => decide (numericShortKey w = b2346.1)) = true := by decide +kernel

private theorem baseline2346 : (mixedCheck b2346 || distinguishes numericPairs b2346) = true := by
  rw [show mixedCheck b2346 = true from (numericMixedCheck_eq b2346).symm.trans (by decide +kernel : numericMixedCheck b2346 = true), Bool.true_or]

private theorem pass2346 : (mixedCheck b2346 || distinguishes numericPairs b2346 || distinguishes (singletonReturnKey 26) b2346) = true := by
  rw [baseline2346, Bool.true_or]

def b2347 : Bucket := ([2066, 293, 904], [[10, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2347 : b2347.2.all (fun w => decide (numericShortKey w = b2347.1)) = true := by decide +kernel

private theorem baseline2347 : (mixedCheck b2347 || distinguishes numericPairs b2347) = true := by
  rw [show mixedCheck b2347 = true from (numericMixedCheck_eq b2347).symm.trans (by decide +kernel : numericMixedCheck b2347 = true), Bool.true_or]

private theorem pass2347 : (mixedCheck b2347 || distinguishes numericPairs b2347 || distinguishes (singletonReturnKey 26) b2347) = true := by
  rw [baseline2347, Bool.true_or]

def b2348 : Bucket := ([2067, 267, 762], [[6, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2348 : b2348.2.all (fun w => decide (numericShortKey w = b2348.1)) = true := by decide +kernel

private theorem baseline2348 : (mixedCheck b2348 || distinguishes numericPairs b2348) = true := by
  rw [show mixedCheck b2348 = true from (numericMixedCheck_eq b2348).symm.trans (by decide +kernel : numericMixedCheck b2348 = true), Bool.true_or]

private theorem pass2348 : (mixedCheck b2348 || distinguishes numericPairs b2348 || distinguishes (singletonReturnKey 26) b2348) = true := by
  rw [baseline2348, Bool.true_or]

def b2349 : Bucket := ([2067, 277, 807], [[10, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2349 : b2349.2.all (fun w => decide (numericShortKey w = b2349.1)) = true := by decide +kernel

private theorem baseline2349 : (mixedCheck b2349 || distinguishes numericPairs b2349) = true := by
  rw [show mixedCheck b2349 = true from (numericMixedCheck_eq b2349).symm.trans (by decide +kernel : numericMixedCheck b2349 = true), Bool.true_or]

private theorem pass2349 : (mixedCheck b2349 || distinguishes numericPairs b2349 || distinguishes (singletonReturnKey 26) b2349) = true := by
  rw [baseline2349, Bool.true_or]

def b2350 : Bucket := ([2068, 254, 708], [[6, 6, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs2350 : b2350.2.all (fun w => decide (numericShortKey w = b2350.1)) = true := by decide +kernel

private theorem baseline2350 : (mixedCheck b2350 || distinguishes numericPairs b2350) = true := by
  rw [show mixedCheck b2350 = true from (numericMixedCheck_eq b2350).symm.trans (by decide +kernel : numericMixedCheck b2350 = true), Bool.true_or]

private theorem pass2350 : (mixedCheck b2350 || distinguishes numericPairs b2350 || distinguishes (singletonReturnKey 26) b2350) = true := by
  rw [baseline2350, Bool.true_or]

def b2351 : Bucket := ([2068, 264, 763], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2351 : b2351.2.all (fun w => decide (numericShortKey w = b2351.1)) = true := by decide +kernel

private theorem baseline2351 : (mixedCheck b2351 || distinguishes numericPairs b2351) = true := by
  rw [show mixedCheck b2351 = true from (numericMixedCheck_eq b2351).symm.trans (by decide +kernel : numericMixedCheck b2351 = true), Bool.true_or]

private theorem pass2351 : (mixedCheck b2351 || distinguishes numericPairs b2351 || distinguishes (singletonReturnKey 26) b2351) = true := by
  rw [baseline2351, Bool.true_or]

def b2352 : Bucket := ([2068, 272, 781], [[8, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2352 : b2352.2.all (fun w => decide (numericShortKey w = b2352.1)) = true := by decide +kernel

private theorem baseline2352 : (mixedCheck b2352 || distinguishes numericPairs b2352) = true := by
  rw [show mixedCheck b2352 = true from (numericMixedCheck_eq b2352).symm.trans (by decide +kernel : numericMixedCheck b2352 = true), Bool.true_or]

private theorem pass2352 : (mixedCheck b2352 || distinguishes numericPairs b2352 || distinguishes (singletonReturnKey 26) b2352) = true := by
  rw [baseline2352, Bool.true_or]

def b2353 : Bucket := ([2069, 246, 680], [[7, 5, 5, 4, 4, 4, 2, 1]])

private theorem hs2353 : b2353.2.all (fun w => decide (numericShortKey w = b2353.1)) = true := by decide +kernel

private theorem baseline2353 : (mixedCheck b2353 || distinguishes numericPairs b2353) = true := by
  rw [show mixedCheck b2353 = true from (numericMixedCheck_eq b2353).symm.trans (by decide +kernel : numericMixedCheck b2353 = true), Bool.true_or]

private theorem pass2353 : (mixedCheck b2353 || distinguishes numericPairs b2353 || distinguishes (singletonReturnKey 26) b2353) = true := by
  rw [baseline2353, Bool.true_or]

def b2354 : Bucket := ([2069, 275, 801], [[7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2354 : b2354.2.all (fun w => decide (numericShortKey w = b2354.1)) = true := by decide +kernel

private theorem baseline2354 : (mixedCheck b2354 || distinguishes numericPairs b2354) = true := by
  rw [show mixedCheck b2354 = true from (numericMixedCheck_eq b2354).symm.trans (by decide +kernel : numericMixedCheck b2354 = true), Bool.true_or]

private theorem pass2354 : (mixedCheck b2354 || distinguishes numericPairs b2354 || distinguishes (singletonReturnKey 26) b2354) = true := by
  rw [baseline2354, Bool.true_or]

def b2355 : Bucket := ([2070, 256, 712], [[6, 6, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs2355 : b2355.2.all (fun w => decide (numericShortKey w = b2355.1)) = true := by decide +kernel

private theorem baseline2355 : (mixedCheck b2355 || distinguishes numericPairs b2355) = true := by
  rw [show mixedCheck b2355 = true from (numericMixedCheck_eq b2355).symm.trans (by decide +kernel : numericMixedCheck b2355 = true), Bool.true_or]

private theorem pass2355 : (mixedCheck b2355 || distinguishes numericPairs b2355 || distinguishes (singletonReturnKey 26) b2355) = true := by
  rw [baseline2355, Bool.true_or]

def b2356 : Bucket := ([2070, 256, 714], [[6, 6, 6, 4, 4, 2, 2, 1, 1]])

private theorem hs2356 : b2356.2.all (fun w => decide (numericShortKey w = b2356.1)) = true := by decide +kernel

private theorem baseline2356 : (mixedCheck b2356 || distinguishes numericPairs b2356) = true := by
  rw [show mixedCheck b2356 = true from (numericMixedCheck_eq b2356).symm.trans (by decide +kernel : numericMixedCheck b2356 = true), Bool.true_or]

private theorem pass2356 : (mixedCheck b2356 || distinguishes numericPairs b2356 || distinguishes (singletonReturnKey 26) b2356) = true := by
  rw [baseline2356, Bool.true_or]

def b2357 : Bucket := ([2070, 275, 815], [[9, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2357 : b2357.2.all (fun w => decide (numericShortKey w = b2357.1)) = true := by decide +kernel

private theorem baseline2357 : (mixedCheck b2357 || distinguishes numericPairs b2357) = true := by
  rw [show mixedCheck b2357 = true from (numericMixedCheck_eq b2357).symm.trans (by decide +kernel : numericMixedCheck b2357 = true), Bool.true_or]

private theorem pass2357 : (mixedCheck b2357 || distinguishes numericPairs b2357 || distinguishes (singletonReturnKey 26) b2357) = true := by
  rw [baseline2357, Bool.true_or]

def b2358 : Bucket := ([2072, 248, 693], [[7, 5, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs2358 : b2358.2.all (fun w => decide (numericShortKey w = b2358.1)) = true := by decide +kernel

private theorem baseline2358 : (mixedCheck b2358 || distinguishes numericPairs b2358) = true := by
  rw [show mixedCheck b2358 = true from (numericMixedCheck_eq b2358).symm.trans (by decide +kernel : numericMixedCheck b2358 = true), Bool.true_or]

private theorem pass2358 : (mixedCheck b2358 || distinguishes numericPairs b2358 || distinguishes (singletonReturnKey 26) b2358) = true := by
  rw [baseline2358, Bool.true_or]

def b2359 : Bucket := ([2072, 261, 754], [[6, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2359 : b2359.2.all (fun w => decide (numericShortKey w = b2359.1)) = true := by decide +kernel

private theorem baseline2359 : (mixedCheck b2359 || distinguishes numericPairs b2359) = true := by
  rw [show mixedCheck b2359 = true from (numericMixedCheck_eq b2359).symm.trans (by decide +kernel : numericMixedCheck b2359 = true), Bool.true_or]

private theorem pass2359 : (mixedCheck b2359 || distinguishes numericPairs b2359 || distinguishes (singletonReturnKey 26) b2359) = true := by
  rw [baseline2359, Bool.true_or]

def b2360 : Bucket := ([2072, 267, 782], [[7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2360 : b2360.2.all (fun w => decide (numericShortKey w = b2360.1)) = true := by decide +kernel

private theorem baseline2360 : (mixedCheck b2360 || distinguishes numericPairs b2360) = true := by
  have pass : numericMixedCheck b2360 = true :=
    numericMixedCheck_of_doubleton (a := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]) (b := [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1] [7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1] 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b2360, pass, Bool.true_or]

private theorem pass2360 : (mixedCheck b2360 || distinguishes numericPairs b2360 || distinguishes (singletonReturnKey 26) b2360) = true := by
  rw [baseline2360, Bool.true_or]

def b2361 : Bucket := ([2072, 268, 778], [[6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2361 : b2361.2.all (fun w => decide (numericShortKey w = b2361.1)) = true := by decide +kernel

private theorem baseline2361 : (mixedCheck b2361 || distinguishes numericPairs b2361) = true := by
  rw [show mixedCheck b2361 = true from (numericMixedCheck_eq b2361).symm.trans (by decide +kernel : numericMixedCheck b2361 = true), Bool.true_or]

private theorem pass2361 : (mixedCheck b2361 || distinguishes numericPairs b2361 || distinguishes (singletonReturnKey 26) b2361) = true := by
  rw [baseline2361, Bool.true_or]

def b2362 : Bucket := ([2073, 270, 779], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2362 : b2362.2.all (fun w => decide (numericShortKey w = b2362.1)) = true := by decide +kernel

private theorem baseline2362 : (mixedCheck b2362 || distinguishes numericPairs b2362) = true := by
  rw [show mixedCheck b2362 = true from (numericMixedCheck_eq b2362).symm.trans (by decide +kernel : numericMixedCheck b2362 = true), Bool.true_or]

private theorem pass2362 : (mixedCheck b2362 || distinguishes numericPairs b2362 || distinguishes (singletonReturnKey 26) b2362) = true := by
  rw [baseline2362, Bool.true_or]

def b2363 : Bucket := ([2074, 259, 726], [[6, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2363 : b2363.2.all (fun w => decide (numericShortKey w = b2363.1)) = true := by decide +kernel

private theorem baseline2363 : (mixedCheck b2363 || distinguishes numericPairs b2363) = true := by
  rw [show mixedCheck b2363 = true from (numericMixedCheck_eq b2363).symm.trans (by decide +kernel : numericMixedCheck b2363 = true), Bool.true_or]

private theorem pass2363 : (mixedCheck b2363 || distinguishes numericPairs b2363 || distinguishes (singletonReturnKey 26) b2363) = true := by
  rw [baseline2363, Bool.true_or]

def b2364 : Bucket := ([2074, 284, 814], [[8, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2364 : b2364.2.all (fun w => decide (numericShortKey w = b2364.1)) = true := by decide +kernel

private theorem baseline2364 : (mixedCheck b2364 || distinguishes numericPairs b2364) = true := by
  rw [show mixedCheck b2364 = true from (numericMixedCheck_eq b2364).symm.trans (by decide +kernel : numericMixedCheck b2364 = true), Bool.true_or]

private theorem pass2364 : (mixedCheck b2364 || distinguishes numericPairs b2364 || distinguishes (singletonReturnKey 26) b2364) = true := by
  rw [baseline2364, Bool.true_or]

def b2365 : Bucket := ([2075, 265, 771], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2365 : b2365.2.all (fun w => decide (numericShortKey w = b2365.1)) = true := by decide +kernel

private theorem baseline2365 : (mixedCheck b2365 || distinguishes numericPairs b2365) = true := by
  rw [show mixedCheck b2365 = true from (numericMixedCheck_eq b2365).symm.trans (by decide +kernel : numericMixedCheck b2365 = true), Bool.true_or]

private theorem pass2365 : (mixedCheck b2365 || distinguishes numericPairs b2365 || distinguishes (singletonReturnKey 26) b2365) = true := by
  rw [baseline2365, Bool.true_or]

def b2366 : Bucket := ([2075, 272, 780], [[7, 7, 6, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2366 : b2366.2.all (fun w => decide (numericShortKey w = b2366.1)) = true := by decide +kernel

private theorem baseline2366 : (mixedCheck b2366 || distinguishes numericPairs b2366) = true := by
  rw [show mixedCheck b2366 = true from (numericMixedCheck_eq b2366).symm.trans (by decide +kernel : numericMixedCheck b2366 = true), Bool.true_or]

private theorem pass2366 : (mixedCheck b2366 || distinguishes numericPairs b2366 || distinguishes (singletonReturnKey 26) b2366) = true := by
  rw [baseline2366, Bool.true_or]

def b2367 : Bucket := ([2076, 269, 774], [[8, 8, 7, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2367 : b2367.2.all (fun w => decide (numericShortKey w = b2367.1)) = true := by decide +kernel

private theorem baseline2367 : (mixedCheck b2367 || distinguishes numericPairs b2367) = true := by
  rw [show mixedCheck b2367 = true from (numericMixedCheck_eq b2367).symm.trans (by decide +kernel : numericMixedCheck b2367 = true), Bool.true_or]

private theorem pass2367 : (mixedCheck b2367 || distinguishes numericPairs b2367 || distinguishes (singletonReturnKey 26) b2367) = true := by
  rw [baseline2367, Bool.true_or]

def b2368 : Bucket := ([2079, 264, 760], [[7, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2368 : b2368.2.all (fun w => decide (numericShortKey w = b2368.1)) = true := by decide +kernel

private theorem baseline2368 : (mixedCheck b2368 || distinguishes numericPairs b2368) = true := by
  rw [show mixedCheck b2368 = true from (numericMixedCheck_eq b2368).symm.trans (by decide +kernel : numericMixedCheck b2368 = true), Bool.true_or]

private theorem pass2368 : (mixedCheck b2368 || distinguishes numericPairs b2368 || distinguishes (singletonReturnKey 26) b2368) = true := by
  rw [baseline2368, Bool.true_or]

def b2369 : Bucket := ([2079, 268, 784], [[8, 7, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs2369 : b2369.2.all (fun w => decide (numericShortKey w = b2369.1)) = true := by decide +kernel

private theorem baseline2369 : (mixedCheck b2369 || distinguishes numericPairs b2369) = true := by
  rw [show mixedCheck b2369 = true from (numericMixedCheck_eq b2369).symm.trans (by decide +kernel : numericMixedCheck b2369 = true), Bool.true_or]

private theorem pass2369 : (mixedCheck b2369 || distinguishes numericPairs b2369 || distinguishes (singletonReturnKey 26) b2369) = true := by
  rw [baseline2369, Bool.true_or]

def b2370 : Bucket := ([2079, 270, 775], [[8, 5, 5, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2370 : b2370.2.all (fun w => decide (numericShortKey w = b2370.1)) = true := by decide +kernel

private theorem baseline2370 : (mixedCheck b2370 || distinguishes numericPairs b2370) = true := by
  rw [show mixedCheck b2370 = true from (numericMixedCheck_eq b2370).symm.trans (by decide +kernel : numericMixedCheck b2370 = true), Bool.true_or]

private theorem pass2370 : (mixedCheck b2370 || distinguishes numericPairs b2370 || distinguishes (singletonReturnKey 26) b2370) = true := by
  rw [baseline2370, Bool.true_or]

def b2371 : Bucket := ([2080, 270, 784], [[6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2371 : b2371.2.all (fun w => decide (numericShortKey w = b2371.1)) = true := by decide +kernel

private theorem baseline2371 : (mixedCheck b2371 || distinguishes numericPairs b2371) = true := by
  rw [show mixedCheck b2371 = true from (numericMixedCheck_eq b2371).symm.trans (by decide +kernel : numericMixedCheck b2371 = true), Bool.true_or]

private theorem pass2371 : (mixedCheck b2371 || distinguishes numericPairs b2371 || distinguishes (singletonReturnKey 26) b2371) = true := by
  rw [baseline2371, Bool.true_or]

def b2372 : Bucket := ([2080, 272, 777], [[7, 7, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2372 : b2372.2.all (fun w => decide (numericShortKey w = b2372.1)) = true := by decide +kernel

private theorem baseline2372 : (mixedCheck b2372 || distinguishes numericPairs b2372) = true := by
  rw [show mixedCheck b2372 = true from (numericMixedCheck_eq b2372).symm.trans (by decide +kernel : numericMixedCheck b2372 = true), Bool.true_or]

private theorem pass2372 : (mixedCheck b2372 || distinguishes numericPairs b2372 || distinguishes (singletonReturnKey 26) b2372) = true := by
  rw [baseline2372, Bool.true_or]

def b2373 : Bucket := ([2080, 276, 799], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2373 : b2373.2.all (fun w => decide (numericShortKey w = b2373.1)) = true := by decide +kernel

private theorem baseline2373 : (mixedCheck b2373 || distinguishes numericPairs b2373) = true := by
  rw [show mixedCheck b2373 = true from (numericMixedCheck_eq b2373).symm.trans (by decide +kernel : numericMixedCheck b2373 = true), Bool.true_or]

private theorem pass2373 : (mixedCheck b2373 || distinguishes numericPairs b2373 || distinguishes (singletonReturnKey 26) b2373) = true := by
  rw [baseline2373, Bool.true_or]

def b2374 : Bucket := ([2080, 276, 826], [[7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2374 : b2374.2.all (fun w => decide (numericShortKey w = b2374.1)) = true := by decide +kernel

private theorem baseline2374 : (mixedCheck b2374 || distinguishes numericPairs b2374) = true := by
  rw [show mixedCheck b2374 = true from (numericMixedCheck_eq b2374).symm.trans (by decide +kernel : numericMixedCheck b2374 = true), Bool.true_or]

private theorem pass2374 : (mixedCheck b2374 || distinguishes numericPairs b2374 || distinguishes (singletonReturnKey 26) b2374) = true := by
  rw [baseline2374, Bool.true_or]

def b2375 : Bucket := ([2080, 282, 832], [[8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2375 : b2375.2.all (fun w => decide (numericShortKey w = b2375.1)) = true := by decide +kernel

private theorem baseline2375 : (mixedCheck b2375 || distinguishes numericPairs b2375) = true := by
  have pass : numericMixedCheck b2375 = true :=
    numericMixedCheck_of_doubleton (a := [8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1] 215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b2375, pass, Bool.true_or]

private theorem pass2375 : (mixedCheck b2375 || distinguishes numericPairs b2375 || distinguishes (singletonReturnKey 26) b2375) = true := by
  rw [baseline2375, Bool.true_or]

def b2376 : Bucket := ([2081, 251, 692], [[6, 5, 5, 4, 3, 3, 3, 2, 1]])

private theorem hs2376 : b2376.2.all (fun w => decide (numericShortKey w = b2376.1)) = true := by decide +kernel

private theorem baseline2376 : (mixedCheck b2376 || distinguishes numericPairs b2376) = true := by
  rw [show mixedCheck b2376 = true from (numericMixedCheck_eq b2376).symm.trans (by decide +kernel : numericMixedCheck b2376 = true), Bool.true_or]

private theorem pass2376 : (mixedCheck b2376 || distinguishes numericPairs b2376 || distinguishes (singletonReturnKey 26) b2376) = true := by
  rw [baseline2376, Bool.true_or]

def b2377 : Bucket := ([2081, 260, 744], [[7, 5, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2377 : b2377.2.all (fun w => decide (numericShortKey w = b2377.1)) = true := by decide +kernel

private theorem baseline2377 : (mixedCheck b2377 || distinguishes numericPairs b2377) = true := by
  rw [show mixedCheck b2377 = true from (numericMixedCheck_eq b2377).symm.trans (by decide +kernel : numericMixedCheck b2377 = true), Bool.true_or]

private theorem pass2377 : (mixedCheck b2377 || distinguishes numericPairs b2377 || distinguishes (singletonReturnKey 26) b2377) = true := by
  rw [baseline2377, Bool.true_or]

def b2378 : Bucket := ([2081, 290, 900], [[10, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2378 : b2378.2.all (fun w => decide (numericShortKey w = b2378.1)) = true := by decide +kernel

private theorem baseline2378 : (mixedCheck b2378 || distinguishes numericPairs b2378) = true := by
  rw [show mixedCheck b2378 = true from (numericMixedCheck_eq b2378).symm.trans (by decide +kernel : numericMixedCheck b2378 = true), Bool.true_or]

private theorem pass2378 : (mixedCheck b2378 || distinguishes numericPairs b2378 || distinguishes (singletonReturnKey 26) b2378) = true := by
  rw [baseline2378, Bool.true_or]

def b2379 : Bucket := ([2081, 293, 905], [[10, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2379 : b2379.2.all (fun w => decide (numericShortKey w = b2379.1)) = true := by decide +kernel

private theorem baseline2379 : (mixedCheck b2379 || distinguishes numericPairs b2379) = true := by
  rw [show mixedCheck b2379 = true from (numericMixedCheck_eq b2379).symm.trans (by decide +kernel : numericMixedCheck b2379 = true), Bool.true_or]

private theorem pass2379 : (mixedCheck b2379 || distinguishes numericPairs b2379 || distinguishes (singletonReturnKey 26) b2379) = true := by
  rw [baseline2379, Bool.true_or]

def b2380 : Bucket := ([2082, 291, 900], [[11, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1], [11, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2380 : b2380.2.all (fun w => decide (numericShortKey w = b2380.1)) = true := by decide +kernel

private theorem baseline2380 : (mixedCheck b2380 || distinguishes numericPairs b2380) = true := by
  rw [show mixedCheck b2380 = true from (numericMixedCheck_eq b2380).symm.trans (by decide +kernel : numericMixedCheck b2380 = true), Bool.true_or]

private theorem pass2380 : (mixedCheck b2380 || distinguishes numericPairs b2380 || distinguishes (singletonReturnKey 26) b2380) = true := by
  rw [baseline2380, Bool.true_or]

def b2381 : Bucket := ([2082, 294, 915], [[11, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2381 : b2381.2.all (fun w => decide (numericShortKey w = b2381.1)) = true := by decide +kernel

private theorem baseline2381 : (mixedCheck b2381 || distinguishes numericPairs b2381) = true := by
  rw [show mixedCheck b2381 = true from (numericMixedCheck_eq b2381).symm.trans (by decide +kernel : numericMixedCheck b2381 = true), Bool.true_or]

private theorem pass2381 : (mixedCheck b2381 || distinguishes numericPairs b2381 || distinguishes (singletonReturnKey 26) b2381) = true := by
  rw [baseline2381, Bool.true_or]

def b2382 : Bucket := ([2083, 295, 915], [[12, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2382 : b2382.2.all (fun w => decide (numericShortKey w = b2382.1)) = true := by decide +kernel

private theorem baseline2382 : (mixedCheck b2382 || distinguishes numericPairs b2382) = true := by
  rw [show mixedCheck b2382 = true from (numericMixedCheck_eq b2382).symm.trans (by decide +kernel : numericMixedCheck b2382 = true), Bool.true_or]

private theorem pass2382 : (mixedCheck b2382 || distinguishes numericPairs b2382 || distinguishes (singletonReturnKey 26) b2382) = true := by
  rw [baseline2382, Bool.true_or]

def b2383 : Bucket := ([2086, 260, 736], [[6, 6, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs2383 : b2383.2.all (fun w => decide (numericShortKey w = b2383.1)) = true := by decide +kernel

private theorem baseline2383 : (mixedCheck b2383 || distinguishes numericPairs b2383) = true := by
  rw [show mixedCheck b2383 = true from (numericMixedCheck_eq b2383).symm.trans (by decide +kernel : numericMixedCheck b2383 = true), Bool.true_or]

private theorem pass2383 : (mixedCheck b2383 || distinguishes numericPairs b2383 || distinguishes (singletonReturnKey 26) b2383) = true := by
  rw [baseline2383, Bool.true_or]

def b2384 : Bucket := ([2086, 281, 823], [[7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2384 : b2384.2.all (fun w => decide (numericShortKey w = b2384.1)) = true := by decide +kernel

private theorem baseline2384 : (mixedCheck b2384 || distinguishes numericPairs b2384) = true := by
  rw [show mixedCheck b2384 = true from (numericMixedCheck_eq b2384).symm.trans (by decide +kernel : numericMixedCheck b2384 = true), Bool.true_or]

private theorem pass2384 : (mixedCheck b2384 || distinguishes numericPairs b2384 || distinguishes (singletonReturnKey 26) b2384) = true := by
  rw [baseline2384, Bool.true_or]

def b2385 : Bucket := ([2087, 255, 723], [[7, 6, 6, 5, 4, 1, 1, 1, 1]])

private theorem hs2385 : b2385.2.all (fun w => decide (numericShortKey w = b2385.1)) = true := by decide +kernel

private theorem baseline2385 : (mixedCheck b2385 || distinguishes numericPairs b2385) = true := by
  rw [show mixedCheck b2385 = true from (numericMixedCheck_eq b2385).symm.trans (by decide +kernel : numericMixedCheck b2385 = true), Bool.true_or]

private theorem pass2385 : (mixedCheck b2385 || distinguishes numericPairs b2385 || distinguishes (singletonReturnKey 26) b2385) = true := by
  rw [baseline2385, Bool.true_or]

def b2386 : Bucket := ([2087, 262, 732], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2386 : b2386.2.all (fun w => decide (numericShortKey w = b2386.1)) = true := by decide +kernel

private theorem baseline2386 : (mixedCheck b2386 || distinguishes numericPairs b2386) = true := by
  rw [show mixedCheck b2386 = true from (numericMixedCheck_eq b2386).symm.trans (by decide +kernel : numericMixedCheck b2386 = true), Bool.true_or]

private theorem pass2386 : (mixedCheck b2386 || distinguishes numericPairs b2386 || distinguishes (singletonReturnKey 26) b2386) = true := by
  rw [baseline2386, Bool.true_or]

def b2387 : Bucket := ([2088, 282, 811], [[7, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2387 : b2387.2.all (fun w => decide (numericShortKey w = b2387.1)) = true := by decide +kernel

private theorem baseline2387 : (mixedCheck b2387 || distinguishes numericPairs b2387) = true := by
  rw [show mixedCheck b2387 = true from (numericMixedCheck_eq b2387).symm.trans (by decide +kernel : numericMixedCheck b2387 = true), Bool.true_or]

private theorem pass2387 : (mixedCheck b2387 || distinguishes numericPairs b2387 || distinguishes (singletonReturnKey 26) b2387) = true := by
  rw [baseline2387, Bool.true_or]

def b2388 : Bucket := ([2089, 273, 766], [[8, 8, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs2388 : b2388.2.all (fun w => decide (numericShortKey w = b2388.1)) = true := by decide +kernel

private theorem baseline2388 : (mixedCheck b2388 || distinguishes numericPairs b2388) = true := by
  rw [show mixedCheck b2388 = true from (numericMixedCheck_eq b2388).symm.trans (by decide +kernel : numericMixedCheck b2388 = true), Bool.true_or]

private theorem pass2388 : (mixedCheck b2388 || distinguishes numericPairs b2388 || distinguishes (singletonReturnKey 26) b2388) = true := by
  rw [baseline2388, Bool.true_or]

def b2389 : Bucket := ([2089, 280, 806], [[7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2389 : b2389.2.all (fun w => decide (numericShortKey w = b2389.1)) = true := by decide +kernel

private theorem baseline2389 : (mixedCheck b2389 || distinguishes numericPairs b2389) = true := by
  rw [show mixedCheck b2389 = true from (numericMixedCheck_eq b2389).symm.trans (by decide +kernel : numericMixedCheck b2389 = true), Bool.true_or]

private theorem pass2389 : (mixedCheck b2389 || distinguishes numericPairs b2389 || distinguishes (singletonReturnKey 26) b2389) = true := by
  rw [baseline2389, Bool.true_or]

def b2390 : Bucket := ([2090, 267, 770], [[7, 7, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs2390 : b2390.2.all (fun w => decide (numericShortKey w = b2390.1)) = true := by decide +kernel

private theorem baseline2390 : (mixedCheck b2390 || distinguishes numericPairs b2390) = true := by
  rw [show mixedCheck b2390 = true from (numericMixedCheck_eq b2390).symm.trans (by decide +kernel : numericMixedCheck b2390 = true), Bool.true_or]

private theorem pass2390 : (mixedCheck b2390 || distinguishes numericPairs b2390 || distinguishes (singletonReturnKey 26) b2390) = true := by
  rw [baseline2390, Bool.true_or]

def b2391 : Bucket := ([2090, 280, 799], [[7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2391 : b2391.2.all (fun w => decide (numericShortKey w = b2391.1)) = true := by decide +kernel

private theorem baseline2391 : (mixedCheck b2391 || distinguishes numericPairs b2391) = true := by
  rw [show mixedCheck b2391 = true from (numericMixedCheck_eq b2391).symm.trans (by decide +kernel : numericMixedCheck b2391 = true), Bool.true_or]

private theorem pass2391 : (mixedCheck b2391 || distinguishes numericPairs b2391 || distinguishes (singletonReturnKey 26) b2391) = true := by
  rw [baseline2391, Bool.true_or]

def b2392 : Bucket := ([2091, 255, 711], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2392 : b2392.2.all (fun w => decide (numericShortKey w = b2392.1)) = true := by decide +kernel

private theorem baseline2392 : (mixedCheck b2392 || distinguishes numericPairs b2392) = true := by
  rw [show mixedCheck b2392 = true from (numericMixedCheck_eq b2392).symm.trans (by decide +kernel : numericMixedCheck b2392 = true), Bool.true_or]

private theorem pass2392 : (mixedCheck b2392 || distinguishes numericPairs b2392 || distinguishes (singletonReturnKey 26) b2392) = true := by
  rw [baseline2392, Bool.true_or]

def b2393 : Bucket := ([2091, 261, 730], [[7, 7, 5, 5, 2, 2, 2, 2]])

private theorem hs2393 : b2393.2.all (fun w => decide (numericShortKey w = b2393.1)) = true := by decide +kernel

private theorem baseline2393 : (mixedCheck b2393 || distinguishes numericPairs b2393) = true := by
  rw [show mixedCheck b2393 = true from (numericMixedCheck_eq b2393).symm.trans (by decide +kernel : numericMixedCheck b2393 = true), Bool.true_or]

private theorem pass2393 : (mixedCheck b2393 || distinguishes numericPairs b2393 || distinguishes (singletonReturnKey 26) b2393) = true := by
  rw [baseline2393, Bool.true_or]

def b2394 : Bucket := ([2092, 260, 735], [[6, 6, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs2394 : b2394.2.all (fun w => decide (numericShortKey w = b2394.1)) = true := by decide +kernel

private theorem baseline2394 : (mixedCheck b2394 || distinguishes numericPairs b2394) = true := by
  rw [show mixedCheck b2394 = true from (numericMixedCheck_eq b2394).symm.trans (by decide +kernel : numericMixedCheck b2394 = true), Bool.true_or]

private theorem pass2394 : (mixedCheck b2394 || distinguishes numericPairs b2394 || distinguishes (singletonReturnKey 26) b2394) = true := by
  rw [baseline2394, Bool.true_or]

def b2395 : Bucket := ([2092, 292, 862], [[11, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2395 : b2395.2.all (fun w => decide (numericShortKey w = b2395.1)) = true := by decide +kernel

private theorem baseline2395 : (mixedCheck b2395 || distinguishes numericPairs b2395) = true := by
  rw [show mixedCheck b2395 = true from (numericMixedCheck_eq b2395).symm.trans (by decide +kernel : numericMixedCheck b2395 = true), Bool.true_or]

private theorem pass2395 : (mixedCheck b2395 || distinguishes numericPairs b2395 || distinguishes (singletonReturnKey 26) b2395) = true := by
  rw [baseline2395, Bool.true_or]

def b2396 : Bucket := ([2093, 263, 744], [[6, 6, 5, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs2396 : b2396.2.all (fun w => decide (numericShortKey w = b2396.1)) = true := by decide +kernel

private theorem baseline2396 : (mixedCheck b2396 || distinguishes numericPairs b2396) = true := by
  rw [show mixedCheck b2396 = true from (numericMixedCheck_eq b2396).symm.trans (by decide +kernel : numericMixedCheck b2396 = true), Bool.true_or]

private theorem pass2396 : (mixedCheck b2396 || distinguishes numericPairs b2396 || distinguishes (singletonReturnKey 26) b2396) = true := by
  rw [baseline2396, Bool.true_or]

def b2397 : Bucket := ([2093, 270, 764], [[8, 6, 6, 2, 2, 2, 2, 2, 2]])

private theorem hs2397 : b2397.2.all (fun w => decide (numericShortKey w = b2397.1)) = true := by decide +kernel

private theorem baseline2397 : (mixedCheck b2397 || distinguishes numericPairs b2397) = true := by
  rw [show mixedCheck b2397 = true from (numericMixedCheck_eq b2397).symm.trans (by decide +kernel : numericMixedCheck b2397 = true), Bool.true_or]

private theorem pass2397 : (mixedCheck b2397 || distinguishes numericPairs b2397 || distinguishes (singletonReturnKey 26) b2397) = true := by
  rw [baseline2397, Bool.true_or]

def b2398 : Bucket := ([2093, 280, 850], [[9, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2398 : b2398.2.all (fun w => decide (numericShortKey w = b2398.1)) = true := by decide +kernel

private theorem baseline2398 : (mixedCheck b2398 || distinguishes numericPairs b2398) = true := by
  rw [show mixedCheck b2398 = true from (numericMixedCheck_eq b2398).symm.trans (by decide +kernel : numericMixedCheck b2398 = true), Bool.true_or]

private theorem pass2398 : (mixedCheck b2398 || distinguishes numericPairs b2398 || distinguishes (singletonReturnKey 26) b2398) = true := by
  rw [baseline2398, Bool.true_or]

def b2399 : Bucket := ([2094, 258, 716], [[7, 7, 7, 4, 2, 2, 2, 1]])

private theorem hs2399 : b2399.2.all (fun w => decide (numericShortKey w = b2399.1)) = true := by decide +kernel

private theorem baseline2399 : (mixedCheck b2399 || distinguishes numericPairs b2399) = true := by
  rw [show mixedCheck b2399 = true from (numericMixedCheck_eq b2399).symm.trans (by decide +kernel : numericMixedCheck b2399 = true), Bool.true_or]

private theorem pass2399 : (mixedCheck b2399 || distinguishes numericPairs b2399 || distinguishes (singletonReturnKey 26) b2399) = true := by
  rw [baseline2399, Bool.true_or]

def b2400 : Bucket := ([2094, 285, 816], [[8, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2400 : b2400.2.all (fun w => decide (numericShortKey w = b2400.1)) = true := by decide +kernel

private theorem baseline2400 : (mixedCheck b2400 || distinguishes numericPairs b2400) = true := by
  rw [show mixedCheck b2400 = true from (numericMixedCheck_eq b2400).symm.trans (by decide +kernel : numericMixedCheck b2400 = true), Bool.true_or]

private theorem pass2400 : (mixedCheck b2400 || distinguishes numericPairs b2400 || distinguishes (singletonReturnKey 26) b2400) = true := by
  rw [baseline2400, Bool.true_or]

def b2401 : Bucket := ([2095, 259, 746], [[6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2401 : b2401.2.all (fun w => decide (numericShortKey w = b2401.1)) = true := by decide +kernel

private theorem baseline2401 : (mixedCheck b2401 || distinguishes numericPairs b2401) = true := by
  rw [show mixedCheck b2401 = true from (numericMixedCheck_eq b2401).symm.trans (by decide +kernel : numericMixedCheck b2401 = true), Bool.true_or]

private theorem pass2401 : (mixedCheck b2401 || distinguishes numericPairs b2401 || distinguishes (singletonReturnKey 26) b2401) = true := by
  rw [baseline2401, Bool.true_or]

def b2402 : Bucket := ([2096, 255, 716], [[6, 6, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs2402 : b2402.2.all (fun w => decide (numericShortKey w = b2402.1)) = true := by decide +kernel

private theorem baseline2402 : (mixedCheck b2402 || distinguishes numericPairs b2402) = true := by
  rw [show mixedCheck b2402 = true from (numericMixedCheck_eq b2402).symm.trans (by decide +kernel : numericMixedCheck b2402 = true), Bool.true_or]

private theorem pass2402 : (mixedCheck b2402 || distinguishes numericPairs b2402 || distinguishes (singletonReturnKey 26) b2402) = true := by
  rw [baseline2402, Bool.true_or]

def b2403 : Bucket := ([2096, 257, 740], [[7, 4, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2403 : b2403.2.all (fun w => decide (numericShortKey w = b2403.1)) = true := by decide +kernel

private theorem baseline2403 : (mixedCheck b2403 || distinguishes numericPairs b2403) = true := by
  rw [show mixedCheck b2403 = true from (numericMixedCheck_eq b2403).symm.trans (by decide +kernel : numericMixedCheck b2403 = true), Bool.true_or]

private theorem pass2403 : (mixedCheck b2403 || distinguishes numericPairs b2403 || distinguishes (singletonReturnKey 26) b2403) = true := by
  rw [baseline2403, Bool.true_or]

def b2404 : Bucket := ([2096, 261, 731], [[6, 6, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2404 : b2404.2.all (fun w => decide (numericShortKey w = b2404.1)) = true := by decide +kernel

private theorem baseline2404 : (mixedCheck b2404 || distinguishes numericPairs b2404) = true := by
  rw [show mixedCheck b2404 = true from (numericMixedCheck_eq b2404).symm.trans (by decide +kernel : numericMixedCheck b2404 = true), Bool.true_or]

private theorem pass2404 : (mixedCheck b2404 || distinguishes numericPairs b2404 || distinguishes (singletonReturnKey 26) b2404) = true := by
  rw [baseline2404, Bool.true_or]

def b2405 : Bucket := ([2096, 275, 798], [[9, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2405 : b2405.2.all (fun w => decide (numericShortKey w = b2405.1)) = true := by decide +kernel

private theorem baseline2405 : (mixedCheck b2405 || distinguishes numericPairs b2405) = true := by
  rw [show mixedCheck b2405 = true from (numericMixedCheck_eq b2405).symm.trans (by decide +kernel : numericMixedCheck b2405 = true), Bool.true_or]

private theorem pass2405 : (mixedCheck b2405 || distinguishes numericPairs b2405 || distinguishes (singletonReturnKey 26) b2405) = true := by
  rw [baseline2405, Bool.true_or]

def b2406 : Bucket := ([2096, 277, 811], [[6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2406 : b2406.2.all (fun w => decide (numericShortKey w = b2406.1)) = true := by decide +kernel

private theorem baseline2406 : (mixedCheck b2406 || distinguishes numericPairs b2406) = true := by
  rw [show mixedCheck b2406 = true from (numericMixedCheck_eq b2406).symm.trans (by decide +kernel : numericMixedCheck b2406 = true), Bool.true_or]

private theorem pass2406 : (mixedCheck b2406 || distinguishes numericPairs b2406 || distinguishes (singletonReturnKey 26) b2406) = true := by
  rw [baseline2406, Bool.true_or]

def b2407 : Bucket := ([2096, 286, 862], [[9, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2407 : b2407.2.all (fun w => decide (numericShortKey w = b2407.1)) = true := by decide +kernel

private theorem baseline2407 : (mixedCheck b2407 || distinguishes numericPairs b2407) = true := by
  rw [show mixedCheck b2407 = true from (numericMixedCheck_eq b2407).symm.trans (by decide +kernel : numericMixedCheck b2407 = true), Bool.true_or]

private theorem pass2407 : (mixedCheck b2407 || distinguishes numericPairs b2407 || distinguishes (singletonReturnKey 26) b2407) = true := by
  rw [baseline2407, Bool.true_or]

def b2408 : Bucket := ([2097, 255, 699], [[7, 6, 6, 3, 3, 3, 3, 1]])

private theorem hs2408 : b2408.2.all (fun w => decide (numericShortKey w = b2408.1)) = true := by decide +kernel

private theorem baseline2408 : (mixedCheck b2408 || distinguishes numericPairs b2408) = true := by
  rw [show mixedCheck b2408 = true from (numericMixedCheck_eq b2408).symm.trans (by decide +kernel : numericMixedCheck b2408 = true), Bool.true_or]

private theorem pass2408 : (mixedCheck b2408 || distinguishes numericPairs b2408 || distinguishes (singletonReturnKey 26) b2408) = true := by
  rw [baseline2408, Bool.true_or]

def b2409 : Bucket := ([2098, 262, 757], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2409 : b2409.2.all (fun w => decide (numericShortKey w = b2409.1)) = true := by decide +kernel

private theorem baseline2409 : (mixedCheck b2409 || distinguishes numericPairs b2409) = true := by
  rw [show mixedCheck b2409 = true from (numericMixedCheck_eq b2409).symm.trans (by decide +kernel : numericMixedCheck b2409 = true), Bool.true_or]

private theorem pass2409 : (mixedCheck b2409 || distinguishes numericPairs b2409 || distinguishes (singletonReturnKey 26) b2409) = true := by
  rw [baseline2409, Bool.true_or]

def b2410 : Bucket := ([2098, 276, 778], [[9, 8, 3, 2, 2, 2, 2, 2, 2], [9, 9, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2410 : b2410.2.all (fun w => decide (numericShortKey w = b2410.1)) = true := by decide +kernel

private theorem baseline2410 : (mixedCheck b2410 || distinguishes numericPairs b2410) = true := by
  rw [show mixedCheck b2410 = true from (numericMixedCheck_eq b2410).symm.trans (by decide +kernel : numericMixedCheck b2410 = true), Bool.true_or]

private theorem pass2410 : (mixedCheck b2410 || distinguishes numericPairs b2410 || distinguishes (singletonReturnKey 26) b2410) = true := by
  rw [baseline2410, Bool.true_or]

def b2411 : Bucket := ([2098, 291, 876], [[10, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2411 : b2411.2.all (fun w => decide (numericShortKey w = b2411.1)) = true := by decide +kernel

private theorem baseline2411 : (mixedCheck b2411 || distinguishes numericPairs b2411) = true := by
  rw [show mixedCheck b2411 = true from (numericMixedCheck_eq b2411).symm.trans (by decide +kernel : numericMixedCheck b2411 = true), Bool.true_or]

private theorem pass2411 : (mixedCheck b2411 || distinguishes numericPairs b2411 || distinguishes (singletonReturnKey 26) b2411) = true := by
  rw [baseline2411, Bool.true_or]

def b2412 : Bucket := ([2099, 254, 712], [[6, 6, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs2412 : b2412.2.all (fun w => decide (numericShortKey w = b2412.1)) = true := by decide +kernel

private theorem baseline2412 : (mixedCheck b2412 || distinguishes numericPairs b2412) = true := by
  rw [show mixedCheck b2412 = true from (numericMixedCheck_eq b2412).symm.trans (by decide +kernel : numericMixedCheck b2412 = true), Bool.true_or]

private theorem pass2412 : (mixedCheck b2412 || distinguishes numericPairs b2412 || distinguishes (singletonReturnKey 26) b2412) = true := by
  rw [baseline2412, Bool.true_or]

def b2413 : Bucket := ([2099, 258, 737], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2413 : b2413.2.all (fun w => decide (numericShortKey w = b2413.1)) = true := by decide +kernel

private theorem baseline2413 : (mixedCheck b2413 || distinguishes numericPairs b2413) = true := by
  rw [show mixedCheck b2413 = true from (numericMixedCheck_eq b2413).symm.trans (by decide +kernel : numericMixedCheck b2413 = true), Bool.true_or]

private theorem pass2413 : (mixedCheck b2413 || distinguishes numericPairs b2413 || distinguishes (singletonReturnKey 26) b2413) = true := by
  rw [baseline2413, Bool.true_or]

def b2414 : Bucket := ([2099, 260, 747], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2414 : b2414.2.all (fun w => decide (numericShortKey w = b2414.1)) = true := by decide +kernel

private theorem baseline2414 : (mixedCheck b2414 || distinguishes numericPairs b2414) = true := by
  rw [show mixedCheck b2414 = true from (numericMixedCheck_eq b2414).symm.trans (by decide +kernel : numericMixedCheck b2414 = true), Bool.true_or]

private theorem pass2414 : (mixedCheck b2414 || distinguishes numericPairs b2414 || distinguishes (singletonReturnKey 26) b2414) = true := by
  rw [baseline2414, Bool.true_or]

def b2415 : Bucket := ([2099, 282, 844], [[8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2415 : b2415.2.all (fun w => decide (numericShortKey w = b2415.1)) = true := by decide +kernel

private theorem baseline2415 : (mixedCheck b2415 || distinguishes numericPairs b2415) = true := by
  rw [show mixedCheck b2415 = true from (numericMixedCheck_eq b2415).symm.trans (by decide +kernel : numericMixedCheck b2415 = true), Bool.true_or]

private theorem pass2415 : (mixedCheck b2415 || distinguishes numericPairs b2415 || distinguishes (singletonReturnKey 26) b2415) = true := by
  rw [baseline2415, Bool.true_or]

def b2416 : Bucket := ([2101, 265, 750], [[6, 6, 6, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2416 : b2416.2.all (fun w => decide (numericShortKey w = b2416.1)) = true := by decide +kernel

private theorem baseline2416 : (mixedCheck b2416 || distinguishes numericPairs b2416) = true := by
  rw [show mixedCheck b2416 = true from (numericMixedCheck_eq b2416).symm.trans (by decide +kernel : numericMixedCheck b2416 = true), Bool.true_or]

private theorem pass2416 : (mixedCheck b2416 || distinguishes numericPairs b2416 || distinguishes (singletonReturnKey 26) b2416) = true := by
  rw [baseline2416, Bool.true_or]

def b2417 : Bucket := ([2101, 266, 760], [[7, 7, 7, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2417 : b2417.2.all (fun w => decide (numericShortKey w = b2417.1)) = true := by decide +kernel

private theorem baseline2417 : (mixedCheck b2417 || distinguishes numericPairs b2417) = true := by
  rw [show mixedCheck b2417 = true from (numericMixedCheck_eq b2417).symm.trans (by decide +kernel : numericMixedCheck b2417 = true), Bool.true_or]

private theorem pass2417 : (mixedCheck b2417 || distinguishes numericPairs b2417 || distinguishes (singletonReturnKey 26) b2417) = true := by
  rw [baseline2417, Bool.true_or]

def b2418 : Bucket := ([2101, 273, 793], [[6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2418 : b2418.2.all (fun w => decide (numericShortKey w = b2418.1)) = true := by decide +kernel

private theorem baseline2418 : (mixedCheck b2418 || distinguishes numericPairs b2418) = true := by
  rw [show mixedCheck b2418 = true from (numericMixedCheck_eq b2418).symm.trans (by decide +kernel : numericMixedCheck b2418 = true), Bool.true_or]

private theorem pass2418 : (mixedCheck b2418 || distinguishes numericPairs b2418 || distinguishes (singletonReturnKey 26) b2418) = true := by
  rw [baseline2418, Bool.true_or]

def b2419 : Bucket := ([2103, 249, 691], [[7, 5, 5, 4, 4, 3, 3, 1]])

private theorem hs2419 : b2419.2.all (fun w => decide (numericShortKey w = b2419.1)) = true := by decide +kernel

private theorem baseline2419 : (mixedCheck b2419 || distinguishes numericPairs b2419) = true := by
  rw [show mixedCheck b2419 = true from (numericMixedCheck_eq b2419).symm.trans (by decide +kernel : numericMixedCheck b2419 = true), Bool.true_or]

private theorem pass2419 : (mixedCheck b2419 || distinguishes numericPairs b2419 || distinguishes (singletonReturnKey 26) b2419) = true := by
  rw [baseline2419, Bool.true_or]

def b2420 : Bucket := ([2104, 261, 736], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2420 : b2420.2.all (fun w => decide (numericShortKey w = b2420.1)) = true := by decide +kernel

private theorem baseline2420 : (mixedCheck b2420 || distinguishes numericPairs b2420) = true := by
  rw [show mixedCheck b2420 = true from (numericMixedCheck_eq b2420).symm.trans (by decide +kernel : numericMixedCheck b2420 = true), Bool.true_or]

private theorem pass2420 : (mixedCheck b2420 || distinguishes numericPairs b2420 || distinguishes (singletonReturnKey 26) b2420) = true := by
  rw [baseline2420, Bool.true_or]

def b2421 : Bucket := ([2106, 285, 830], [[10, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2421 : b2421.2.all (fun w => decide (numericShortKey w = b2421.1)) = true := by decide +kernel

private theorem baseline2421 : (mixedCheck b2421 || distinguishes numericPairs b2421) = true := by
  rw [show mixedCheck b2421 = true from (numericMixedCheck_eq b2421).symm.trans (by decide +kernel : numericMixedCheck b2421 = true), Bool.true_or]

private theorem pass2421 : (mixedCheck b2421 || distinguishes numericPairs b2421 || distinguishes (singletonReturnKey 26) b2421) = true := by
  rw [baseline2421, Bool.true_or]

def b2422 : Bucket := ([2107, 261, 740], [[6, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2422 : b2422.2.all (fun w => decide (numericShortKey w = b2422.1)) = true := by decide +kernel

private theorem baseline2422 : (mixedCheck b2422 || distinguishes numericPairs b2422) = true := by
  rw [show mixedCheck b2422 = true from (numericMixedCheck_eq b2422).symm.trans (by decide +kernel : numericMixedCheck b2422 = true), Bool.true_or]

private theorem pass2422 : (mixedCheck b2422 || distinguishes numericPairs b2422 || distinguishes (singletonReturnKey 26) b2422) = true := by
  rw [baseline2422, Bool.true_or]

def b2423 : Bucket := ([2108, 254, 708], [[7, 5, 5, 5, 3, 3, 2, 2]])

private theorem hs2423 : b2423.2.all (fun w => decide (numericShortKey w = b2423.1)) = true := by decide +kernel

private theorem baseline2423 : (mixedCheck b2423 || distinguishes numericPairs b2423) = true := by
  rw [show mixedCheck b2423 = true from (numericMixedCheck_eq b2423).symm.trans (by decide +kernel : numericMixedCheck b2423 = true), Bool.true_or]

private theorem pass2423 : (mixedCheck b2423 || distinguishes numericPairs b2423 || distinguishes (singletonReturnKey 26) b2423) = true := by
  rw [baseline2423, Bool.true_or]

def b2424 : Bucket := ([2108, 269, 791], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2424 : b2424.2.all (fun w => decide (numericShortKey w = b2424.1)) = true := by decide +kernel

private theorem baseline2424 : (mixedCheck b2424 || distinguishes numericPairs b2424) = true := by
  rw [show mixedCheck b2424 = true from (numericMixedCheck_eq b2424).symm.trans (by decide +kernel : numericMixedCheck b2424 = true), Bool.true_or]

private theorem pass2424 : (mixedCheck b2424 || distinguishes numericPairs b2424 || distinguishes (singletonReturnKey 26) b2424) = true := by
  rw [baseline2424, Bool.true_or]

def b2425 : Bucket := ([2108, 275, 816], [[9, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2425 : b2425.2.all (fun w => decide (numericShortKey w = b2425.1)) = true := by decide +kernel

private theorem baseline2425 : (mixedCheck b2425 || distinguishes numericPairs b2425) = true := by
  rw [show mixedCheck b2425 = true from (numericMixedCheck_eq b2425).symm.trans (by decide +kernel : numericMixedCheck b2425 = true), Bool.true_or]

private theorem pass2425 : (mixedCheck b2425 || distinguishes numericPairs b2425 || distinguishes (singletonReturnKey 26) b2425) = true := by
  rw [baseline2425, Bool.true_or]

def b2426 : Bucket := ([2109, 272, 799], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2426 : b2426.2.all (fun w => decide (numericShortKey w = b2426.1)) = true := by decide +kernel

private theorem baseline2426 : (mixedCheck b2426 || distinguishes numericPairs b2426) = true := by
  rw [show mixedCheck b2426 = true from (numericMixedCheck_eq b2426).symm.trans (by decide +kernel : numericMixedCheck b2426 = true), Bool.true_or]

private theorem pass2426 : (mixedCheck b2426 || distinguishes numericPairs b2426 || distinguishes (singletonReturnKey 26) b2426) = true := by
  rw [baseline2426, Bool.true_or]

def b2427 : Bucket := ([2110, 273, 769], [[8, 8, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2427 : b2427.2.all (fun w => decide (numericShortKey w = b2427.1)) = true := by decide +kernel

private theorem baseline2427 : (mixedCheck b2427 || distinguishes numericPairs b2427) = true := by
  rw [show mixedCheck b2427 = true from (numericMixedCheck_eq b2427).symm.trans (by decide +kernel : numericMixedCheck b2427 = true), Bool.true_or]

private theorem pass2427 : (mixedCheck b2427 || distinguishes numericPairs b2427 || distinguishes (singletonReturnKey 26) b2427) = true := by
  rw [baseline2427, Bool.true_or]

def b2428 : Bucket := ([2110, 288, 856], [[9, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2428 : b2428.2.all (fun w => decide (numericShortKey w = b2428.1)) = true := by decide +kernel

private theorem baseline2428 : (mixedCheck b2428 || distinguishes numericPairs b2428) = true := by
  rw [show mixedCheck b2428 = true from (numericMixedCheck_eq b2428).symm.trans (by decide +kernel : numericMixedCheck b2428 = true), Bool.true_or]

private theorem pass2428 : (mixedCheck b2428 || distinguishes numericPairs b2428 || distinguishes (singletonReturnKey 26) b2428) = true := by
  rw [baseline2428, Bool.true_or]

def b2429 : Bucket := ([2110, 292, 910], [[10, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2429 : b2429.2.all (fun w => decide (numericShortKey w = b2429.1)) = true := by decide +kernel

private theorem baseline2429 : (mixedCheck b2429 || distinguishes numericPairs b2429) = true := by
  rw [show mixedCheck b2429 = true from (numericMixedCheck_eq b2429).symm.trans (by decide +kernel : numericMixedCheck b2429 = true), Bool.true_or]

private theorem pass2429 : (mixedCheck b2429 || distinguishes numericPairs b2429 || distinguishes (singletonReturnKey 26) b2429) = true := by
  rw [baseline2429, Bool.true_or]

def b2430 : Bucket := ([2111, 253, 706], [[7, 5, 5, 4, 3, 3, 3, 2]])

private theorem hs2430 : b2430.2.all (fun w => decide (numericShortKey w = b2430.1)) = true := by decide +kernel

private theorem baseline2430 : (mixedCheck b2430 || distinguishes numericPairs b2430) = true := by
  rw [show mixedCheck b2430 = true from (numericMixedCheck_eq b2430).symm.trans (by decide +kernel : numericMixedCheck b2430 = true), Bool.true_or]

private theorem pass2430 : (mixedCheck b2430 || distinguishes numericPairs b2430 || distinguishes (singletonReturnKey 26) b2430) = true := by
  rw [baseline2430, Bool.true_or]

def b2431 : Bucket := ([2111, 258, 733], [[6, 6, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs2431 : b2431.2.all (fun w => decide (numericShortKey w = b2431.1)) = true := by decide +kernel

private theorem baseline2431 : (mixedCheck b2431 || distinguishes numericPairs b2431) = true := by
  rw [show mixedCheck b2431 = true from (numericMixedCheck_eq b2431).symm.trans (by decide +kernel : numericMixedCheck b2431 = true), Bool.true_or]

private theorem pass2431 : (mixedCheck b2431 || distinguishes numericPairs b2431 || distinguishes (singletonReturnKey 26) b2431) = true := by
  rw [baseline2431, Bool.true_or]

def chunk18 : List Bucket := [b2304, b2305, b2306, b2307, b2308, b2309, b2310, b2311, b2312, b2313, b2314, b2315, b2316, b2317, b2318, b2319, b2320, b2321, b2322, b2323, b2324, b2325, b2326, b2327, b2328, b2329, b2330, b2331, b2332, b2333, b2334, b2335, b2336, b2337, b2338, b2339, b2340, b2341, b2342, b2343, b2344, b2345, b2346, b2347, b2348, b2349, b2350, b2351, b2352, b2353, b2354, b2355, b2356, b2357, b2358, b2359, b2360, b2361, b2362, b2363, b2364, b2365, b2366, b2367, b2368, b2369, b2370, b2371, b2372, b2373, b2374, b2375, b2376, b2377, b2378, b2379, b2380, b2381, b2382, b2383, b2384, b2385, b2386, b2387, b2388, b2389, b2390, b2391, b2392, b2393, b2394, b2395, b2396, b2397, b2398, b2399, b2400, b2401, b2402, b2403, b2404, b2405, b2406, b2407, b2408, b2409, b2410, b2411, b2412, b2413, b2414, b2415, b2416, b2417, b2418, b2419, b2420, b2421, b2422, b2423, b2424, b2425, b2426, b2427, b2428, b2429, b2430, b2431]

theorem chunk18_checks : chunk18.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 26) g) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, Bool.true_and, pass2304, pass2305, pass2306, pass2307, pass2308, pass2309, pass2310, pass2311, pass2312, pass2313, pass2314, pass2315, pass2316, pass2317, pass2318, pass2319, pass2320, pass2321, pass2322, pass2323, pass2324, pass2325, pass2326, pass2327, pass2328, pass2329, pass2330, pass2331, pass2332, pass2333, pass2334, pass2335, pass2336, pass2337, pass2338, pass2339, pass2340, pass2341, pass2342, pass2343, pass2344, pass2345, pass2346, pass2347, pass2348, pass2349, pass2350, pass2351, pass2352, pass2353, pass2354, pass2355, pass2356, pass2357, pass2358, pass2359, pass2360, pass2361, pass2362, pass2363, pass2364, pass2365, pass2366, pass2367, pass2368, pass2369, pass2370, pass2371, pass2372, pass2373, pass2374, pass2375, pass2376, pass2377, pass2378, pass2379, pass2380, pass2381, pass2382, pass2383, pass2384, pass2385, pass2386, pass2387, pass2388, pass2389, pass2390, pass2391, pass2392, pass2393, pass2394, pass2395, pass2396, pass2397, pass2398, pass2399, pass2400, pass2401, pass2402, pass2403, pass2404, pass2405, pass2406, pass2407, pass2408, pass2409, pass2410, pass2411, pass2412, pass2413, pass2414, pass2415, pass2416, pass2417, pass2418, pass2419, pass2420, pass2421, pass2422, pass2423, pass2424, pass2425, pass2426, pass2427, pass2428, pass2429, pass2430, pass2431]

theorem chunk18_keys : chunk18.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, Bool.true_and, hs2304, hs2305, hs2306, hs2307, hs2308, hs2309, hs2310, hs2311, hs2312, hs2313, hs2314, hs2315, hs2316, hs2317, hs2318, hs2319, hs2320, hs2321, hs2322, hs2323, hs2324, hs2325, hs2326, hs2327, hs2328, hs2329, hs2330, hs2331, hs2332, hs2333, hs2334, hs2335, hs2336, hs2337, hs2338, hs2339, hs2340, hs2341, hs2342, hs2343, hs2344, hs2345, hs2346, hs2347, hs2348, hs2349, hs2350, hs2351, hs2352, hs2353, hs2354, hs2355, hs2356, hs2357, hs2358, hs2359, hs2360, hs2361, hs2362, hs2363, hs2364, hs2365, hs2366, hs2367, hs2368, hs2369, hs2370, hs2371, hs2372, hs2373, hs2374, hs2375, hs2376, hs2377, hs2378, hs2379, hs2380, hs2381, hs2382, hs2383, hs2384, hs2385, hs2386, hs2387, hs2388, hs2389, hs2390, hs2391, hs2392, hs2393, hs2394, hs2395, hs2396, hs2397, hs2398, hs2399, hs2400, hs2401, hs2402, hs2403, hs2404, hs2405, hs2406, hs2407, hs2408, hs2409, hs2410, hs2411, hs2412, hs2413, hs2414, hs2415, hs2416, hs2417, hs2418, hs2419, hs2420, hs2421, hs2422, hs2423, hs2424, hs2425, hs2426, hs2427, hs2428, hs2429, hs2430, hs2431]

end AllDiagrams.NumericCompact32
