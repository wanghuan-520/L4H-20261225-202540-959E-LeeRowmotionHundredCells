import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2304 : Bucket := ([2478, 321, 956], [[5, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2304 : b2304.2.all (fun w => decide (numericShortKey w = b2304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2304 : (mixedCheck b2304 || distinguishes numericPairs b2304) = true := by
  rw [show mixedCheck b2304 = true from (numericMixedCheck_eq b2304).symm.trans (by decide +kernel : numericMixedCheck b2304 = true), Bool.true_or]

def b2305 : Bucket := ([2478, 351, 1110], [[8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2305 : b2305.2.all (fun w => decide (numericShortKey w = b2305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2305 : (mixedCheck b2305 || distinguishes numericPairs b2305) = true := by
  rw [show mixedCheck b2305 = true from (numericMixedCheck_eq b2305).symm.trans (by decide +kernel : numericMixedCheck b2305 = true), Bool.true_or]

def b2306 : Bucket := ([2479, 321, 961], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2306 : b2306.2.all (fun w => decide (numericShortKey w = b2306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2306 : (mixedCheck b2306 || distinguishes numericPairs b2306) = true := by
  rw [show mixedCheck b2306 = true from (numericMixedCheck_eq b2306).symm.trans (by decide +kernel : numericMixedCheck b2306 = true), Bool.true_or]

def b2307 : Bucket := ([2480, 337, 1005], [[8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2307 : b2307.2.all (fun w => decide (numericShortKey w = b2307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2307 : (mixedCheck b2307 || distinguishes numericPairs b2307) = true := by
  rw [show mixedCheck b2307 = true from (numericMixedCheck_eq b2307).symm.trans (by decide +kernel : numericMixedCheck b2307 = true), Bool.true_or]

def b2308 : Bucket := ([2481, 329, 988], [[5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2308 : b2308.2.all (fun w => decide (numericShortKey w = b2308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2308 : (mixedCheck b2308 || distinguishes numericPairs b2308) = true := by
  rw [show mixedCheck b2308 = true from (numericMixedCheck_eq b2308).symm.trans (by decide +kernel : numericMixedCheck b2308 = true), Bool.true_or]

def b2309 : Bucket := ([2481, 359, 1140], [[8, 8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2309 : b2309.2.all (fun w => decide (numericShortKey w = b2309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2309 : (mixedCheck b2309 || distinguishes numericPairs b2309) = true := by
  rw [show mixedCheck b2309 = true from (numericMixedCheck_eq b2309).symm.trans (by decide +kernel : numericMixedCheck b2309 = true), Bool.true_or]

def b2310 : Bucket := ([2482, 335, 1070], [[7, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2310 : b2310.2.all (fun w => decide (numericShortKey w = b2310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2310 : (mixedCheck b2310 || distinguishes numericPairs b2310) = true := by
  rw [show mixedCheck b2310 = true from (numericMixedCheck_eq b2310).symm.trans (by decide +kernel : numericMixedCheck b2310 = true), Bool.true_or]

def b2311 : Bucket := ([2482, 361, 1164], [[11, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2311 : b2311.2.all (fun w => decide (numericShortKey w = b2311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2311 : (mixedCheck b2311 || distinguishes numericPairs b2311) = true := by
  rw [show mixedCheck b2311 = true from (numericMixedCheck_eq b2311).symm.trans (by decide +kernel : numericMixedCheck b2311 = true), Bool.true_or]

def b2312 : Bucket := ([2483, 295, 836], [[7, 5, 5, 4, 4, 4, 4, 3]])

private theorem hs2312 : b2312.2.all (fun w => decide (numericShortKey w = b2312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2312 : (mixedCheck b2312 || distinguishes numericPairs b2312) = true := by
  rw [show mixedCheck b2312 = true from (numericMixedCheck_eq b2312).symm.trans (by decide +kernel : numericMixedCheck b2312 = true), Bool.true_or]

def b2313 : Bucket := ([2485, 303, 864], [[6, 6, 4, 4, 4, 3, 3, 3, 3]])

private theorem hs2313 : b2313.2.all (fun w => decide (numericShortKey w = b2313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2313 : (mixedCheck b2313 || distinguishes numericPairs b2313) = true := by
  rw [show mixedCheck b2313 = true from (numericMixedCheck_eq b2313).symm.trans (by decide +kernel : numericMixedCheck b2313 = true), Bool.true_or]

def b2314 : Bucket := ([2485, 319, 929], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2314 : b2314.2.all (fun w => decide (numericShortKey w = b2314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2314 : (mixedCheck b2314 || distinguishes numericPairs b2314) = true := by
  rw [show mixedCheck b2314 = true from (numericMixedCheck_eq b2314).symm.trans (by decide +kernel : numericMixedCheck b2314 = true), Bool.true_or]

def b2315 : Bucket := ([2485, 362, 1120], [[9, 9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2315 : b2315.2.all (fun w => decide (numericShortKey w = b2315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2315 : (mixedCheck b2315 || distinguishes numericPairs b2315) = true := by
  rw [show mixedCheck b2315 = true from (numericMixedCheck_eq b2315).symm.trans (by decide +kernel : numericMixedCheck b2315 = true), Bool.true_or]

def b2316 : Bucket := ([2486, 316, 936], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2316 : b2316.2.all (fun w => decide (numericShortKey w = b2316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2316 : (mixedCheck b2316 || distinguishes numericPairs b2316) = true := by
  rw [show mixedCheck b2316 = true from (numericMixedCheck_eq b2316).symm.trans (by decide +kernel : numericMixedCheck b2316 = true), Bool.true_or]

def b2317 : Bucket := ([2486, 362, 1147], [[13, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [13, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2317 : b2317.2.all (fun w => decide (numericShortKey w = b2317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2317 : (mixedCheck b2317 || distinguishes numericPairs b2317) = true := by
  rw [show mixedCheck b2317 = true from (numericMixedCheck_eq b2317).symm.trans (by decide +kernel : numericMixedCheck b2317 = true), Bool.true_or]

def b2318 : Bucket := ([2487, 313, 920], [[5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2318 : b2318.2.all (fun w => decide (numericShortKey w = b2318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2318 : (mixedCheck b2318 || distinguishes numericPairs b2318) = true := by
  rw [show mixedCheck b2318 = true from (numericMixedCheck_eq b2318).symm.trans (by decide +kernel : numericMixedCheck b2318 = true), Bool.true_or]

def b2319 : Bucket := ([2487, 333, 1018], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2319 : b2319.2.all (fun w => decide (numericShortKey w = b2319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2319 : (mixedCheck b2319 || distinguishes numericPairs b2319) = true := by
  rw [show mixedCheck b2319 = true from (numericMixedCheck_eq b2319).symm.trans (by decide +kernel : numericMixedCheck b2319 = true), Bool.true_or]

def b2320 : Bucket := ([2487, 354, 1088], [[10, 9, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2320 : b2320.2.all (fun w => decide (numericShortKey w = b2320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2320 : (mixedCheck b2320 || distinguishes numericPairs b2320) = true := by
  rw [show mixedCheck b2320 = true from (numericMixedCheck_eq b2320).symm.trans (by decide +kernel : numericMixedCheck b2320 = true), Bool.true_or]

def b2321 : Bucket := ([2488, 331, 998], [[7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2321 : b2321.2.all (fun w => decide (numericShortKey w = b2321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2321 : (mixedCheck b2321 || distinguishes numericPairs b2321) = true := by
  rw [show mixedCheck b2321 = true from (numericMixedCheck_eq b2321).symm.trans (by decide +kernel : numericMixedCheck b2321 = true), Bool.true_or]

def b2322 : Bucket := ([2490, 338, 1090], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2322 : b2322.2.all (fun w => decide (numericShortKey w = b2322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2322 : (mixedCheck b2322 || distinguishes numericPairs b2322) = true := by
  rw [show mixedCheck b2322 = true from (numericMixedCheck_eq b2322).symm.trans (by decide +kernel : numericMixedCheck b2322 = true), Bool.true_or]

def b2323 : Bucket := ([2490, 346, 1127], [[10, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2323 : b2323.2.all (fun w => decide (numericShortKey w = b2323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2323 : (mixedCheck b2323 || distinguishes numericPairs b2323) = true := by
  rw [show mixedCheck b2323 = true from (numericMixedCheck_eq b2323).symm.trans (by decide +kernel : numericMixedCheck b2323 = true), Bool.true_or]

def b2324 : Bucket := ([2490, 348, 1017], [[7, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2324 : b2324.2.all (fun w => decide (numericShortKey w = b2324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2324 : (mixedCheck b2324 || distinguishes numericPairs b2324) = true := by
  rw [show mixedCheck b2324 = true from (numericMixedCheck_eq b2324).symm.trans (by decide +kernel : numericMixedCheck b2324 = true), Bool.true_or]

def b2325 : Bucket := ([2490, 354, 1118], [[12, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], [12, 11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2325 : b2325.2.all (fun w => decide (numericShortKey w = b2325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2325 : (mixedCheck b2325 || distinguishes numericPairs b2325) = true := by
  rw [show mixedCheck b2325 = true from (numericMixedCheck_eq b2325).symm.trans (by decide +kernel : numericMixedCheck b2325 = true), Bool.true_or]

def b2326 : Bucket := ([2491, 339, 1009], [[7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2326 : b2326.2.all (fun w => decide (numericShortKey w = b2326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2326 : (mixedCheck b2326 || distinguishes numericPairs b2326) = true := by
  rw [show mixedCheck b2326 = true from (numericMixedCheck_eq b2326).symm.trans (by decide +kernel : numericMixedCheck b2326 = true), Bool.true_or]

def b2327 : Bucket := ([2492, 300, 875], [[7, 7, 6, 6, 6, 1, 1, 1, 1]])

private theorem hs2327 : b2327.2.all (fun w => decide (numericShortKey w = b2327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2327 : (mixedCheck b2327 || distinguishes numericPairs b2327) = true := by
  rw [show mixedCheck b2327 = true from (numericMixedCheck_eq b2327).symm.trans (by decide +kernel : numericMixedCheck b2327 = true), Bool.true_or]

def b2328 : Bucket := ([2492, 310, 890], [[6, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs2328 : b2328.2.all (fun w => decide (numericShortKey w = b2328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2328 : (mixedCheck b2328 || distinguishes numericPairs b2328) = true := by
  rw [show mixedCheck b2328 = true from (numericMixedCheck_eq b2328).symm.trans (by decide +kernel : numericMixedCheck b2328 = true), Bool.true_or]

def b2329 : Bucket := ([2492, 323, 980], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2329 : b2329.2.all (fun w => decide (numericShortKey w = b2329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2329 : (mixedCheck b2329 || distinguishes numericPairs b2329) = true := by
  rw [show mixedCheck b2329 = true from (numericMixedCheck_eq b2329).symm.trans (by decide +kernel : numericMixedCheck b2329 = true), Bool.true_or]

def b2330 : Bucket := ([2492, 365, 1210], [[11, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2330 : b2330.2.all (fun w => decide (numericShortKey w = b2330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2330 : (mixedCheck b2330 || distinguishes numericPairs b2330) = true := by
  rw [show mixedCheck b2330 = true from (numericMixedCheck_eq b2330).symm.trans (by decide +kernel : numericMixedCheck b2330 = true), Bool.true_or]

def b2331 : Bucket := ([2492, 371, 1174], [[13, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2331 : b2331.2.all (fun w => decide (numericShortKey w = b2331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2331 : (mixedCheck b2331 || distinguishes numericPairs b2331) = true := by
  rw [show mixedCheck b2331 = true from (numericMixedCheck_eq b2331).symm.trans (by decide +kernel : numericMixedCheck b2331 = true), Bool.true_or]

def b2332 : Bucket := ([2493, 344, 1016], [[6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2332 : b2332.2.all (fun w => decide (numericShortKey w = b2332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2332 : (mixedCheck b2332 || distinguishes numericPairs b2332) = true := by
  rw [show mixedCheck b2332 = true from (numericMixedCheck_eq b2332).symm.trans (by decide +kernel : numericMixedCheck b2332 = true), Bool.true_or]

def b2333 : Bucket := ([2493, 357, 1114], [[10, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2333 : b2333.2.all (fun w => decide (numericShortKey w = b2333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2333 : (mixedCheck b2333 || distinguishes numericPairs b2333) = true := by
  rw [show mixedCheck b2333 = true from (numericMixedCheck_eq b2333).symm.trans (by decide +kernel : numericMixedCheck b2333 = true), Bool.true_or]

def b2334 : Bucket := ([2494, 339, 974], [[6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2334 : b2334.2.all (fun w => decide (numericShortKey w = b2334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2334 : (mixedCheck b2334 || distinguishes numericPairs b2334) = true := by
  rw [show mixedCheck b2334 = true from (numericMixedCheck_eq b2334).symm.trans (by decide +kernel : numericMixedCheck b2334 = true), Bool.true_or]

def b2335 : Bucket := ([2494, 356, 1126], [[8, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2335 : b2335.2.all (fun w => decide (numericShortKey w = b2335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2335 : (mixedCheck b2335 || distinguishes numericPairs b2335) = true := by
  rw [show mixedCheck b2335 = true from (numericMixedCheck_eq b2335).symm.trans (by decide +kernel : numericMixedCheck b2335 = true), Bool.true_or]

def b2336 : Bucket := ([2495, 356, 1157], [[10, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2336 : b2336.2.all (fun w => decide (numericShortKey w = b2336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2336 : (mixedCheck b2336 || distinguishes numericPairs b2336) = true := by
  rw [show mixedCheck b2336 = true from (numericMixedCheck_eq b2336).symm.trans (by decide +kernel : numericMixedCheck b2336 = true), Bool.true_or]

def b2337 : Bucket := ([2496, 318, 940], [[5, 5, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2337 : b2337.2.all (fun w => decide (numericShortKey w = b2337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2337 : (mixedCheck b2337 || distinguishes numericPairs b2337) = true := by
  rw [show mixedCheck b2337 = true from (numericMixedCheck_eq b2337).symm.trans (by decide +kernel : numericMixedCheck b2337 = true), Bool.true_or]

def b2338 : Bucket := ([2496, 345, 1106], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2338 : b2338.2.all (fun w => decide (numericShortKey w = b2338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2338 : (mixedCheck b2338 || distinguishes numericPairs b2338) = true := by
  rw [show mixedCheck b2338 = true from (numericMixedCheck_eq b2338).symm.trans (by decide +kernel : numericMixedCheck b2338 = true), Bool.true_or]

def b2339 : Bucket := ([2497, 321, 940], [[5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2339 : b2339.2.all (fun w => decide (numericShortKey w = b2339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2339 : (mixedCheck b2339 || distinguishes numericPairs b2339) = true := by
  rw [show mixedCheck b2339 = true from (numericMixedCheck_eq b2339).symm.trans (by decide +kernel : numericMixedCheck b2339 = true), Bool.true_or]

def b2340 : Bucket := ([2498, 293, 825], [[6, 5, 5, 4, 4, 4, 4, 3, 1]])

private theorem hs2340 : b2340.2.all (fun w => decide (numericShortKey w = b2340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2340 : (mixedCheck b2340 || distinguishes numericPairs b2340) = true := by
  rw [show mixedCheck b2340 = true from (numericMixedCheck_eq b2340).symm.trans (by decide +kernel : numericMixedCheck b2340 = true), Bool.true_or]

def b2341 : Bucket := ([2498, 351, 1132], [[9, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2341 : b2341.2.all (fun w => decide (numericShortKey w = b2341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2341 : (mixedCheck b2341 || distinguishes numericPairs b2341) = true := by
  rw [show mixedCheck b2341 = true from (numericMixedCheck_eq b2341).symm.trans (by decide +kernel : numericMixedCheck b2341 = true), Bool.true_or]

def b2342 : Bucket := ([2498, 367, 1156], [[11, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2342 : b2342.2.all (fun w => decide (numericShortKey w = b2342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2342 : (mixedCheck b2342 || distinguishes numericPairs b2342) = true := by
  rw [show mixedCheck b2342 = true from (numericMixedCheck_eq b2342).symm.trans (by decide +kernel : numericMixedCheck b2342 = true), Bool.true_or]

def b2343 : Bucket := ([2500, 328, 966], [[9, 9, 9, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2343 : b2343.2.all (fun w => decide (numericShortKey w = b2343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2343 : (mixedCheck b2343 || distinguishes numericPairs b2343) = true := by
  rw [show mixedCheck b2343 = true from (numericMixedCheck_eq b2343).symm.trans (by decide +kernel : numericMixedCheck b2343 = true), Bool.true_or]

def b2344 : Bucket := ([2500, 368, 1150], [[12, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2344 : b2344.2.all (fun w => decide (numericShortKey w = b2344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2344 : (mixedCheck b2344 || distinguishes numericPairs b2344) = true := by
  rw [show mixedCheck b2344 = true from (numericMixedCheck_eq b2344).symm.trans (by decide +kernel : numericMixedCheck b2344 = true), Bool.true_or]

def b2345 : Bucket := ([2501, 317, 921], [[5, 5, 5, 5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs2345 : b2345.2.all (fun w => decide (numericShortKey w = b2345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2345 : (mixedCheck b2345 || distinguishes numericPairs b2345) = true := by
  rw [show mixedCheck b2345 = true from (numericMixedCheck_eq b2345).symm.trans (by decide +kernel : numericMixedCheck b2345 = true), Bool.true_or]

def b2346 : Bucket := ([2501, 323, 950], [[5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2346 : b2346.2.all (fun w => decide (numericShortKey w = b2346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2346 : (mixedCheck b2346 || distinguishes numericPairs b2346) = true := by
  rw [show mixedCheck b2346 = true from (numericMixedCheck_eq b2346).symm.trans (by decide +kernel : numericMixedCheck b2346 = true), Bool.true_or]

def b2347 : Bucket := ([2501, 336, 971], [[6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2347 : b2347.2.all (fun w => decide (numericShortKey w = b2347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2347 : (mixedCheck b2347 || distinguishes numericPairs b2347) = true := by
  rw [show mixedCheck b2347 = true from (numericMixedCheck_eq b2347).symm.trans (by decide +kernel : numericMixedCheck b2347 = true), Bool.true_or]

def b2348 : Bucket := ([2501, 358, 1116], [[10, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2348 : b2348.2.all (fun w => decide (numericShortKey w = b2348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2348 : (mixedCheck b2348 || distinguishes numericPairs b2348) = true := by
  rw [show mixedCheck b2348 = true from (numericMixedCheck_eq b2348).symm.trans (by decide +kernel : numericMixedCheck b2348 = true), Bool.true_or]

def b2349 : Bucket := ([2505, 302, 870], [[6, 6, 4, 4, 4, 4, 4, 2, 2]])

private theorem hs2349 : b2349.2.all (fun w => decide (numericShortKey w = b2349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2349 : (mixedCheck b2349 || distinguishes numericPairs b2349) = true := by
  rw [show mixedCheck b2349 = true from (numericMixedCheck_eq b2349).symm.trans (by decide +kernel : numericMixedCheck b2349 = true), Bool.true_or]

def b2350 : Bucket := ([2505, 326, 997], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2350 : b2350.2.all (fun w => decide (numericShortKey w = b2350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2350 : (mixedCheck b2350 || distinguishes numericPairs b2350) = true := by
  rw [show mixedCheck b2350 = true from (numericMixedCheck_eq b2350).symm.trans (by decide +kernel : numericMixedCheck b2350 = true), Bool.true_or]

def b2351 : Bucket := ([2506, 312, 913], [[5, 5, 5, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2351 : b2351.2.all (fun w => decide (numericShortKey w = b2351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2351 : (mixedCheck b2351 || distinguishes numericPairs b2351) = true := by
  rw [show mixedCheck b2351 = true from (numericMixedCheck_eq b2351).symm.trans (by decide +kernel : numericMixedCheck b2351 = true), Bool.true_or]

def b2352 : Bucket := ([2506, 335, 974], [[7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2352 : b2352.2.all (fun w => decide (numericShortKey w = b2352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2352 : (mixedCheck b2352 || distinguishes numericPairs b2352) = true := by
  rw [show mixedCheck b2352 = true from (numericMixedCheck_eq b2352).symm.trans (by decide +kernel : numericMixedCheck b2352 = true), Bool.true_or]

def b2353 : Bucket := ([2506, 344, 1110], [[10, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2353 : b2353.2.all (fun w => decide (numericShortKey w = b2353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2353 : (mixedCheck b2353 || distinguishes numericPairs b2353) = true := by
  rw [show mixedCheck b2353 = true from (numericMixedCheck_eq b2353).symm.trans (by decide +kernel : numericMixedCheck b2353 = true), Bool.true_or]

def b2354 : Bucket := ([2508, 322, 959], [[8, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2354 : b2354.2.all (fun w => decide (numericShortKey w = b2354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2354 : (mixedCheck b2354 || distinguishes numericPairs b2354) = true := by
  rw [show mixedCheck b2354 = true from (numericMixedCheck_eq b2354).symm.trans (by decide +kernel : numericMixedCheck b2354 = true), Bool.true_or]

def b2355 : Bucket := ([2510, 311, 924], [[5, 5, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2355 : b2355.2.all (fun w => decide (numericShortKey w = b2355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2355 : (mixedCheck b2355 || distinguishes numericPairs b2355) = true := by
  rw [show mixedCheck b2355 = true from (numericMixedCheck_eq b2355).symm.trans (by decide +kernel : numericMixedCheck b2355 = true), Bool.true_or]

def b2356 : Bucket := ([2510, 339, 985], [[6, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2356 : b2356.2.all (fun w => decide (numericShortKey w = b2356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2356 : (mixedCheck b2356 || distinguishes numericPairs b2356) = true := by
  rw [show mixedCheck b2356 = true from (numericMixedCheck_eq b2356).symm.trans (by decide +kernel : numericMixedCheck b2356 = true), Bool.true_or]

def b2357 : Bucket := ([2510, 352, 1051], [[8, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2357 : b2357.2.all (fun w => decide (numericShortKey w = b2357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2357 : (mixedCheck b2357 || distinguishes numericPairs b2357) = true := by
  rw [show mixedCheck b2357 = true from (numericMixedCheck_eq b2357).symm.trans (by decide +kernel : numericMixedCheck b2357 = true), Bool.true_or]

def b2358 : Bucket := ([2511, 307, 913], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2358 : b2358.2.all (fun w => decide (numericShortKey w = b2358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2358 : (mixedCheck b2358 || distinguishes numericPairs b2358) = true := by
  rw [show mixedCheck b2358 = true from (numericMixedCheck_eq b2358).symm.trans (by decide +kernel : numericMixedCheck b2358 = true), Bool.true_or]

def b2359 : Bucket := ([2511, 316, 940], [[5, 5, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2359 : b2359.2.all (fun w => decide (numericShortKey w = b2359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2359 : (mixedCheck b2359 || distinguishes numericPairs b2359) = true := by
  rw [show mixedCheck b2359 = true from (numericMixedCheck_eq b2359).symm.trans (by decide +kernel : numericMixedCheck b2359 = true), Bool.true_or]

def b2360 : Bucket := ([2511, 318, 942], [[5, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2360 : b2360.2.all (fun w => decide (numericShortKey w = b2360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2360 : (mixedCheck b2360 || distinguishes numericPairs b2360) = true := by
  rw [show mixedCheck b2360 = true from (numericMixedCheck_eq b2360).symm.trans (by decide +kernel : numericMixedCheck b2360 = true), Bool.true_or]

def b2361 : Bucket := ([2511, 344, 1115], [[8, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2361 : b2361.2.all (fun w => decide (numericShortKey w = b2361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2361 : (mixedCheck b2361 || distinguishes numericPairs b2361) = true := by
  rw [show mixedCheck b2361 = true from (numericMixedCheck_eq b2361).symm.trans (by decide +kernel : numericMixedCheck b2361 = true), Bool.true_or]

def b2362 : Bucket := ([2513, 332, 1024], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2362 : b2362.2.all (fun w => decide (numericShortKey w = b2362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2362 : (mixedCheck b2362 || distinguishes numericPairs b2362) = true := by
  rw [show mixedCheck b2362 = true from (numericMixedCheck_eq b2362).symm.trans (by decide +kernel : numericMixedCheck b2362 = true), Bool.true_or]

def b2363 : Bucket := ([2513, 333, 982], [[6, 6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2363 : b2363.2.all (fun w => decide (numericShortKey w = b2363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2363 : (mixedCheck b2363 || distinguishes numericPairs b2363) = true := by
  rw [show mixedCheck b2363 = true from (numericMixedCheck_eq b2363).symm.trans (by decide +kernel : numericMixedCheck b2363 = true), Bool.true_or]

def b2364 : Bucket := ([2513, 346, 1122], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2364 : b2364.2.all (fun w => decide (numericShortKey w = b2364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2364 : (mixedCheck b2364 || distinguishes numericPairs b2364) = true := by
  rw [show mixedCheck b2364 = true from (numericMixedCheck_eq b2364).symm.trans (by decide +kernel : numericMixedCheck b2364 = true), Bool.true_or]

def b2365 : Bucket := ([2513, 371, 1225], [[13, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2365 : b2365.2.all (fun w => decide (numericShortKey w = b2365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2365 : (mixedCheck b2365 || distinguishes numericPairs b2365) = true := by
  rw [show mixedCheck b2365 = true from (numericMixedCheck_eq b2365).symm.trans (by decide +kernel : numericMixedCheck b2365 = true), Bool.true_or]

def b2366 : Bucket := ([2515, 339, 979], [[6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2366 : b2366.2.all (fun w => decide (numericShortKey w = b2366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2366 : (mixedCheck b2366 || distinguishes numericPairs b2366) = true := by
  rw [show mixedCheck b2366 = true from (numericMixedCheck_eq b2366).symm.trans (by decide +kernel : numericMixedCheck b2366 = true), Bool.true_or]

def b2367 : Bucket := ([2516, 325, 974], [[5, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2367 : b2367.2.all (fun w => decide (numericShortKey w = b2367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2367 : (mixedCheck b2367 || distinguishes numericPairs b2367) = true := by
  rw [show mixedCheck b2367 = true from (numericMixedCheck_eq b2367).symm.trans (by decide +kernel : numericMixedCheck b2367 = true), Bool.true_or]

def b2368 : Bucket := ([2516, 330, 998], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2368 : b2368.2.all (fun w => decide (numericShortKey w = b2368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2368 : (mixedCheck b2368 || distinguishes numericPairs b2368) = true := by
  rw [show mixedCheck b2368 = true from (numericMixedCheck_eq b2368).symm.trans (by decide +kernel : numericMixedCheck b2368 = true), Bool.true_or]

def b2369 : Bucket := ([2516, 353, 1153], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2369 : b2369.2.all (fun w => decide (numericShortKey w = b2369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2369 : (mixedCheck b2369 || distinguishes numericPairs b2369) = true := by
  rw [show mixedCheck b2369 = true from (numericMixedCheck_eq b2369).symm.trans (by decide +kernel : numericMixedCheck b2369 = true), Bool.true_or]

def b2370 : Bucket := ([2517, 327, 981], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2370 : b2370.2.all (fun w => decide (numericShortKey w = b2370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2370 : (mixedCheck b2370 || distinguishes numericPairs b2370) = true := by
  rw [show mixedCheck b2370 = true from (numericMixedCheck_eq b2370).symm.trans (by decide +kernel : numericMixedCheck b2370 = true), Bool.true_or]

def b2371 : Bucket := ([2518, 330, 974], [[5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2371 : b2371.2.all (fun w => decide (numericShortKey w = b2371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2371 : (mixedCheck b2371 || distinguishes numericPairs b2371) = true := by
  rw [show mixedCheck b2371 = true from (numericMixedCheck_eq b2371).symm.trans (by decide +kernel : numericMixedCheck b2371 = true), Bool.true_or]

def b2372 : Bucket := ([2519, 345, 987], [[6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2372 : b2372.2.all (fun w => decide (numericShortKey w = b2372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2372 : (mixedCheck b2372 || distinguishes numericPairs b2372) = true := by
  rw [show mixedCheck b2372 = true from (numericMixedCheck_eq b2372).symm.trans (by decide +kernel : numericMixedCheck b2372 = true), Bool.true_or]

def b2373 : Bucket := ([2519, 349, 1053], [[7, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2373 : b2373.2.all (fun w => decide (numericShortKey w = b2373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2373 : (mixedCheck b2373 || distinguishes numericPairs b2373) = true := by
  rw [show mixedCheck b2373 = true from (numericMixedCheck_eq b2373).symm.trans (by decide +kernel : numericMixedCheck b2373 = true), Bool.true_or]

def b2374 : Bucket := ([2520, 310, 924], [[8, 4, 4, 4, 4, 3, 3, 3, 3]])

private theorem hs2374 : b2374.2.all (fun w => decide (numericShortKey w = b2374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2374 : (mixedCheck b2374 || distinguishes numericPairs b2374) = true := by
  rw [show mixedCheck b2374 = true from (numericMixedCheck_eq b2374).symm.trans (by decide +kernel : numericMixedCheck b2374 = true), Bool.true_or]

def b2375 : Bucket := ([2520, 318, 934], [[5, 5, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2375 : b2375.2.all (fun w => decide (numericShortKey w = b2375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2375 : (mixedCheck b2375 || distinguishes numericPairs b2375) = true := by
  rw [show mixedCheck b2375 = true from (numericMixedCheck_eq b2375).symm.trans (by decide +kernel : numericMixedCheck b2375 = true), Bool.true_or]

def b2376 : Bucket := ([2520, 336, 986], [[6, 6, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2376 : b2376.2.all (fun w => decide (numericShortKey w = b2376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2376 : (mixedCheck b2376 || distinguishes numericPairs b2376) = true := by
  rw [show mixedCheck b2376 = true from (numericMixedCheck_eq b2376).symm.trans (by decide +kernel : numericMixedCheck b2376 = true), Bool.true_or]

def b2377 : Bucket := ([2520, 340, 969], [[6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2377 : b2377.2.all (fun w => decide (numericShortKey w = b2377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2377 : (mixedCheck b2377 || distinguishes numericPairs b2377) = true := by
  rw [show mixedCheck b2377 = true from (numericMixedCheck_eq b2377).symm.trans (by decide +kernel : numericMixedCheck b2377 = true), Bool.true_or]

def b2378 : Bucket := ([2520, 371, 1202], [[12, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2378 : b2378.2.all (fun w => decide (numericShortKey w = b2378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2378 : (mixedCheck b2378 || distinguishes numericPairs b2378) = true := by
  rw [show mixedCheck b2378 = true from (numericMixedCheck_eq b2378).symm.trans (by decide +kernel : numericMixedCheck b2378 = true), Bool.true_or]

def b2379 : Bucket := ([2521, 343, 1045], [[8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2379 : b2379.2.all (fun w => decide (numericShortKey w = b2379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2379 : (mixedCheck b2379 || distinguishes numericPairs b2379) = true := by
  rw [show mixedCheck b2379 = true from (numericMixedCheck_eq b2379).symm.trans (by decide +kernel : numericMixedCheck b2379 = true), Bool.true_or]

def b2380 : Bucket := ([2521, 348, 1128], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2380 : b2380.2.all (fun w => decide (numericShortKey w = b2380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2380 : (mixedCheck b2380 || distinguishes numericPairs b2380) = true := by
  rw [show mixedCheck b2380 = true from (numericMixedCheck_eq b2380).symm.trans (by decide +kernel : numericMixedCheck b2380 = true), Bool.true_or]

def b2381 : Bucket := ([2521, 349, 1062], [[9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2381 : b2381.2.all (fun w => decide (numericShortKey w = b2381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2381 : (mixedCheck b2381 || distinguishes numericPairs b2381) = true := by
  rw [show mixedCheck b2381 = true from (numericMixedCheck_eq b2381).symm.trans (by decide +kernel : numericMixedCheck b2381 = true), Bool.true_or]

def b2382 : Bucket := ([2521, 351, 1054], [[7, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2382 : b2382.2.all (fun w => decide (numericShortKey w = b2382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2382 : (mixedCheck b2382 || distinguishes numericPairs b2382) = true := by
  rw [show mixedCheck b2382 = true from (numericMixedCheck_eq b2382).symm.trans (by decide +kernel : numericMixedCheck b2382 = true), Bool.true_or]

def b2383 : Bucket := ([2521, 367, 1151], [[12, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2383 : b2383.2.all (fun w => decide (numericShortKey w = b2383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2383 : (mixedCheck b2383 || distinguishes numericPairs b2383) = true := by
  rw [show mixedCheck b2383 = true from (numericMixedCheck_eq b2383).symm.trans (by decide +kernel : numericMixedCheck b2383 = true), Bool.true_or]

def b2384 : Bucket := ([2523, 301, 890], [[7, 4, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs2384 : b2384.2.all (fun w => decide (numericShortKey w = b2384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2384 : (mixedCheck b2384 || distinguishes numericPairs b2384) = true := by
  rw [show mixedCheck b2384 = true from (numericMixedCheck_eq b2384).symm.trans (by decide +kernel : numericMixedCheck b2384 = true), Bool.true_or]

def b2385 : Bucket := ([2523, 341, 991], [[7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2385 : b2385.2.all (fun w => decide (numericShortKey w = b2385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2385 : (mixedCheck b2385 || distinguishes numericPairs b2385) = true := by
  rw [show mixedCheck b2385 = true from (numericMixedCheck_eq b2385).symm.trans (by decide +kernel : numericMixedCheck b2385 = true), Bool.true_or]

def b2386 : Bucket := ([2524, 314, 914], [[5, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs2386 : b2386.2.all (fun w => decide (numericShortKey w = b2386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2386 : (mixedCheck b2386 || distinguishes numericPairs b2386) = true := by
  rw [show mixedCheck b2386 = true from (numericMixedCheck_eq b2386).symm.trans (by decide +kernel : numericMixedCheck b2386 = true), Bool.true_or]

def b2387 : Bucket := ([2524, 363, 1180], [[11, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2387 : b2387.2.all (fun w => decide (numericShortKey w = b2387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2387 : (mixedCheck b2387 || distinguishes numericPairs b2387) = true := by
  rw [show mixedCheck b2387 = true from (numericMixedCheck_eq b2387).symm.trans (by decide +kernel : numericMixedCheck b2387 = true), Bool.true_or]

def b2388 : Bucket := ([2525, 354, 1144], [[11, 9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2388 : b2388.2.all (fun w => decide (numericShortKey w = b2388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2388 : (mixedCheck b2388 || distinguishes numericPairs b2388) = true := by
  rw [show mixedCheck b2388 = true from (numericMixedCheck_eq b2388).symm.trans (by decide +kernel : numericMixedCheck b2388 = true), Bool.true_or]

def b2389 : Bucket := ([2525, 365, 1138], [[12, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2389 : b2389.2.all (fun w => decide (numericShortKey w = b2389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2389 : (mixedCheck b2389 || distinguishes numericPairs b2389) = true := by
  rw [show mixedCheck b2389 = true from (numericMixedCheck_eq b2389).symm.trans (by decide +kernel : numericMixedCheck b2389 = true), Bool.true_or]

def b2390 : Bucket := ([2526, 298, 851], [[7, 6, 4, 4, 4, 4, 4, 3]])

private theorem hs2390 : b2390.2.all (fun w => decide (numericShortKey w = b2390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2390 : (mixedCheck b2390 || distinguishes numericPairs b2390) = true := by
  rw [show mixedCheck b2390 = true from (numericMixedCheck_eq b2390).symm.trans (by decide +kernel : numericMixedCheck b2390 = true), Bool.true_or]

def b2391 : Bucket := ([2526, 309, 926], [[8, 4, 4, 4, 4, 4, 4, 2, 2]])

private theorem hs2391 : b2391.2.all (fun w => decide (numericShortKey w = b2391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2391 : (mixedCheck b2391 || distinguishes numericPairs b2391) = true := by
  rw [show mixedCheck b2391 = true from (numericMixedCheck_eq b2391).symm.trans (by decide +kernel : numericMixedCheck b2391 = true), Bool.true_or]

def b2392 : Bucket := ([2526, 324, 991], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2392 : b2392.2.all (fun w => decide (numericShortKey w = b2392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2392 : (mixedCheck b2392 || distinguishes numericPairs b2392) = true := by
  rw [show mixedCheck b2392 = true from (numericMixedCheck_eq b2392).symm.trans (by decide +kernel : numericMixedCheck b2392 = true), Bool.true_or]

def b2393 : Bucket := ([2526, 333, 1008], [[6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2393 : b2393.2.all (fun w => decide (numericShortKey w = b2393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2393 : (mixedCheck b2393 || distinguishes numericPairs b2393) = true := by
  rw [show mixedCheck b2393 = true from (numericMixedCheck_eq b2393).symm.trans (by decide +kernel : numericMixedCheck b2393 = true), Bool.true_or]

def b2394 : Bucket := ([2526, 347, 1013], [[7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2394 : b2394.2.all (fun w => decide (numericShortKey w = b2394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2394 : (mixedCheck b2394 || distinguishes numericPairs b2394) = true := by
  rw [show mixedCheck b2394 = true from (numericMixedCheck_eq b2394).symm.trans (by decide +kernel : numericMixedCheck b2394 = true), Bool.true_or]

def b2395 : Bucket := ([2526, 368, 1118], [[14, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2395 : b2395.2.all (fun w => decide (numericShortKey w = b2395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2395 : (mixedCheck b2395 || distinguishes numericPairs b2395) = true := by
  rw [show mixedCheck b2395 = true from (numericMixedCheck_eq b2395).symm.trans (by decide +kernel : numericMixedCheck b2395 = true), Bool.true_or]

def b2396 : Bucket := ([2527, 333, 1018], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2396 : b2396.2.all (fun w => decide (numericShortKey w = b2396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2396 : (mixedCheck b2396 || distinguishes numericPairs b2396) = true := by
  rw [show mixedCheck b2396 = true from (numericMixedCheck_eq b2396).symm.trans (by decide +kernel : numericMixedCheck b2396 = true), Bool.true_or]

def b2397 : Bucket := ([2527, 352, 1038], [[7, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2397 : b2397.2.all (fun w => decide (numericShortKey w = b2397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2397 : (mixedCheck b2397 || distinguishes numericPairs b2397) = true := by
  rw [show mixedCheck b2397 = true from (numericMixedCheck_eq b2397).symm.trans (by decide +kernel : numericMixedCheck b2397 = true), Bool.true_or]

def b2398 : Bucket := ([2527, 355, 1145], [[11, 10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2398 : b2398.2.all (fun w => decide (numericShortKey w = b2398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2398 : (mixedCheck b2398 || distinguishes numericPairs b2398) = true := by
  rw [show mixedCheck b2398 = true from (numericMixedCheck_eq b2398).symm.trans (by decide +kernel : numericMixedCheck b2398 = true), Bool.true_or]

def b2399 : Bucket := ([2529, 312, 920], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2399 : b2399.2.all (fun w => decide (numericShortKey w = b2399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2399 : (mixedCheck b2399 || distinguishes numericPairs b2399) = true := by
  rw [show mixedCheck b2399 = true from (numericMixedCheck_eq b2399).symm.trans (by decide +kernel : numericMixedCheck b2399 = true), Bool.true_or]

def b2400 : Bucket := ([2530, 308, 909], [[5, 5, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs2400 : b2400.2.all (fun w => decide (numericShortKey w = b2400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2400 : (mixedCheck b2400 || distinguishes numericPairs b2400) = true := by
  rw [show mixedCheck b2400 = true from (numericMixedCheck_eq b2400).symm.trans (by decide +kernel : numericMixedCheck b2400 = true), Bool.true_or]

def b2401 : Bucket := ([2530, 343, 1030], [[7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2401 : b2401.2.all (fun w => decide (numericShortKey w = b2401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2401 : (mixedCheck b2401 || distinguishes numericPairs b2401) = true := by
  rw [show mixedCheck b2401 = true from (numericMixedCheck_eq b2401).symm.trans (by decide +kernel : numericMixedCheck b2401 = true), Bool.true_or]

def b2402 : Bucket := ([2531, 329, 1005], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2402 : b2402.2.all (fun w => decide (numericShortKey w = b2402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2402 : (mixedCheck b2402 || distinguishes numericPairs b2402) = true := by
  rw [show mixedCheck b2402 = true from (numericMixedCheck_eq b2402).symm.trans (by decide +kernel : numericMixedCheck b2402 = true), Bool.true_or]

def b2403 : Bucket := ([2531, 336, 1016], [[5, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2403 : b2403.2.all (fun w => decide (numericShortKey w = b2403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2403 : (mixedCheck b2403 || distinguishes numericPairs b2403) = true := by
  rw [show mixedCheck b2403 = true from (numericMixedCheck_eq b2403).symm.trans (by decide +kernel : numericMixedCheck b2403 = true), Bool.true_or]

def b2404 : Bucket := ([2531, 339, 1022], [[5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2404 : b2404.2.all (fun w => decide (numericShortKey w = b2404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2404 : (mixedCheck b2404 || distinguishes numericPairs b2404) = true := by
  rw [show mixedCheck b2404 = true from (numericMixedCheck_eq b2404).symm.trans (by decide +kernel : numericMixedCheck b2404 = true), Bool.true_or]

def b2405 : Bucket := ([2531, 365, 1144], [[12, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2405 : b2405.2.all (fun w => decide (numericShortKey w = b2405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2405 : (mixedCheck b2405 || distinguishes numericPairs b2405) = true := by
  rw [show mixedCheck b2405 = true from (numericMixedCheck_eq b2405).symm.trans (by decide +kernel : numericMixedCheck b2405 = true), Bool.true_or]

def b2406 : Bucket := ([2532, 369, 1176], [[13, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2406 : b2406.2.all (fun w => decide (numericShortKey w = b2406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2406 : (mixedCheck b2406 || distinguishes numericPairs b2406) = true := by
  rw [show mixedCheck b2406 = true from (numericMixedCheck_eq b2406).symm.trans (by decide +kernel : numericMixedCheck b2406 = true), Bool.true_or]

def b2407 : Bucket := ([2533, 357, 1164], [[10, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2407 : b2407.2.all (fun w => decide (numericShortKey w = b2407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2407 : (mixedCheck b2407 || distinguishes numericPairs b2407) = true := by
  rw [show mixedCheck b2407 = true from (numericMixedCheck_eq b2407).symm.trans (by decide +kernel : numericMixedCheck b2407 = true), Bool.true_or]

def b2408 : Bucket := ([2534, 350, 1033], [[7, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2408 : b2408.2.all (fun w => decide (numericShortKey w = b2408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2408 : (mixedCheck b2408 || distinguishes numericPairs b2408) = true := by
  rw [show mixedCheck b2408 = true from (numericMixedCheck_eq b2408).symm.trans (by decide +kernel : numericMixedCheck b2408 = true), Bool.true_or]

def b2409 : Bucket := ([2535, 306, 896], [[7, 7, 7, 7, 4, 1, 1, 1, 1]])

private theorem hs2409 : b2409.2.all (fun w => decide (numericShortKey w = b2409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2409 : (mixedCheck b2409 || distinguishes numericPairs b2409) = true := by
  rw [show mixedCheck b2409 = true from (numericMixedCheck_eq b2409).symm.trans (by decide +kernel : numericMixedCheck b2409 = true), Bool.true_or]

def b2410 : Bucket := ([2535, 372, 1176], [[14, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2410 : b2410.2.all (fun w => decide (numericShortKey w = b2410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2410 : (mixedCheck b2410 || distinguishes numericPairs b2410) = true := by
  rw [show mixedCheck b2410 = true from (numericMixedCheck_eq b2410).symm.trans (by decide +kernel : numericMixedCheck b2410 = true), Bool.true_or]

def b2411 : Bucket := ([2536, 314, 932], [[5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2411 : b2411.2.all (fun w => decide (numericShortKey w = b2411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2411 : (mixedCheck b2411 || distinguishes numericPairs b2411) = true := by
  rw [show mixedCheck b2411 = true from (numericMixedCheck_eq b2411).symm.trans (by decide +kernel : numericMixedCheck b2411 = true), Bool.true_or]

def b2412 : Bucket := ([2536, 325, 995], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2412 : b2412.2.all (fun w => decide (numericShortKey w = b2412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2412 : (mixedCheck b2412 || distinguishes numericPairs b2412) = true := by
  rw [show mixedCheck b2412 = true from (numericMixedCheck_eq b2412).symm.trans (by decide +kernel : numericMixedCheck b2412 = true), Bool.true_or]

def b2413 : Bucket := ([2536, 339, 1008], [[6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2413 : b2413.2.all (fun w => decide (numericShortKey w = b2413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2413 : (mixedCheck b2413 || distinguishes numericPairs b2413) = true := by
  rw [show mixedCheck b2413 = true from (numericMixedCheck_eq b2413).symm.trans (by decide +kernel : numericMixedCheck b2413 = true), Bool.true_or]

def b2414 : Bucket := ([2536, 359, 1160], [[11, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2414 : b2414.2.all (fun w => decide (numericShortKey w = b2414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2414 : (mixedCheck b2414 || distinguishes numericPairs b2414) = true := by
  rw [show mixedCheck b2414 = true from (numericMixedCheck_eq b2414).symm.trans (by decide +kernel : numericMixedCheck b2414 = true), Bool.true_or]

def b2415 : Bucket := ([2537, 311, 929], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2415 : b2415.2.all (fun w => decide (numericShortKey w = b2415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2415 : (mixedCheck b2415 || distinguishes numericPairs b2415) = true := by
  rw [show mixedCheck b2415 = true from (numericMixedCheck_eq b2415).symm.trans (by decide +kernel : numericMixedCheck b2415 = true), Bool.true_or]

def b2416 : Bucket := ([2537, 344, 1001], [[6, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2416 : b2416.2.all (fun w => decide (numericShortKey w = b2416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2416 : (mixedCheck b2416 || distinguishes numericPairs b2416) = true := by
  rw [show mixedCheck b2416 = true from (numericMixedCheck_eq b2416).symm.trans (by decide +kernel : numericMixedCheck b2416 = true), Bool.true_or]

def b2417 : Bucket := ([2537, 354, 1158], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2417 : b2417.2.all (fun w => decide (numericShortKey w = b2417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2417 : (mixedCheck b2417 || distinguishes numericPairs b2417) = true := by
  rw [show mixedCheck b2417 = true from (numericMixedCheck_eq b2417).symm.trans (by decide +kernel : numericMixedCheck b2417 = true), Bool.true_or]

def b2418 : Bucket := ([2537, 364, 1128], [[10, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2418 : b2418.2.all (fun w => decide (numericShortKey w = b2418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2418 : (mixedCheck b2418 || distinguishes numericPairs b2418) = true := by
  rw [show mixedCheck b2418 = true from (numericMixedCheck_eq b2418).symm.trans (by decide +kernel : numericMixedCheck b2418 = true), Bool.true_or]

def b2419 : Bucket := ([2538, 336, 1090], [[8, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2419 : b2419.2.all (fun w => decide (numericShortKey w = b2419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2419 : (mixedCheck b2419 || distinguishes numericPairs b2419) = true := by
  rw [show mixedCheck b2419 = true from (numericMixedCheck_eq b2419).symm.trans (by decide +kernel : numericMixedCheck b2419 = true), Bool.true_or]

def b2420 : Bucket := ([2540, 300, 848], [[6, 5, 5, 4, 4, 3, 3, 3, 3]])

private theorem hs2420 : b2420.2.all (fun w => decide (numericShortKey w = b2420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2420 : (mixedCheck b2420 || distinguishes numericPairs b2420) = true := by
  rw [show mixedCheck b2420 = true from (numericMixedCheck_eq b2420).symm.trans (by decide +kernel : numericMixedCheck b2420 = true), Bool.true_or]

def b2421 : Bucket := ([2540, 363, 1190], [[12, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2421 : b2421.2.all (fun w => decide (numericShortKey w = b2421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2421 : (mixedCheck b2421 || distinguishes numericPairs b2421) = true := by
  rw [show mixedCheck b2421 = true from (numericMixedCheck_eq b2421).symm.trans (by decide +kernel : numericMixedCheck b2421 = true), Bool.true_or]

def b2422 : Bucket := ([2541, 369, 1235], [[12, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2422 : b2422.2.all (fun w => decide (numericShortKey w = b2422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2422 : (mixedCheck b2422 || distinguishes numericPairs b2422) = true := by
  rw [show mixedCheck b2422 = true from (numericMixedCheck_eq b2422).symm.trans (by decide +kernel : numericMixedCheck b2422 = true), Bool.true_or]

def b2423 : Bucket := ([2542, 303, 858], [[6, 5, 5, 5, 5, 4, 2, 2, 2]])

private theorem hs2423 : b2423.2.all (fun w => decide (numericShortKey w = b2423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2423 : (mixedCheck b2423 || distinguishes numericPairs b2423) = true := by
  rw [show mixedCheck b2423 = true from (numericMixedCheck_eq b2423).symm.trans (by decide +kernel : numericMixedCheck b2423 = true), Bool.true_or]

def b2424 : Bucket := ([2543, 341, 994], [[6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2424 : b2424.2.all (fun w => decide (numericShortKey w = b2424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2424 : (mixedCheck b2424 || distinguishes numericPairs b2424) = true := by
  rw [show mixedCheck b2424 = true from (numericMixedCheck_eq b2424).symm.trans (by decide +kernel : numericMixedCheck b2424 = true), Bool.true_or]

def b2425 : Bucket := ([2543, 356, 1170], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2425 : b2425.2.all (fun w => decide (numericShortKey w = b2425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2425 : (mixedCheck b2425 || distinguishes numericPairs b2425) = true := by
  rw [show mixedCheck b2425 = true from (numericMixedCheck_eq b2425).symm.trans (by decide +kernel : numericMixedCheck b2425 = true), Bool.true_or]

def b2426 : Bucket := ([2545, 345, 1123], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2426 : b2426.2.all (fun w => decide (numericShortKey w = b2426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2426 : (mixedCheck b2426 || distinguishes numericPairs b2426) = true := by
  rw [show mixedCheck b2426 = true from (numericMixedCheck_eq b2426).symm.trans (by decide +kernel : numericMixedCheck b2426 = true), Bool.true_or]

def b2427 : Bucket := ([2545, 366, 1158], [[11, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2427 : b2427.2.all (fun w => decide (numericShortKey w = b2427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2427 : (mixedCheck b2427 || distinguishes numericPairs b2427) = true := by
  rw [show mixedCheck b2427 = true from (numericMixedCheck_eq b2427).symm.trans (by decide +kernel : numericMixedCheck b2427 = true), Bool.true_or]

def b2428 : Bucket := ([2545, 369, 1164], [[12, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2428 : b2428.2.all (fun w => decide (numericShortKey w = b2428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2428 : (mixedCheck b2428 || distinguishes numericPairs b2428) = true := by
  rw [show mixedCheck b2428 = true from (numericMixedCheck_eq b2428).symm.trans (by decide +kernel : numericMixedCheck b2428 = true), Bool.true_or]

def b2429 : Bucket := ([2546, 303, 886], [[6, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs2429 : b2429.2.all (fun w => decide (numericShortKey w = b2429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2429 : (mixedCheck b2429 || distinguishes numericPairs b2429) = true := by
  rw [show mixedCheck b2429 = true from (numericMixedCheck_eq b2429).symm.trans (by decide +kernel : numericMixedCheck b2429 = true), Bool.true_or]

def b2430 : Bucket := ([2546, 326, 971], [[5, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2430 : b2430.2.all (fun w => decide (numericShortKey w = b2430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2430 : (mixedCheck b2430 || distinguishes numericPairs b2430) = true := by
  rw [show mixedCheck b2430 = true from (numericMixedCheck_eq b2430).symm.trans (by decide +kernel : numericMixedCheck b2430 = true), Bool.true_or]

def b2431 : Bucket := ([2546, 335, 998], [[5, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2431 : b2431.2.all (fun w => decide (numericShortKey w = b2431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass2431 : (mixedCheck b2431 || distinguishes numericPairs b2431) = true := by
  rw [show mixedCheck b2431 = true from (numericMixedCheck_eq b2431).symm.trans (by decide +kernel : numericMixedCheck b2431 = true), Bool.true_or]

def chunk18 : List Bucket := [b2304, b2305, b2306, b2307, b2308, b2309, b2310, b2311, b2312, b2313, b2314, b2315, b2316, b2317, b2318, b2319, b2320, b2321, b2322, b2323, b2324, b2325, b2326, b2327, b2328, b2329, b2330, b2331, b2332, b2333, b2334, b2335, b2336, b2337, b2338, b2339, b2340, b2341, b2342, b2343, b2344, b2345, b2346, b2347, b2348, b2349, b2350, b2351, b2352, b2353, b2354, b2355, b2356, b2357, b2358, b2359, b2360, b2361, b2362, b2363, b2364, b2365, b2366, b2367, b2368, b2369, b2370, b2371, b2372, b2373, b2374, b2375, b2376, b2377, b2378, b2379, b2380, b2381, b2382, b2383, b2384, b2385, b2386, b2387, b2388, b2389, b2390, b2391, b2392, b2393, b2394, b2395, b2396, b2397, b2398, b2399, b2400, b2401, b2402, b2403, b2404, b2405, b2406, b2407, b2408, b2409, b2410, b2411, b2412, b2413, b2414, b2415, b2416, b2417, b2418, b2419, b2420, b2421, b2422, b2423, b2424, b2425, b2426, b2427, b2428, b2429, b2430, b2431]

theorem chunk18_checks : chunk18.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, Bool.true_and, pass2304, pass2305, pass2306, pass2307, pass2308, pass2309, pass2310, pass2311, pass2312, pass2313, pass2314, pass2315, pass2316, pass2317, pass2318, pass2319, pass2320, pass2321, pass2322, pass2323, pass2324, pass2325, pass2326, pass2327, pass2328, pass2329, pass2330, pass2331, pass2332, pass2333, pass2334, pass2335, pass2336, pass2337, pass2338, pass2339, pass2340, pass2341, pass2342, pass2343, pass2344, pass2345, pass2346, pass2347, pass2348, pass2349, pass2350, pass2351, pass2352, pass2353, pass2354, pass2355, pass2356, pass2357, pass2358, pass2359, pass2360, pass2361, pass2362, pass2363, pass2364, pass2365, pass2366, pass2367, pass2368, pass2369, pass2370, pass2371, pass2372, pass2373, pass2374, pass2375, pass2376, pass2377, pass2378, pass2379, pass2380, pass2381, pass2382, pass2383, pass2384, pass2385, pass2386, pass2387, pass2388, pass2389, pass2390, pass2391, pass2392, pass2393, pass2394, pass2395, pass2396, pass2397, pass2398, pass2399, pass2400, pass2401, pass2402, pass2403, pass2404, pass2405, pass2406, pass2407, pass2408, pass2409, pass2410, pass2411, pass2412, pass2413, pass2414, pass2415, pass2416, pass2417, pass2418, pass2419, pass2420, pass2421, pass2422, pass2423, pass2424, pass2425, pass2426, pass2427, pass2428, pass2429, pass2430, pass2431]

theorem chunk18_keys : chunk18.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk18, List.all_cons, List.all_nil, Bool.true_and, hs2304, hs2305, hs2306, hs2307, hs2308, hs2309, hs2310, hs2311, hs2312, hs2313, hs2314, hs2315, hs2316, hs2317, hs2318, hs2319, hs2320, hs2321, hs2322, hs2323, hs2324, hs2325, hs2326, hs2327, hs2328, hs2329, hs2330, hs2331, hs2332, hs2333, hs2334, hs2335, hs2336, hs2337, hs2338, hs2339, hs2340, hs2341, hs2342, hs2343, hs2344, hs2345, hs2346, hs2347, hs2348, hs2349, hs2350, hs2351, hs2352, hs2353, hs2354, hs2355, hs2356, hs2357, hs2358, hs2359, hs2360, hs2361, hs2362, hs2363, hs2364, hs2365, hs2366, hs2367, hs2368, hs2369, hs2370, hs2371, hs2372, hs2373, hs2374, hs2375, hs2376, hs2377, hs2378, hs2379, hs2380, hs2381, hs2382, hs2383, hs2384, hs2385, hs2386, hs2387, hs2388, hs2389, hs2390, hs2391, hs2392, hs2393, hs2394, hs2395, hs2396, hs2397, hs2398, hs2399, hs2400, hs2401, hs2402, hs2403, hs2404, hs2405, hs2406, hs2407, hs2408, hs2409, hs2410, hs2411, hs2412, hs2413, hs2414, hs2415, hs2416, hs2417, hs2418, hs2419, hs2420, hs2421, hs2422, hs2423, hs2424, hs2425, hs2426, hs2427, hs2428, hs2429, hs2430, hs2431]

end AllDiagrams.NumericCompact36
